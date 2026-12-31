import FPL.Setting

/-!
# 3.1: bounds for the root recursion

The recursion 3.1 along a rooting: induction up and down, the bounds of `ρ_v` and `r_v` (3.1(b)), and the
independent coins of 3.1(d).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Forest

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-! ## The recursion -/

lemma mem_ch (R : Rooting G) {v c : V} : c ∈ R.ch v ↔ R.par c = some v := by simp [Rooting.ch]

lemma rho_eq (R : Rooting G) (l : ℝ) (v : V) :
    R.rho l v = l * ∏ c ∈ R.ch v, (1 - R.r l c) := by
  rw [Rooting.rho]
  congr 1
  exact Finset.prod_attach (R.ch v) (fun c => 1 - R.rho l c / (1 + R.rho l c))

lemma dcoef_eq (R : Rooting G) (l : ℝ) (c : V → ℝ) (v : V) :
    R.dcoef l c v = c v - ∑ i ∈ R.ch v, R.r l i * R.dcoef l c i := by
  rw [Rooting.dcoef]
  congr 1
  exact Finset.sum_attach (R.ch v) (fun i => R.r l i * R.dcoef l c i)

/-- Induction from the vertices without children up to the roots. -/
lemma up_induction (R : Rooting G) {P : V → Prop} (h : ∀ v, (∀ c ∈ R.ch v, P c) → P v) (v : V) :
    P v := by
  induction hn : univ.sup R.rk - R.rk v using Nat.strong_induction_on generalizing v with
  | _ n ih => exact h v fun c hc => ih _ (hn ▸ R.sup_sub_lt hc) c rfl

/-- Induction from the roots down. -/
lemma down_induction (R : Rooting G) {P : V → Prop} (h : ∀ v, (∀ u, R.par v = some u → P u) → P v)
    (v : V) : P v := by
  induction hn : R.rk v using Nat.strong_induction_on generalizing v with
  | _ n ih => exact h v fun u hu => ih _ (hn ▸ R.rk_lt u v hu) u rfl

lemma rho_pos (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 < R.rho l v := by
  refine up_induction R (P := fun v => 0 < R.rho l v) (fun v ih => ?_) v
  rw [rho_eq]
  refine mul_pos hl (Finset.prod_pos fun c hc => ?_)
  have h := ih c hc
  have : 1 - R.r l c = 1 / (1 + R.rho l c) := by unfold Rooting.r; field_simp; ring
  rw [this]; positivity

lemma one_sub_r (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    1 - R.r l v = 1 / (1 + R.rho l v) := by
  have h := rho_pos R hl v
  unfold Rooting.r; field_simp; ring

lemma r_pos (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 < R.r l v := by
  have h := rho_pos R hl v
  unfold Rooting.r; positivity

lemma one_sub_r_pos (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 < 1 - R.r l v := by
  have h := rho_pos R hl v
  rw [one_sub_r R hl]; positivity

lemma r_eq (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    R.r l v = R.rho l v * (1 - R.r l v) := by
  rw [one_sub_r R hl]; unfold Rooting.r; ring

lemma w_eq (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    R.w l v = ∏ c ∈ R.ch v, (1 - R.r l c) := by
  unfold Rooting.w; rw [rho_eq]; field_simp

/-- **[3.1(b)]** `0 < ρ_v ≤ λ` and `0 < r_v ≤ q`; with `w_v = ρ_v/λ`: `0 < w_v ≤ 1`, and `w_v = 1` exactly when `v` has
no child. -/
theorem _root_.FPL.HardCore.rho_r_bounds (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    0 < R.rho l v ∧ R.rho l v ≤ l ∧ 0 < R.r l v ∧ R.r l v ≤ qq l ∧ 0 < R.w l v ∧ R.w l v ≤ 1 ∧
      (R.w l v = 1 ↔ R.ch v = ∅) := by
  have h0 := rho_pos R hl v
  have hw0 : 0 < R.w l v := div_pos h0 hl
  have hw1 : R.w l v ≤ 1 := by
    rw [w_eq R hl]
    exact Finset.prod_le_one₀ (fun c _ => (one_sub_r_pos R hl c).le)
      fun c _ => by linarith [r_pos R hl c]
  have h1 : R.rho l v ≤ l := by
    have := (div_le_one hl).1 hw1
    exact this
  refine ⟨h0, h1, r_pos R hl v, ?_, hw0, hw1, ⟨fun h => ?_, fun h => ?_⟩⟩
  · unfold Rooting.r qq
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  · by_contra hne
    obtain ⟨c, hc⟩ := Finset.nonempty_iff_ne_empty.2 hne
    rw [w_eq R hl] at h
    have : ∏ c ∈ R.ch v, (1 - R.r l c) < ∏ c ∈ R.ch v, (1 : ℝ) :=
      Finset.prod_lt_prod₀ (fun c _ => one_sub_r_pos R hl c) (fun c _ => by linarith [r_pos R hl c])
        ⟨c, hc, by linarith [r_pos R hl c]⟩
    rw [h, Finset.prod_const_one] at this
    exact lt_irrefl _ this
  · rw [w_eq R hl, h, Finset.prod_empty]

/-! ## The construction from the roots down -/

/-- `v ∈ S'`, for the coins `ξ`. -/
def inS (R : Rooting G) (ξ : V → Bool) (v : V) : Prop :=
  ξ v = true ∧ ∀ u, (h : R.par v = some u) → ¬ inS R ξ u
termination_by R.rk v
decreasing_by exact R.rk_lt _ _ h

/-- The set `S'` of 2.1 (d). -/
noncomputable def cS (R : Rooting G) (ξ : V → Bool) : Finset V := univ.filter (inS R ξ)

/-- The probability of the coins `ξ`. -/
noncomputable def coin (R : Rooting G) (l : ℝ) (ξ : V → Bool) : ℝ :=
  ∏ v, (if ξ v then R.r l v else 1 - R.r l v)

lemma mem_cS (R : Rooting G) (ξ : V → Bool) (v : V) :
    v ∈ cS R ξ ↔ ξ v = true ∧ ∀ u, R.par v = some u → u ∉ cS R ξ := by
  simp only [cS, mem_filter, mem_univ, true_and]
  rw [inS]

lemma cS_unique (R : Rooting G) (ξ : V → Bool) (T : Finset V)
    (h : ∀ v, v ∈ T ↔ ξ v = true ∧ ∀ u, R.par v = some u → u ∉ T) : cS R ξ = T := by
  ext v
  refine down_induction R (P := fun v => v ∈ cS R ξ ↔ v ∈ T) (fun v ih => ?_) v
  rw [mem_cS, h]
  exact and_congr_right fun _ => forall₂_congr fun u hu => not_congr (ih u hu)

/-- The parent of `v` lies in `T`. -/
def paIn (R : Rooting G) (T : Finset V) (v : V) : Prop := ∃ u, R.par v = some u ∧ u ∈ T

lemma not_paIn (R : Rooting G) (T : Finset V) (v : V) :
    ¬ paIn R T v ↔ ∀ u, R.par v = some u → u ∉ T := by simp [paIn]

lemma mem_cS' (R : Rooting G) (ξ : V → Bool) (v : V) :
    v ∈ cS R ξ ↔ ξ v = true ∧ ¬ paIn R (cS R ξ) v := by rw [mem_cS, not_paIn]

lemma cS_eq_iff (R : Rooting G) (ξ : V → Bool) (T : Finset V) :
    cS R ξ = T ↔ ∀ v, v ∈ T ↔ ξ v = true ∧ ¬ paIn R T v := by
  constructor
  · rintro rfl v; exact mem_cS' R ξ v
  · intro h; exact cS_unique R ξ T fun v => by rw [h, not_paIn]

/-- The conditional probability of the state of `v` in `T`, given the state of its parent. -/
noncomputable def fac (R : Rooting G) (l : ℝ) (T : Finset V) (v : V) : ℝ :=
  if paIn R T v then (if v ∈ T then 0 else 1) else (if v ∈ T then R.r l v else 1 - R.r l v)

lemma sum_coin_fiber (R : Rooting G) (l : ℝ) (T : Finset V) :
    ∑ ξ : V → Bool, (if cS R ξ = T then coin R l ξ else 0) = ∏ v, fac R l T v := by
  have h1 : ∀ v, fac R l T v = ∑ b : Bool, if (v ∈ T ↔ b = true ∧ ¬ paIn R T v) then
      (if b then R.r l v else 1 - R.r l v) else 0 := by
    intro v
    rw [Fintype.sum_bool]
    unfold fac
    by_cases hp : paIn R T v <;> by_cases hv : v ∈ T <;> simp [hp, hv]
  rw [Finset.prod_congr rfl fun v _ => h1 v, Fintype.prod_sum]
  refine Finset.sum_congr rfl fun ξ _ => ?_
  rw [Finset.prod_ite_zero]
  simp only [cS_eq_iff, mem_univ, true_implies]
  rfl

lemma sum_coin (R : Rooting G) (l : ℝ) : ∑ ξ : V → Bool, coin R l ξ = 1 := by
  unfold coin
  rw [← Fintype.prod_sum (fun v (b : Bool) => if b then R.r l v else 1 - R.r l v)]
  exact Finset.prod_eq_one fun v _ => by simp

lemma prod_fac_of_not_ind (R : Rooting G) (l : ℝ) (T : Finset V) (hT : ¬ IsInd G T) :
    ∏ v, fac R l T v = 0 := by
  have key : ∀ u v, u ∈ T → v ∈ T → R.par u = some v → ∏ v, fac R l T v = 0 := by
    intro u v hu hv h
    refine Finset.prod_eq_zero (mem_univ u) ?_
    rw [fac, ite_eq_left ⟨v, h, hv⟩, ite_eq_left hu]
  unfold IsInd at hT
  push Not at hT
  obtain ⟨u, hu, v, hv, h⟩ := hT
  rcases (R.adj_iff u v).1 h with h | h
  · exact key u v hu hv h
  · exact key v u hv hu h

lemma prod_fac_of_ind (R : Rooting G) {l : ℝ} (hl : 0 < l) (T : Finset V) (hT : IsInd G T) :
    ∏ v, fac R l T v = l ^ T.card * ∏ v, (1 - R.r l v) := by
  have h1 : ∀ v, fac R l T v =
      (if v ∈ T then R.rho l v else 1) * (if paIn R T v then 1 else 1 - R.r l v) := by
    intro v
    unfold fac
    by_cases hp : paIn R T v
    · have hv : v ∉ T := by
        obtain ⟨u, hu, huT⟩ := hp
        exact fun hv => hT v hv u huT ((R.adj_iff v u).2 (Or.inl hu))
      simp [hp, hv]
    · by_cases hv : v ∈ T
      · simp only [hp, hv, ite_true, ite_false]; exact r_eq R hl v
      · simp [hp, hv]
  have h2 : ∏ v, (if v ∈ T then R.rho l v else 1) =
      l ^ T.card * ∏ c, (if paIn R T c then 1 - R.r l c else 1) := by
    rw [Finset.prod_ite_mem, univ_inter, Finset.prod_congr rfl fun v _ => rho_eq R l v,
      Finset.prod_mul_distrib, Finset.prod_const]
    congr 1
    rw [Finset.prod_comm' (t' := univ.filter (paIn R T))
      (s' := fun c => T.filter fun v => R.par c = some v)]
    · rw [Finset.prod_filter]
      refine Finset.prod_congr rfl fun c _ => ?_
      split_ifs with h
      · obtain ⟨u, hu, huT⟩ := h
        have : (T.filter fun v => R.par c = some v) = {u} := by
          ext x; simp only [mem_filter, mem_singleton, hu, Option.some.injEq]
          exact ⟨fun h => h.2.symm, fun h => by subst h; exact ⟨huT, rfl⟩⟩
        rw [this, Finset.prod_singleton]
      · rfl
    · intro v c
      simp only [mem_ch, mem_filter, mem_univ, true_and, paIn]
      exact ⟨fun h => ⟨h, v, h.2, h.1⟩, fun h => h.1⟩
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_mul_distrib, h2, mul_assoc,
    ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> ring

lemma Z_pos (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) : 0 < Z G l := by
  refine Finset.sum_pos' (fun T _ => by split_ifs <;> positivity) ⟨∅, mem_univ _, ?_⟩
  rw [ite_eq_left (show IsInd G ∅ from fun u hu => absurd hu (Finset.notMem_empty u))]
  positivity

/-- The hard-core law is the product of the conditional probabilities. -/
lemma hc_eq_prod (R : Rooting G) {l : ℝ} (hl : 0 < l) (T : Finset V) :
    hc G l T = ∏ v, fac R l T v := by
  have h1 : ∀ T, ∏ v, fac R l T v = (if IsInd G T then l ^ T.card else 0) * ∏ v, (1 - R.r l v) := by
    intro T
    split_ifs with h
    · exact prod_fac_of_ind R hl T h
    · rw [prod_fac_of_not_ind R l T h, zero_mul]
  have h2 : Z G l * ∏ v, (1 - R.r l v) = 1 := by
    rw [Z, Finset.sum_mul, ← Finset.sum_congr rfl fun T _ => h1 T,
      ← Finset.sum_congr rfl fun T _ => sum_coin_fiber R l T, Finset.sum_comm]
    simpa using sum_coin R l
  have h3 := (Z_pos G hl).ne'
  rw [h1, hc, div_eq_iff h3, mul_assoc, mul_comm (∏ v, _), h2, mul_one]

/-- **[3.1, remark]** `S` is built from independent coins `ξ_v` with success probabilities `r_v`, from the roots down. -/
theorem _root_.FPL.HardCore.s2_1d (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) :
    ∃ Φ : (V → Bool) → Finset V,
      (∀ ξ v, v ∈ Φ ξ ↔ ξ v = true ∧ ∀ u, R.par v = some u → u ∉ Φ ξ) ∧
      ∀ T, hc G l T = ∑ ξ : V → Bool, if Φ ξ = T then ∏ v, (if ξ v then R.r l v else 1 - R.r l v) else 0 :=
  ⟨cS R, mem_cS R, fun T => by rw [hc_eq_prod R hl, ← sum_coin_fiber]; rfl⟩

end FPL.HardCore.Forest

#print axioms FPL.HardCore.rho_r_bounds
