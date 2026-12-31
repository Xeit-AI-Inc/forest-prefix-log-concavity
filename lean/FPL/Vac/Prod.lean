import FPL.HardCore.Innovations
import FPL.Coins.Tower

/-!
# 5.4: the product bound

`E t^m = P(S ∩ A = ∅)`, and this probability is at most `∏ v, (1 + y_v)/(1 + ρ_v)`, where `y_v = 0` on `A` and
`y_v = λ ∏ (1 - r_c)`, over the children `c ∉ A` of `v`, for `v ∉ A`.  Proof: the process from the roots down with
coins `s_v = y_v/(1+y_v)` gives every independent set `T` that avoids `A` at least the probability
`λ^|T| ∏ (1 - s_v)`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Vac.Tree

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- The factor of `v` in the probability of `T`, for coins with probabilities `s`. -/
noncomputable def gf (R : Rooting G) (s : V → ℝ) (T : Finset V) (v : V) : ℝ :=
  if HardCore.Forest.paIn R T v then (if v ∈ T then 0 else 1) else (if v ∈ T then s v else 1 - s v)

/-- The process with coins `s` has total probability one. -/
lemma sum_gf (R : Rooting G) (s : V → ℝ) : ∑ T : Finset V, ∏ v, gf R s T v = 1 := by
  have h1 : ∀ T : Finset V, ∏ v, gf R s T v =
      ∑ ξ : V → Bool, (if HardCore.Forest.cS R ξ = T then ∏ v, (if ξ v then s v else 1 - s v) else 0) := by
    intro T
    have h2 : ∀ v, gf R s T v = ∑ b : Bool, if (v ∈ T ↔ b = true ∧ ¬ HardCore.Forest.paIn R T v) then
        (if b then s v else 1 - s v) else 0 := by
      intro v
      rw [Fintype.sum_bool]
      unfold gf
      by_cases hp : HardCore.Forest.paIn R T v <;> by_cases hv : v ∈ T <;> simp [hp, hv]
    rw [Finset.prod_congr rfl fun v _ => h2 v, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun ξ _ => ?_
    rw [Finset.prod_ite_zero]
    simp only [HardCore.Forest.cS_eq_iff, mem_univ, true_implies]
  rw [Finset.sum_congr rfl fun T _ => h1 T, Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, ite_true]
  rw [← Fintype.prod_sum (fun v (b : Bool) => if b then s v else 1 - s v)]
  exact Finset.prod_eq_one fun v _ => by simp

lemma gf_nonneg (R : Rooting G) {s : V → ℝ} (h0 : ∀ v, 0 ≤ s v) (h1 : ∀ v, s v ≤ 1) (T : Finset V) (v : V) :
    0 ≤ gf R s T v := by
  unfold gf
  split_ifs
  exacts [le_rfl, zero_le_one, h0 v, sub_nonneg.2 (h1 v)]

/-- A lower bound for the probability of an independent set. -/
lemma prod_gf_ge (R : Rooting G) {l : ℝ} (hl : 0 < l) (y : V → ℝ) (hy : ∀ v, 0 ≤ y v) (T : Finset V)
    (hT : IsInd G T) (h : ∀ v ∈ T, l * ∏ c ∈ R.ch v, (1 + y c)⁻¹ ≤ y v) :
    l ^ T.card * ∏ v, (1 + y v)⁻¹ ≤ ∏ v, gf R (fun v => y v / (1 + y v)) T v := by
  have hp : ∀ v, 0 < 1 + y v := fun v => by linarith [hy v]
  have hi : ∀ v, 1 - y v / (1 + y v) = (1 + y v)⁻¹ := fun v => by have := (hp v).ne'; field_simp; ring
  have h1 : ∀ v, gf R (fun v => y v / (1 + y v)) T v =
      (if v ∈ T then y v else 1) * (if HardCore.Forest.paIn R T v then 1 else (1 + y v)⁻¹) := by
    intro v
    unfold gf
    by_cases hp : HardCore.Forest.paIn R T v
    · have hv : v ∉ T := by
        obtain ⟨u, hu, huT⟩ := hp
        exact fun hv => hT v hv u huT ((R.adj_iff v u).2 (Or.inl hu))
      simp [hp, hv]
    · by_cases hv : v ∈ T
      · simp [hp, hv, div_eq_mul_inv]
      · simp [hp, hv, hi]
  have h2 : l ^ T.card * ∏ c, (if HardCore.Forest.paIn R T c then (1 + y c)⁻¹ else 1) ≤ ∏ v, (if v ∈ T then y v else 1) := by
    rw [Finset.prod_ite_mem, univ_inter]
    refine le_trans (le_of_eq ?_) (Finset.prod_le_prod₀ (fun v _ => ?_) h)
    · rw [Finset.prod_mul_distrib, Finset.prod_const]
      congr 1
      rw [Finset.prod_comm' (t' := univ.filter (HardCore.Forest.paIn R T))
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
        simp only [HardCore.Forest.mem_ch, mem_filter, mem_univ, true_and, HardCore.Forest.paIn]
        exact ⟨fun h => ⟨h, v, h.2, h.1⟩, fun h => h.1⟩
    · exact mul_nonneg hl.le (Finset.prod_nonneg fun c _ => (inv_pos.2 (hp c)).le)
  rw [Finset.prod_congr rfl fun v _ => h1 v, Finset.prod_mul_distrib]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2
    (Finset.prod_nonneg fun v _ => by split_ifs; exacts [zero_le_one, (inv_pos.2 (hp v)).le]))
  rw [mul_assoc, ← Finset.prod_mul_distrib]
  congr 1
  refine Finset.prod_congr rfl fun v _ => ?_
  split_ifs <;> ring

/-- `1/Z = ∏ (1 - r_v)`. -/
lemma inv_Z (R : Rooting G) {l : ℝ} (hl : 0 < l) : (Z G l)⁻¹ = ∏ v, (1 - R.r l v) := by
  have h := HardCore.Forest.hc_eq_prod R hl ∅
  rw [HardCore.Forest.prod_fac_of_ind R hl ∅ (Coins.Tower.ind_empty G), hc, ite_eq_left (Coins.Tower.ind_empty G)] at h
  simpa using h

/-- `E t^m` is the probability that `S` avoids `A`. -/
lemma ex_vac (G : SimpleGraph V) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) =
      (∑ T ∈ univ.filter (fun T : Finset V => IsInd G T ∧ Disjoint T A), l ^ T.card) * (Z G l)⁻¹ := by
  have h := Coins.Tower.tower G hl hA (fun _ j => if j = 0 then 1 else 0)
  have e1 : ∀ T, ∑ j ∈ range (mA G A T + 1), bin (qq l) (mA G A T) (j : ℤ) * (if j = 0 then (1 : ℝ) else 0) =
      (1 - qq l) ^ mA G A T := by
    intro T
    rw [Finset.sum_eq_single 0]
    · simp [bin]
    · intro j _ hj; simp [hj]
    · simp
  simp only [e1] at h
  rw [← h, ex, Finset.sum_filter, Finset.sum_mul]
  refine Finset.sum_congr rfl fun T _ => ?_
  rw [hc, div_eq_mul_inv]
  simp only [Finset.card_eq_zero, ← Finset.disjoint_iff_inter_eq_empty]
  by_cases h1 : IsInd G T <;> by_cases h2 : Disjoint T A <;> simp [h1, h2]

/-- `y_v`. -/
noncomputable def yy (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : ℝ :=
  if v ∈ A then 0 else l * ∏ c ∈ R.ch v, (if c ∈ A then 1 else 1 - R.r l c)

lemma yy_nonneg (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) : 0 ≤ yy R l A v := by
  unfold yy
  split_ifs
  · exact le_rfl
  · refine mul_nonneg hl.le (Finset.prod_nonneg fun c _ => ?_)
    split_ifs
    exacts [zero_le_one, (HardCore.Forest.one_sub_r_pos R hl c).le]

lemma rho_le_yy (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) {v : V} (hv : v ∉ A) :
    R.rho l v ≤ yy R l A v := by
  rw [yy, ite_eq_right hv, HardCore.Forest.rho_eq]
  refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun c _ => (HardCore.Forest.one_sub_r_pos R hl c).le) fun c _ => ?_) hl.le
  split_ifs
  exacts [by linarith [HardCore.Forest.r_pos R hl c], le_rfl]

/-- The product bound. -/
theorem prod_bound (R : Rooting G) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : IsInd G A) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤
      Real.exp (∑ v, (Real.log (1 + yy R l A v) - R.eta l v)) := by
  have hy := yy_nonneg R hl A
  have hp : ∀ v, 0 < 1 + yy R l A v := fun v => by linarith [hy v]
  have hr : ∀ v, 0 < 1 + R.rho l v := fun v => by linarith [HardCore.Forest.rho_pos R hl v]
  have e : Real.exp (∑ v, (Real.log (1 + yy R l A v) - R.eta l v)) =
      (∏ v, (1 + yy R l A v)) * (Z G l)⁻¹ := by
    rw [Real.exp_sum, inv_Z R hl, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun v _ => ?_
    rw [Real.exp_sub, Real.exp_log (hp v), Rooting.eta, Real.exp_log (hr v), HardCore.Forest.one_sub_r R hl]
    ring
  rw [ex_vac G hl hA, e]
  refine mul_le_mul_of_nonneg_right ?_ (inv_pos.2 (HardCore.Forest.Z_pos G hl)).le
  have hs0 : ∀ v, 0 ≤ yy R l A v / (1 + yy R l A v) := fun v => div_nonneg (hy v) (hp v).le
  have hs1 : ∀ v, yy R l A v / (1 + yy R l A v) ≤ 1 := fun v => (div_le_one (hp v)).2 (by linarith)
  have h1 : ∑ T ∈ univ.filter (fun T : Finset V => IsInd G T ∧ Disjoint T A),
      l ^ T.card * ∏ v, (1 + yy R l A v)⁻¹ ≤ 1 := by
    refine le_trans ?_ (sum_gf R (fun v => yy R l A v / (1 + yy R l A v))).le
    refine (Finset.sum_le_sum fun T hT => ?_).trans (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      fun T _ _ => Finset.prod_nonneg fun v _ => gf_nonneg R hs0 hs1 T v)
    obtain ⟨-, hI, hD⟩ := mem_filter.1 hT
    refine prod_gf_ge R hl _ hy T hI fun v hv => ?_
    have hvA : v ∉ A := fun h => Finset.disjoint_left.1 hD hv h
    conv_rhs => rw [yy, ite_eq_right hvA]
    refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun c _ => (inv_pos.2 (hp c)).le) fun c _ => ?_) hl.le
    split_ifs with hc
    · rw [yy, ite_eq_left hc]; norm_num
    · rw [HardCore.Forest.one_sub_r R hl, one_div]
      exact inv_anti₀ (hr c) (by linarith [rho_le_yy R hl A hc])
  rw [← Finset.sum_mul, Finset.prod_inv_distrib] at h1
  exact (mul_inv_le_iff₀ (Finset.prod_pos fun v _ => hp v)).1 h1 |>.trans (by rw [one_mul])

end FPL.Vac.Tree
