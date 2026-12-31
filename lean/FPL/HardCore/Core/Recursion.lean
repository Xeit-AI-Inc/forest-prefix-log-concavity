import FPL.HardCore.Core.Coins

/-!
# 3.1: the root recursion

`R` is a rooting of `G` (so `G` is a forest) and `V_v = R.below v`.  `ex_occ` is 3.1(a): if `f` depends only on `S`
outside `V_v` and vanishes when the parent of `v` is in `S`, then `E[1_{v∈S} f] = r_v E f`.  The proof is an induction
from the leaves that uses only the toggle identity: toggling `v` gives
`E[1_{v∈S} f] = λ E[f · 1_{v∉S} · ∏_c 1_{c∉S}]` (product over the children `c`), and the children are removed one at a
time, each at the price of the factor `1 - r_c`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rooting G) {l : ℝ}

/-! ## Children and subtrees -/

lemma mem_ch {c v : V} : c ∈ R.ch v ↔ R.par c = some v := by simp [Rooting.ch]

lemma mem_below {u v : V} : u ∈ R.below v ↔ Relation.ReflTransGen (fun a b => R.par a = some b) u v := by
  simp [Rooting.below]

lemma self_mem_below (v : V) : v ∈ R.below v := (mem_below R).2 Relation.ReflTransGen.refl

/-- A vertex of `V_v` is `v` or has larger rank. -/
lemma rk_below {u v : V} (h : u ∈ R.below v) : u = v ∨ R.rk v < R.rk u := by
  rw [mem_below] at h
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => exact Or.inl rfl
  | head h _ ih =>
    have := R.rk_lt _ _ h
    rcases ih with rfl | ih
    · exact Or.inr this
    · exact Or.inr (ih.trans this)

lemma below_of_par {u w v : V} (h : R.par u = some w) (hw : w ∈ R.below v) : u ∈ R.below v :=
  (mem_below R).2 (Relation.ReflTransGen.head h ((mem_below R).1 hw))

/-- The parent of `v` is not in `V_v`. -/
lemma par_not_below {u v : V} (h : R.par v = some u) : u ∉ R.below v := by
  intro hu
  have h1 := R.rk_lt u v h
  rcases rk_below R hu with rfl | h2 <;> omega

lemma below_child_subset {c v : V} (hc : c ∈ R.ch v) : R.below c ⊆ R.below v := fun u hu =>
  (mem_below R).2 (((mem_below R).1 hu).tail ((mem_ch R).1 hc))

lemma not_mem_below_child {c v : V} (hc : c ∈ R.ch v) : v ∉ R.below c :=
  par_not_below R ((mem_ch R).1 hc)

/-- A child of `v` is not in the subtree of another child of `v`. -/
lemma sibling_not_below {c c' v : V} (hc : c ∈ R.ch v) (hc' : c' ∈ R.ch v) (h : c' ≠ c) :
    c' ∉ R.below c := by
  intro hb
  rcases Relation.ReflTransGen.cases_head ((mem_below R).1 hb) with rfl | ⟨w, hw, hwc⟩
  · exact h rfl
  · have e : w = v := Option.some.inj (hw.symm.trans ((mem_ch R).1 hc'))
    exact not_mem_below_child R hc ((mem_below R).2 (e ▸ hwc))

/-- If `u` is not in `V_v`, neither is its parent. -/
lemma par_not_mem_below {u w v : V} (h : R.par u = some w) (hu : u ∉ R.below v) : w ∉ R.below v :=
  fun hw => hu (below_of_par R h hw)

/-- Of two different vertices one is not below the other. -/
lemma not_below_or {u v : V} (h : u ≠ v) : u ∉ R.below v ∨ v ∉ R.below u := by
  by_contra hc
  push Not at hc
  have h1 := (rk_below R hc.1).resolve_left h
  have h2 := (rk_below R hc.2).resolve_left h.symm
  omega

/-! ## `ρ` and `r` -/

/-- `ρ_v = λ ∏ (1 - r_c)`, over the children `c`. -/
lemma rho_eq (l : ℝ) (v : V) : R.rho l v = l * ∏ c ∈ R.ch v, (1 - R.r l c) := by
  rw [Rooting.rho]
  congr 1
  exact Finset.prod_attach (R.ch v) (fun c => 1 - R.rho l c / (1 + R.rho l c))

/-- Induction from the leaves to the roots. -/
lemma up_induction {P : V → Prop} (step : ∀ v, (∀ c ∈ R.ch v, P c) → P v) (v : V) : P v := by
  induction h : univ.sup R.rk - R.rk v using Nat.strong_induction_on generalizing v with
  | _ n ih => exact step v fun c hc => ih _ (h ▸ R.sup_sub_lt hc) c rfl

lemma rho_pos (hl : 0 < l) (v : V) : 0 < R.rho l v := by
  induction v using up_induction R with
  | step v ih =>
    rw [rho_eq]
    refine mul_pos hl (prod_pos fun c hc => ?_)
    have h := ih c hc
    rw [Rooting.r, sub_pos, div_lt_one (by linarith)]
    linarith

lemma one_sub_r (hl : 0 < l) (v : V) : 1 - R.r l v = 1 / (1 + R.rho l v) := by
  have : (1 : ℝ) + R.rho l v ≠ 0 := by have := rho_pos R hl v; positivity
  unfold Rooting.r
  field_simp
  ring

lemma one_sub_r_pos (hl : 0 < l) (v : V) : 0 < 1 - R.r l v := by
  have := rho_pos R hl v
  rw [one_sub_r R hl]; positivity

lemma r_pos (hl : 0 < l) (v : V) : 0 < R.r l v := by
  have := rho_pos R hl v
  unfold Rooting.r
  positivity

lemma r_lt_one (hl : 0 < l) (v : V) : R.r l v < 1 := by linarith [one_sub_r_pos R hl v]

/-- `r = ρ (1 - r)`. -/
lemma r_eq_rho_mul (hl : 0 < l) (v : V) : R.r l v = R.rho l v * (1 - R.r l v) := by
  rw [one_sub_r R hl, mul_one_div]; rfl

/-- `ρ_v ≤ λ`. -/
lemma rho_le (hl : 0 < l) (v : V) : R.rho l v ≤ l := by
  rw [rho_eq]
  refine mul_le_of_le_one_right hl.le (prod_le_one₀ (fun c _ => (one_sub_r_pos R hl c).le) fun c _ => ?_)
  linarith [r_pos R hl c]

/-- `ρ_v = λ` exactly when `v` has no child. -/
lemma rho_eq_iff (hl : 0 < l) (v : V) : R.rho l v = l ↔ R.ch v = ∅ := by
  constructor
  · intro h
    by_contra hne
    obtain ⟨c, hc⟩ := nonempty_of_ne_empty hne
    have h1 : ∏ c ∈ R.ch v, (1 - R.r l c) < 1 := by
      rw [← mul_prod_erase _ _ hc]
      have h2 : ∏ d ∈ (R.ch v).erase c, (1 - R.r l d) ≤ 1 :=
        prod_le_one₀ (fun d _ => (one_sub_r_pos R hl d).le) fun d _ => by linarith [r_pos R hl d]
      have h3 := mul_le_of_le_one_right (one_sub_r_pos R hl c).le h2
      linarith [r_pos R hl c]
    rw [rho_eq] at h
    exact absurd h (mul_lt_of_lt_one_right hl h1).ne
  · intro h
    rw [rho_eq, h, prod_empty, mul_one]

/-- `r_v ≤ q`. -/
lemma r_le_qq (hl : 0 < l) (v : V) : R.r l v ≤ qq l := by
  have h1 := rho_pos R hl v
  have h2 := rho_le R hl v
  unfold Rooting.r qq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## 3.1(a) -/

/-- `f` depends only on `S` outside `V_v`: adding a vertex of `V_v` does not change it. -/
def Outside (v : V) (f : Finset V → ℝ) : Prop := ∀ w ∈ R.below v, ∀ T, f (insert w T) = f T

/-- Membership of a vertex `u` does not change when another vertex is added. -/
lemma mem_insert_iff_of_ne {u w : V} (h : u ≠ w) (T : Finset V) : u ∈ insert w T ↔ u ∈ T := by
  simp [mem_insert, h]

/-- **[3.1(a)]** `E[1_{v∈S} f] = r_v E f` if `f` depends only on `S` outside `V_v` and vanishes when the
parent of `v` is in `S`. -/
theorem ex_occ (hl : 0 < l) (v : V) (f : Finset V → ℝ) (hf : Outside R v f)
    (hpa : ∀ T u, R.par v = some u → u ∈ T → f T = 0) :
    ex (hc G l) (fun T => if v ∈ T then f T else 0) = R.r l v * ex (hc G l) f := by
  induction v using up_induction R generalizing f with
  | step v ih =>
    -- `g` is `f` on the sets without `v`
    set g : Finset V → ℝ := fun T => if v ∈ T then 0 else f T with hg
    -- Toggle `v`.
    have h1 : ex (hc G l) (fun T => if v ∈ T then f T else 0) =
        l * ex (hc G l) (fun T => if ∀ c ∈ R.ch v, c ∉ T then g T else 0) := by
      rw [toggle G v]
      congr 1
      refine ex_congr G fun T _ => ?_
      rw [hf v (self_mem_below R v)]
      by_cases hv : v ∈ T
      · simp [hg, hv]
      by_cases hp : ∃ u, R.par v = some u ∧ u ∈ T
      · obtain ⟨u, hu, huT⟩ := hp
        simp [hg, hv, hpa T u hu huT]
      have e : Free G T v ↔ ∀ c ∈ R.ch v, c ∉ T := by
        constructor
        · intro h c hc hcT
          exact h c hcT ((R.adj_iff v c).2 (Or.inr ((mem_ch R).1 hc)))
        · intro h u hu hadj
          rcases (R.adj_iff v u).1 hadj with hvu | huv
          · exact hp ⟨u, hvu, hu⟩
          · exact h u ((mem_ch R).2 huv) hu
      simp only [hg, hv, not_false_eq_true, true_and, ite_false, e]
    -- Remove the children one at a time.
    have h2 : ∀ C ⊆ R.ch v, ex (hc G l) (fun T => if ∀ c ∈ C, c ∉ T then g T else 0) =
        (∏ c ∈ C, (1 - R.r l c)) * ex (hc G l) g := by
      intro C
      induction C using Finset.induction_on with
      | empty => intro _; simp
      | insert c C hcC ihC =>
        intro hC
        have hch : c ∈ R.ch v := hC (mem_insert_self _ _)
        have hC' : C ⊆ R.ch v := (subset_insert _ _).trans hC
        set k : Finset V → ℝ := fun T => if ∀ d ∈ C, d ∉ T then g T else 0 with hk
        have hko : Outside R c k := by
          intro w hw T
          have hwv : v ≠ w := fun h => not_mem_below_child R hch (h ▸ hw)
          have e1 : (∀ d ∈ C, d ∉ insert w T) ↔ ∀ d ∈ C, d ∉ T := by
            refine forall₂_congr fun d hd => not_congr (mem_insert_iff_of_ne ?_ T)
            rintro rfl
            exact sibling_not_below R hch (hC' hd) (fun h => hcC (h ▸ hd)) hw
          have e2 : g (insert w T) = g T := by
            simp only [hg, mem_insert_iff_of_ne hwv, hf w (below_child_subset R hch hw)]
          simp only [hk, e1, e2]
        have hkp : ∀ T u, R.par c = some u → u ∈ T → k T = 0 := by
          intro T u hu huT
          have e : u = v := Option.some.inj (hu.symm.trans ((mem_ch R).1 hch))
          have : g T = 0 := by simp [hg, show v ∈ T from e ▸ huT]
          simp [hk, this]
        have h3 := ih c hch k hko hkp
        have h4 : ex (hc G l) (fun T => if ∀ d ∈ insert c C, d ∉ T then g T else 0) =
            ex (hc G l) (fun T => k T - (if c ∈ T then k T else 0)) := by
          refine ex_congr G fun T _ => ?_
          simp only [forall_mem_insert, hk]
          by_cases hcT : c ∈ T <;> simp [hcT]
        rw [h4, ex_sub, h3, prod_insert hcC, mul_assoc, ← ihC hC']
        ring
    -- Solve for `E[1_{v∈S} f]`.
    have h5 : ex (hc G l) g = ex (hc G l) f - ex (hc G l) (fun T => if v ∈ T then f T else 0) := by
      rw [← ex_sub]
      refine ex_congr G fun T _ => ?_
      by_cases hv : v ∈ T <;> simp [hg, hv]
    have h6 : ex (hc G l) (fun T => if v ∈ T then f T else 0) =
        R.rho l v * (ex (hc G l) f - ex (hc G l) (fun T => if v ∈ T then f T else 0)) := by
      rw [← h5]
      conv_lhs => rw [h1, h2 _ Subset.rfl]
      rw [rho_eq, mul_assoc]
    have h7 : (1 : ℝ) + R.rho l v ≠ 0 := by have := rho_pos R hl v; positivity
    rw [Rooting.r, div_mul_eq_mul_div, eq_div_iff h7]
    linear_combination h6

/-! ## 3.1(c) -/

/-- The indicator that the parent of `v` is not in `S`; it is `1` at a root. -/
noncomputable def parOut (v : V) (T : Finset V) : ℝ := if ∃ u, R.par v = some u ∧ u ∈ T then 0 else 1

lemma outside_parOut (v : V) : Outside R v (parOut R v) := by
  intro w hw T
  have : (∃ u, R.par v = some u ∧ u ∈ insert w T) ↔ ∃ u, R.par v = some u ∧ u ∈ T := by
    refine exists_congr fun _ => and_congr_right fun hu => ?_
    exact mem_insert_iff_of_ne (fun h => par_not_below R hu (by rw [h]; exact hw)) T
  simp only [parOut, this]

lemma parOut_eq_zero (v : V) (T : Finset V) (u : V) (hu : R.par v = some u) (huT : u ∈ T) :
    parOut R v T = 0 := by
  rw [parOut, ite_eq_left ⟨u, hu, huT⟩]

/-- On an independent set, `v ∈ S` forces the parent out. -/
lemma parOut_of_mem {v : V} {T : Finset V} (hT : IsInd G T) (hv : v ∈ T) : parOut R v T = 1 := by
  refine ite_eq_right ?_
  rintro ⟨u, hu, huT⟩
  exact hT v hv u huT ((R.adj_iff v u).2 (Or.inl hu))

lemma ex_parOut (hl : 0 < l) (v : V) : ex (hc G l) (parOut R v) = 1 - R.pi l v := by
  unfold Rooting.pi
  cases h : R.par v with
  | none =>
    have : parOut R v = fun _ => 1 := by funext T; simp [parOut, h]
    rw [this, ex_const G hl, sub_zero]
  | some u =>
    have : parOut R v = fun T => 1 - (if u ∈ T then 1 else 0) := by
      funext T
      by_cases hu : u ∈ T <;> simp [parOut, h, hu]
    simp only [this]
    rw [ex_sub, ex_const G hl, pv, pr_eq_ex]
    congr 1
    exact ex_congr G fun T _ => by split_ifs <;> rfl

/-- `p_v = P(v ∈ S)` as a mean. -/
lemma pv_eq_ex (v : V) : pv G l v = ex (hc G l) (fun T => if v ∈ T then 1 else 0) := by
  rw [pv, pr_eq_ex]
  exact ex_congr G fun T _ => by split_ifs <;> rfl

/-- **[3.1(c)]** `p_v = (1 - π_v) r_v`. -/
theorem pv_eq (hl : 0 < l) (v : V) : pv G l v = (1 - R.pi l v) * R.r l v := by
  have h := ex_occ R hl v (parOut R v) (outside_parOut R v) (parOut_eq_zero R v)
  rw [ex_parOut R hl] at h
  rw [pv_eq_ex, mul_comm, ← h]
  refine ex_congr G fun T hT => ?_
  by_cases hv : v ∈ T
  · simp [hv, parOut_of_mem R hT hv]
  · simp [hv]

lemma pi_nonneg (hl : 0 < l) (v : V) : 0 ≤ R.pi l v := by
  unfold Rooting.pi
  split
  · exact le_rfl
  · exact (pv_pos G hl _).le

/-- `π_v = p_u` if `u` is the parent of `v`. -/
lemma pi_of_ch (l : ℝ) {i v : V} (h : i ∈ R.ch v) : R.pi l i = pv G l v := by
  unfold Rooting.pi
  rw [(mem_ch R).1 h]

/-- `p_v ≤ r_v`. -/
lemma pv_le_r (hl : 0 < l) (v : V) : pv G l v ≤ R.r l v := by
  rw [pv_eq R hl]
  exact mul_le_of_le_one_left (r_pos R hl v).le (by linarith [pi_nonneg R hl v])

lemma pi_lt_one (hl : 0 < l) (v : V) : R.pi l v < 1 := by
  unfold Rooting.pi
  split
  · exact zero_lt_one
  · exact (pv_le_r R hl _).trans_lt (r_lt_one R hl _)

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.ex_occ
#print axioms FPL.HardCore.Core.pv_eq
