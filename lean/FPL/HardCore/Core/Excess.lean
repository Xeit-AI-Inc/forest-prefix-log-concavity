import FPL.HardCore.Core.Variance

/-!
# 3.5: excesses

`h_v = max(0, p_v - ∑_{children} h)`.  For a heaviest set `A`: `W(A) = ∑_v h_v`.  The set chosen from the roots down
(`v` is taken if `h_v > 0` and its parent is not taken) has weight `∑ h`, and no independent set has more.  The
equality cases give 3.5(a) and (b).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rooting G)

/-! ## The excess -/

lemma excess_eq (p : V → ℝ) (v : V) :
    R.excess p v = max 0 (p v - ∑ i ∈ R.ch v, R.excess p i) := by
  rw [Rooting.excess]
  congr 2
  exact Finset.sum_attach (R.ch v) (fun i => R.excess p i)

lemma excess_nonneg (p : V → ℝ) (v : V) : 0 ≤ R.excess p v := by
  rw [excess_eq]; exact le_max_left _ _

/-- `p_v ≤ h_v + ∑ h_i`. -/
lemma le_excess_add (p : V → ℝ) (v : V) : p v ≤ R.excess p v + ∑ i ∈ R.ch v, R.excess p i := by
  have := le_max_right 0 (p v - ∑ i ∈ R.ch v, R.excess p i)
  rw [← excess_eq] at this; linarith

lemma excess_add_of_pos (p : V → ℝ) (v : V) (h : 0 < R.excess p v) :
    p v = R.excess p v + ∑ i ∈ R.ch v, R.excess p i := by
  rw [excess_eq] at h
  have h1 := (lt_max_iff.1 h).resolve_left (lt_irrefl _)
  have h2 := excess_eq R p v
  rw [max_eq_right h1.le] at h2; linarith

/-! ## Independent sets and covering -/

/-- The parent of `v` is in `I`. -/
def paIn (I : Finset V) (v : V) : Prop := ∃ u, R.par v = some u ∧ u ∈ I

/-- `[v ∈ I] + [pa(v) ∈ I]`, the number of times `h_v` is counted in `∑_{a∈I} (h_a + ∑ h_i)`. -/
noncomputable def cover (I : Finset V) (v : V) : ℝ :=
  (if v ∈ I then 1 else 0) + (if paIn R I v then 1 else 0)

lemma sum_cover (h : V → ℝ) (I : Finset V) :
    ∑ v ∈ I, (h v + ∑ i ∈ R.ch v, h i) = ∑ v, h v * cover R I v := by
  have h1 : ∑ v ∈ I, ∑ i ∈ R.ch v, h i = ∑ v, if paIn R I v then h v else 0 := by
    have h2 : ∑ v ∈ I, ∑ i ∈ R.ch v, h i = ∑ v, ∑ i ∈ R.ch v, (if v ∈ I then h i else 0) := by
      rw [← univ_inter I, ← sum_ite_mem, univ_inter]
      refine sum_congr rfl fun v _ => ?_
      split_ifs
      exacts [rfl, sum_const_zero.symm]
    rw [h2, sum_children R fun x v => if x ∈ I then h v else 0]
    refine sum_congr rfl fun v _ => ?_
    unfold paIn
    cases R.par v with
    | none => simp
    | some u => simp
  rw [sum_add_distrib, h1, ← univ_inter I, ← sum_ite_mem, univ_inter, ← sum_add_distrib]
  refine sum_congr rfl fun v _ => ?_
  unfold cover
  split_ifs <;> ring

lemma cover_le_one {I : Finset V} (hI : IsInd G I) (v : V) : cover R I v ≤ 1 := by
  unfold cover
  by_cases h1 : v ∈ I <;> by_cases h2 : paIn R I v <;> simp only [h1, h2, ite_true, ite_false] <;> norm_num
  obtain ⟨u, hu, huI⟩ := h2
  exact hI v h1 u huI ((R.adj_iff v u).2 (Or.inl hu))

/-! ## The set chosen from the roots down -/

/-- `v` is taken if `P v` holds and the parent of `v` is not taken. -/
def taken (P : V → Prop) (v : V) : Prop :=
  P v ∧ ∀ u, (_ : R.par v = some u) → ¬ taken P u
termination_by R.rk v
decreasing_by exact R.rk_lt u v ‹_›

lemma taken_iff (P : V → Prop) (v : V) : taken R P v ↔ P v ∧ ∀ u, R.par v = some u → ¬ taken R P u := by
  rw [taken]

/-- There is an independent set of weight `∑ h`. -/
lemma exists_weight_eq_sum_excess (p : V → ℝ) :
    ∃ I, IsInd G I ∧ ∑ v ∈ I, p v = ∑ v, R.excess p v := by
  set I := univ.filter (taken R fun v => 0 < R.excess p v) with hI
  have mem : ∀ v, v ∈ I ↔ 0 < R.excess p v ∧ ¬ paIn R I v := by
    intro v
    have e : ∀ u, u ∈ I ↔ taken R (fun v => 0 < R.excess p v) u := fun u => by simp [hI]
    rw [e, taken_iff]
    refine and_congr_right fun _ => ?_
    unfold paIn
    simp only [e, not_exists, not_and]
  have ind : IsInd G I := by
    intro u hu v hv h
    rcases (R.adj_iff u v).1 h with h | h
    · exact ((mem u).1 hu).2 ⟨v, h, hv⟩
    · exact ((mem v).1 hv).2 ⟨u, h, hu⟩
  refine ⟨I, ind, ?_⟩
  have h1 : ∀ v ∈ I, p v = R.excess p v + ∑ i ∈ R.ch v, R.excess p i := fun v hv =>
    excess_add_of_pos R p v ((mem v).1 hv).1
  rw [sum_congr rfl h1, sum_cover]
  refine sum_congr rfl fun v _ => ?_
  rcases (excess_nonneg R p v).eq_or_lt with h | h
  · rw [← h, zero_mul]
  · have h3 : cover R I v = 1 := by
      refine le_antisymm (cover_le_one R ind v) ?_
      unfold cover
      by_cases h4 : paIn R I v
      · rw [ite_eq_left h4]; split_ifs <;> norm_num
      · rw [ite_eq_left ((mem v).2 ⟨h, h4⟩)]; split_ifs <;> norm_num
    rw [h3, mul_one]

/-! ## Heaviest sets -/

/-- **[3.5]** `W = ∑_v h_v`, and for a heaviest `A` all the inequalities used are equalities. -/
lemma slack {l : ℝ} {A : Finset V} (hA : Heaviest G l A) :
    wt G l A = ∑ v, R.excess (pv G l) v ∧
    (∀ v ∈ A, pv G l v = R.excess (pv G l) v + ∑ i ∈ R.ch v, R.excess (pv G l) i) ∧
    ∀ v, R.excess (pv G l) v * (1 - cover R A v) = 0 := by
  obtain ⟨I, hI, hIw⟩ := exists_weight_eq_sum_excess R (pv G l)
  have h1 : ∑ v, R.excess (pv G l) v ≤ wt G l A := hIw ▸ hA.2 I hI
  have h2 : wt G l A ≤ ∑ v ∈ A, (R.excess (pv G l) v + ∑ i ∈ R.ch v, R.excess (pv G l) i) :=
    sum_le_sum fun v _ => le_excess_add R _ v
  have h3 := sum_cover R (R.excess (pv G l)) A
  have h4 : ∀ v, 0 ≤ R.excess (pv G l) v * (1 - cover R A v) := fun v =>
    mul_nonneg (excess_nonneg R _ v) (by linarith [cover_le_one R hA.1 v])
  have h5 : ∑ v, R.excess (pv G l) v * (1 - cover R A v) =
      ∑ v, R.excess (pv G l) v - ∑ v, R.excess (pv G l) v * cover R A v := by
    rw [← sum_sub_distrib]; exact sum_congr rfl fun v _ => by ring
  have h6 := sum_nonneg fun v (_ : v ∈ univ) => h4 v
  have h7 : wt G l A = ∑ v, R.excess (pv G l) v := by linarith
  refine ⟨h7, fun v hv => ?_, fun v => ?_⟩
  · have h8 : ∑ v ∈ A, pv G l v = ∑ v ∈ A, (R.excess (pv G l) v + ∑ i ∈ R.ch v, R.excess (pv G l) i) := by
      change wt G l A = _
      linarith
    exact (sum_eq_sum_iff_of_le fun v _ => le_excess_add R _ v).1 h8 v hv
  · exact (sum_eq_zero_iff_of_nonneg fun v _ => h4 v).1 (by linarith) v (mem_univ v)

/-- `η_v > 0`. -/
lemma eta_pos {l : ℝ} (hl : 0 < l) (v : V) : 0 < R.eta l v :=
  Real.log_pos (by linarith [rho_pos R hl v])

/-- `r = 1 - e^{-η}`. -/
lemma one_sub_r_eq_exp {l : ℝ} (hl : 0 < l) (v : V) : 1 - R.r l v = Real.exp (-R.eta l v) := by
  have h := rho_pos R hl v
  rw [one_sub_r R hl, Rooting.eta, Real.exp_neg, Real.exp_log (by linarith), one_div]

/-- **[3.5]** `W = ∑ h_v`; with `G_v = ∑ h_i` over the children:
(a) `v ∈ A` gives `G_v ≤ p_v` and `h_v = p_v - G_v`; (b) `v ∉ A` with parent outside `A` (or a root) gives
`p_v ≤ G_v` and `h_v = 0`. -/
theorem heaviest_eq_sum_excess {l : ℝ} {A : Finset V} (hA : Heaviest G l A) :
    wt G l A = ∑ v, R.excess (pv G l) v ∧
    (∀ v ∈ A, ∑ i ∈ R.ch v, R.excess (pv G l) i ≤ pv G l v ∧
      R.excess (pv G l) v = pv G l v - ∑ i ∈ R.ch v, R.excess (pv G l) i) ∧
    (∀ v ∉ A, (∀ u, R.par v = some u → u ∉ A) →
      pv G l v ≤ ∑ i ∈ R.ch v, R.excess (pv G l) i ∧ R.excess (pv G l) v = 0) := by
  obtain ⟨h1, h2, h3⟩ := slack R hA
  have hb : ∀ v ∉ A, (∀ u, R.par v = some u → u ∉ A) → R.excess (pv G l) v = 0 := by
    intro v hv hu
    have h4 : cover R A v = 0 := by
      unfold cover
      rw [ite_eq_right hv, ite_eq_right (fun ⟨u, e, huA⟩ => hu u e huA), add_zero]
    have := h3 v
    rwa [h4, sub_zero, mul_one] at this
  refine ⟨h1, fun v hv => ?_, fun v hv hu => ⟨?_, hb v hv hu⟩⟩
  · have := h2 v hv
    exact ⟨by linarith [excess_nonneg R (pv G l) v], by linarith⟩
  · linarith [le_excess_add R (pv G l) v, hb v hv hu]

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.heaviest_eq_sum_excess
