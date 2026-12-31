import FPL.HardCore.Core.Recursion

/-!
# 3.3: the variance identity

`Cov(∑_{v∈S} c_v, ∑_{v∈S} c'_v) = ∑_v p_v (1 - r_v) D_v D'_v` with `D_v = c_v - ∑_{children} r_i D_i`.

Put `ζ_v = 1_{v∈S} - r_v·1_{pa(v)∉S}`.  Three steps: `∑_v D_v ζ_v = ∑_{v∈S} c_v - ∑_v r_v D_v` (algebra);
`E[ζ_v f] = 0` for every `f` of `S` outside `V_v` (3.1(a)), so the `ζ_v` are centred and orthogonal; and
`E ζ_v² = p_v (1 - r_v)` (3.1(c)).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V} (R : Rooting G) {l : ℝ}

/-- A sum over all pairs (vertex, child) is a sum over the non-roots. -/
lemma sum_children (f : V → V → ℝ) :
    ∑ u, ∑ v ∈ R.ch u, f u v = ∑ v, (R.par v).elim 0 (fun u => f u v) := by
  have h : ∀ u, ∑ v ∈ R.ch u, f u v = ∑ v, if R.par v = some u then f u v else 0 :=
    fun u => by rw [Rooting.ch, sum_filter]
  rw [sum_congr rfl fun u _ => h u, sum_comm]
  refine sum_congr rfl fun v _ => ?_
  cases R.par v with
  | none => simp
  | some w => simp [Option.some.injEq]

lemma dcoef_eq (l : ℝ) (c : V → ℝ) (v : V) :
    R.dcoef l c v = c v - ∑ i ∈ R.ch v, R.r l i * R.dcoef l c i := by
  rw [Rooting.dcoef]
  congr 1
  exact Finset.sum_attach (R.ch v) (fun i => R.r l i * R.dcoef l c i)

/-- The innovation `ζ_v = 1_{v∈S} - r_v·1_{pa(v)∉S}`. -/
noncomputable def zeta (l : ℝ) (v : V) (T : Finset V) : ℝ :=
  (if v ∈ T then 1 else 0) - R.r l v * parOut R v T

/-- `∑_v D_v ζ_v = ∑_{v∈T} c_v - ∑_v r_v D_v`, for every set `T`. -/
lemma sum_dcoef_zeta (l : ℝ) (c : V → ℝ) (T : Finset V) :
    ∑ v, R.dcoef l c v * zeta R l v T = ∑ v ∈ T, c v - ∑ v, R.r l v * R.dcoef l c v := by
  set D := R.dcoef l c with hD
  have h1 : ∀ v, D v * zeta R l v T = (if v ∈ T then D v else 0) - R.r l v * D v
      + (R.par v).elim 0 (fun u => if u ∈ T then R.r l v * D v else 0) := by
    intro v
    unfold zeta parOut
    cases h : R.par v with
    | none =>
      simp only [reduceCtorEq, false_and, exists_false, ite_false, Option.elim]
      split_ifs <;> ring
    | some u =>
      simp only [Option.some.injEq, exists_eq_left', Option.elim]
      split_ifs <;> ring
  have h2 : ∑ v, (R.par v).elim 0 (fun u => if u ∈ T then R.r l v * D v else 0)
      = ∑ u ∈ T, (c u - D u) := by
    rw [← sum_children R (fun u v => if u ∈ T then R.r l v * D v else 0)]
    have : ∀ u, ∑ v ∈ R.ch u, (if u ∈ T then R.r l v * D v else 0)
        = if u ∈ T then c u - D u else 0 := by
      intro u
      split_ifs
      · have := dcoef_eq R l c u
        rw [← hD] at this
        linarith
      · exact sum_const_zero
    rw [sum_congr rfl fun u _ => this u, sum_ite_mem, univ_inter]
  rw [sum_congr rfl fun v _ => h1 v, sum_add_distrib, sum_sub_distrib, h2, sum_ite_mem, univ_inter,
    sum_sub_distrib]
  ring

/-- `ζ_v` is orthogonal to every function of `S` outside `V_v`. -/
lemma ex_zeta_mul (hl : 0 < l) (v : V) (f : Finset V → ℝ) (hf : Outside R v f) :
    ex (hc G l) (fun T => zeta R l v T * f T) = 0 := by
  have h := ex_occ R hl v (fun T => parOut R v T * f T)
    (fun w hw T => by
      change parOut R v (insert w T) * f (insert w T) = _
      rw [outside_parOut R v w hw, hf w hw])
    (fun T u hu huT => by
      rw [parOut_eq_zero R v T u hu huT, zero_mul])
  have h1 : ex (hc G l) (fun T => if v ∈ T then parOut R v T * f T else 0)
      = ex (hc G l) (fun T => if v ∈ T then f T else 0) := by
    refine ex_congr G fun T hT => ?_
    by_cases hv : v ∈ T
    · simp [hv, parOut_of_mem R hT hv]
    · simp [hv]
  have h2 : ∀ T, zeta R l v T * f T = (if v ∈ T then f T else 0) - R.r l v * (parOut R v T * f T) := by
    intro T
    unfold zeta
    split_ifs <;> ring
  simp only [h2]
  rw [ex_sub, ex_mul_left, ← h, h1, sub_self]

/-- `E ζ_v = 0`. -/
lemma ex_zeta (hl : 0 < l) (v : V) : ex (hc G l) (zeta R l v) = 0 := by
  have := ex_zeta_mul R hl v (fun _ => 1) (fun _ _ _ => rfl)
  simpa using this

/-- If `u` is not in `V_v`, then `ζ_u` is a function of `S` outside `V_v`. -/
lemma outside_zeta {u v : V} (l : ℝ) (h : u ∉ R.below v) : Outside R v (zeta R l u) := by
  intro w hw T
  have h1 : u ∈ insert w T ↔ u ∈ T := mem_insert_iff_of_ne (fun e => h (by rw [e]; exact hw)) T
  have h2 : (∃ p, R.par u = some p ∧ p ∈ insert w T) ↔ ∃ p, R.par u = some p ∧ p ∈ T := by
    refine exists_congr fun p => and_congr_right fun hp => ?_
    exact mem_insert_iff_of_ne (fun e => par_not_mem_below R hp h (by rw [e]; exact hw)) T
  simp only [zeta, parOut, h1, h2]

/-- Different innovations are orthogonal. -/
lemma ex_zeta_zeta_of_ne (hl : 0 < l) {u v : V} (h : u ≠ v) :
    ex (hc G l) (fun T => zeta R l u T * zeta R l v T) = 0 := by
  rcases not_below_or R h with h' | h'
  · have := ex_zeta_mul R hl v (zeta R l u) (outside_zeta R l h')
    simpa only [mul_comm] using this
  · exact ex_zeta_mul R hl u (zeta R l v) (outside_zeta R l h')

/-- `E ζ_v² = p_v (1 - r_v)`. -/
lemma ex_zeta_sq (hl : 0 < l) (v : V) :
    ex (hc G l) (fun T => zeta R l v T * zeta R l v T) = pv G l v * (1 - R.r l v) := by
  have h1 : ex (hc G l) (fun T => zeta R l v T * zeta R l v T)
      = ex (hc G l) (fun T => (1 - 2 * R.r l v) * (if v ∈ T then 1 else 0)
          + R.r l v ^ 2 * parOut R v T) := by
    refine ex_congr G fun T hT => ?_
    unfold zeta
    by_cases hv : v ∈ T
    · simp only [hv, ite_true, parOut_of_mem R hT hv]; ring
    · have : parOut R v T * parOut R v T = parOut R v T := by unfold parOut; split_ifs <;> ring
      simp only [hv, ite_false]
      linear_combination R.r l v ^ 2 * this
  rw [h1, ex_add, ex_mul_left, ex_mul_left, ← pv_eq_ex, ex_parOut R hl]
  linear_combination (-R.r l v) * pv_eq R hl v

/-- **[3.3] The variance identity.** -/
theorem cov_eq_sum (hl : 0 < l) (c c' : V → ℝ) :
    cov (hc G l) (fun T => ∑ v ∈ T, c v) (fun T => ∑ v ∈ T, c' v) =
      ∑ v, pv G l v * (1 - R.r l v) * R.dcoef l c v * R.dcoef l c' v := by
  -- the centred variable is `∑ D_v ζ_v`
  have centred : ∀ c : V → ℝ, ∀ T : Finset V,
      ∑ v ∈ T, c v - ex (hc G l) (fun T => ∑ v ∈ T, c v) = ∑ v, R.dcoef l c v * zeta R l v T := by
    intro c T
    have h1 : ∀ T : Finset V, ∑ v ∈ T, c v
        = (∑ v, R.dcoef l c v * zeta R l v T) + ∑ v, R.r l v * R.dcoef l c v := by
      intro T
      rw [sum_dcoef_zeta]; ring
    have h2 : ex (hc G l) (fun T => ∑ v ∈ T, c v) = ∑ v, R.r l v * R.dcoef l c v := by
      simp only [h1]
      rw [ex_add, ex_sum, ex_const G hl, sum_eq_zero, zero_add]
      intro v _
      rw [ex_mul_left, ex_zeta R hl, mul_zero]
    rw [h2, h1 T]; ring
  unfold cov
  simp only [centred, sum_mul_sum]
  rw [ex_sum]
  refine sum_congr rfl fun u _ => ?_
  rw [ex_sum, sum_eq_single u]
  · have h : ∀ T, R.dcoef l c u * zeta R l u T * (R.dcoef l c' u * zeta R l u T)
        = (R.dcoef l c u * R.dcoef l c' u) * (zeta R l u T * zeta R l u T) := fun T => by ring
    simp only [h]
    rw [ex_mul_left, ex_zeta_sq R hl]; ring
  · intro v _ hvu
    have h : ∀ T, R.dcoef l c u * zeta R l u T * (R.dcoef l c' v * zeta R l v T)
        = (R.dcoef l c u * R.dcoef l c' v) * (zeta R l u T * zeta R l v T) := fun T => by ring
    simp only [h]
    rw [ex_mul_left, ex_zeta_zeta_of_ne R hl hvu.symm, mul_zero]
  · exact fun h => absurd (mem_univ u) h

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.cov_eq_sum
