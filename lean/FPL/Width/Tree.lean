import FPL.Width.Step
import FPL.HardCore.Innovations

/-!
# 5.3 on a rooted forest, as a sum of local inequalities

The recursion of the mean minus the variance on `V_v` is linear, with nonnegative coefficients.  So one may insert the
lower bounds in every step, multiply the inequality at `v` by `P(parent of v not in S)`, and add up: the terms cancel,
and `E N_A - Var N_A ≥ 0` remains.  No conditional laws are needed.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Width

open FPL.HardCore.Forest

set_option linter.unusedSectionVars false

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- `H_v = ∑_{i child of v} η_i`. -/
noncomputable def HH (R : Rooting G) (l : ℝ) (v : V) : ℝ := ∑ i ∈ R.ch v, R.eta l i

lemma rho_rh (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : R.rho l v = rh l (HH R l v) := by
  rw [rho_eq, rh, HH, ← Finset.sum_neg_distrib, Real.exp_sum]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  have h := rho_pos R hl i
  rw [one_sub_r R hl, Rooting.eta, Real.exp_neg, Real.exp_log (by linarith), one_div]

lemma r_rr (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : R.r l v = rr l (HH R l v) := by
  rw [Rooting.r, rho_rh R hl]; rfl

lemma eta_et (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : R.eta l v = et l (HH R l v) := by
  rw [Rooting.eta, rho_rh R hl]; rfl

/-- The indicator of `A`. -/
noncomputable def chi (A : Finset V) (v : V) : ℝ := if v ∈ A then 1 else 0

/-- `a_v = χ_v - ∑_i r_i a_i`. -/
noncomputable def aa (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : ℝ := R.dcoef l (chi A) v

/-- The lower bound `μ η_v + ν g_v²/η_v` of (R3.2). -/
noncomputable def Lb (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : ℝ :=
  mu l * R.eta l v + nu l * (R.r l v * aa R l A v) ^ 2 / R.eta l v

/-- Its sum over the children. -/
noncomputable def Sb (R : Rooting G) (l : ℝ) (A : Finset V) (v : V) : ℝ := ∑ i ∈ R.ch v, Lb R l A i

lemma eta_pos (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 < R.eta l v := by
  rw [eta_et R hl]; exact et_pos hl _

lemma Lb_nonneg (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) : 0 ≤ Lb R l A v := by
  have h1 := eta_pos R hl v
  have h2 := mu_pos hl
  have h3 := nu_pos hl
  unfold Lb; positivity

/-- (ii): `∑_j Lb_j ≥ μ H`. -/
lemma Sb_ge (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) :
    mu l * HH R l v ≤ Sb R l A v := by
  rw [HH, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  have h1 := eta_pos R hl i
  have h3 := nu_pos hl
  have : 0 ≤ nu l * (R.r l i * aa R l A i) ^ 2 / R.eta l i := by positivity
  unfold Lb; linarith

/-- (iii): for `v ∉ A` with children, `∑_j Lb_j ≥ μ H + ν a_v²/H`. -/
lemma Sb_ge' (R : Rooting G) {l : ℝ} (hl : 0 < l) (A : Finset V) (v : V) (hv : v ∉ A)
    (hc : (R.ch v).Nonempty) :
    0 < HH R l v ∧ mu l * HH R l v + nu l * aa R l A v ^ 2 / HH R l v ≤ Sb R l A v := by
  have h0 : 0 < HH R l v := Finset.sum_pos (fun i _ => eta_pos R hl i) hc
  refine ⟨h0, ?_⟩
  have h1 := cauchy (R.ch v) (fun i => R.r l i * aa R l A i) (R.eta l) fun i _ => eta_pos R hl i
  have h2 : aa R l A v ^ 2 = (∑ i ∈ R.ch v, R.r l i * aa R l A i) ^ 2 := by
    rw [aa, dcoef_eq, chi, ite_eq_right hv]; unfold aa; ring
  have h3 : aa R l A v ^ 2 / HH R l v ≤ ∑ i ∈ R.ch v, (R.r l i * aa R l A i) ^ 2 / R.eta l i := by
    rw [div_le_iff₀ h0, h2, mul_comm]; exact h1
  have h4 := mul_le_mul_of_nonneg_left h3 (nu_pos hl).le
  have h5 : Sb R l A v = mu l * HH R l v +
      nu l * ∑ i ∈ R.ch v, (R.r l i * aa R l A i) ^ 2 / R.eta l i := by
    unfold Sb Lb HH
    rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [h5, mul_div_assoc]; linarith

/-- The local inequality. -/
lemma local_ineq (R : Rooting G) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (A : Finset V) (hA : IsInd G A)
    (hch : ∀ v, R.ch v = ∅ → v ∈ A) (v : V) :
    Lb R l A v ≤ R.r l v * chi A v + (1 - R.r l v) * Sb R l A v + R.r l v * ∑ i ∈ R.ch v, Sb R l A i -
      R.r l v * (1 - R.r l v) * aa R l A v ^ 2 := by
  have ha : aa R l A v = chi A v - ∑ i ∈ R.ch v, rr l (HH R l i) * aa R l A i := by
    rw [aa, dcoef_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [r_rr R hl i]; rfl
  rcases Finset.eq_empty_or_nonempty (R.ch v) with h | h
  · -- no children: (B)
    have hv := hch v h
    have e1 : HH R l v = 0 := by rw [HH, h, Finset.sum_empty]
    have e2 : chi A v = 1 := ite_eq_left hv
    have e3 : rh l 0 = l := by simp [rh]
    have hB := ineqB hl hl'
    unfold Lb Sb
    rw [ha, h, Finset.sum_empty, Finset.sum_empty, Finset.sum_empty, e2, r_rr R hl, eta_et R hl, e1]
    unfold rr et
    rw [e3]
    have : l / (1 + l) * (1 - l / (1 + l)) = l / (1 + l) - (l / (1 + l)) ^ 2 := by ring
    rw [this, sub_zero, mul_one]
    linarith
  · have hs := step hl hl' (R.ch v) h (HH R l) (aa R l A) (Sb R l A) (chi A v)
      (fun i _ => Sb_ge R hl A i) ?_ (HH R l v)
      (Finset.sum_congr rfl fun i _ => eta_et R hl i) (aa R l A v) ha
    · have e : Sb R l A v = ∑ i ∈ R.ch v, (mu l * et l (HH R l i) +
          nu l * (rr l (HH R l i) * aa R l A i) ^ 2 / et l (HH R l i)) :=
        Finset.sum_congr rfl fun i _ => by rw [Lb, r_rr R hl, eta_et R hl]
      rw [e, Lb, r_rr R hl v, eta_et R hl v]
      exact hs
    · by_cases hv : v ∈ A
      · refine Or.inr ⟨ite_eq_left hv, fun i hi => ?_⟩
        have hiA : i ∉ A := fun hi' =>
          hA v hv i hi' ((R.adj_iff v i).2 (Or.inr ((mem_ch R).1 hi)))
        exact Sb_ge' R hl A i hiA (Finset.nonempty_iff_ne_empty.2 fun h' => hiA (hch i h'))
      · exact Or.inl (ite_eq_right hv)

end FPL.Width
