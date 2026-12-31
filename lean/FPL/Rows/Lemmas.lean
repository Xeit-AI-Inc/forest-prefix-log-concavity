import FPL.Rows.LawLemmas
import FPL.Rows.RowLemma
/-!
# 7.1: the row lemma for the low rows

A pair `(m,d)` on a finite probability space with `E m > 0` and `E(d - mq) = 0` is a `Pair`.  A valid low row, the point
`(q, X)` in its range and the budgets give `E K > 0`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Rows

variable {Ω : Type} [Fintype Ω] {Pr : Ω → ℝ} {m : Ω → ℕ} {d : Ω → ℤ} {q : ℝ}

/-- **[7.1] for a low row.**  If a low row is valid, `q` and `X = E m` lie in its rectangle, and the budgets
`E e² ≤ h(q) X`, `Var m ≤ X`, `E t^m ≤ t^{(9/10) X}` hold, then `E K(m,d) > 0`.  This is
`pos_of_scalar_row` with `H = h(q_b)`, `Ω = 1`, `c = 0` and `e^{-a} = (1 - q_a)^{9/10}`. -/
theorem diff_pos_of_row_low (hP : Pair Pr m d q) (r : LowRow) (hs : r.Shape) (hr : r.Valid)
    (h1 : (r.qa : ℝ) ≤ q) (h2 : q ≤ r.qb) (h3 : (r.Xa : ℝ) ≤ pX Pr m) (h4 : pX Pr m ≤ r.Xb)
    (he : pe2 Pr m d q ≤ hq q * pX Pr m) (hv : var Pr (fun x => (m x : ℝ)) ≤ pX Pr m)
    (hvac : pvac Pr m q ≤ (1 - q) ^ (0.9 * pX Pr m)) : 0 < pK 1 Pr m d q := by
  obtain ⟨s1, -, s3, -, s5, s6, s7, s8⟩ := hs
  obtain ⟨hs0, hF⟩ := hr
  have q0 := hP.q0
  have cqa : (0 : ℝ) < r.qa := by exact_mod_cast s1
  have cqb : (r.qb : ℝ) ≤ 1 / 5 := by
    have : ((r.qb : ℚ) : ℝ) ≤ ((1 / 5 : ℚ) : ℝ) := by exact_mod_cast s3
    simpa using this
  have hqa1 : (0 : ℝ) < 1 - r.qa := by linarith
  -- the vacancy budget of a low row, written as an exponential
  have ev : ∀ X : ℝ, (1 - (r.qa : ℝ)) ^ (0.9 * X)
      = Real.exp (-0 - -(Real.log (1 - r.qa) * 0.9) * X) := fun X => by
    rw [Real.rpow_def_of_pos hqa1]; ring_nf
  have L : ∀ X : ℝ, rowL r.C r.A r.b r.J (hq r.qb) 1 0 (-(Real.log (1 - r.qa) * 0.9)) r.X0 X = r.L X := fun X => by
    unfold rowL LowRow.L; rw [ev]; ring
  have hh : hq q ≤ hq r.qb := s11_h ⟨q0, h2.trans cqb⟩ ⟨q0.trans_le h2, cqb⟩ h2
  have vac : pvac Pr m q ≤ Real.exp (-0 - -(Real.log (1 - r.qa) * 0.9) * pX Pr m) :=
    hvac.trans ((Real.rpow_le_rpow (by linarith [hP.q1]) (by linarith : (1 : ℝ) - q ≤ 1 - r.qa)
      (mul_nonneg (by norm_num) hP.X_pos.le)).trans_eq (ev _))
  refine pos_of_scalar_row hP (C := r.C) (A := r.A) (b := r.b) (J := r.J) (H := hq r.qb) (Om := 1) (c := 0)
    (a := -(Real.log (1 - r.qa) * 0.9)) (X0 := r.X0) (Xa := r.Xa) (Xb := r.Xb) (s := r.s) (v := r.v) (Lam := r.Λ)
    (by exact_mod_cast s6) (by exact_mod_cast s7) (by exact_mod_cast s8) hs0 (by exact_mod_cast s5) h3 h4
    ((min_le_left _ _).trans_eq (L _).symm) ((min_le_right _ _).trans_eq (L _).symm) (fun n j => ?_)
    (he.trans (mul_le_mul_of_nonneg_right hh hP.X_pos.le)) (by rwa [one_mul]) vac
  refine (hF q h1 h2 n j).trans (le_of_eq ?_)
  simp only [LowRow.form, Form.F]; ring

end FPL.Rows

#print axioms FPL.Rows.diff_pos_of_row_low
