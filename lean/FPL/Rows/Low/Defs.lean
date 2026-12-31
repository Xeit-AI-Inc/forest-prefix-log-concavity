import FPL.Rows.Defs

/-!
# 8.1: the function `g`

The function `g` of 8.1.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL

/-- `g(q) = 2q/(1+q) - q/(2(1-q))`: the lower bound of `1 - θ` that the displacement bound 5.2 gives at activity
below `1/4`. -/
noncomputable def gLow (q : ℝ) : ℝ := 2 * q / (1 + q) - q / (2 * (1 - q))

/-- `g(q)(1-q) = q(3-5q)/(2(1+q))` for `0 < q < 1`. -/
lemma gLow_mul {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) : gLow q * (1 - q) = q * (3 - 5 * q) / (2 * (1 + q)) := by
  have h1 : (1 - q) ≠ 0 := by linarith
  have h2 : (1 + q) ≠ 0 := by linarith
  unfold gLow
  field_simp
  ring

end FPL
