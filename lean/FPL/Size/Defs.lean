import FPL.Setting

/-!
# 5.7: the conditions (I1) to (I3)

The definitions that the size potential uses.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL

/-- The set `𝓓_λ`. -/
def DD (l : ℝ) : Set (ℝ × ℝ) :=
  {z | 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ z.1 ≤ qq l * (1 - z.2) ∧ z.2 ≤ qq l * (1 - z.1)}

/-- (I1), (I2), (I3) on `𝓓_λ`. -/
structure SizeOK (l vk : ℝ) (fa fb : ℝ → ℝ) : Prop where
  I1 : ∀ x y, (x, y) ∈ DD l → 0 < x → 0 ≤ fa x * Real.log (x / (l * (1 - x - y))) +
    fb y * Real.log ((1 - y) / (1 - x - y)) + (1 + vk) * x - 2 / 3
  I2 : ∀ x y, (x, y) ∈ DD l → 0 < y → 0 ≤ fb y * Real.log (y / (l * (1 - x - y))) +
    fa x * Real.log ((1 - x) / (1 - x - y)) + y
  I3 : ∀ x y, (x, y) ∈ DD l → 0 < y → 0 ≤ fb y * Real.log (y / (l * (1 - x - y))) +
    fb x * Real.log ((1 - x) / (1 - x - y)) + y

end FPL
