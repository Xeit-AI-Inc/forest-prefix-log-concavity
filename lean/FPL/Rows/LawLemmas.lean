import FPL.Rows.Base

/-!
# 7.1, the low rows: the budget `h` increases

`s11_h`: `h(q) = q(1-q)²/(1+q) + q²/2` does not decrease on `(0, 1/5]`.  The low rows take `H = h(q_b)` for a whole
cell by it (`FPL.Rows.diff_pos_of_row_low`, `FPL/Rows/Lemmas.lean`).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Rows.Av

lemma rat_mono {a b : ℝ} (ha : 0 < a) (h : a ≤ b) (hb : b ≤ 1 / 5) :
    a * (1 - a) ^ 2 / (1 + a) ≤ b * (1 - b) ^ 2 / (1 + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  have key : b * (1 - b) ^ 2 * (1 + a) - a * (1 - a) ^ 2 * (1 + b)
      = (b - a) * (1 - 2 * (a + b) + (a ^ 2 + a * b + b ^ 2) - 2 * a * b + a * b * (a + b)) := by ring
  have h2 : 0 ≤ 1 - 2 * (a + b) + (a ^ 2 + a * b + b ^ 2) - 2 * a * b + a * b * (a + b) := by
    nlinarith [mul_nonneg ha.le (ha.le.trans h), sq_nonneg (a - b), mul_nonneg (mul_nonneg ha.le (ha.le.trans h)) (add_nonneg ha.le (ha.le.trans h))]
  nlinarith [mul_nonneg (sub_nonneg.2 h) h2]

end FPL.Rows.Av

namespace FPL.Rows
open FPL.Rows.Av

/-- `h(q) = q(1-q)²/(1+q) + q²/2` increases on `(0, 1/5]`.  -/
theorem s11_h : MonotoneOn hq (Set.Ioc 0 (1 / 5)) := by
  intro a ha b hb hab
  obtain ⟨ha0, ha1⟩ := ha
  obtain ⟨hb0, hb1⟩ := hb
  unfold hq
  have h1 := rat_mono ha0 hab hb1
  have h2 : a ^ 2 ≤ b ^ 2 := by nlinarith
  linarith

end FPL.Rows
