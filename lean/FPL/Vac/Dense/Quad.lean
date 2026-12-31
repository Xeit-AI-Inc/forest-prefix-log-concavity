import FPL.Vac.Dense.VacDense

/-!
# 5.5(c): one quadratic for (H)

`hyp_linear`: (H) holds with `θ = 1 - c q` as soon as a quadratic in `x = s - 1` has no positive root.

S is claimed, not established.
-/

namespace FPL.Vac
open Real Finset FPL

/-- **(H) from a quadratic.** With `w = 1-q`: `(2c-w)x² + 2(c(1+w)-1)x + 2w(c-q) ≥ 0` for `x ≥ 0`. -/
theorem hyp_linear {l c : ℝ} (hl : 0 < l) (h1 : qq l ≤ c) (h2 : 1 - qq l ≤ 2 * c)
    (h3 : 1 ≤ c * (2 - qq l) ∨
      (1 - c * (2 - qq l)) ^ 2 ≤ 2 * (1 - qq l) * (2 * c - 1 + qq l) * (c - qq l)) :
    Hyp l (1 - c * qq l) := by
  refine hyp_of_slope hl fun s hs => ?_
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  set q := qq l
  have s0 : 0 < s := by linarith
  have sq : 0 < s - q := by linarith
  have t0 : 0 < 1 - q := by linarith
  have hlog : log s ≤ (s - s⁻¹) / 2 := log_le_half hs
  obtain ⟨x, hx⟩ : ∃ x, s = 1 + x := ⟨s - 1, by ring⟩
  have x0 : 0 ≤ x := by linarith
  have p : 0 ≤ (2 * c - (1 - q)) * x ^ 2 + 2 * (c * (2 - q) - 1) * x + 2 * (1 - q) * (c - q) := by
    have a0 : 0 ≤ 2 * c - (1 - q) := by linarith
    have c0 : 0 ≤ 2 * (1 - q) * (c - q) := mul_nonneg (by linarith) (by linarith)
    rcases h3 with h | h
    · have := mul_nonneg a0 (sq_nonneg x)
      have := mul_nonneg (sub_nonneg.2 h) x0
      linarith
    · rcases a0.eq_or_lt with e | e
      · have : (1 - c * (2 - q)) ^ 2 ≤ 0 := h.trans (le_of_eq (by rw [show 2 * c - 1 + q = 0 by linarith]; ring))
        have : 1 - c * (2 - q) = 0 := by nlinarith [sq_nonneg (1 - c * (2 - q))]
        rw [← e, show c * (2 - q) - 1 = 0 by linarith]; linarith
      · refine nonneg_of_mul_nonneg_right ?_ e
        nlinarith [sq_nonneg ((2 * c - (1 - q)) * x + (c * (2 - q) - 1))]
  have h1 : q * (1 - q) * log s / (s - q) ≤ q * (1 - q) * ((s - s⁻¹) / 2) / (s - q) :=
    div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hlog (mul_nonneg q0.le t0.le)) sq.le
  have h2 : q ^ 2 / s + q * (1 - q) * ((s - s⁻¹) / 2) / (s - q) ≤ c * q := by
    have e : c * q - (q ^ 2 / s + q * (1 - q) * ((s - s⁻¹) / 2) / (s - q)) =
        q * ((2 * c - (1 - q)) * x ^ 2 + 2 * (c * (2 - q) - 1) * x + 2 * (1 - q) * (c - q)) / (2 * s * (s - q)) := by
      have : 1 + x - q ≠ 0 := by rw [← hx]; exact sq.ne'
      have : 1 + x ≠ 0 := by rw [← hx]; exact s0.ne'
      rw [hx]; field_simp; ring
    have := div_nonneg (mul_nonneg q0.le p) (show 0 ≤ 2 * s * (s - q) by positivity)
    linarith
  linarith

end FPL.Vac
#print axioms FPL.Vac.hyp_linear
