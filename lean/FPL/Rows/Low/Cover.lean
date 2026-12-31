import FPL.Rows.Low.Defs

/-! Two real bounds on the low end of the region of 7.4. -/

namespace FPL.Rows.Low
open FPL

/-- `√w + 1/√w` increases on `[1,∞)`. -/
lemma sqrt_add_inv_mono {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.sqrt a + 1 / Real.sqrt a ≤ Real.sqrt b + 1 / Real.sqrt b := by
  have h1 : 1 ≤ Real.sqrt a := Real.one_le_sqrt.2 ha
  have h2 := Real.sqrt_le_sqrt hab
  have ha0 : 0 < Real.sqrt a := by linarith
  have hb0 : 0 < Real.sqrt b := by linarith
  have e : Real.sqrt b + 1 / Real.sqrt b - (Real.sqrt a + 1 / Real.sqrt a) =
      (Real.sqrt b - Real.sqrt a) * (Real.sqrt a * Real.sqrt b - 1) / (Real.sqrt a * Real.sqrt b) := by
    field_simp; ring
  have : 0 ≤ (Real.sqrt b - Real.sqrt a) * (Real.sqrt a * Real.sqrt b - 1) / (Real.sqrt a * Real.sqrt b) :=
    div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by positivity)
  linarith

/-- **Small `q`.** `(*)` and `q ≤ 181/2000` force `√w > 9.44`. -/
lemma far {q w : ℝ} (hq0 : 0 < q) (hq : q ≤ 181 / 2000) (h1 : 1 ≤ w)
    (h : 1 < q * (Real.sqrt w + 3 / 2 + 1 / Real.sqrt w)) : 944 / 100 < Real.sqrt w := by
  by_contra hc
  push Not at hc
  have hs1 : 1 ≤ Real.sqrt w := Real.one_le_sqrt.2 h1
  have hw : w ≤ (944 / 100) ^ 2 := by
    rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ w)]
    exact pow_le_pow_left₀ (by linarith) hc 2
  have hm := sqrt_add_inv_mono h1 hw
  rw [Real.sqrt_sq (by norm_num)] at hm
  have h2 : q * (Real.sqrt w + 3 / 2 + 1 / Real.sqrt w) ≤ 181 / 2000 * (944 / 100 + 1 / (944 / 100) + 3 / 2) :=
    mul_le_mul hq (by linarith) (by positivity) (by norm_num)
  have n : (181 / 2000 : ℝ) * (944 / 100 + 1 / (944 / 100) + 3 / 2) < 1 := by norm_num
  linarith

/-- Below this cutoff only the large-variance case occurs. -/
lemma region_far {q X : ℝ} (hq0 : 0 < q) (hq : q ≤ 181 / 2000) (h1 : 1 ≤ 2 * q * X)
    (h : 1 < q * (Real.sqrt (2 * q * X) + 3 / 2 + 1 / Real.sqrt (2 * q * X))) : 40 ≤ q * (1 - q) * X := by
  have s9 := far hq0 hq h1 h
  have hw : (944 / 100) ^ 2 ≤ 2 * q * X := by
    rw [← Real.sq_sqrt (by linarith : (0 : ℝ) ≤ 2 * q * X)]
    exact pow_le_pow_left₀ (by norm_num) s9.le 2
  nlinarith

/-! ## The check -/

/-- The first row of a strip with top `b` begins below the region: with `y = 2 b x`, either `y ≤ 1` or
`√y + 1/√y ≤ 1/b - 3/2`. -/
def startOK (b x : ℚ) : Bool :=
  let y := 2 * b * x
  decide (y ≤ 1) || (decide (1 ≤ y) && decide (0 ≤ 1 / b - 3 / 2) && decide (y + 2 + 1 / y ≤ (1 / b - 3 / 2) ^ 2))

lemma startOK_sound {b x : ℚ} (h : startOK b x = true) {q X : ℝ} (hq0 : 0 < q) (hq : q ≤ b) (h14 : 1 ≤ 2 * q * X)
    (h43 : 1 < q * (Real.sqrt (2 * q * X) + 3 / 2 + 1 / Real.sqrt (2 * q * X))) : (x : ℝ) ≤ X := by
  by_contra hc
  push Not at hc
  have hX : 0 < X := by by_contra h0; push Not at h0; nlinarith
  have hb : (0 : ℝ) < b := hq0.trans_le hq
  have hwy : 2 * q * X < 2 * (b : ℝ) * (x : ℚ) := mul_lt_mul' (by linarith) hc hX.le (by linarith)
  unfold startOK at h
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨⟨hy1, hd⟩, hle⟩
  · have := (Rat.cast_le (K := ℝ)).2 h; push_cast at this; linarith
  · have hy1' := (Rat.cast_le (K := ℝ)).2 hy1
    have hd' := (Rat.cast_le (K := ℝ)).2 hd
    have hle' := (Rat.cast_le (K := ℝ)).2 hle
    push_cast at hy1' hd' hle'
    set y : ℝ := 2 * (b : ℝ) * (x : ℝ) with hy
    have hs1 : 1 ≤ Real.sqrt y := Real.one_le_sqrt.2 hy1'
    have hs0 : 0 < Real.sqrt y := by linarith
    have hsq : (Real.sqrt y + 1 / Real.sqrt y) ^ 2 = y + 2 + 1 / y := by
      have : Real.sqrt y ^ 2 = y := Real.sq_sqrt (by linarith)
      field_simp
      rw [this]; ring
    have hbb : Real.sqrt y + 1 / Real.sqrt y ≤ 1 / (b : ℝ) - 3 / 2 :=
      le_of_sq_le_sq (by rw [hsq]; exact hle') hd'
    have hm := sqrt_add_inv_mono (by linarith : (1 : ℝ) ≤ 2 * q * X) hwy.le
    have hinv : 1 / (b : ℝ) ≤ 1 / q := one_div_le_one_div_of_le hq0 hq
    have : q * (Real.sqrt (2 * q * X) + 3 / 2 + 1 / Real.sqrt (2 * q * X)) ≤ q * (1 / q) :=
      mul_le_mul_of_nonneg_left (by linarith) hq0.le
    rw [mul_one_div_cancel hq0.ne'] at this
    linarith

end FPL.Rows.Low
