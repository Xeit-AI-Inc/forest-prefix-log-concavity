import FPL.Width.Elem

/-!
# 5.3: the two inequalities in one variable

The one-variable inequalities that the local step of 5.3 needs.

S is claimed, not established.
-/

namespace FPL.Width

open Real

variable {l x : ℝ}

/-! ## 5a -/

lemma rr_mul_le (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 ≤ x) :
    rr l x * (1 - rr l x) ≤ l / (1 + l) ^ 2 := by
  have h0 := rh_pos hl x
  have h1 := rh_le hl hx
  rw [one_sub_rr hl]
  have : rr l x * (1 / (1 + rh l x)) = rh l x / (1 + rh l x) ^ 2 := by unfold rr; field_simp
  rw [this, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ 1 - l * rh l x by nlinarith)]

/-- `N(H) = r - ν s - μ/s`. -/
noncomputable def NN (l x : ℝ) : ℝ := rr l x - nu l * ss l x - mu l / ss l x

lemma NN_zero (hl : 0 < l) (hl' : l ≤ 1 / 4) : 0 ≤ NN l 0 := by
  have h0 : 0 < log (1 + l) := log_pos (by linarith)
  have hB := ineqB hl hl'
  have e1 : rh l 0 = l := by simp [rh]
  have : NN l 0 = (1 + l) / l *
      ((l / (1 + l)) ^ 2 - (mu l * log (1 + l) + nu l * (l / (1 + l)) ^ 2 / log (1 + l))) := by
    unfold NN ss rr et; rw [e1]; field_simp; ring
  rw [this]
  exact mul_nonneg (by positivity) (by linarith)

lemma NN_bound (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 ≤ x) :
    0 ≤ NN l x + 401 / 400 * (l / (1 + l) ^ 2) * x := by
  set c := 401 / 400 * (l / (1 + l) ^ 2) with hc
  have hd : ∀ y, 0 ≤ y → HasDerivAt (fun y => NN l y + c * y)
      (-(rr l y * (1 - rr l y)) - nu l * (ss l y * (ss l y + rr l y - 1)) -
        mu l * (-(ss l y * (ss l y + rr l y - 1)) / ss l y ^ 2) + c) y := by
    intro y _
    have hs := hasDerivAt_ss hl y
    have h1 : HasDerivAt (fun y => mu l / ss l y)
        (mu l * (-(ss l y * (ss l y + rr l y - 1)) / ss l y ^ 2)) y := by
      have h : HasDerivAt (fun y => mu l * (ss l y)⁻¹)
          (mu l * (-(ss l y * (ss l y + rr l y - 1)) / ss l y ^ 2)) y :=
        (hs.inv (ss_pos hl y).ne').const_mul (mu l)
      simp only [div_eq_mul_inv] at h ⊢
      exact h
    have h2 : HasDerivAt (fun y : ℝ => c * y) c y := by
      simpa using (hasDerivAt_id y).const_mul c
    exact (((hasDerivAt_rr hl y).sub (hs.const_mul (nu l))).sub h1).add h2
  have := zero_le_of_deriv hd (fun y hy => ?_) hx
  · simp only [mul_zero, add_zero] at this
    exact (NN_zero hl hl').trans this
  · have h1 := rr_mul_le hl hl' hy
    have h2 := zeta_nonneg hl y
    have h3 := ss_le hl y
    have h4 := ss_le_one hl y
    have h5 := ss_pos hl y
    have h6 := rr_le_q hl hy
    have h7 := rr_pos hl y
    set r := rr l y
    set s := ss l y
    set z := s + r - 1 with hz
    have hz0 : 0 ≤ z := by linarith
    have hz1 : z ≤ l / (1 + l) / 2 := by linarith
    have e1 : -(r * (1 - r)) - nu l * (s * z) - mu l * (-(s * z) / s ^ 2) + c =
        c - r * (1 - r) + z * (mu l / s - nu l * s) := by field_simp; ring
    rw [e1]
    have h8 : mu l ≤ mu l / s := by
      rw [le_div_iff₀ h5]; nlinarith [mu_pos hl]
    have h9 : nu l * s ≤ nu l := mul_le_of_le_one_right (nu_pos hl).le h4
    have h10 : nu l - mu l ≤ 2 * l / 125 := by
      have : 48 / 125 ≤ 3 / 5 / (1 + l) ^ 2 := by
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have e : mu l = l * (3 / 5 / (1 + l) ^ 2) := by unfold mu; ring
      rw [e]; unfold nu
      nlinarith
    have h11 : -(2 * l / 125) * (l / (1 + l) / 2) ≤ z * (mu l / s - nu l * s) := by
      have : -(2 * l / 125) ≤ mu l / s - nu l * s := by linarith
      nlinarith [mul_le_mul_of_nonneg_left this hz0]
    have h12 : l / (1 + l) ^ 2 + 2 * l / 125 * (l / (1 + l) / 2) ≤ c := by
      have : c - (l / (1 + l) ^ 2 + 2 * l / 125 * (l / (1 + l) / 2)) =
          l / (1 + l) ^ 2 * (1 / 400 - l * (1 + l) / 125) := by rw [hc]; field_simp; ring
      have h : 0 ≤ l / (1 + l) ^ 2 * (1 / 400 - l * (1 + l) / 125) :=
        mul_nonneg (by positivity) (by nlinarith)
      linarith
    linarith

/-! ## 5b -/

/-- `ς = ρ/((1+ρ)² log(1+ρ))`. -/
noncomputable def vs (l x : ℝ) : ℝ := rh l x / ((1 + rh l x) ^ 2 * et l x)

/-- `𝓑 = (5/2) x e^{-x} ς`. -/
noncomputable def BB (l x : ℝ) : ℝ := 5 / 2 * (x * exp (-x)) * vs l x

lemma vs_pos (hl : 0 < l) (x : ℝ) : 0 < vs l x := by
  have := rh_pos hl x
  have := et_pos hl x
  unfold vs; positivity

lemma vs_le (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 ≤ x) : vs l x ≤ 1 - 28 / 25 * rh l x := by
  have h0 := rh_pos hl x
  have h1 := (rh_le hl hx).trans hl'
  have h2 := le_log h0
  have h3 := et_pos hl x
  set z := rh l x with hz
  have h4 : z ≤ (1 + z / 2) * et l x := by
    calc z = (1 + z / 2) * (2 * z / (z + 2)) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)
  have h5 : 1 + z / 2 ≤ (1 - 28 / 25 * z) * (1 + z) ^ 2 := by nlinarith [mul_nonneg h0.le (sub_nonneg.2 h1)]
  unfold vs
  rw [div_le_iff₀ (by positivity)]
  calc z ≤ _ := h4
    _ ≤ (1 - 28 / 25 * z) * (1 + z) ^ 2 * et l x := mul_le_mul_of_nonneg_right h5 h3.le
    _ = _ := by ring

lemma BB_nonneg (hl : 0 < l) (hx : 0 < x) : 0 ≤ BB l x := by
  have := vs_pos hl x
  unfold BB; positivity

lemma BB_le (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) : BB l x ≤ 23 / 25 := by
  have h1 := vs_le hl hl' hx.le
  have h2 := rh_pos hl x
  have h3 : x * exp (-x) ≤ 46 / 125 := by
    rw [exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    nlinarith [e_mul_le x, mul_lt_mul_of_pos_right e_gt hx]
  have h4 : 0 ≤ x * exp (-x) := by positivity
  have h5 := vs_pos hl x
  unfold BB
  nlinarith

/-- `Θ(H) ≥ Θ(0)`. -/
lemma theta_mono (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) {H : ℝ} (hH : 0 ≤ H) :
    3 / 5 / (1 + l) ^ 2 - hh l 0 ^ 2 * BB l x ≤
      3 / 5 / (1 + l) ^ 2 * exp H - hh l H ^ 2 * BB l x := by
  have hd : ∀ y, 0 ≤ y → HasDerivAt (fun y => 3 / 5 / (1 + l) ^ 2 * exp y - hh l y ^ 2 * BB l x)
      (3 / 5 / (1 + l) ^ 2 * exp y - (2 * hh l y *
        (rr l y * (1 - rr l y) + nu l * (ss l y * (ss l y + rr l y - 1)))) * BB l x) y := by
    intro y _
    have h1 := ((hasDerivAt_hh hl y).pow 2).mul_const (BB l x)
    have h2 := (hasDerivAt_exp y).const_mul (3 / 5 / (1 + l) ^ 2)
    refine (h2.sub h1).congr_deriv ?_
    norm_num
  have := zero_le_of_deriv hd (fun y hy => ?_) hH
  · simpa using this
  · have h1 := rr_mul_le hl hl' hy
    have h2 := zeta_nonneg hl y
    have h3 := ss_le hl y
    have h4 := ss_le_one hl y
    have h5 := ss_pos hl y
    have h6 := rr_le_q hl hy
    have h7 := rr_pos hl y
    have h8 := hh_le hl hl' y
    have h9 := hh_pos hl y
    have hB0 := BB_nonneg hl hx
    have hB1 := BB_le hl hl' hx
    have hn := nu_pos hl
    set D := rr l y * (1 - rr l y) + nu l * (ss l y * (ss l y + rr l y - 1)) with hD
    have hD0 : 0 ≤ D := by
      have a : 0 ≤ rr l y * (1 - rr l y) := mul_nonneg h7.le (by linarith [rr_lt_one hl y])
      have b : 0 ≤ nu l * (ss l y * (ss l y + rr l y - 1)) :=
        mul_nonneg hn.le (mul_nonneg h5.le (by linarith))
      linarith
    have hD1 : D ≤ 17 / 64 / (1 + l) ^ 2 := by
      have a : ss l y * (ss l y + rr l y - 1) ≤ l / (1 + l) / 2 := by
        have : ss l y * (ss l y + rr l y - 1) ≤ 1 * (l / (1 + l) / 2) :=
          mul_le_mul h4 (by linarith) (by linarith) (by norm_num)
        linarith
      have b : l / (1 + l) ^ 2 + nu l * (l / (1 + l) / 2) ≤ 17 / 64 / (1 + l) ^ 2 := by
        have e : l / (1 + l) ^ 2 + nu l * (l / (1 + l) / 2) =
            (l * (1 + nu l * (1 + l) / 2)) / (1 + l) ^ 2 := by field_simp
        rw [e]
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        unfold nu
        have : 2 / 5 * l * (1 + l) / 2 ≤ 1 / 16 := by nlinarith
        nlinarith
      nlinarith [mul_le_mul_of_nonneg_left a hn.le]
    have k : 0 < 1 / (1 + l) ^ 2 := by positivity
    have a1 : 2 * hh l y * D ≤ 11 / 5 * (17 / 64 / (1 + l) ^ 2) :=
      mul_le_mul (by linarith) hD1 hD0 (by norm_num)
    have a2 : 2 * hh l y * D * BB l x ≤ 11 / 5 * (17 / 64 / (1 + l) ^ 2) * (23 / 25) :=
      mul_le_mul a1 hB1 hB0 (by positivity)
    have a3 : 3 / 5 / (1 + l) ^ 2 ≤ 3 / 5 / (1 + l) ^ 2 * exp y :=
      le_mul_of_one_le_right (by positivity) (one_le_exp hy)
    have e1 : 11 / 5 * (17 / 64 / (1 + l) ^ 2) * (23 / 25) = 11 / 5 * (17 / 64) * (23 / 25) * (1 / (1 + l) ^ 2) := by
      ring
    have e2 : 3 / 5 / (1 + l) ^ 2 = 3 / 5 * (1 / (1 + l) ^ 2) := by ring
    rw [e1] at a2
    rw [e2] at a3 ⊢
    nlinarith

/-! ## 5c, 5d, 5e -/

/-- `log(1+z) ≤ z - z²/2 + z³/3`. -/
lemma log_le_cubic {z : ℝ} (hz : 0 ≤ z) : log (1 + z) ≤ z - z ^ 2 / 2 + z ^ 3 / 3 := by
  have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt (fun y => y - y ^ 2 / 2 + y ^ 3 / 3 - log (1 + y))
      (y ^ 3 / (1 + y)) y := by
    intro y hy
    have h0 : (1 + y) ≠ 0 := by linarith
    have h1 : HasDerivAt (fun y : ℝ => log (1 + y)) (1 / (1 + y)) y :=
      ((hasDerivAt_id y).const_add 1).log h0
    have h2 : HasDerivAt (fun y : ℝ => y ^ 2 / 2) (y) y := by
      refine ((hasDerivAt_pow 2 y).div_const 2).congr_deriv ?_
      norm_num
    have h3 : HasDerivAt (fun y : ℝ => y ^ 3 / 3) (y ^ 2) y := by
      refine ((hasDerivAt_pow 3 y).div_const 3).congr_deriv ?_
      norm_num
    refine ((((hasDerivAt_id y).sub h2).add h3).sub h1).congr_deriv ?_
    field_simp; ring
  have := zero_le_of_deriv hd (fun y hy => by positivity) hz
  simp at this
  linarith

/-- `z / log(1+z) ≥ 1 + (5/12) z` for `0 < z ≤ 1/4`. -/
lemma div_log_ge {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1 / 4) : 1 + 5 / 12 * z ≤ z / log (1 + z) := by
  have h0 : 0 < log (1 + z) := log_pos (by linarith)
  have h1 := log_le_cubic hz.le
  rw [le_div_iff₀ h0]
  calc (1 + 5 / 12 * z) * log (1 + z) ≤ (1 + 5 / 12 * z) * (z - z ^ 2 / 2 + z ^ 3 / 3) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ ≤ z := by
      have : z - (1 + 5 / 12 * z) * (z - z ^ 2 / 2 + z ^ 3 / 3) =
          z ^ 2 * (1 / 12 - z / 8 - 5 / 36 * z ^ 2) := by ring
      nlinarith [mul_nonneg (sq_nonneg z) (show 0 ≤ 1 / 12 - z / 8 - 5 / 36 * z ^ 2 by nlinarith)]

/-- The function `G_λ(x)`. -/
noncomputable def GG (l x : ℝ) : ℝ := 1 + x * exp x + l * (5 / 12 * x - 401 / 240) -
  25 / 6 * (x * exp (-x)) * (1 + l * (24 / 25 - 28 / 25 * exp (-x)))

/-- 5d -/
lemma GG_zero (hx : 0 < x) : 0 ≤ GG 0 x := by
  have h1 : 0 < exp x := exp_pos x
  have h2 : (25 / 12) ^ 2 * x ≤ exp x ^ 3 := by
    have : exp x ^ 3 = exp (3 * x) := by rw [← exp_nat_mul]; norm_num
    rw [this]
    nlinarith [e_mul_le (3 * x), mul_lt_mul_of_pos_right e_gt hx]
  have h3 : 25 / 6 * x ≤ exp x + x * exp x ^ 2 := by
    refine le_of_sq_le_sq ?_ (by positivity)
    nlinarith [sq_nonneg (exp x - x * exp x ^ 2), mul_le_mul_of_nonneg_left h2 hx.le]
  have h4 : GG 0 x = (exp x + x * exp x ^ 2 - 25 / 6 * x) / exp x := by
    unfold GG; rw [exp_neg]; field_simp; ring
  rw [h4]
  exact div_nonneg (by linarith) h1.le

/-- 5e -/
lemma GG_quarter (hx : 0 < x) : 0 ≤ GG (1 / 4) x := by
  have h0 : 0 < exp x := exp_pos x
  have h1 : 1 + x + x ^ 2 / 2 ≤ exp x := quadratic_le_exp_of_nonneg hx.le
  have h2 : 1 + 2 * x + 2 * x ^ 2 + 4 / 3 * x ^ 3 ≤ exp x ^ 2 := by
    have e : exp x ^ 2 = exp (2 * x) := by rw [← exp_nat_mul]; norm_num
    have := sum_le_exp_of_nonneg (show 0 ≤ 2 * x by linarith) 4
    simp [Finset.sum_range_succ, Nat.factorial] at this
    rw [e]; linarith
  have h3 : 1 - x + x ^ 2 / 2 - x ^ 3 / 6 ≤ exp (-x) := by
    have hd : ∀ y : ℝ, 0 ≤ y → HasDerivAt (fun y => exp (-y) - (1 - y + y ^ 2 / 2 - y ^ 3 / 6))
        (-exp (-y) + 1 - y + y ^ 2 / 2) y := by
      intro y _
      have a : HasDerivAt (fun y : ℝ => exp (-y)) (exp (-y) * -1) y := (hasDerivAt_neg y).exp
      have b2 := (hasDerivAt_pow 2 y).div_const 2
      have b3 := (hasDerivAt_pow 3 y).div_const 6
      refine (a.sub ((((hasDerivAt_id y).const_sub 1).add b2).sub b3)).congr_deriv ?_
      norm_num; ring
    have := zero_le_of_deriv hd (fun y hy => ?_) hx.le
    · simp at this; linarith
    · -- `e^{-y} ≤ 1 - y + y²/2`
      have a := quadratic_le_exp_of_nonneg hy
      have b : 0 < 1 + y + y ^ 2 / 2 := by positivity
      have c : exp (-y) ≤ 1 / (1 + y + y ^ 2 / 2) := by
        rw [exp_neg, ← one_div]; exact one_div_le_one_div_of_le b a
      have d : 1 / (1 + y + y ^ 2 / 2) ≤ 1 - y + y ^ 2 / 2 := by
        rw [div_le_iff₀ b]; nlinarith [sq_nonneg (y ^ 2)]
      linarith
  -- the polynomial inequality
  have h4 : 31 / 6 * x ≤ 559 / 960 * (1 + x + x ^ 2 / 2) +
      x * (1 + 2 * x + 2 * x ^ 2 + 4 / 3 * x ^ 3) + 5 / 48 * x * (1 + x) +
      7 / 6 * x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) := by
    have a : 0 ≤ x * (31 / 12 * (x - 2 / 5) ^ 2 + (4 / 3 - 7 / 36) * x ^ 3) := by positivity
    have b : 0 ≤ 559 / 960 - (31 / 6 - 2739 / 960 + 31 / 75) * x + (2359 / 1920 + 31 / 15) * x ^ 2 := by
      nlinarith [sq_nonneg (x - 0.4137)]
    nlinarith
  have h5 : 31 / 6 * x ≤ 559 / 960 * exp x + x * exp x ^ 2 + 5 / 48 * x * exp x +
      7 / 6 * x * exp (-x) := by
    have a : x * (1 + 2 * x + 2 * x ^ 2 + 4 / 3 * x ^ 3) ≤ x * exp x ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hx.le
    have b : 5 / 48 * x * (1 + x) ≤ 5 / 48 * x * exp x :=
      mul_le_mul_of_nonneg_left (by linarith [add_one_le_exp x]) (by positivity)
    have c : 7 / 6 * x * (1 - x + x ^ 2 / 2 - x ^ 3 / 6) ≤ 7 / 6 * x * exp (-x) :=
      mul_le_mul_of_nonneg_left h3 (by positivity)
    linarith
  have h6 : GG (1 / 4) x = (559 / 960 * exp x + x * exp x ^ 2 + 5 / 48 * x * exp x +
      7 / 6 * x * exp (-x) - 31 / 6 * x) / exp x := by
    unfold GG; rw [exp_neg]; field_simp; ring
  rw [h6]
  exact div_nonneg (by linarith) h0.le

lemma GG_nonneg (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) : 0 ≤ GG l x := by
  have e : GG l x = (1 - 4 * l) * GG 0 x + 4 * l * GG (1 / 4) x := by unfold GG; ring
  rw [e]
  exact add_nonneg (mul_nonneg (by linarith) (GG_zero hx)) (mul_nonneg (by linarith) (GG_quarter hx))

/-- (R3.4) -/
lemma R34 (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) :
    0 ≤ 3 / 5 / (1 + l) ^ 2 - hh l 0 ^ 2 * BB l x + mu l * x / et l x - 401 / 400 * (l / (1 + l) ^ 2) := by
  have hz := rh_pos hl x
  have hz' := (rh_le hl hx.le).trans hl'
  have he := et_pos hl x
  have hv := vs_pos hl x
  have hv' := vs_le hl hl' hx.le
  have hX := exp_pos x
  have hY := exp_pos (-x)
  have hY1 : exp (-x) ≤ 1 := exp_le_one_iff.2 (by linarith)
  have hG := GG_nonneg hl hl' hx
  obtain ⟨hxi0, hxi1⟩ := xi_bounds hl
  have h0 : 0 < log (1 + l) := log_pos (by linarith)
  set xi := l / log (1 + l) with hxi
  have eh : (1 + l) * hh l 0 = 1 + 2 / 5 * l * xi := by
    have e1 : rh l 0 = l := by simp [rh]
    unfold hh ss rr et nu; rw [e1, hxi]; field_simp; ring
  have hK : ((1 + l) * hh l 0) ^ 2 ≤ 1 + 24 / 25 * l := by
    rw [eh]
    have a : 1 + 2 / 5 * l * xi ≤ 1 + 9 / 20 * l := by nlinarith
    have b : 0 ≤ 1 + 2 / 5 * l * xi := by positivity
    nlinarith [pow_le_pow_left₀ b a 2]
  set K := ((1 + l) * hh l 0) ^ 2 with hKd
  have hK0 : 0 ≤ K := sq_nonneg _
  -- the term with `x/η_x`
  have hA : x * exp x + 5 / 12 * l * x ≤ l * x / et l x := by
    have a := mul_le_mul_of_nonneg_left (div_log_ge hz hz') (show 0 ≤ x * exp x by positivity)
    have b : x * exp x * (1 + 5 / 12 * rh l x) = x * exp x + 5 / 12 * l * x := by
      unfold rh; rw [exp_neg]; field_simp
    have c : x * exp x * (rh l x / log (1 + rh l x)) = l * x / et l x := by
      unfold et
      rw [show x * exp x * (rh l x / log (1 + rh l x)) = x * (exp x * rh l x) / log (1 + rh l x) by ring]
      congr 1
      unfold rh; rw [exp_neg]; field_simp
    linarith
  -- the term with `ς`
  have hC : K * vs l x ≤ 1 + l * (24 / 25 - 28 / 25 * exp (-x)) := by
    have a : K * vs l x ≤ (1 + 24 / 25 * l) * (1 - 28 / 25 * rh l x) :=
      mul_le_mul hK hv' hv.le (by positivity)
    have b : (1 + 24 / 25 * l) * (1 - 28 / 25 * rh l x) ≤ 1 + l * (24 / 25 - 28 / 25 * exp (-x)) := by
      have : 0 ≤ l * rh l x := by positivity
      unfold rh at this ⊢
      nlinarith
    linarith
  have hD : 25 / 6 * (x * exp (-x)) * (K * vs l x) ≤
      25 / 6 * (x * exp (-x)) * (1 + l * (24 / 25 - 28 / 25 * exp (-x))) :=
    mul_le_mul_of_nonneg_left hC (by positivity)
  have key : 3 / 5 / (1 + l) ^ 2 - hh l 0 ^ 2 * BB l x + mu l * x / et l x - 401 / 400 * (l / (1 + l) ^ 2) =
      3 / 5 / (1 + l) ^ 2 *
        (1 + l * x / et l x - 401 / 240 * l - 25 / 6 * (x * exp (-x)) * (K * vs l x)) := by
    rw [hKd]; unfold BB mu; field_simp; ring
  rw [key]
  refine mul_nonneg (by positivity) ?_
  unfold GG at hG
  linarith

/-- (AC) -/
lemma ineqAC (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) {H : ℝ} (hH : 0 < H) :
    hh l H ^ 2 * rr l x ^ 2 * x / (nu l * et l x) ≤
      mu l * (exp H / l + x / et l x) + 1 / H * (rr l H - nu l * ss l H - mu l / ss l H) := by
  have hz := rh_pos hl x
  have he := et_pos hl x
  have h1 := R34 hl hl' hx
  have h2 := theta_mono hl hl' hx hH.le
  have h3 : -(401 / 400 * (l / (1 + l) ^ 2)) ≤ 1 / H * NN l H := by
    have := NN_bound hl hl' hH.le
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hH]; linarith
  have e1 : hh l H ^ 2 * rr l x ^ 2 * x / (nu l * et l x) = hh l H ^ 2 * BB l x := by
    have : rh l x = l * exp (-x) := rfl
    have a : exp (-x) = rh l x / l := by rw [this]; field_simp
    unfold BB vs rr nu; rw [a]; field_simp
  have e2 : mu l * (exp H / l + x / et l x) = 3 / 5 / (1 + l) ^ 2 * exp H + mu l * x / et l x := by
    unfold mu; field_simp
  have e3 : 1 / H * (rr l H - nu l * ss l H - mu l / ss l H) = 1 / H * NN l H := rfl
  rw [e1, e2, e3]
  linarith

end FPL.Width
