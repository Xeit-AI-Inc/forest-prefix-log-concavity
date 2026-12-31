import FPL.Rows.Kernel1

/-!
# 7.2 (checker): bounds of `K` and of its second difference

Bounds of `K_τ` and of its second difference, and interpolation in `q`.

S is claimed, not established.
-/

open Real MeasureTheory
namespace FPL.Rows
open FPL

/-! ## Gaussian moments -/

lemma moment_half (k : ℕ) {b : ℝ} (hb : 0 < b) :
    ∫ y in (0:ℝ)..π, |y| ^ k * Real.exp (-b * y ^ 2) ≤ b ^ (-((k : ℝ) + 1) / 2) * (1 / 2) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hk : (-1 : ℝ) < k := by have : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                               linarith
  have hi := integrableOn_rpow_mul_exp_neg_mul_rpow hk (p := 2) (by norm_num) hb
  rw [← integral_rpow_mul_exp_neg_mul_rpow (p := 2) (by norm_num) hk hb, intervalIntegral.integral_of_le pi_pos.le]
  have e : ∫ y in Set.Ioc 0 π, |y| ^ k * Real.exp (-b * y ^ 2) =
      ∫ y in Set.Ioc 0 π, y ^ (k : ℝ) * Real.exp (-b * y ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
    simp only [abs_of_pos hy.1, Real.rpow_natCast, Real.rpow_two]
  rw [e]
  refine setIntegral_mono_set hi ?_ (Filter.Eventually.of_forall Set.Ioc_subset_Ioi_self)
  refine (ae_restrict_iff' measurableSet_Ioi).mpr (Filter.Eventually.of_forall fun y hy => ?_)
  have : (0 : ℝ) < y := hy
  simp only [Pi.zero_apply]; positivity

lemma moment_cont (k : ℕ) (b : ℝ) : Continuous fun y : ℝ => |y| ^ k * Real.exp (-b * y ^ 2) := by fun_prop

lemma moment (k : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫ y in (-π)..π, |y| ^ k * Real.exp (-(x ^ 2)⁻¹ * y ^ 2) ≤ x ^ (k + 1) * Real.Gamma (((k : ℝ) + 1) / 2) := by
  have hb : 0 < (x ^ 2)⁻¹ := by positivity
  have hc := moment_cont k (x ^ 2)⁻¹
  rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable (-π) 0) (hc.intervalIntegrable 0 π)]
  have e : ∫ y in (-π)..0, |y| ^ k * Real.exp (-(x ^ 2)⁻¹ * y ^ 2) =
      ∫ y in (0:ℝ)..π, |y| ^ k * Real.exp (-(x ^ 2)⁻¹ * y ^ 2) := by
    have := intervalIntegral.integral_comp_neg (a := 0) (b := π) (fun y : ℝ => |y| ^ k * Real.exp (-(x ^ 2)⁻¹ * y ^ 2))
    simp only [abs_neg, neg_sq, neg_zero] at this
    exact this.symm
  have h := moment_half k hb
  have e2 : ((x ^ 2)⁻¹ : ℝ) ^ (-((k : ℝ) + 1) / 2) = x ^ (k + 1) := by
    rw [← Real.rpow_natCast x 2, ← Real.rpow_neg hx.le, ← Real.rpow_mul hx.le, ← Real.rpow_natCast]
    congr 1; push_cast; ring
  rw [e2] at h; rw [e]; linarith

lemma gam0 : Real.Gamma (((0 : ℕ) + 1 : ℝ) / 2) = √π := by rw [← Real.Gamma_one_half_eq]; norm_num
lemma gam1 : Real.Gamma (((1 : ℕ) + 1 : ℝ) / 2) = 1 := by rw [← Real.Gamma_one]; norm_num
lemma gam2 : Real.Gamma (((2 : ℕ) + 1 : ℝ) / 2) = √π / 2 := by
  rw [show (((2 : ℕ) + 1 : ℝ) / 2) = 1 / 2 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring
lemma gam3 : Real.Gamma (((3 : ℕ) + 1 : ℝ) / 2) = 1 := by
  rw [show (((3 : ℕ) + 1 : ℝ) / 2) = 1 + 1 by norm_num, Real.Gamma_add_one (by norm_num), Real.Gamma_one]; ring
lemma gam4 : Real.Gamma (((4 : ℕ) + 1 : ℝ) / 2) = 3 * √π / 4 := by
  rw [show (((4 : ℕ) + 1 : ℝ) / 2) = (1 / 2 + 1) + 1 by norm_num, Real.Gamma_add_one (by norm_num),
    Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]; ring

lemma sqrt_pi_le : √π ≤ 0.5642 * π := by
  have h := Real.pi_gt_d6
  rw [Real.sqrt_le_left (by positivity)]
  nlinarith

/-! ## The kernel as an integral -/

open Complex in
/-- `2 - τ e^{iy} - τ⁻¹ e^{-iy}`. -/
noncomputable def SS (τ y : ℝ) : ℂ := 2 - (τ : ℂ) * Complex.exp (I * y) - ((τ⁻¹ : ℝ) : ℂ) * Complex.exp (-(I * y))

open Complex in
lemma SS_cont (τ : ℝ) : Continuous (SS τ) := by unfold SS; fun_prop

open Complex in
lemma Kt_int (τ q : ℝ) (m : ℕ) (d : ℤ) :
    ∫ y in (-π)..π, psi q y ^ m * Complex.exp (-(I * d * y)) * SS τ y = 2 * π * (Kt τ q m d : ℂ) := by
  have hcont : ∀ k : ℤ, Continuous fun y : ℝ => psi q y ^ m * Complex.exp (-(I * k * y)) := by
    intro k; have := psi_cont q; fun_prop
  have hi : ∀ k : ℤ, IntervalIntegrable (fun y : ℝ => psi q y ^ m * Complex.exp (-(I * k * y))) volume (-π) π :=
    fun k => (hcont k).intervalIntegrable _ _
  have e : ∀ y : ℝ, psi q y ^ m * Complex.exp (-(I * d * y)) * SS τ y =
      2 * (psi q y ^ m * Complex.exp (-(I * d * y))) - (τ : ℂ) * (psi q y ^ m * Complex.exp (-(I * ((d - 1 : ℤ) : ℂ) * y)))
        - ((τ⁻¹ : ℝ) : ℂ) * (psi q y ^ m * Complex.exp (-(I * ((d + 1 : ℤ) : ℂ) * y))) := by
    intro y
    have h1 : Complex.exp (-(I * ((d - 1 : ℤ) : ℂ) * y)) = Complex.exp (-(I * d * y)) * Complex.exp (I * y) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(I * ((d + 1 : ℤ) : ℂ) * y)) = Complex.exp (-(I * d * y)) * Complex.exp (-(I * y)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2, SS]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_sub (((hi d).const_mul _).sub ((hi _).const_mul _)) ((hi _).const_mul _),
    intervalIntegral.integral_sub ((hi d).const_mul _) ((hi _).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    fourier_bin, fourier_bin, fourier_bin, Kt]
  push_cast; ring

open Complex in
lemma K2_int (τ q : ℝ) (m : ℕ) (d : ℤ) :
    ∫ y in (-π)..π, psi q y ^ m * Complex.exp (-(I * d * y)) * (SS τ y * (Complex.exp (I * y) - 1) ^ 2) =
      2 * π * (K2 τ q m d : ℂ) := by
  have hcont : ∀ k : ℤ, Continuous fun y : ℝ => psi q y ^ m * Complex.exp (-(I * k * y)) * SS τ y := by
    intro k; have := psi_cont q; have := SS_cont τ; fun_prop
  have hi : ∀ k : ℤ, IntervalIntegrable (fun y : ℝ => psi q y ^ m * Complex.exp (-(I * k * y)) * SS τ y) volume (-π) π :=
    fun k => (hcont k).intervalIntegrable _ _
  have e : ∀ y : ℝ, psi q y ^ m * Complex.exp (-(I * d * y)) * (SS τ y * (Complex.exp (I * y) - 1) ^ 2) =
      psi q y ^ m * Complex.exp (-(I * ((d - 2 : ℤ) : ℂ) * y)) * SS τ y
        - 2 * (psi q y ^ m * Complex.exp (-(I * ((d - 1 : ℤ) : ℂ) * y)) * SS τ y)
        + psi q y ^ m * Complex.exp (-(I * d * y)) * SS τ y := by
    intro y
    have h1 : Complex.exp (-(I * ((d - 1 : ℤ) : ℂ) * y)) = Complex.exp (-(I * d * y)) * Complex.exp (I * y) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    have h2 : Complex.exp (-(I * ((d - 2 : ℤ) : ℂ) * y)) = Complex.exp (-(I * d * y)) * Complex.exp (I * y) ^ 2 := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    rw [h1, h2]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_add ((hi _).sub ((hi _).const_mul _)) (hi _),
    intervalIntegral.integral_sub (hi _) ((hi _).const_mul _), intervalIntegral.integral_const_mul,
    Kt_int, Kt_int, Kt_int, K2]
  push_cast; ring

/-! ## Bounds of the symbols -/

/-- `(τ-1)²/τ`. -/
noncomputable def tt (τ : ℝ) : ℝ := (τ - 1) ^ 2 / τ

lemma norm_e1 (y : ℝ) : ‖Complex.exp (Complex.I * y) - 1‖ ≤ |y| := by
  simpa using Real.norm_exp_I_mul_ofReal_sub_one_le (x := y)

lemma norm_e1' (y : ℝ) : ‖Complex.exp (-(Complex.I * y)) - 1‖ ≤ |y| := by
  have := norm_e1 (-y); simpa using this

lemma norm_e (y : ℝ) : ‖Complex.exp (Complex.I * y)‖ = 1 := by
  rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I y

lemma norm_e' (y : ℝ) : ‖Complex.exp (-(Complex.I * y))‖ = 1 := by
  have := norm_e (-y); simpa using this

lemma SS_le {τ : ℝ} (hτ : 1 ≤ τ) (y : ℝ) : ‖SS τ y‖ ≤ |y| ^ 2 + 2 * (τ - 1) * |y| + tt τ := by
  have h0 : 0 < τ := by linarith
  have hc : (τ : ℂ) ≠ 0 := by exact_mod_cast h0.ne'
  set E := Complex.exp (Complex.I * y) with hE
  set E' := Complex.exp (-(Complex.I * y)) with hE'
  have hEE : E * E' = 1 := by rw [hE, hE', ← Complex.exp_add]; simp
  have e : SS τ y = (E - 1) * (E' - 1) + (-((τ - 1 : ℝ) : ℂ) * (E - 1) + ((1 - τ⁻¹ : ℝ) : ℂ) * (E' - 1)) - ((tt τ : ℝ) : ℂ) := by
    have : (E - 1) * (E' - 1) = 2 - E - E' := by linear_combination hEE
    rw [this, SS, tt]; push_cast; field_simp; ring
  have hi : 1 - τ⁻¹ ≤ τ - 1 := by
    have : τ + τ⁻¹ - 2 = (τ - 1) ^ 2 / τ := by field_simp; ring
    have : 0 ≤ (τ - 1) ^ 2 / τ := by positivity
    linarith
  have hi0 : 0 ≤ 1 - τ⁻¹ := by have := inv_le_one_of_one_le₀ hτ; linarith
  have ht : 0 ≤ tt τ := by unfold tt; positivity
  have a1 := norm_e1 y
  have a2 := norm_e1' y
  have ay := abs_nonneg y
  calc ‖SS τ y‖ ≤ ‖E - 1‖ * ‖E' - 1‖ + ((τ - 1) * ‖E - 1‖ + (1 - τ⁻¹) * ‖E' - 1‖) + tt τ := by
        rw [e]
        refine (norm_sub_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add (norm_mul _ _).le
          ((norm_add_le _ _).trans (add_le_add ?_ ?_)))) ?_)
        · rw [norm_mul, norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hi0]
        · rw [Complex.norm_real, Real.norm_of_nonneg ht]
    _ ≤ |y| * |y| + ((τ - 1) * |y| + (τ - 1) * |y|) + tt τ := by
        have : 0 ≤ τ - 1 := by linarith
        gcongr
    _ = _ := by ring

lemma SS_le' {τ : ℝ} (hτ : 1 ≤ τ) (y : ℝ) : ‖SS τ y‖ ≤ 2 + τ + τ⁻¹ := by
  have h0 : 0 < τ := by linarith
  unfold SS
  refine (norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add (by simp) ?_)) ?_)
  · rw [norm_mul, norm_e, Complex.norm_real, Real.norm_of_nonneg h0.le, mul_one]
  · rw [norm_mul, norm_e', Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_one]

lemma sq_le4 (y : ℝ) : ‖(Complex.exp (Complex.I * y) - 1) ^ 2‖ ≤ 4 := by
  have : ‖Complex.exp (Complex.I * y) - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_; rw [norm_e]; norm_num
  rw [norm_pow]; nlinarith [norm_nonneg (Complex.exp (Complex.I * y) - 1)]

lemma sq_le_sq' (y : ℝ) : ‖(Complex.exp (Complex.I * y) - 1) ^ 2‖ ≤ |y| ^ 2 := by
  rw [norm_pow]; have := norm_e1 y; gcongr

/-! ## The bounds -/

lemma norm_edy (d : ℤ) (y : ℝ) : ‖Complex.exp (-(Complex.I * d * y))‖ = 1 := by
  have := norm_e' (d * y); rw [← this]; congr 2; push_cast; ring

/-- The general estimate: a symbol bounded by a constant. -/
lemma est_const {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) (G : ℝ → ℂ) (B K : ℝ) (hG : ∀ y, ‖G y‖ ≤ B)
    (hK : ∫ y in (-π)..π, psi q y ^ m * Complex.exp (-(Complex.I * d * y)) * G y = 2 * π * (K : ℂ)) : |K| ≤ B := by
  have hp := pi_pos
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := -π) (b := π) (C := B)
    (f := fun y => psi q y ^ m * Complex.exp (-(Complex.I * d * y)) * G y) (by
      intro y _
      rw [norm_mul, norm_mul, norm_edy, mul_one, norm_pow]
      have := pow_le_one₀ (n := m) (norm_nonneg _) (norm_psi_le h0 h1 y)
      have := mul_le_mul this (hG y) (norm_nonneg _) zero_le_one
      linarith)
  rw [hK] at h
  have e : ‖(2 * π * (K : ℂ) : ℂ)‖ = 2 * π * |K| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]; simp
  rw [e, abs_of_pos (show 0 < π - -π by linarith)] at h
  have : 2 * π * |K| ≤ 2 * π * B := by linarith
  exact le_of_mul_le_mul_left this (by positivity)

/-- The general estimate: a symbol bounded by a polynomial of `|y|` with three terms. -/
lemma est_poly {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) {x : ℝ} (hx : 0 < x)
    (h : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * m)) (G : ℝ → ℂ) (K c1 c2 c3 : ℝ) (k1 k2 k3 : ℕ)
    (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hc3 : 0 ≤ c3)
    (hG : ∀ y, ‖G y‖ ≤ c1 * |y| ^ k1 + c2 * |y| ^ k2 + c3 * |y| ^ k3)
    (hK : ∫ y in (-π)..π, psi q y ^ m * Complex.exp (-(Complex.I * d * y)) * G y = 2 * π * (K : ℂ)) :
    2 * π * |K| ≤ c1 * (x ^ (k1 + 1) * Real.Gamma (((k1 : ℝ) + 1) / 2)) +
      c2 * (x ^ (k2 + 1) * Real.Gamma (((k2 : ℝ) + 1) / 2)) + c3 * (x ^ (k3 + 1) * Real.Gamma (((k3 : ℝ) + 1) / 2)) := by
  have hp := pi_pos
  have e : ‖(2 * π * (K : ℂ) : ℂ)‖ = 2 * π * |K| := by
    rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hp]; simp
  let g : ℕ → ℝ → ℝ := fun k y => |y| ^ k * Real.exp (-(x ^ 2)⁻¹ * y ^ 2)
  have gi : ∀ k, IntervalIntegrable (g k) volume (-π) π := fun k => (moment_cont k _).intervalIntegrable _ _
  have hle := intervalIntegral.norm_integral_le_of_norm_le (a := -π) (b := π) (μ := volume)
    (f := fun y => psi q y ^ m * Complex.exp (-(Complex.I * d * y)) * G y)
    (g := fun y => c1 * g k1 y + c2 * g k2 y + c3 * g k3 y) (by linarith) (by
      refine Filter.Eventually.of_forall fun y hy => ?_
      have hy' : |y| ≤ π := abs_le.mpr ⟨hy.1.le, hy.2⟩
      rw [norm_mul, norm_mul, norm_edy, mul_one, norm_pow]
      refine (mul_le_mul (norm_psi_pow h0 h1 hy' m hx h) (hG y) (norm_nonneg _) (Real.exp_pos _).le).trans (le_of_eq ?_)
      simp only [g]; ring)
    ((((gi k1).const_mul _).add ((gi k2).const_mul _)).add ((gi k3).const_mul _))
  rw [hK, e, intervalIntegral.integral_add (((gi k1).const_mul _).add ((gi k2).const_mul _)) ((gi k3).const_mul _),
    intervalIntegral.integral_add ((gi k1).const_mul _) ((gi k2).const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hle
  refine hle.trans ?_
  have m1 := moment k1 hx
  have m2 := moment k2 hx
  have m3 := moment k3 hx
  gcongr

lemma tt_nonneg {τ : ℝ} (hτ : 1 ≤ τ) : 0 ≤ tt τ := by unfold tt; positivity

/-- Upper bound of `|K_τ(m,·)|`. -/
lemma Kt_abs {τ q : ℝ} (hτ : 1 ≤ τ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) {x : ℝ} (hx : 0 < x)
    (h : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * m)) :
    |Kt τ q m d| ≤ 0.1411 * x ^ 3 + (τ - 1) * 0.31832 * x ^ 2 + tt τ * 0.2821 * x := by
  have ht := tt_nonneg hτ
  have hτ' : 0 ≤ τ - 1 := by linarith
  have := est_poly h0 h1 m d hx h (SS τ) (Kt τ q m d) 1 (2 * (τ - 1)) (tt τ) 2 1 0 zero_le_one (by linarith) ht
    (fun y => by have := SS_le hτ y; simpa using this) (Kt_int τ q m d)
  rw [gam0, gam1, gam2] at this
  have hs := sqrt_pi_le
  have hp := Real.pi_gt_d6
  have hp0 := pi_pos
  refine le_of_mul_le_mul_left (this.trans ?_) (show 0 < 2 * π by positivity)
  have a1 : x ^ 3 * (√π / 2) ≤ 2 * π * (0.1411 * x ^ 3) := by
    have := mul_le_mul_of_nonneg_left (show √π / 2 ≤ 2 * π * 0.1411 by linarith) (pow_nonneg hx.le 3); linarith
  have a2 : (τ - 1) * x ^ 2 * 2 ≤ (τ - 1) * x ^ 2 * (2 * π * 0.31832) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a3 : tt τ * x * √π ≤ tt τ * x * (2 * π * 0.2821) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  norm_num at this ⊢
  nlinarith

lemma Kt_abs' {τ q : ℝ} (hτ : 1 ≤ τ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) : |Kt τ q m d| ≤ 2 + τ + τ⁻¹ :=
  est_const h0 h1 m d (SS τ) _ _ (SS_le' hτ) (Kt_int τ q m d)

/-- Upper bound of the second difference. -/
lemma K2_abs {τ q : ℝ} (hτ : 1 ≤ τ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) {x : ℝ} (hx : 0 < x)
    (h : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * m)) :
    |K2 τ q m d| ≤ 0.2116 * x ^ 5 + (τ - 1) * 0.31832 * x ^ 4 + tt τ * 0.1411 * x ^ 3 := by
  have ht := tt_nonneg hτ
  have hτ' : 0 ≤ τ - 1 := by linarith
  have := est_poly h0 h1 m d hx h (fun y => SS τ y * (Complex.exp (Complex.I * y) - 1) ^ 2) (K2 τ q m d)
    1 (2 * (τ - 1)) (tt τ) 4 3 2 zero_le_one (by linarith) ht
    (fun y => by
      rw [norm_mul]
      refine (mul_le_mul (SS_le hτ y) (sq_le_sq' y) (norm_nonneg _) (by positivity)).trans (le_of_eq (by ring)))
    (K2_int τ q m d)
  rw [gam2, gam3, gam4] at this
  have hs := sqrt_pi_le
  have hp := Real.pi_gt_d6
  have hp0 := pi_pos
  refine le_of_mul_le_mul_left (this.trans ?_) (show 0 < 2 * π by positivity)
  have a1 : x ^ 5 * (3 * √π / 4) ≤ x ^ 5 * (2 * π * 0.2116) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a2 : (τ - 1) * x ^ 4 * 2 ≤ (τ - 1) * x ^ 4 * (2 * π * 0.31832) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have a3 : tt τ * x ^ 3 * (√π / 2) ≤ tt τ * x ^ 3 * (2 * π * 0.1411) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  norm_num at this ⊢
  nlinarith

lemma K2_abs' {τ q : ℝ} (hτ : 1 ≤ τ) (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) :
    |K2 τ q m d| ≤ 4 * (2 + τ + τ⁻¹) :=
  est_const h0 h1 m d (fun y => SS τ y * (Complex.exp (Complex.I * y) - 1) ^ 2) _ _ (fun y => by
    rw [norm_mul]
    have hp : 0 ≤ 2 + τ + τ⁻¹ := by positivity
    exact (mul_le_mul (SS_le' hτ y) (sq_le4 y) (norm_nonneg _) hp).trans (le_of_eq (by ring))) (K2_int τ q m d)

/-! ## Interpolation -/

/-- If `f'' ≤ Σ` on `[q₁,q₂]`, then `f ≥ min - Σ (q₂-q₁)²/8`. -/
lemma interp {f f' f'' : ℝ → ℝ} {q1 q2 S L : ℝ} (hS : 0 ≤ S) (h1 : ∀ q, HasDerivAt f (f' q) q)
    (h2 : ∀ q, HasDerivAt f' (f'' q) q) (h3 : ∀ q, q1 ≤ q → q ≤ q2 → f'' q ≤ S)
    (a1 : L + S * (q2 - q1) ^ 2 / 8 ≤ f q1) (a2 : L + S * (q2 - q1) ^ 2 / 8 ≤ f q2) {q : ℝ} (b1 : q1 ≤ q) (b2 : q ≤ q2) :
    L ≤ f q := by
  let g : ℝ → ℝ := fun q => f q - S / 2 * q ^ 2
  have g1 : ∀ q, HasDerivAt g (f' q - S * q) q := fun q => by
    convert! (h1 q).sub (((hasDerivAt_id q).pow 2).const_mul (S / 2)) using 1; simp; ring
  have g2 : ∀ q, HasDerivAt (fun q => f' q - S * q) (f'' q - S) q := fun q => by
    convert! (h2 q).sub ((hasDerivAt_id q).const_mul S) using 1; simp
  have d1 : deriv g = fun q => f' q - S * q := funext fun q => (g1 q).deriv
  have hc : ConcaveOn ℝ (Set.Icc q1 q2) g := by
    refine concaveOn_of_deriv2_nonpos' (convex_Icc _ _) (fun q _ => (g1 q).differentiableAt.differentiableWithinAt)
      (fun q _ => ?_) (fun q hq => ?_)
    · rw [d1]; exact (g2 q).differentiableAt.differentiableWithinAt
    · simp only [Function.iterate_succ, Function.iterate_zero, Function.comp, id]
      rw [d1, (g2 q).deriv]; linarith [h3 q hq.1 hq.2]
  rcases eq_or_lt_of_le (b1.trans b2) with he | hlt
  · have : q = q1 := le_antisymm (by linarith) b1
    subst this; have := mul_nonneg hS (sq_nonneg (q2 - q)); linarith
  have hd : 0 < q2 - q1 := by linarith
  have := hc.2 (Set.left_mem_Icc.mpr hlt.le) (Set.right_mem_Icc.mpr hlt.le)
    (show 0 ≤ (q2 - q) / (q2 - q1) from div_nonneg (by linarith) hd.le)
    (show 0 ≤ (q - q1) / (q2 - q1) from div_nonneg (by linarith) hd.le) (by field_simp; ring)
  have e : ((q2 - q) / (q2 - q1)) • q1 + ((q - q1) / (q2 - q1)) • q2 = q := by
    simp only [smul_eq_mul]; field_simp; ring
  rw [e] at this
  simp only [g, smul_eq_mul] at this
  have t1 : 0 ≤ (q2 - q) / (q2 - q1) := div_nonneg (by linarith) hd.le
  have t2 : 0 ≤ (q - q1) / (q2 - q1) := div_nonneg (by linarith) hd.le
  have t3 : (q2 - q) / (q2 - q1) + (q - q1) / (q2 - q1) = 1 := by field_simp; ring
  have s1 := mul_le_mul_of_nonneg_left a1 t1
  have s2 := mul_le_mul_of_nonneg_left a2 t2
  have key : (q2 - q) / (q2 - q1) * (S / 2 * q1 ^ 2) + (q - q1) / (q2 - q1) * (S / 2 * q2 ^ 2)
      = S / 2 * q ^ 2 + S / 2 * ((q - q1) * (q2 - q)) := by field_simp; ring
  have amgm : (q - q1) * (q2 - q) ≤ (q2 - q1) ^ 2 / 4 := by nlinarith [sq_nonneg ((q - q1) - (q2 - q))]
  have amgm' := mul_le_mul_of_nonneg_left amgm (show 0 ≤ S / 2 by linarith)
  have comb : (q2 - q) / (q2 - q1) * (L + S * (q2 - q1) ^ 2 / 8) + (q - q1) / (q2 - q1) * (L + S * (q2 - q1) ^ 2 / 8)
      = L + S * (q2 - q1) ^ 2 / 8 := by rw [← add_mul, t3, one_mul]
  nlinarith

end FPL.Rows
