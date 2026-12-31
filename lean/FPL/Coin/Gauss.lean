import Mathlib

/-!
# 6.2: Gaussian integrals on the half line

Moments of `exp(-aθ²/2)` and the two transforms `cos(uθ)`, `θ³ sin(uθ)` used in the local limit bound.

S is claimed, not established.
-/

namespace FPL.Coin

open Real MeasureTheory Set Filter Topology

noncomputable def g (a θ : ℝ) : ℝ := exp (-(a / 2) * θ ^ 2)

lemma g_pos (a θ : ℝ) : 0 < g a θ := exp_pos _

lemma integrable_pow_g {a : ℝ} (ha : 0 < a) (k : ℕ) : Integrable (fun θ => θ ^ k * g a θ) := by
  have h := integrable_rpow_mul_exp_neg_mul_sq (b := a / 2) (by linarith) (s := (k : ℝ))
    (by have : (0 : ℝ) ≤ k := k.cast_nonneg; linarith)
  simpa only [rpow_natCast, g] using h

lemma integrable_pow_g_bdd {a : ℝ} (ha : 0 < a) (k : ℕ) {f : ℝ → ℝ} (hf : Continuous f)
    (hb : ∀ x, |f x| ≤ 1) : Integrable (fun θ => θ ^ k * g a θ * f θ) :=
  (integrable_pow_g ha k).mul_bdd (c := 1) hf.aestronglyMeasurable
    (Eventually.of_forall fun x => by simpa [Real.norm_eq_abs] using hb x)

lemma tendsto_pow_g {a : ℝ} (ha : 0 < a) (k : ℕ) : Tendsto (fun θ => θ ^ k * g a θ) atTop (𝓝 0) := by
  have h := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (b := a / 2) (by linarith) (k : ℝ)
  have h2 : Tendsto (fun x : ℝ => exp (-(1 / 2) * x)) atTop (𝓝 0) := by
    refine tendsto_exp_atBot.comp ?_
    exact tendsto_id.const_mul_atTop_of_neg (by norm_num)
  have := h.trans_tendsto h2
  simpa only [rpow_natCast, g] using this

lemma tendsto_pow_g_bdd {a : ℝ} (ha : 0 < a) (k : ℕ) {f : ℝ → ℝ} (hb : ∀ x, |f x| ≤ 1) :
    Tendsto (fun θ => θ ^ k * g a θ * f θ) atTop (𝓝 0) := by
  have h0 : Tendsto (fun θ => ‖θ ^ k * g a θ‖) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.1 (tendsto_pow_g ha k)
  refine squeeze_zero_norm' ?_ h0
  refine Eventually.of_forall fun x => ?_
  rw [norm_mul]
  exact mul_le_of_le_one_right (norm_nonneg _) (by simpa [Real.norm_eq_abs] using hb x)

lemma hasDerivAt_g (a θ : ℝ) : HasDerivAt (g a) (-(a * θ) * g a θ) θ := by
  have h : HasDerivAt (fun x : ℝ => -(a / 2) * x ^ 2) (-(a * θ)) θ := by
    have := (hasDerivAt_pow 2 θ).const_mul (-(a / 2))
    refine this.congr_deriv ?_
    push_cast; ring
  exact h.exp.congr_deriv (by rw [g]; ring)

/-- `∫₀^∞ e^{-aθ²/2} = √(π/2)/√a`. -/
lemma M0 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), g a θ = √(π / 2) / √a := by
  unfold g
  rw [integral_gaussian_Ioi, ← sqrt_div' _ ha.le]
  have : π / (a / 2) = 4 * (π / 2 / a) := by field_simp; ring
  rw [this, sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  ring

lemma M1 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), θ * g a θ = 1 / a := by
  have i : IntegrableOn (fun θ => θ * g a θ) (Ioi 0) := by
    simpa using (integrable_pow_g ha 1).integrableOn
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun θ => -(1 / a) * g a θ) (f' := fun θ => θ * g a θ) (m := 0)
    (fun x _ => ((hasDerivAt_g a x).const_mul (-(1 / a))).congr_deriv (by field_simp))
    i (by simpa using (tendsto_pow_g ha 0).const_mul (-(1 / a)))
  rw [h]
  simp [g]

/-- `a M_{k+2} = (k+1) M_k`. -/
lemma Mrec {a : ℝ} (ha : 0 < a) (k : ℕ) :
    a * ∫ θ in Ioi (0 : ℝ), θ ^ (k + 2) * g a θ = (k + 1) * ∫ θ in Ioi (0 : ℝ), θ ^ k * g a θ := by
  have i1 := (integrable_pow_g ha (k + 2)).integrableOn (s := Ioi 0)
  have i0 := (integrable_pow_g ha k).integrableOn (s := Ioi 0)
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun θ => θ ^ (k + 1) * g a θ)
    (f' := fun θ => (k + 1) * (θ ^ k * g a θ) - a * (θ ^ (k + 2) * g a θ)) (m := 0)
    (fun x _ => ((hasDerivAt_pow (k + 1) x).mul (hasDerivAt_g a x)).congr_deriv (by
      push_cast; ring))
    ((i0.const_mul _).sub (i1.const_mul _)) (tendsto_pow_g ha (k + 1))
  rw [integral_sub (i0.const_mul _) (i1.const_mul _), integral_const_mul, integral_const_mul] at h
  simp only [ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow,
    zero_mul, sub_zero] at h
  linarith

lemma M2 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), θ ^ 2 * g a θ = √(π / 2) / √a / a := by
  have h := Mrec ha 0
  simp only [zero_add, pow_zero, one_mul, Nat.cast_zero, M0 ha] at h
  rw [eq_div_iff ha.ne', mul_comm, h]

lemma M4 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), θ ^ 4 * g a θ = 3 * (√(π / 2) / √a) / a ^ 2 := by
  have h := Mrec ha 2
  rw [M2 ha, show (((2 : ℕ) : ℝ) + 1) = 3 by norm_num, show (2 : ℕ) + 2 = 4 by norm_num] at h
  rw [eq_div_iff (pow_ne_zero 2 ha.ne')]
  calc (∫ θ in Ioi (0 : ℝ), θ ^ 4 * g a θ) * a ^ 2
      = a * (a * ∫ θ in Ioi (0 : ℝ), θ ^ 4 * g a θ) := by ring
    _ = 3 * (√(π / 2) / √a) := by rw [h]; field_simp

lemma M6 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), θ ^ 6 * g a θ = 15 * (√(π / 2) / √a) / a ^ 3 := by
  have h := Mrec ha 4
  rw [M4 ha, show (((4 : ℕ) : ℝ) + 1) = 5 by norm_num, show (4 : ℕ) + 2 = 6 by norm_num] at h
  rw [eq_div_iff (pow_ne_zero 3 ha.ne')]
  calc (∫ θ in Ioi (0 : ℝ), θ ^ 6 * g a θ) * a ^ 3
      = a ^ 2 * (a * ∫ θ in Ioi (0 : ℝ), θ ^ 6 * g a θ) := by ring
    _ = 15 * (√(π / 2) / √a) := by rw [h]; field_simp; ring

lemma M5 {a : ℝ} (ha : 0 < a) : ∫ θ in Ioi (0 : ℝ), θ ^ 5 * g a θ = 8 / a ^ 3 := by
  have h1 := Mrec ha 1
  have h3 := Mrec ha 3
  simp only [pow_one, M1 ha, show (1 : ℕ) + 2 = 3 by norm_num] at h1
  rw [show (((1 : ℕ) : ℝ) + 1) = 2 by norm_num] at h1
  rw [show (((3 : ℕ) : ℝ) + 1) = 4 by norm_num, show (3 : ℕ) + 2 = 5 by norm_num] at h3
  rw [eq_div_iff (pow_ne_zero 3 ha.ne')]
  calc (∫ θ in Ioi (0 : ℝ), θ ^ 5 * g a θ) * a ^ 3
      = a ^ 2 * (a * ∫ θ in Ioi (0 : ℝ), θ ^ 5 * g a θ) := by ring
    _ = 4 * a * (a * ∫ θ in Ioi (0 : ℝ), θ ^ 3 * g a θ) := by rw [h3]; ring
    _ = 8 := by rw [h1]; field_simp; ring

/-- `∫₀^∞ e^{-aθ²/2} cos(uθ) = √(π/2)/√a · e^{-u²/(2a)}`. -/
lemma C0 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ θ in Ioi (0 : ℝ), g a θ * cos (u * θ) = √(π / 2) / √a * exp (-(u ^ 2) / (2 * a)) := by
  -- the integral over the whole line, from the Fourier transform of the Gaussian
  have hb : 0 < (((a / 2 : ℝ)) : ℂ).re := by simpa using half_pos ha
  have F := fourierIntegral_gaussian hb (u : ℂ)
  have e : ∀ x : ℝ, Complex.exp (Complex.I * u * x) * Complex.exp (-((a / 2 : ℝ) : ℂ) * (x : ℂ) ^ 2)
      = ((g a x : ℝ) : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I) := by
    intro x
    rw [g, Complex.ofReal_exp, mul_comm]; congr 1
    · push_cast; ring_nf
    · congr 1; push_cast; ring
  simp only [e] at F
  have ig : Integrable (fun x => ((g a x : ℝ) : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)) := by
    have := (integrable_pow_g ha 0)
    simp only [pow_zero, one_mul] at this
    refine this.ofReal.mul_bdd (c := 1) (by fun_prop) (Eventually.of_forall fun x => ?_)
    rw [Complex.norm_exp_ofReal_mul_I]
  have re := integral_re ig
  have re' : ∫ x : ℝ, g a x * cos (u * x)
      = (((π : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)))).re := by
    rw [← F]
    refine Eq.trans ?_ re
    congr 1; funext x
    change _ = (((g a x : ℝ) : ℂ) * Complex.exp (((u * x : ℝ) : ℂ) * Complex.I)).re
    rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
  have rhs : (((π : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) * Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ)))).re
      = √(π / (a / 2)) * exp (-(u ^ 2) / (2 * a)) := by
    have h1 : ((π : ℂ) / ((a / 2 : ℝ) : ℂ)) ^ (1 / 2 : ℂ) = ((√(π / (a / 2)) : ℝ) : ℂ) := by
      have h0 : (0 : ℝ) ≤ π / (a / 2) := by positivity
      rw [sqrt_eq_rpow, Complex.ofReal_cpow h0]
      push_cast; rfl
    have h2 : Complex.exp (-(u : ℂ) ^ 2 / (4 * ((a / 2 : ℝ) : ℂ))) = ((exp (-(u ^ 2) / (2 * a)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [h1, h2, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [rhs] at re'
  -- even integrand
  have even : ∫ x : ℝ, g a x * cos (u * x) = 2 * ∫ x in Ioi (0 : ℝ), g a x * cos (u * x) := by
    have := integral_comp_abs (f := fun x => g a x * cos (u * x))
    rw [← this]
    congr 1; funext x
    rcases abs_cases x with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
    · rw [h]; simp [g, mul_neg, cos_neg]
  rw [even] at re'
  have s : √(π / (a / 2)) = 2 * (√(π / 2) / √a) := by
    rw [← sqrt_div' _ ha.le]
    have : π / (a / 2) = 4 * (π / 2 / a) := by field_simp; ring
    rw [this, sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  rw [s] at re'
  linarith

lemma int_cos {a : ℝ} (ha : 0 < a) (k : ℕ) (u : ℝ) :
    IntegrableOn (fun θ => θ ^ k * g a θ * cos (u * θ)) (Ioi 0) :=
  (integrable_pow_g_bdd ha k (by fun_prop) (fun x => abs_cos_le_one _)).integrableOn

lemma int_sin {a : ℝ} (ha : 0 < a) (k : ℕ) (u : ℝ) :
    IntegrableOn (fun θ => θ ^ k * g a θ * sin (u * θ)) (Ioi 0) :=
  (integrable_pow_g_bdd ha k (by fun_prop) (fun x => abs_sin_le_one _)).integrableOn

lemma hasDerivAt_sin_u (u x : ℝ) : HasDerivAt (fun x => sin (u * x)) (cos (u * x) * u) x := by
  simpa using ((hasDerivAt_id x).const_mul u).sin

lemma hasDerivAt_cos_u (u x : ℝ) : HasDerivAt (fun x => cos (u * x)) (-sin (u * x) * u) x := by
  simpa using ((hasDerivAt_id x).const_mul u).cos

/-- Integration by parts for the sine transforms: `a S_{k+1} = k S_{k-1} + u C_k`. -/
lemma Srec {a : ℝ} (ha : 0 < a) (k : ℕ) (u : ℝ) :
    a * ∫ θ in Ioi (0 : ℝ), θ ^ (k + 1) * g a θ * sin (u * θ)
      = k * (∫ θ in Ioi (0 : ℝ), θ ^ (k - 1) * g a θ * sin (u * θ))
        + u * ∫ θ in Ioi (0 : ℝ), θ ^ k * g a θ * cos (u * θ) := by
  have i1 := int_sin ha (k + 1) u
  have i2 := int_sin ha (k - 1) u
  have i3 := int_cos ha k u
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun θ => θ ^ k * g a θ * sin (u * θ))
    (f' := fun θ => (k : ℝ) * (θ ^ (k - 1) * g a θ * sin (u * θ))
      + u * (θ ^ k * g a θ * cos (u * θ)) - a * (θ ^ (k + 1) * g a θ * sin (u * θ))) (m := 0)
    (fun x _ => (((hasDerivAt_pow k x).mul (hasDerivAt_g a x)).mul (hasDerivAt_sin_u u x)).congr_deriv (by
      simp only [Pi.mul_apply]; ring))
    (((i2.const_mul _).add (i3.const_mul _)).sub (i1.const_mul _))
    (tendsto_pow_g_bdd ha k (fun x => abs_sin_le_one _))
  have j1 : IntegrableOn (fun θ => (k : ℝ) * (θ ^ (k - 1) * g a θ * sin (u * θ))
      + u * (θ ^ k * g a θ * cos (u * θ))) (Ioi 0) := (i2.const_mul _).add (i3.const_mul _)
  rw [integral_sub j1 (i1.const_mul _), integral_add (i2.const_mul _) (i3.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul] at h
  simp only [mul_zero, sin_zero, sub_self] at h
  linarith

/-- Integration by parts for the cosine transforms: `a C_2 = C_0 - u S_1`. -/
lemma Crec1 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    a * ∫ θ in Ioi (0 : ℝ), θ ^ 2 * g a θ * cos (u * θ)
      = (∫ θ in Ioi (0 : ℝ), θ ^ 0 * g a θ * cos (u * θ))
        - u * ∫ θ in Ioi (0 : ℝ), θ ^ 1 * g a θ * sin (u * θ) := by
  have i1 := int_cos ha 2 u
  have i2 := int_cos ha 0 u
  have i3 := int_sin ha 1 u
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (0 : ℝ))
    (f := fun θ => θ ^ 1 * g a θ * cos (u * θ))
    (f' := fun θ => (θ ^ 0 * g a θ * cos (u * θ))
      - u * (θ ^ 1 * g a θ * sin (u * θ)) - a * (θ ^ 2 * g a θ * cos (u * θ))) (m := 0)
    (fun x _ => (((hasDerivAt_pow 1 x).mul (hasDerivAt_g a x)).mul (hasDerivAt_cos_u u x)).congr_deriv (by
      simp only [Pi.mul_apply, Nat.cast_one, Nat.sub_self]; ring))
    ((i2.sub (i3.const_mul _)).sub (i1.const_mul _))
    (tendsto_pow_g_bdd ha 1 (fun x => abs_cos_le_one _))
  have j1 : IntegrableOn (fun θ => (θ ^ 0 * g a θ * cos (u * θ))
      - u * (θ ^ 1 * g a θ * sin (u * θ))) (Ioi 0) := i2.sub (i3.const_mul _)
  rw [integral_sub j1 (i1.const_mul _), integral_sub i2 (i3.const_mul _),
    integral_const_mul, integral_const_mul] at h
  simp only [pow_one, zero_mul, sub_zero] at h ⊢
  linarith

/-- `∫₀^∞ e^{-aθ²/2} θ³ sin(uθ) = C₀ · u (3 - u²/a)/a²`. -/
lemma S3 {a : ℝ} (ha : 0 < a) (u : ℝ) :
    ∫ θ in Ioi (0 : ℝ), θ ^ 3 * g a θ * sin (u * θ)
      = √(π / 2) / √a * exp (-(u ^ 2) / (2 * a)) * (u * (3 - u ^ 2 / a) / a ^ 2) := by
  have h0 := Srec ha 0 u
  have h2 := Srec ha 2 u
  have hc := Crec1 ha u
  have c0 : ∫ θ in Ioi (0 : ℝ), θ ^ 0 * g a θ * cos (u * θ)
      = √(π / 2) / √a * exp (-(u ^ 2) / (2 * a)) := by
    simp only [pow_zero, one_mul]; exact C0 ha u
  simp only [Nat.cast_zero, zero_mul, zero_add, c0] at h0
  rw [c0] at hc
  norm_num only [Nat.cast_ofNat] at h2
  simp only [pow_one] at h2 hc h0
  set I := √(π / 2) / √a * exp (-(u ^ 2) / (2 * a))
  set S1 := ∫ θ in Ioi (0 : ℝ), θ * g a θ * sin (u * θ)
  set C2 := ∫ θ in Ioi (0 : ℝ), θ ^ 2 * g a θ * cos (u * θ)
  set S := ∫ θ in Ioi (0 : ℝ), θ ^ 3 * g a θ * sin (u * θ)
  have e1 : S1 = u * I / a := by rw [eq_div_iff ha.ne', mul_comm, h0]
  have e2 : C2 = (I - u * S1) / a := by rw [eq_div_iff ha.ne', mul_comm, hc]
  have e3 : S = (2 * S1 + u * C2) / a := by rw [eq_div_iff ha.ne', mul_comm, h2]
  rw [e3, e2, e1]
  field_simp
  ring

end FPL.Coin

#print axioms FPL.Coin.S3
#print axioms FPL.Coin.M6
