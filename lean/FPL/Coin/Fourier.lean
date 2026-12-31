import FPL.Coin.Kernel

/-!
# 6.2: Fourier inversion for the binomial weights

`F q n j θ` is the integrand of the inversion formula: `π · b_n(j) = ∫₀^π F q n j θ dθ`.  It is bounded by
`exp(-nκ(1 - cos θ))` and on `[0,1]` it has the polar form `exp(-n A(θ)) cos(n B(θ) - u θ)` with `u = j - nq`.

S is claimed, not established.
-/

namespace FPL.Coin

open Real MeasureTheory
open FPL.Coin (bin K)

noncomputable def F (q : ℝ) (n : ℕ) (j : ℤ) (θ : ℝ) : ℝ :=
  ∑ k ∈ Finset.range (n + 1),
    (n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) * cos ((((k : ℤ) - j : ℤ) : ℝ) * θ)

/-- `|t + q e^{iθ}|²`. -/
noncomputable def Dn (q θ : ℝ) : ℝ := 1 - 2 * (q * (1 - q)) * (1 - cos θ)

noncomputable def z (q θ : ℝ) : ℂ := ((1 - q : ℝ) : ℂ) + (q : ℂ) * Complex.exp (θ * Complex.I)

lemma continuous_F (q : ℝ) (n : ℕ) (j : ℤ) : Continuous (F q n j) := by
  unfold F
  fun_prop

lemma integral_cos_int (m : ℤ) : ∫ θ in (0 : ℝ)..π, cos ((m : ℝ) * θ) = if m = 0 then π else 0 := by
  split_ifs with h
  · subst h; simp
  · have hm : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 h
    rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) hm]
    simp [integral_cos, sin_int_mul_pi]

/-- **Inversion.** `π b_n(j) = ∫₀^π F`. -/
theorem integral_F (q : ℝ) (n : ℕ) (j : ℤ) : ∫ θ in (0 : ℝ)..π, F q n j θ = π * bin q n j := by
  unfold F
  rw [intervalIntegral.integral_finsetSum]
  swap
  · intro k _; exact (Continuous.intervalIntegrable (by fun_prop) _ _)
  simp only [intervalIntegral.integral_const_mul, integral_cos_int, sub_eq_zero]
  unfold FPL.Coin.bin
  split_ifs with h
  · obtain ⟨i, rfl⟩ : ∃ i : ℕ, j = i := ⟨j.toNat, by omega⟩
    have hi : i ∈ Finset.range (n + 1) := Finset.mem_range.2 (by omega)
    rw [Finset.sum_eq_single_of_mem i hi]
    · simp only [if_true, Int.toNat_natCast]; ring
    · intro b _ hb
      rw [if_neg (by exact_mod_cast hb), mul_zero]
  · rw [mul_zero]
    refine Finset.sum_eq_zero fun k hk => ?_
    have := Finset.mem_range.1 hk
    rw [if_neg (by omega), mul_zero]

lemma F_eq_re (q : ℝ) (n : ℕ) (j : ℤ) (θ : ℝ) :
    F q n j θ = (z q θ ^ n * Complex.exp (((-(j * θ) : ℝ) : ℂ) * Complex.I)).re := by
  unfold F z
  rw [add_comm (((1 - q : ℝ) : ℂ)), add_pow, Finset.sum_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h : ((q : ℂ) * Complex.exp (θ * Complex.I)) ^ k * (((1 - q : ℝ)) : ℂ) ^ (n - k) * (n.choose k : ℂ)
        * Complex.exp (((-(j * θ) : ℝ) : ℂ) * Complex.I)
      = (((n.choose k : ℝ) * q ^ k * (1 - q) ^ (n - k) : ℝ) : ℂ)
        * Complex.exp ((((((k : ℤ) - j : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
    have e : Complex.exp (θ * Complex.I) ^ k * Complex.exp (((-(j * θ) : ℝ) : ℂ) * Complex.I)
        = Complex.exp ((((((k : ℤ) - j : ℤ) : ℝ) * θ : ℝ) : ℂ) * Complex.I) := by
      rw [← Complex.exp_nat_mul, ← Complex.exp_add]
      congr 1; push_cast; ring
    rw [← e, mul_pow]; push_cast; ring
  rw [h, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]

lemma z_re (q θ : ℝ) : (z q θ).re = 1 - q + q * cos θ := by
  simp [z, Complex.exp_ofReal_mul_I_re]

lemma z_im (q θ : ℝ) : (z q θ).im = q * sin θ := by
  simp [z, Complex.exp_ofReal_mul_I_im]

lemma normSq_z (q θ : ℝ) : Complex.normSq (z q θ) = Dn q θ := by
  rw [Complex.normSq_apply, z_re, z_im]
  unfold Dn
  have := sin_sq_add_cos_sq θ
  linear_combination (q ^ 2) * this

lemma norm_z (q θ : ℝ) : ‖z q θ‖ = √(Dn q θ) := by
  rw [Complex.norm_def, normSq_z]

lemma norm_z_le (q θ : ℝ) : ‖z q θ‖ ≤ exp (-(q * (1 - q) * (1 - cos θ))) := by
  rw [norm_z, sqrt_le_left (exp_pos _).le, ← exp_nat_mul]
  have := add_one_le_exp (((2 : ℕ) : ℝ) * -(q * (1 - q) * (1 - cos θ)))
  unfold Dn
  push_cast at this ⊢
  linarith

/-- **Decay.** `|F| ≤ exp(-nκ(1 - cos θ))`. -/
theorem abs_F_le (q : ℝ) (n : ℕ) (j : ℤ) (θ : ℝ) :
    |F q n j θ| ≤ exp (-(n * (q * (1 - q)) * (1 - cos θ))) := by
  rw [F_eq_re]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul, norm_pow, Complex.norm_exp_ofReal_mul_I, mul_one]
  refine (pow_le_pow_left₀ (norm_nonneg _) (norm_z_le q θ) n).trans (le_of_eq ?_)
  rw [← exp_nat_mul]; congr 1; ring

/-- The second difference under the integral sign. -/
lemma F_second (q : ℝ) (m : ℕ) (d : ℤ) (θ : ℝ) :
    2 * F q m d θ - F q m (d - 1) θ - F q m (d + 1) θ = 2 * (1 - cos θ) * F q m d θ := by
  have h : F q m (d - 1) θ + F q m (d + 1) θ = 2 * cos θ * F q m d θ := by
    unfold F
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : ((((k : ℤ) - (d - 1) : ℤ)) : ℝ) * θ = (((k : ℤ) - d : ℤ) : ℝ) * θ + θ := by
      push_cast; ring
    have e2 : ((((k : ℤ) - (d + 1) : ℤ)) : ℝ) * θ = (((k : ℤ) - d : ℤ) : ℝ) * θ - θ := by
      push_cast; ring
    rw [e1, e2, cos_add, cos_sub]; ring
  linear_combination -h

/-- **Inversion for `K`.** `π K(m,d) = ∫₀^π 2(1 - cos θ) F`. -/
theorem integral_K (q : ℝ) (m : ℕ) (d : ℤ) :
    ∫ θ in (0 : ℝ)..π, 2 * (1 - cos θ) * F q m d θ = π * K q m d := by
  have i : ∀ j : ℤ, IntervalIntegrable (F q m j) volume 0 π :=
    fun j => (continuous_F q m j).intervalIntegrable _ _
  simp only [← F_second]
  rw [intervalIntegral.integral_sub (((i d).const_mul 2).sub (i (d - 1))) (i (d + 1)),
    intervalIntegral.integral_sub ((i d).const_mul 2) (i (d - 1)),
    intervalIntegral.integral_const_mul, integral_F, integral_F, integral_F]
  unfold FPL.Coin.K; ring

end FPL.Coin

#print axioms FPL.Coin.integral_F
#print axioms FPL.Coin.integral_K
#print axioms FPL.Coin.abs_F_le
