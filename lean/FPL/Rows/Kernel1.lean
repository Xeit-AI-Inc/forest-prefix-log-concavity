import FPL.Rows.Defs

/-!
# 7.2 (checker): the kernel `K`, its derivatives in `q`

Pascal's rule, derivatives in `q`, the Fourier integral and bounds.

S is claimed, not established.
-/

open Real
namespace FPL.Rows
open FPL

/-! ## Pascal's rule and derivatives -/

lemma bin_neg (q : ℝ) (m : ℕ) {j : ℤ} (h : j < 0) : bin q m j = 0 := by
  unfold bin; rw [ite_eq_right]; omega

lemma bin_gt (q : ℝ) (m : ℕ) {j : ℤ} (h : (m : ℤ) < j) : bin q m j = 0 := by
  unfold bin; rw [ite_eq_right]; omega

lemma bin_nat (q : ℝ) (m n : ℕ) : bin q m (n : ℤ) = (m.choose n : ℝ) * q ^ n * (1 - q) ^ (m - n) := by
  unfold bin
  by_cases h : n ≤ m
  · rw [ite_eq_left (by omega)]; simp
  · rw [ite_eq_right (by omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

lemma bin_zero (q : ℝ) (j : ℤ) : bin q 0 j = if j = 0 then 1 else 0 := by
  split_ifs with h
  · subst h; have := bin_nat q 0 0; simpa using this
  · rcases lt_or_gt_of_ne h with h | h
    · exact bin_neg q 0 h
    · exact bin_gt q 0 (by simpa using h)

lemma bin_succ (q : ℝ) (m : ℕ) (j : ℤ) : bin q (m + 1) j = (1 - q) * bin q m j + q * bin q m (j - 1) := by
  rcases lt_or_ge j 0 with h | h
  · rw [bin_neg _ _ h, bin_neg _ _ h, bin_neg _ _ (by omega)]; simp
  obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le h
  cases n with
  | zero =>
    rw [bin_neg q m (j := ((0 : ℕ) : ℤ) - 1) (by simp), bin_nat, bin_nat]; simp [pow_succ]; ring
  | succ n =>
    have e : ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) := by push_cast; ring
    rw [e, bin_nat, bin_nat, bin_nat, Nat.choose_succ_succ]
    rcases lt_trichotomy n m with h | h | h
    · have e1 : m + 1 - (n + 1) = (m - (n + 1)) + 1 := by omega
      have e2 : m - n = (m - (n + 1)) + 1 := by omega
      rw [e1, e2]; push_cast; ring
    · subst h; simp; ring
    · rw [Nat.choose_eq_zero_of_lt h, Nat.choose_eq_zero_of_lt (show m < n + 1 by omega)]; simp

lemma bin_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (j : ℤ) : 0 ≤ bin q m j := by
  have : 0 ≤ 1 - q := by linarith
  unfold bin; split_ifs <;> positivity

lemma hasDerivAt_bin (m : ℕ) : ∀ (j : ℤ) (q : ℝ),
    HasDerivAt (fun q => bin q (m + 1) j) ((m + 1 : ℝ) * (bin q m (j - 1) - bin q m j)) q := by
  have key : ∀ (n : ℕ) (j : ℤ) (q D1 D2 : ℝ), HasDerivAt (fun q => bin q n j) D1 q →
      HasDerivAt (fun q => bin q n (j - 1)) D2 q →
      HasDerivAt (fun q => bin q (n + 1) j) (-bin q n j + (1 - q) * D1 + (bin q n (j - 1) + q * D2)) q := by
    intro n j q D1 D2 h1 h2
    have h3 := (((hasDerivAt_id q).const_sub 1).mul h1).add ((hasDerivAt_id q).mul h2)
    have e : (fun q => bin q (n + 1) j) = (fun q => (1 - id q) * bin q n j + id q * bin q n (j - 1)) := by
      funext q; simp [bin_succ]
    rw [e]
    convert! h3 using 1
    simp
  induction m with
  | zero =>
    intro j q
    have c : ∀ j : ℤ, HasDerivAt (fun q => bin q 0 j) 0 q := by
      intro j; simp only [bin_zero]; exact hasDerivAt_const _ _
    have := key 0 j q 0 0 (c j) (c (j - 1))
    convert! this using 1; simp; ring
  | succ m ih =>
    intro j q
    have := key (m + 1) j q _ _ (ih j q) (ih (j - 1) q)
    convert! this using 1
    rw [bin_succ q m j, bin_succ q m (j - 1)]; push_cast; ring

/-- The second difference of `K_τ(m,·)`. -/
noncomputable def K2 (τ q : ℝ) (m : ℕ) (d : ℤ) : ℝ := Kt τ q m (d - 2) - 2 * Kt τ q m (d - 1) + Kt τ q m d

lemma hasDerivAt_Kt (τ : ℝ) (m : ℕ) (d : ℤ) (q : ℝ) :
    HasDerivAt (fun q => Kt τ q (m + 1) d) ((m + 1 : ℝ) * (Kt τ q m (d - 1) - Kt τ q m d)) q := by
  have h := (((hasDerivAt_bin m d q).const_mul 2).sub ((hasDerivAt_bin m (d - 1) q).const_mul τ)).sub
    ((hasDerivAt_bin m (d + 1) q).const_mul τ⁻¹)
  unfold Kt
  convert! h using 1
  rw [show d - 1 + 1 = d by ring, show d + 1 - 1 = d by ring]; ring

/-- First and second derivative of `K_τ(m,d)` in `q`; `m(m-1)` times the second difference at `m-2`. -/
lemma Kt_derivs (τ : ℝ) (m : ℕ) (d : ℤ) : ∃ K' : ℝ → ℝ,
    (∀ q, HasDerivAt (fun q => Kt τ q m d) (K' q) q) ∧
    ∀ q, HasDerivAt K' ((m : ℝ) * (m - 1) * K2 τ q (m - 2) d) q := by
  match m with
  | 0 =>
    refine ⟨fun _ => 0, fun q => ?_, fun q => ?_⟩
    · unfold Kt; simp only [bin_zero]; exact hasDerivAt_const _ _
    · simpa using hasDerivAt_const q (0 : ℝ)
  | 1 =>
    refine ⟨_, hasDerivAt_Kt τ 0 d, fun q => ?_⟩
    unfold Kt; simp only [bin_zero]; simpa using hasDerivAt_const q _
  | m + 2 =>
    refine ⟨_, hasDerivAt_Kt τ (m + 1) d, fun q => ?_⟩
    have h := ((hasDerivAt_Kt τ m (d - 1) q).sub (hasDerivAt_Kt τ m d q)).const_mul (((m + 1 : ℕ) : ℝ) + 1)
    convert! h using 1
    simp only [K2, Nat.add_sub_cancel, show d - 1 - 1 = d - 2 by ring]; push_cast; ring

/-! ## The Fourier integral -/

open Complex in
/-- `t + q e^{iy}`. -/
noncomputable def psi (q y : ℝ) : ℂ := (1 - q : ℝ) + (q : ℝ) * Complex.exp (I * y)

open Complex in
lemma psi_cont (q : ℝ) : Continuous (psi q) := by unfold psi; fun_prop

open Complex in
lemma fourier_bin (q : ℝ) (m : ℕ) : ∀ j : ℤ,
    ∫ y in (-π)..π, psi q y ^ m * Complex.exp (-(I * j * y)) = 2 * π * (bin q m j : ℂ) := by
  induction m with
  | zero =>
    intro j
    simp only [pow_zero, one_mul, bin_zero]
    by_cases h : j = 0
    · subst h; simp; ring
    · have hc : -(I * (j : ℂ)) ≠ 0 := by simp [h]
      have e : ∀ y : ℝ, Complex.exp (-(I * j * y)) = Complex.exp (-(I * (j : ℂ)) * y) := by intro y; ring_nf
      simp_rw [e]
      rw [integral_exp_mul_complex hc, ite_eq_right h]
      have : Complex.exp (-(I * (j : ℂ)) * (π : ℝ)) = Complex.exp (-(I * (j : ℂ)) * ((-π : ℝ) : ℂ)) := by
        rw [Complex.exp_eq_exp_iff_exists_int]
        exact ⟨-j, by push_cast; ring⟩
      rw [this]; simp
  | succ m ih =>
    intro j
    have e : ∀ y : ℝ, psi q y ^ (m + 1) * Complex.exp (-(I * j * y)) =
        ((1 - q : ℝ) : ℂ) * (psi q y ^ m * Complex.exp (-(I * j * y))) +
        ((q : ℝ) : ℂ) * (psi q y ^ m * Complex.exp (-(I * ((j - 1 : ℤ) : ℂ) * y))) := by
      intro y
      have : Complex.exp (-(I * ((j - 1 : ℤ) : ℂ) * y)) = Complex.exp (I * y) * Complex.exp (-(I * j * y)) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, pow_succ]; nth_rewrite 2 [psi]; ring
    simp_rw [e]
    have hcont : ∀ k : ℤ, Continuous fun y : ℝ => psi q y ^ m * Complex.exp (-(I * k * y)) := by
      intro k; have := psi_cont q; fun_prop
    rw [intervalIntegral.integral_add (((hcont j).intervalIntegrable _ _).const_mul _)
      (((hcont (j - 1)).intervalIntegrable _ _).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, ih, ih, bin_succ]
    push_cast; ring

/-! ## Size of the integrand -/

lemma norm_psi_sq (q y : ℝ) : ‖psi q y‖ ^ 2 = 1 - 2 * (q * (1 - q)) * (1 - Real.cos y) := by
  have : psi q y = ((1 - q + q * Real.cos y : ℝ) : ℂ) + ((q * Real.sin y : ℝ) : ℂ) * Complex.I := by
    unfold psi; rw [mul_comm Complex.I, Complex.exp_mul_I]; push_cast; ring
  rw [this, Complex.sq_norm, Complex.normSq_add_mul_I]
  rw [mul_pow, Real.sin_sq]; ring

lemma norm_psi_le {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (y : ℝ) : ‖psi q y‖ ≤ 1 := by
  have h := norm_psi_sq q y
  have : 0 ≤ q * (1 - q) := mul_nonneg h0 (by linarith)
  have h2 : 0 ≤ (q * (1 - q)) * (1 - Real.cos y) := mul_nonneg this (by linarith [Real.cos_le_one y])
  nlinarith [norm_nonneg (psi q y)]

/-- `2/π²` from below. -/
lemma two_div_pi_sq : (0.20264 : ℝ) ≤ 2 / π ^ 2 := by
  have h := Real.pi_lt_d6
  have h0 := Real.pi_pos
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma norm_psi_pow {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) {y : ℝ} (hy : |y| ≤ π) (m : ℕ) {x : ℝ} (hx : 0 < x)
    (h : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * m)) : ‖psi q y‖ ^ m ≤ Real.exp (-(x ^ 2)⁻¹ * y ^ 2) := by
  have hk : 0 ≤ q * (1 - q) := mul_nonneg h0 (by linarith)
  have hcos : Real.cos y ≤ 1 - 0.20264 * y ^ 2 := by
    have := Real.cos_le_one_sub_mul_cos_sq hy
    nlinarith [two_div_pi_sq, sq_nonneg y]
  have h2 : ‖psi q y‖ ^ 2 ≤ Real.exp (-(2 * (0.20264 * (q * (1 - q)))) * y ^ 2) := by
    rw [norm_psi_sq]
    refine le_trans ?_ (Real.add_one_le_exp _)
    nlinarith
  have h3 : ‖psi q y‖ ≤ Real.exp (-(0.20264 * (q * (1 - q))) * y ^ 2) := by
    refine le_of_sq_le_sq ?_ (Real.exp_pos _).le
    rw [← Real.exp_nat_mul]; convert! h2 using 2; push_cast; ring
  calc ‖psi q y‖ ^ m ≤ Real.exp (-(0.20264 * (q * (1 - q))) * y ^ 2) ^ m := by gcongr
    _ = Real.exp (-(0.20264 * (q * (1 - q)) * m) * y ^ 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
    _ ≤ _ := by
      apply Real.exp_le_exp.mpr
      have : (x ^ 2)⁻¹ ≤ 0.20264 * (q * (1 - q)) * m := by
        rw [inv_le_iff_one_le_mul₀ (by positivity)]; linarith
      nlinarith [sq_nonneg y]

end FPL.Rows
