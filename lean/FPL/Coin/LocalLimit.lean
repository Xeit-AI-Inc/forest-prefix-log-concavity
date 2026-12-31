import FPL.Coin.Fourier
import FPL.Coin.Gauss

/-!
# 6.2: a local limit bound with an explicit error

Uniform in `q` and `j`: for `σ² = nκ ≥ 24`, `z = (j - nq)/σ`:
`|√(2π) σ b_n(j) - e^{-z²/2} (1 + (1-2q)(z³-3z)/(6σ))| ≤ (51/100)/σ²`.

S is claimed, not established.
-/

namespace FPL.Coin

open Real MeasureTheory Set
open FPL.Coin (bin)

/-! ## Elementary inequalities on `[0,1]` -/

/-- A function that vanishes at `0` and has a non-negative derivative on `[0,T]` is non-negative there. -/
lemma nonneg_of_deriv {f f' : ℝ → ℝ} {T : ℝ} (hf : ∀ x ∈ Icc 0 T, HasDerivAt f (f' x) x)
    (h0 : f 0 = 0) (h' : ∀ x ∈ Icc 0 T, 0 ≤ f' x) : ∀ x ∈ Icc 0 T, 0 ≤ f x := by
  intro x hx
  have mono : MonotoneOn f (Icc 0 T) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := f') (convex_Icc 0 T)
      (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hf y (interior_subset hy)).hasDerivWithinAt)
      (fun y hy => h' y (interior_subset hy))
  have := mono (left_mem_Icc.2 (hx.1.trans hx.2)) hx hx.1
  rwa [h0] at this

lemma cos_le_four (x : ℝ) (hx : 0 ≤ x) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have s3 : ∀ y ∈ Icc (0 : ℝ) x, 0 ≤ sin y - (y - y ^ 3 / 6) := by
    refine nonneg_of_deriv (f' := fun y => cos y - (1 - y ^ 2 / 2)) (fun y _ => ?_) (by simp) (fun y _ => ?_)
    · exact ((hasDerivAt_sin y).sub ((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6))).congr_deriv
        (by push_cast; ring)
    · have := one_sub_sq_div_two_le_cos (x := y); linarith
  have c4 : ∀ y ∈ Icc (0 : ℝ) x, 0 ≤ 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y := by
    refine nonneg_of_deriv (f' := fun y => sin y - (y - y ^ 3 / 6)) (fun y _ => ?_) (by simp) s3
    exact (((((hasDerivAt_pow 2 y).div_const 2).const_sub 1).add ((hasDerivAt_pow 4 y).div_const 24)).sub
      (hasDerivAt_cos y)).congr_deriv (by push_cast; ring)
  have := c4 x ⟨hx, le_rfl⟩
  linarith

lemma sin_le_five (x : ℝ) (hx : 0 ≤ x) : sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have s5 : ∀ y ∈ Icc (0 : ℝ) x, 0 ≤ y - y ^ 3 / 6 + y ^ 5 / 120 - sin y := by
    refine nonneg_of_deriv (f' := fun y => 1 - y ^ 2 / 2 + y ^ 4 / 24 - cos y) (fun y _ => ?_) (by simp)
      (fun y hy => ?_)
    · exact ((((hasDerivAt_id y).sub ((hasDerivAt_pow 3 y).div_const 6)).add
        ((hasDerivAt_pow 5 y).div_const 120)).sub (hasDerivAt_sin y)).congr_deriv (by push_cast; ring)
    · have := cos_le_four y hy.1; linarith
  have := s5 x ⟨hx, le_rfl⟩
  linarith

/-- `|e^{ix} - 1 - ix| ≤ x²/2`, squared. -/
lemma sq_remainder (x : ℝ) : (cos x - 1) ^ 2 + (sin x - x) ^ 2 ≤ (x ^ 2 / 2) ^ 2 := by
  have key : ∀ y : ℝ, 0 ≤ y → 0 ≤ (y ^ 2 / 2) ^ 2 - ((cos y - 1) ^ 2 + (sin y - y) ^ 2) := by
    intro y hy
    refine nonneg_of_deriv (T := y) (f := fun y => (y ^ 2 / 2) ^ 2 - ((cos y - 1) ^ 2 + (sin y - y) ^ 2))
      (f' := fun y => y * (y ^ 2 - 2 * (1 - cos y))) (fun w _ => ?_) (by simp) (fun w hw => ?_) y ⟨hy, le_rfl⟩
    · exact (((((hasDerivAt_pow 2 w).div_const 2).pow 2).sub ((((hasDerivAt_cos w).sub_const 1).pow 2).add
        (((hasDerivAt_sin w).sub (hasDerivAt_id w)).pow 2)))).congr_deriv (by
          simp only [id_eq, Pi.sub_apply]; push_cast; ring)
    · have := one_sub_sq_div_two_le_cos (x := w)
      exact mul_nonneg hw.1 (by linarith)
  rcases le_total 0 x with h | h
  · have := key x h; linarith
  · have := key (-x) (by linarith)
    rw [cos_neg, sin_neg] at this
    nlinarith

lemma abs_sub_exp_le {x y m : ℝ} (hx : m ≤ x) (hy : m ≤ y) :
    |exp (-x) - exp (-y)| ≤ |x - y| * exp (-m) := by
  have main : ∀ x y : ℝ, m ≤ x → x ≤ y → |exp (-x) - exp (-y)| ≤ |x - y| * exp (-m) := by
    intro x y hm hxy
    have e : exp (-y) = exp (-x) * exp (-(y - x)) := by rw [← exp_add]; ring_nf
    have h1 : exp (-(y - x)) ≤ 1 := exp_le_one_iff.2 (by linarith)
    have h2 := add_one_le_exp (-(y - x))
    have h3 : exp (-x) ≤ exp (-m) := exp_le_exp.2 (by linarith)
    have h4 := (exp_pos (-x)).le
    rw [abs_of_nonneg (by rw [e]; nlinarith), abs_sub_comm, abs_of_nonneg (by linarith : 0 ≤ y - x), e]
    calc exp (-x) - exp (-x) * exp (-(y - x)) = exp (-x) * (1 - exp (-(y - x))) := by ring
      _ ≤ exp (-m) * (y - x) := mul_le_mul h3 (by linarith) (by linarith) (exp_pos _).le
      _ = (y - x) * exp (-m) := by ring
  rcases le_total x y with h | h
  · exact main x y hx h
  · rw [abs_sub_comm, abs_sub_comm x]; exact main y x hy h

/-! ## The polar form of the integrand on `[0,1]` -/

variable {q θ : ℝ}

lemma kappa_le (q : ℝ) : q * (1 - q) ≤ 1 / 4 := by nlinarith [sq_nonneg (q - 1 / 2)]

lemma c_le (θ : ℝ) : 1 - cos θ ≤ θ ^ 2 / 2 := by
  have := one_sub_sq_div_two_le_cos (x := θ); linarith

lemma c_ge (hθ : θ ∈ Icc (0 : ℝ) 1) : θ ^ 2 / 2 - θ ^ 4 / 24 ≤ 1 - cos θ := by
  have := cos_le_four θ hθ.1; linarith

lemma sq_le_one' (hθ : θ ∈ Icc (0 : ℝ) 1) : θ ^ 2 ≤ 1 := by nlinarith [hθ.1, hθ.2]

lemma Dn_ge (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) : 1 - (1 - cos θ) / 2 ≤ Dn q θ := by
  unfold Dn
  have h1 := kappa_le q
  have h2 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  nlinarith

lemma Dn_le_one (hq0 : 0 < q) (hq1 : q < 1) (θ : ℝ) : Dn q θ ≤ 1 := by
  unfold Dn
  have h1 : 0 < q * (1 - q) := mul_pos hq0 (by linarith)
  have h2 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  nlinarith

lemma Dn_pos (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < Dn q θ := by
  have := Dn_ge hq0 hq1 θ
  have := c_le θ
  have := sq_le_one' hθ
  linarith

lemma re_pos (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) : 0 < 1 - q + q * cos θ := by
  have := c_le θ
  have := sq_le_one' hθ
  nlinarith

noncomputable def A (q θ : ℝ) : ℝ := -log (Dn q θ) / 2

noncomputable def B (q θ : ℝ) : ℝ := arctan (q * sin θ / (1 - q + q * cos θ)) - q * θ

lemma F_polar (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (j : ℤ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    F q n j θ = exp (-(n * A q θ)) * cos ((j - n * q) * θ - n * B q θ) := by
  have hre := re_pos hq0 hq1 hθ
  have D0 := Dn_pos hq0 hq1 hθ
  have zre : 0 < (z q θ).re := by rw [z_re]; exact hre
  have harg : (z q θ).arg = B q θ + q * θ := by
    have h : |(z q θ).arg| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (Or.inl zre)
    rw [abs_lt] at h
    unfold B
    rw [← z_re, ← z_im, ← Complex.tan_arg, arctan_tan h.1 h.2]; ring
  have hnorm : ‖z q θ‖ = exp (-(A q θ)) := by
    rw [norm_z, A, sqrt_eq_rpow, rpow_def_of_pos D0]; congr 1; ring
  have hz : z q θ = (exp (-(A q θ)) : ℂ) * Complex.exp (((B q θ + q * θ : ℝ) : ℂ) * Complex.I) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I (z q θ)]
    rw [hnorm, harg]
  rw [F_eq_re, hz, mul_pow, ← Complex.exp_nat_mul, mul_assoc, ← Complex.exp_add,
    ← Complex.ofReal_pow]
  have : (n : ℂ) * (((B q θ + q * θ : ℝ) : ℂ) * Complex.I) + ((-(j * θ) : ℝ) : ℂ) * Complex.I
      = ((n * (B q θ + q * θ) - j * θ : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [this, Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re, ← exp_nat_mul,
    ← cos_neg (_ - n * B q θ)]
  congr 1
  · congr 1; ring
  · congr 1; ring

lemma hasDerivAt_Dn (q x : ℝ) : HasDerivAt (Dn q) (-(2 * (q * (1 - q)) * sin x)) x := by
  have h := (((hasDerivAt_cos x).const_sub 1).const_mul (2 * (q * (1 - q)))).const_sub 1
  exact h.congr_deriv (by ring)

lemma hasDerivAt_A (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (A q) (q * (1 - q) * sin θ / Dn q θ) θ := by
  have D0 := Dn_pos hq0 hq1 hθ
  have h := (((hasDerivAt_Dn q θ).log D0.ne').neg).div_const 2
  exact h.congr_deriv (by field_simp)

lemma hasDerivAt_B (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (B q) (-(q * (1 - q) * (1 - 2 * q) * ((1 - cos θ) / Dn q θ))) θ := by
  have D0 := Dn_pos hq0 hq1 hθ
  have hre := re_pos hq0 hq1 hθ
  have hN : HasDerivAt (fun x => q * sin x) (q * cos θ) θ := (hasDerivAt_sin θ).const_mul q
  have hM : HasDerivAt (fun x => 1 - q + q * cos x) (q * -sin θ) θ :=
    ((hasDerivAt_cos θ).const_mul q).const_add (1 - q)
  have h := ((hN.div hM hre.ne').arctan).sub ((hasDerivAt_id θ).const_mul q)
  have pyth := sin_sq_add_cos_sq θ
  have eD : (1 - q + q * cos θ) ^ 2 + (q * sin θ) ^ 2 = Dn q θ := by
    unfold Dn; linear_combination q ^ 2 * pyth
  refine h.congr_deriv ?_
  have e1 : 1 + (q * sin θ / (1 - q + q * cos θ)) ^ 2 = Dn q θ / (1 - q + q * cos θ) ^ 2 := by
    rw [← eD]; field_simp
  have e2 : q * cos θ * (1 - q + q * cos θ) - q * sin θ * (q * -sin θ)
      = q * ((1 - q) * cos θ + q) := by linear_combination q ^ 2 * pyth
  rw [Pi.div_apply, e1, e2]
  field_simp
  unfold Dn
  ring

lemma A_bounds (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    q * (1 - q) * (1 - cos θ) ≤ A q θ ∧
      |A q θ - q * (1 - q) * θ ^ 2 / 2| ≤ q * (1 - q) * θ ^ 4 / 24 := by
  set κ := q * (1 - q) with hκ
  have κ0 : 0 < κ := mul_pos hq0 (by linarith)
  have D0 := Dn_pos hq0 hq1 hθ
  have low : κ * (1 - cos θ) ≤ A q θ := by
    have h := log_le_sub_one_of_pos D0
    have e : Dn q θ = 1 - 2 * κ * (1 - cos θ) := rfl
    unfold A; linarith
  have up : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ κ * x ^ 2 / 2 + κ * x ^ 4 / 24 - A q x := by
    refine nonneg_of_deriv (f' := fun x => κ * x + κ * x ^ 3 / 6 - κ * sin x / Dn q x)
      (fun x hx => ?_) (by simp [A, Dn]) (fun x hx => ?_)
    · have h := ((((hasDerivAt_pow 2 x).const_mul κ).div_const 2).add
        (((hasDerivAt_pow 4 x).const_mul κ).div_const 24)).sub (hasDerivAt_A hq0 hq1 hx)
      exact h.congr_deriv (by rw [← hκ]; push_cast; ring)
    · have Dx := Dn_pos hq0 hq1 hx
      have x2 := sq_le_one' hx
      have s := sin_le_five x hx.1
      have x0 := hx.1
      have Dl : 1 - x ^ 2 / 4 ≤ Dn q x := by
        have := Dn_ge hq0 hq1 x; have := c_le x; linarith
      have key : sin x ≤ (x + x ^ 3 / 6) * Dn q x := by
        have h1 : (x + x ^ 3 / 6) * (1 - x ^ 2 / 4) ≤ (x + x ^ 3 / 6) * Dn q x :=
          mul_le_mul_of_nonneg_left Dl (by positivity)
        have h2 : 0 ≤ x ^ 3 * (1 / 12 - x ^ 2 / 20) :=
          mul_nonneg (by positivity) (by linarith)
        nlinarith
      have : κ * sin x / Dn q x ≤ κ * x + κ * x ^ 3 / 6 := by
        rw [div_le_iff₀ Dx]
        have := mul_le_mul_of_nonneg_left key κ0.le
        nlinarith
      linarith
  have low2 : κ * θ ^ 2 / 2 - κ * θ ^ 4 / 24 ≤ A q θ := by
    have := mul_le_mul_of_nonneg_left (c_ge hθ) κ0.le
    nlinarith
  refine ⟨low, abs_le.2 ⟨by linarith, ?_⟩⟩
  have := up θ hθ
  linarith

lemma ratio_bounds (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |(1 - cos θ) / Dn q θ - θ ^ 2 / 2| ≤ θ ^ 4 / 6 := by
  have D0 := Dn_pos hq0 hq1 hθ
  have D1 := Dn_le_one hq0 hq1 θ
  have c0 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
  have cu := c_le θ
  have cl := c_ge hθ
  have x2 := sq_le_one' hθ
  have x4 : 0 ≤ θ ^ 4 := by positivity
  rw [abs_le]
  constructor
  · have : 1 - cos θ ≤ (1 - cos θ) / Dn q θ := le_div_self c0 D0 D1
    linarith
  · have h : (1 - cos θ) / Dn q θ ≤ θ ^ 2 / 2 + θ ^ 4 / 6 := by
      rw [div_le_iff₀ D0]
      have Dl := Dn_ge hq0 hq1 θ
      set P := θ ^ 2 / 2 + θ ^ 4 / 6 with hP
      have P0 : 0 ≤ P := by positivity
      have h1 : P * (1 - (1 - cos θ) / 2) ≤ P * Dn q θ := mul_le_mul_of_nonneg_left Dl P0
      have h2 : (1 - cos θ) * (1 + P / 2) ≤ θ ^ 2 / 2 * (1 + P / 2) :=
        mul_le_mul_of_nonneg_right cu (by linarith)
      have h3 : 0 ≤ θ ^ 4 * (1 - θ ^ 2) := mul_nonneg x4 (by linarith)
      have h4 : θ ^ 2 / 2 * (1 + P / 2) ≤ P := by rw [hP]; nlinarith
      nlinarith
    linarith

lemma B_bounds (hq0 : 0 < q) (hq1 : q < 1) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |B q θ + q * (1 - q) * (1 - 2 * q) * θ ^ 3 / 6| ≤ q * (1 - q) * |1 - 2 * q| * θ ^ 5 / 30 ∧
      |B q θ| ≤ q * (1 - q) * |1 - 2 * q| * θ ^ 3 / 5 := by
  set κ := q * (1 - q) with hκ
  set γ := 1 - 2 * q with hγ
  have κ0 : 0 < κ := mul_pos hq0 (by linarith)
  have main : ∀ s : ℝ, |s| = 1 → ∀ x ∈ Icc (0 : ℝ) 1,
      0 ≤ κ * |γ| * x ^ 5 / 30 - s * (B q x + κ * γ * x ^ 3 / 6) := by
    intro s hs
    refine nonneg_of_deriv (f' := fun x => κ * |γ| * x ^ 4 / 6
        - s * (-(κ * γ * ((1 - cos x) / Dn q x)) + κ * γ * x ^ 2 / 2))
      (fun x hx => ?_) (by simp [B]) (fun x hx => ?_)
    · have h := (((hasDerivAt_pow 5 x).const_mul (κ * |γ|)).div_const 30).sub
        (((hasDerivAt_B hq0 hq1 hx).add (((hasDerivAt_pow 3 x).const_mul (κ * γ)).div_const 6)).const_mul s)
      exact h.congr_deriv (by rw [← hκ, ← hγ]; push_cast; ring)
    · have r := ratio_bounds hq0 hq1 hx
      have : s * (-(κ * γ * ((1 - cos x) / Dn q x)) + κ * γ * x ^ 2 / 2) ≤ κ * |γ| * x ^ 4 / 6 := by
        refine (le_abs_self _).trans ?_
        have e : -(κ * γ * ((1 - cos x) / Dn q x)) + κ * γ * x ^ 2 / 2
            = -(κ * γ) * ((1 - cos x) / Dn q x - x ^ 2 / 2) := by ring
        rw [abs_mul, hs, one_mul, e, abs_mul, abs_neg, abs_mul, abs_of_pos κ0]
        have := mul_le_mul_of_nonneg_left r (mul_nonneg κ0.le (abs_nonneg γ))
        linarith
      linarith
  have h1 : |B q θ + κ * γ * θ ^ 3 / 6| ≤ κ * |γ| * θ ^ 5 / 30 := by
    have a := main 1 (by simp) θ hθ
    have b := main (-1) (by simp) θ hθ
    rw [abs_le]; constructor <;> linarith
  refine ⟨h1, ?_⟩
  have x0 := hθ.1
  have x2 := sq_le_one' hθ
  have h2 : |κ * γ * θ ^ 3 / 6| = κ * |γ| * θ ^ 3 / 6 := by
    rw [abs_div, abs_mul, abs_mul, abs_of_pos κ0, abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 3),
      abs_of_pos (by norm_num : (0 : ℝ) < 6)]
  have h3 : θ ^ 5 ≤ θ ^ 3 := pow_le_pow_of_le_one x0 hθ.2 (by norm_num)
  have h4 := mul_le_mul_of_nonneg_left h3 (mul_nonneg κ0.le (abs_nonneg γ))
  calc |B q θ| = |(B q θ + κ * γ * θ ^ 3 / 6) - κ * γ * θ ^ 3 / 6| := by ring_nf
    _ ≤ |B q θ + κ * γ * θ ^ 3 / 6| + |κ * γ * θ ^ 3 / 6| := abs_sub _ _
    _ ≤ κ * |γ| * θ ^ 3 / 5 := by rw [h2]; linarith

/-! ## The error on `[0,1]` and the two tails -/

/-- The majorant of the error on `[0,1]`; `s = σ²`. -/
noncomputable def H (s θ : ℝ) : ℝ :=
  s / 24 * (θ ^ 4 * g (11 * s / 12) θ) + s ^ 2 / 50 * (θ ^ 6 * g s θ) + s / 30 * (θ ^ 5 * g s θ)

set_option maxHeartbeats 800000 in
lemma err_pointwise (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (j : ℤ) (hθ : θ ∈ Icc (0 : ℝ) 1) :
    |F q n j θ - g (n * (q * (1 - q))) θ * (cos ((j - n * q) * θ)
        - n * (q * (1 - q)) * (1 - 2 * q) * θ ^ 3 / 6 * sin ((j - n * q) * θ))|
      ≤ H (n * (q * (1 - q))) θ := by
  set κ := q * (1 - q) with hκ
  set γ := 1 - 2 * q with hγ
  set s := (n : ℝ) * κ with hs
  set u := (j : ℝ) - n * q with hu
  have κ0 : 0 < κ := mul_pos hq0 (by linarith)
  have s0 : 0 ≤ s := mul_nonneg n.cast_nonneg κ0.le
  have n0 : (0 : ℝ) ≤ n := n.cast_nonneg
  have x0 := hθ.1
  have x2 := sq_le_one' hθ
  have γ1 : |γ| ≤ 1 := by rw [hγ, abs_le]; constructor <;> linarith
  obtain ⟨Alow, Aabs⟩ := A_bounds hq0 hq1 hθ
  obtain ⟨B5, B3⟩ := B_bounds hq0 hq1 hθ
  rw [← hκ] at Alow Aabs
  rw [← hκ, ← hγ] at B5 B3
  rw [F_polar hq0 hq1 n j hθ, ← hu]
  set a := s / 2 * θ ^ 2 with ha
  set x := (n : ℝ) * B q θ with hx
  set β := s * γ * θ ^ 3 / 6 with hβ
  have eg : g s θ = exp (-a) := by unfold g; rw [ha]; congr 1; ring
  rw [eg]
  have split : exp (-(n * A q θ)) * cos (u * θ - x) - exp (-a) * (cos (u * θ) - β * sin (u * θ))
      = (exp (-(n * A q θ)) - exp (-a)) * cos (u * θ - x)
        + exp (-a) * ((cos (u * θ) * (cos x - 1) + sin (u * θ) * (sin x - x))
          + sin (u * θ) * (x + β)) := by
    rw [cos_sub]; ring
  rw [split]
  -- the two exponentials
  have m1 : s * (1 - cos θ) ≤ n * A q θ := by
    rw [hs, mul_assoc]; exact mul_le_mul_of_nonneg_left Alow n0
  have m2 : s * (1 - cos θ) ≤ a := by
    rw [ha]; have := mul_le_mul_of_nonneg_left (c_le θ) s0; linarith
  have dA : |n * A q θ - a| ≤ s * θ ^ 4 / 24 := by
    have e : n * A q θ - a = n * (A q θ - κ * θ ^ 2 / 2) := by rw [ha, hs]; ring
    rw [e, abs_mul, abs_of_nonneg n0]
    have := mul_le_mul_of_nonneg_left Aabs n0
    refine this.trans (le_of_eq ?_)
    rw [hs]; ring
  have T1 : |exp (-(n * A q θ)) - exp (-a)| ≤ s * θ ^ 4 / 24 * g (11 * s / 12) θ := by
    refine (abs_sub_exp_le m1 m2).trans (mul_le_mul dA ?_ (exp_pos _).le (by positivity))
    unfold g
    refine exp_le_exp.2 ?_
    have h : 11 / 24 * θ ^ 2 ≤ 1 - cos θ := by
      have := c_ge hθ
      have : θ ^ 4 ≤ θ ^ 2 := by nlinarith [sq_nonneg θ]
      linarith
    have := mul_le_mul_of_nonneg_left h s0
    linarith
  -- the second-order remainder of `e^{ix}`
  have T2 : |cos (u * θ) * (cos x - 1) + sin (u * θ) * (sin x - x)| ≤ x ^ 2 / 2 := by
    refine abs_le_of_sq_le_sq ?_ (by positivity)
    have h := sq_remainder x
    have p := sin_sq_add_cos_sq (u * θ)
    have cs : (cos (u * θ) * (cos x - 1) + sin (u * θ) * (sin x - x)) ^ 2
        ≤ (cos x - 1) ^ 2 + (sin x - x) ^ 2 := by
      have i : (cos (u * θ) * (cos x - 1) + sin (u * θ) * (sin x - x)) ^ 2
          + (cos (u * θ) * (sin x - x) - sin (u * θ) * (cos x - 1)) ^ 2
          = (cos x - 1) ^ 2 + (sin x - x) ^ 2 := by
        linear_combination ((cos x - 1) ^ 2 + (sin x - x) ^ 2) * p
      nlinarith [sq_nonneg (cos (u * θ) * (sin x - x) - sin (u * θ) * (cos x - 1))]
    exact cs.trans h
  have xb : |x| ≤ s * θ ^ 3 / 5 := by
    rw [hx, abs_mul, abs_of_nonneg n0]
    have h1 : κ * |γ| * θ ^ 3 / 5 ≤ κ * θ ^ 3 / 5 := by
      have := mul_le_mul_of_nonneg_left γ1 (mul_nonneg κ0.le (pow_nonneg x0 3))
      linarith
    have := mul_le_mul_of_nonneg_left (B3.trans h1) n0
    refine this.trans (le_of_eq ?_)
    rw [hs]; ring
  have x2b : x ^ 2 / 2 ≤ s ^ 2 * θ ^ 6 / 50 := by
    have := pow_le_pow_left₀ (abs_nonneg x) xb 2
    rw [sq_abs] at this
    have e : (s * θ ^ 3 / 5) ^ 2 = s ^ 2 * θ ^ 6 / 25 := by ring
    linarith
  have T3 : |sin (u * θ) * (x + β)| ≤ s * θ ^ 5 / 30 := by
    rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (abs_sin_le_one _)).trans ?_
    have e : x + β = n * (B q θ + κ * γ * θ ^ 3 / 6) := by rw [hx, hβ, hs]; ring
    rw [e, abs_mul, abs_of_nonneg n0]
    have h1 : κ * |γ| * θ ^ 5 / 30 ≤ κ * θ ^ 5 / 30 := by
      have := mul_le_mul_of_nonneg_left γ1 (mul_nonneg κ0.le (pow_nonneg x0 5))
      linarith
    have := mul_le_mul_of_nonneg_left (B5.trans h1) n0
    refine this.trans (le_of_eq ?_)
    rw [hs]; ring
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul, abs_of_pos (exp_pos (-a))]
  have c1 := mul_le_mul T1 (abs_cos_le_one (u * θ - x)) (abs_nonneg _)
    (mul_nonneg (by positivity : (0 : ℝ) ≤ s * θ ^ 4 / 24) (g_pos _ _).le)
  have c2 := mul_le_mul_of_nonneg_left
    ((abs_add_le _ _).trans (add_le_add (T2.trans x2b) T3)) (exp_pos (-a)).le
  unfold H
  rw [eg]
  nlinarith [c1, c2]

/-- `∫₀^∞ H`, bounded. -/
lemma int_H {s : ℝ} (hs : 24 ≤ s) :
    ∫ θ in Ioi (0 : ℝ), H s θ ≤ 499 / 1000 * √(π / 2) / (s * √s) := by
  have s0 : 0 < s := by linarith
  have t0 : 0 < 11 * s / 12 := by linarith
  have i1 := ((integrable_pow_g t0 4).const_mul (s / 24)).integrableOn (s := Ioi 0)
  have i2 := ((integrable_pow_g s0 6).const_mul (s ^ 2 / 50)).integrableOn (s := Ioi 0)
  have i3 := ((integrable_pow_g s0 5).const_mul (s / 30)).integrableOn (s := Ioi 0)
  have i12 : IntegrableOn (fun θ => s / 24 * (θ ^ 4 * g (11 * s / 12) θ)
      + s ^ 2 / 50 * (θ ^ 6 * g s θ)) (Ioi 0) := i1.add i2
  unfold H
  rw [integral_add i12 i3, integral_add i1 i2, integral_const_mul, integral_const_mul,
    integral_const_mul, M4 t0, M6 s0, M5 s0]
  set r := √s with hr
  have r0 : 0 < r := sqrt_pos.2 s0
  have r2 : r ^ 2 = s := sq_sqrt s0.le
  set w := √(11 / 12 : ℝ) with hw
  have w0 : 0 < w := sqrt_pos.2 (by norm_num)
  have w2 : w ^ 2 = 11 / 12 := sq_sqrt (by norm_num)
  have sw : √(11 * s / 12) = w * r := by
    rw [show 11 * s / 12 = 11 / 12 * s by ring, sqrt_mul (by norm_num)]
  have wl : (0.957 : ℝ) ≤ w := by
    refine le_sqrt_of_sq_le ?_; norm_num
  have r48 : (4.898 : ℝ) ≤ r := by
    refine le_sqrt_of_sq_le ?_; norm_num; linarith
  set P := √(π / 2) with hP
  have P125 : (1.2532 : ℝ) ≤ P := by
    refine le_sqrt_of_sq_le ?_
    have := pi_gt_d4; norm_num; linarith
  rw [sw]
  have e : s / 24 * (3 * (P / (w * r)) / (11 * s / 12) ^ 2)
      + s ^ 2 / 50 * (15 * (P / r) / s ^ 3) + s / 30 * (8 / s ^ 3)
      = (P * (1 / 8 * (144 / 121) / w + 3 / 10) + 8 / 30 / r) / (s * r) := by
    have rr : r * r = s := by rw [← sq]; exact r2
    field_simp
    rw [← rr]
    ring
  rw [e, div_le_div_iff_of_pos_right (mul_pos s0 r0)]
  have h1 : 1 / 8 * (144 / 121) / w ≤ 1555 / 10000 := by
    rw [div_le_iff₀ w0]; nlinarith
  have h2 : 8 / 30 / r ≤ 435 / 10000 * P := by
    rw [div_le_iff₀ r0]; nlinarith
  have P0 : 0 ≤ P := by linarith
  have := mul_le_mul_of_nonneg_left h1 P0
  nlinarith

/-- The tail `θ ≥ 1` of the Gaussian side. -/
lemma gauss_tail {s : ℝ} (hs : 0 < s) (u γ : ℝ) (hγ : |γ| ≤ 1) :
    |∫ θ in Ioi (1 : ℝ), g s θ * (cos (u * θ) - s * γ * θ ^ 3 / 6 * sin (u * θ))|
      ≤ (1 + s / 6) * (1 / s + 2 / s ^ 2) * exp (-(s / 2)) := by
  have i3 := (integrable_pow_g hs 3).integrableOn (s := Ioi 1)
  have int3 : ∫ θ in Ioi (1 : ℝ), θ ^ 3 * g s θ = (1 / s + 2 / s ^ 2) * exp (-(s / 2)) := by
    have h := integral_Ioi_of_hasDerivAt_of_tendsto' (a := (1 : ℝ))
      (f := fun θ => -(1 / s) * (θ ^ 2 * g s θ) - 2 / s ^ 2 * g s θ)
      (f' := fun θ => θ ^ 3 * g s θ) (m := 0)
      (fun x _ => ((((hasDerivAt_pow 2 x).mul (hasDerivAt_g s x)).const_mul (-(1 / s))).sub
        ((hasDerivAt_g s x).const_mul (2 / s ^ 2))).congr_deriv (by push_cast; field_simp; ring))
      i3 (by
        have h1 := (tendsto_pow_g hs 2).const_mul (-(1 / s))
        have h2 := (tendsto_pow_g hs 0).const_mul (2 / s ^ 2)
        have := h1.sub h2
        simpa only [pow_zero, one_mul, mul_zero, sub_zero] using this)
    rw [h]
    have e : g s 1 = exp (-(s / 2)) := by unfold g; congr 1; ring
    rw [e]; ring
  have bound : ∀ θ ∈ Ioi (1 : ℝ), ‖g s θ * (cos (u * θ) - s * γ * θ ^ 3 / 6 * sin (u * θ))‖
      ≤ (1 + s / 6) * (θ ^ 3 * g s θ) := by
    intro θ hθ
    have t1 : (1 : ℝ) ≤ θ := (mem_Ioi.1 hθ).le
    have t3 : (1 : ℝ) ≤ θ ^ 3 := one_le_pow₀ t1
    have t0 : 0 ≤ θ := by linarith
    have h1 : |cos (u * θ) - s * γ * θ ^ 3 / 6 * sin (u * θ)| ≤ (1 + s / 6) * θ ^ 3 := by
      refine (abs_sub _ _).trans ?_
      have a := abs_cos_le_one (u * θ)
      have b : |s * γ * θ ^ 3 / 6 * sin (u * θ)| ≤ s * θ ^ 3 / 6 := by
        rw [abs_mul]
        refine (mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one _)).trans ?_
        rw [abs_div, abs_mul, abs_mul, abs_of_pos hs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ θ ^ 3), abs_of_pos (by norm_num : (0 : ℝ) < 6)]
        have := mul_le_mul_of_nonneg_left hγ (mul_nonneg hs.le (pow_nonneg t0 3))
        linarith
      linarith
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (g_pos _ _)]
    have := mul_le_mul_of_nonneg_left h1 (g_pos s θ).le
    refine this.trans (le_of_eq (by ring))
  have := norm_integral_le_of_norm_le (i3.const_mul (1 + s / 6))
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall bound))
  rw [Real.norm_eq_abs, integral_const_mul, int3] at this
  linarith

/-- Both tails are negligible once `s ≥ 24`. -/
lemma tails_small {s : ℝ} (hs : 24 ≤ s) :
    2.15 * exp (-(0.458 * s)) + (1 + s / 6) * (1 / s + 2 / s ^ 2) * exp (-(s / 2))
      ≤ 11 / 1000 * √(π / 2) / (s * √s) := by
  have s0 : 0 < s := by linarith
  set r := √s with hr
  have r0 : 0 < r := sqrt_pos.2 s0
  have r2 : r * r = s := mul_self_sqrt s0.le
  have r48 : (4.89 : ℝ) ≤ r := by
    refine le_sqrt_of_sq_le ?_; norm_num; linarith
  set P := √(π / 2) with hP
  have P125 : (1.25 : ℝ) ≤ P := by
    refine le_sqrt_of_sq_le ?_
    have := pi_gt_d4; norm_num; linarith
  -- `s² ≤ 576 e^{(s-24)/12}`
  have sq : s ^ 2 ≤ 576 * exp ((s - 24) / 12) := by
    have h := add_one_le_exp ((s - 24) / 24)
    have h' : s / 24 ≤ exp ((s - 24) / 24) := by linarith
    have := pow_le_pow_left₀ (by positivity) h' 2
    have e : exp ((s - 24) / 24) ^ 2 = exp ((s - 24) / 12) := by
      rw [← exp_nat_mul]; congr 1; push_cast; ring
    rw [e] at this
    nlinarith
  have e10 : exp (-(10992 / 1000 : ℝ)) ≤ 1 / 54000 := by
    rw [exp_neg, one_div]
    refine inv_anti₀ (by norm_num) ?_
    have a : (22000 : ℝ) ≤ exp 10 := by
      have h : exp 10 = exp 1 ^ 10 := by rw [← exp_nat_mul]; norm_num
      rw [h]
      have b : (2.718 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) b 10)
    have b : (2.48 : ℝ) ≤ exp (992 / 1000) := by
      have := sum_le_exp_of_nonneg (x := (992 / 1000 : ℝ)) (by norm_num) 5
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have : exp (10992 / 1000) = exp 10 * exp (992 / 1000) := by rw [← exp_add]; norm_num
    rw [this]
    calc (54000 : ℝ) ≤ 22000 * 2.48 := by norm_num
      _ ≤ exp 10 * exp (992 / 1000) := mul_le_mul a b (by norm_num) (exp_pos _).le
  -- first tail
  have d1 : s ^ 2 * exp (-(0.458 * s)) ≤ 576 / 54000 := by
    have h := mul_le_mul_of_nonneg_right sq (exp_pos (-(0.458 * s))).le
    have e : 576 * exp ((s - 24) / 12) * exp (-(0.458 * s))
        = 576 * exp ((s - 24) / 12 + -(0.458 * s)) := by rw [mul_assoc, ← exp_add]
    have le : exp ((s - 24) / 12 + -(0.458 * s)) ≤ exp (-(10992 / 1000 : ℝ)) :=
      exp_le_exp.2 (by norm_num; linarith)
    linarith [le.trans e10]
  have d2 : s ^ 2 * exp (-(s / 2)) ≤ 576 / 54000 := by
    refine le_trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg s)) d1
    norm_num; linarith
  have poly : (1 + s / 6) * (1 / s + 2 / s ^ 2) ≤ 23 / 100 := by
    have h1 : (1 + s / 6) * (1 / s + 2 / s ^ 2) = 1 / 6 + 4 / (3 * s) + 2 / s ^ 2 := by
      field_simp; ring
    have h2 : 4 / (3 * s) ≤ 4 / (3 * 24) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    have h3 : 2 / s ^ 2 ≤ 2 / 24 ^ 2 := by
      refine div_le_div_of_nonneg_left (by norm_num) (by norm_num) ?_
      exact pow_le_pow_left₀ (by norm_num) hs 2
    norm_num at h2 h3
    linarith
  rw [le_div_iff₀ (mul_pos s0 r0)]
  -- `s r ≤ s² / r₀`
  have sr : s * r ≤ s ^ 2 / 4.89 := by
    rw [le_div_iff₀ (by norm_num)]
    have h := mul_le_mul_of_nonneg_left r48 (mul_nonneg s0.le r0.le)
    have : s * r * r = s ^ 2 := by rw [mul_assoc, r2, pow_two]
    linarith
  set E1 := exp (-(0.458 * s))
  set E2 := exp (-(s / 2))
  have E10 : 0 ≤ E1 := (exp_pos _).le
  have E20 : 0 ≤ E2 := (exp_pos _).le
  have T : 2.15 * E1 + (1 + s / 6) * (1 / s + 2 / s ^ 2) * E2 ≤ 2.15 * E1 + 23 / 100 * E2 := by
    have := mul_le_mul_of_nonneg_right poly E20
    linarith
  have T0 : 0 ≤ 2.15 * E1 + 23 / 100 * E2 := by positivity
  calc (2.15 * E1 + (1 + s / 6) * (1 / s + 2 / s ^ 2) * E2) * (s * r)
      ≤ (2.15 * E1 + 23 / 100 * E2) * (s ^ 2 / 4.89) := mul_le_mul T sr (mul_nonneg s0.le r0.le) T0
    _ = (2.15 * (s ^ 2 * E1) + 23 / 100 * (s ^ 2 * E2)) / 4.89 := by ring
    _ ≤ (2.15 * (576 / 54000) + 23 / 100 * (576 / 54000)) / 4.89 := by
        gcongr
    _ ≤ 11 / 1000 * P := by norm_num; linarith

/-! ## The theorem -/

theorem local_limit (hq0 : 0 < q) (hq1 : q < 1) (n : ℕ) (j : ℤ) (hs : 24 ≤ n * (q * (1 - q))) :
    |√(2 * π) * √(n * (q * (1 - q))) * bin q n j
      - exp (-(((j - n * q) / √(n * (q * (1 - q)))) ^ 2) / 2)
        * (1 + (1 - 2 * q) * (((j - n * q) / √(n * (q * (1 - q)))) ^ 3
            - 3 * ((j - n * q) / √(n * (q * (1 - q))))) / (6 * √(n * (q * (1 - q)))))|
      ≤ 51 / 100 / (n * (q * (1 - q))) := by
  set κ := q * (1 - q) with hκ
  set γ := 1 - 2 * q with hγ
  set s := (n : ℝ) * κ with hsd
  set u := (j : ℝ) - n * q with hu
  set r := √s with hr
  have s0 : 0 < s := by linarith
  have r0 : 0 < r := sqrt_pos.2 s0
  have r2 : r ^ 2 = s := sq_sqrt s0.le
  have κ0 : 0 < κ := mul_pos hq0 (by linarith)
  have γ1 : |γ| ≤ 1 := by rw [hγ, abs_le]; constructor <;> linarith
  set G : ℝ → ℝ := fun θ => g s θ * (cos (u * θ) - s * γ * θ ^ 3 / 6 * sin (u * θ)) with hG
  -- the Gaussian side in closed form
  have iC : IntegrableOn (fun θ => g s θ * cos (u * θ)) (Ioi 0) := by
    simpa only [pow_zero, one_mul] using int_cos s0 0 u
  have iS := int_sin s0 3 u
  have eG : (fun θ => G θ) = fun θ => g s θ * cos (u * θ) - s * γ / 6 * (θ ^ 3 * g s θ * sin (u * θ)) := by
    funext θ; rw [hG]; ring
  have iG : IntegrableOn G (Ioi 0) := by
    rw [show G = _ from eG]; exact iC.sub (iS.const_mul _)
  set z := u / r with hz
  have intG : ∫ θ in Ioi (0 : ℝ), G θ
      = √(π / 2) / r * (exp (-(z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * r))) := by
    rw [show (∫ θ in Ioi (0 : ℝ), G θ) = ∫ θ in Ioi (0 : ℝ),
        (g s θ * cos (u * θ) - s * γ / 6 * (θ ^ 3 * g s θ * sin (u * θ))) by rw [← eG]]
    rw [integral_sub iC (iS.const_mul _), integral_const_mul, C0 s0, S3 s0, ← hr]
    have ex : -(u ^ 2) / (2 * s) = -(z ^ 2) / 2 := by rw [hz, ← r2]; field_simp
    have uz : u = z * r := by rw [hz]; field_simp
    rw [ex, uz, ← r2]
    field_simp
    ring
  -- the binomial side
  have cF := continuous_F q n j
  have inv : ∫ θ in (0 : ℝ)..π, F q n j θ = π * bin q n j := integral_F q n j
  have pi3 := pi_gt_three
  have split : ∫ θ in (0 : ℝ)..π, F q n j θ
      = (∫ θ in (0 : ℝ)..1, F q n j θ) + ∫ θ in (1 : ℝ)..π, F q n j θ :=
    (intervalIntegral.integral_add_adjacent_intervals (cF.intervalIntegrable _ _)
      (cF.intervalIntegrable _ _)).symm
  have splitG : ∫ θ in Ioi (0 : ℝ), G θ = (∫ θ in (0 : ℝ)..1, G θ) + ∫ θ in Ioi (1 : ℝ), G θ := by
    rw [intervalIntegral.integral_interval_add_Ioi iG (iG.mono_set (Ioi_subset_Ioi zero_le_one))]
  -- the three errors
  have cG : Continuous G := by rw [hG]; unfold g; fun_prop
  have iH : IntegrableOn (H s) (Ioi 0) := by
    have t0 : 0 < 11 * s / 12 := by linarith
    exact (((integrable_pow_g t0 4).const_mul (s / 24)).add ((integrable_pow_g s0 6).const_mul (s ^ 2 / 50))
      |>.add ((integrable_pow_g s0 5).const_mul (s / 30))).integrableOn
  have H0 : ∀ θ ∈ Ioi (0 : ℝ), 0 ≤ H s θ := by
    intro θ hθ
    have t0 : 0 ≤ θ := (mem_Ioi.1 hθ).le
    unfold H
    have a := (g_pos (11 * s / 12) θ).le
    have b := (g_pos s θ).le
    positivity
  have E1 : |(∫ θ in (0 : ℝ)..1, F q n j θ) - ∫ θ in (0 : ℝ)..1, G θ|
      ≤ 499 / 1000 * √(π / 2) / (s * r) := by
    rw [← intervalIntegral.integral_sub (cF.intervalIntegrable _ _) (cG.intervalIntegrable _ _)]
    have iH1 : IntervalIntegrable (H s) volume 0 1 :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2 (iH.mono_set Ioc_subset_Ioi_self)
    have h : ‖∫ θ in (0 : ℝ)..1, (F q n j θ - G θ)‖ ≤ ∫ θ in (0 : ℝ)..1, H s θ := by
      refine intervalIntegral.norm_integral_le_of_norm_le zero_le_one ?_ iH1
      refine Filter.Eventually.of_forall fun θ hθ => ?_
      rw [Real.norm_eq_abs, hG]
      exact err_pointwise hq0 hq1 n j ⟨hθ.1.le, hθ.2⟩
    refine h.trans ?_
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine le_trans ?_ (int_H hs)
    exact setIntegral_mono_set iH ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall H0))
      (Ioc_subset_Ioi_self.eventuallyLE)
  have E2 : |∫ θ in (1 : ℝ)..π, F q n j θ| ≤ 2.15 * exp (-(0.458 * s)) := by
    have bound : ∀ θ ∈ uIoc (1 : ℝ) π, ‖F q n j θ‖ ≤ exp (-(0.458 * s)) := by
      intro θ hθ
      rw [uIoc_of_le (by linarith)] at hθ
      rw [Real.norm_eq_abs]
      refine (abs_F_le q n j θ).trans (exp_le_exp.2 (neg_le_neg ?_))
      rw [← hκ, ← hsd]
      have c1 : cos θ ≤ cos 1 := cos_le_cos_of_nonneg_of_le_pi zero_le_one hθ.2 hθ.1.le
      have c2 := cos_le_four 1 zero_le_one
      norm_num at c2
      have : (0.458 : ℝ) ≤ 1 - cos θ := by norm_num; linarith
      have := mul_le_mul_of_nonneg_left this s0.le
      linarith
    have h := intervalIntegral.norm_integral_le_of_norm_le_const bound
    rw [Real.norm_eq_abs, abs_of_nonneg (by linarith : (0 : ℝ) ≤ π - 1)] at h
    refine h.trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right (by have := pi_lt_d2; norm_num at this ⊢; linarith) (exp_pos _).le
  have E3 := gauss_tail s0 u γ γ1
  have total : |π * bin q n j - ∫ θ in Ioi (0 : ℝ), G θ| ≤ 51 / 100 * √(π / 2) / (s * r) := by
    rw [← inv, split, splitG]
    have tri : ∀ a b c d : ℝ, |a + b - (c + d)| ≤ |a - c| + |b| + |d| := by
      intro a b c d
      have : a + b - (c + d) = (a - c) + b + -d := by ring
      rw [this]
      refine (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_of_eq (abs_neg _)))
    refine (tri _ _ _ _).trans ?_
    have t := tails_small hs
    rw [← hr] at t
    have E3' : |∫ θ in Ioi (1 : ℝ), G θ| ≤ (1 + s / 6) * (1 / s + 2 / s ^ 2) * exp (-(s / 2)) := E3
    have e : (499 : ℝ) / 1000 * √(π / 2) / (s * r) + 11 / 1000 * √(π / 2) / (s * r)
        = 51 / 100 * √(π / 2) / (s * r) := by ring
    linarith
  -- rescale
  set P := √(π / 2) with hP
  have P0 : 0 < P := sqrt_pos.2 (by positivity)
  have PQ : √(2 * π) * P = π := by
    rw [hP, ← sqrt_mul (by positivity)]
    have : 2 * π * (π / 2) = π ^ 2 := by ring
    rw [this, sqrt_sq pi_pos.le]
  have two : √(2 * π) = π / P := by rw [eq_div_iff P0.ne', PQ]
  have scale : √(2 * π) * r * bin q n j - exp (-(z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * r))
      = r / P * (π * bin q n j - ∫ θ in Ioi (0 : ℝ), G θ) := by
    rw [intG, two]; field_simp
  rw [scale, abs_mul, abs_of_pos (div_pos r0 P0)]
  refine (mul_le_mul_of_nonneg_left total (div_pos r0 P0).le).trans (le_of_eq ?_)
  field_simp

end FPL.Coin

#print axioms FPL.Coin.local_limit
