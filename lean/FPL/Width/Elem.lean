import Mathlib

/-!
# 5.3: the functions of one variable

The functions of the potential of 5.3, their derivatives and first inequalities.  `l` is the activity, `x` stands for
`H = -log w`, `ρ = l e^{-x}`.

S is claimed, not established.
-/

namespace FPL.Width

open Real

/-- `ρ_x = λ e^{-x}`. -/
noncomputable def rh (l x : ℝ) : ℝ := l * exp (-x)
/-- `r = ρ/(1+ρ)`. -/
noncomputable def rr (l x : ℝ) : ℝ := rh l x / (1 + rh l x)
/-- `η = log(1+ρ)`. -/
noncomputable def et (l x : ℝ) : ℝ := log (1 + rh l x)
/-- `s = r/η`. -/
noncomputable def ss (l x : ℝ) : ℝ := rr l x / et l x
/-- `μ = (3/5) λ/(1+λ)²`. -/
noncomputable def mu (l : ℝ) : ℝ := 3 / 5 * (l / (1 + l) ^ 2)
/-- `ν = (2/5) λ`. -/
noncomputable def nu (l : ℝ) : ℝ := 2 / 5 * l
/-- `h = 1 - r + ν s`. -/
noncomputable def hh (l x : ℝ) : ℝ := 1 - rr l x + nu l * ss l x

variable {l x : ℝ}

lemma rh_pos (hl : 0 < l) (x : ℝ) : 0 < rh l x := mul_pos hl (exp_pos _)

lemma rh_le (hl : 0 < l) (hx : 0 ≤ x) : rh l x ≤ l :=
  mul_le_of_le_one_right hl.le (exp_le_one_iff.2 (by linarith))

lemma rr_pos (hl : 0 < l) (x : ℝ) : 0 < rr l x := by
  have := rh_pos hl x
  unfold rr; positivity

lemma one_sub_rr (hl : 0 < l) (x : ℝ) : 1 - rr l x = 1 / (1 + rh l x) := by
  have := rh_pos hl x
  unfold rr; field_simp; ring

lemma rr_lt_one (hl : 0 < l) (x : ℝ) : rr l x < 1 := by
  have h1 := one_sub_rr hl x
  have h2 := rh_pos hl x
  have : 0 < 1 / (1 + rh l x) := by positivity
  linarith

lemma et_pos (hl : 0 < l) (x : ℝ) : 0 < et l x := log_pos (by linarith [rh_pos hl x])

lemma ss_pos (hl : 0 < l) (x : ℝ) : 0 < ss l x := div_pos (rr_pos hl x) (et_pos hl x)

lemma rr_le_q (hl : 0 < l) (hx : 0 ≤ x) : rr l x ≤ l / (1 + l) := by
  have h1 := rh_pos hl x
  have h2 := rh_le hl hx
  unfold rr
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

lemma mu_pos (hl : 0 < l) : 0 < mu l := by unfold mu; positivity
lemma nu_pos (hl : 0 < l) : 0 < nu l := by unfold nu; positivity

/-! ## (3a), (3b) -/

lemma log_le {z : ℝ} (hz : 0 < z) : log (1 + z) ≤ z := by
  have := log_le_sub_one_of_pos (show 0 < 1 + z by linarith)
  linarith

lemma le_log {z : ℝ} (hz : 0 < z) : 2 * z / (z + 2) ≤ log (1 + z) :=
  le_log_one_add_of_nonneg hz.le

/-- (3b), left: `1 - r ≤ s`. -/
lemma zeta_nonneg (hl : 0 < l) (x : ℝ) : 1 - rr l x ≤ ss l x := by
  have h1 := rh_pos hl x
  have h2 := log_le h1
  have h3 := et_pos hl x
  rw [ss, le_div_iff₀ h3, one_sub_rr hl]
  unfold rr
  rw [div_mul_eq_mul_div, one_mul]
  exact div_le_div_of_nonneg_right h2 (by linarith)

/-- (3b), right: `s ≤ 1 - r/2`. -/
lemma ss_le (hl : 0 < l) (x : ℝ) : ss l x ≤ 1 - rr l x / 2 := by
  have h1 := rh_pos hl x
  have h2 := le_log h1
  have h3 := et_pos hl x
  have h4 : rr l x = (1 - rr l x / 2) * (2 * rh l x / (rh l x + 2)) := by
    unfold rr; field_simp; ring
  rw [ss, div_le_iff₀ h3]
  have h5 : 0 ≤ 1 - rr l x / 2 := by linarith [rr_lt_one hl x]
  calc rr l x = _ := h4
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 h5

lemma ss_le_one (hl : 0 < l) (x : ℝ) : ss l x ≤ 1 := by
  linarith [ss_le hl x, rr_pos hl x]

/-- (3a): `1 ≤ λ/ℓ ≤ 1 + λ/2`. -/
lemma xi_bounds (hl : 0 < l) : 1 ≤ l / log (1 + l) ∧ l / log (1 + l) ≤ 1 + l / 2 := by
  have h0 : 0 < log (1 + l) := log_pos (by linarith)
  have h1 := log_le hl
  have h2 := le_log hl
  refine ⟨(one_le_div h0).2 h1, ?_⟩
  rw [div_le_iff₀ h0]
  calc l = (1 + l / 2) * (2 * l / (l + 2)) := by field_simp; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by linarith)

/-- (B): `q² ≥ μ ℓ + ν q²/ℓ`. -/
lemma ineqB (hl : 0 < l) (hl' : l ≤ 1 / 4) :
    mu l * log (1 + l) + nu l * (l / (1 + l)) ^ 2 / log (1 + l) ≤ (l / (1 + l)) ^ 2 := by
  have h0 : 0 < log (1 + l) := log_pos (by linarith)
  obtain ⟨h1, h2⟩ := xi_bounds hl
  set L := log (1 + l) with hL
  set xi := l / L with hxi
  have e : l = xi * L := by rw [hxi]; field_simp
  have key : (l / (1 + l)) ^ 2 - (mu l * L + nu l * (l / (1 + l)) ^ 2 / L) =
      l * L / (1 + l) ^ 2 * (xi - 3 / 5 - 2 / 5 * xi ^ 2) := by
    rw [hxi]; unfold mu nu; field_simp; ring
  have : 0 ≤ l * L / (1 + l) ^ 2 * (xi - 3 / 5 - 2 / 5 * xi ^ 2) :=
    mul_nonneg (by positivity) (by nlinarith)
  linarith

/-! ## Bounds for `e` and `e^{5/4}` -/

lemma e_gt : (2.718 : ℝ) < exp 1 := by linarith [exp_one_gt_d9]

lemma e54_pow : exp (5 / 4) ^ 4 = exp 1 ^ 5 := by
  rw [← exp_nat_mul, ← exp_nat_mul]; norm_num

lemma e54_lt : exp (5 / 4) < 7 / 2 := by
  refine lt_of_pow_lt_pow_left₀ 4 (by norm_num) ?_
  rw [e54_pow]
  calc exp 1 ^ 5 < 2.7182818286 ^ 5 :=
        pow_lt_pow_left₀ exp_one_lt_d9 (exp_pos _).le (by norm_num)
    _ < _ := by norm_num

lemma e54_gt : 3.45 < exp (5 / 4) := by
  refine lt_of_pow_lt_pow_left₀ 4 (exp_pos _).le ?_
  rw [e54_pow]
  calc (3.45 : ℝ) ^ 4 < 2.718 ^ 5 := by norm_num
    _ < _ := pow_lt_pow_left₀ e_gt (by norm_num) (by norm_num)

lemma e_mul_le (x : ℝ) : exp 1 * x ≤ exp x := by
  have h := add_one_le_exp (x - 1)
  have : exp x = exp 1 * exp (x - 1) := by rw [← exp_add]; ring_nf
  rw [this]
  exact mul_le_mul_of_nonneg_left (by linarith) (exp_pos _).le

/-! ## (L) -/

lemma hh_eq (hl : 0 < l) (x : ℝ) : hh l x = 1 + ss l x * (nu l - et l x) := by
  have := et_pos hl x
  have h : rr l x = ss l x * et l x := by unfold ss; field_simp
  unfold hh; rw [mul_sub, ← h]; ring

lemma hh_pos (hl : 0 < l) (x : ℝ) : 0 < hh l x := by
  have := mul_pos (nu_pos hl) (ss_pos hl x)
  unfold hh; linarith [rr_lt_one hl x]

lemma hh_le (hl : 0 < l) (hl' : l ≤ 1 / 4) (x : ℝ) : hh l x ≤ 11 / 10 := by
  rw [hh_eq hl]
  have h1 := ss_pos hl x
  have h2 := ss_le_one hl x
  have h3 := et_pos hl x
  have h4 : nu l ≤ 1 / 10 := by unfold nu; linarith
  have h5 := nu_pos hl
  nlinarith [mul_pos h1 h3, mul_le_mul_of_nonneg_right h2 h5.le]

/-- (L): `h H ≤ (2/5) e^H`. -/
lemma ineqL (hl : 0 < l) (hl' : l ≤ 1 / 4) (hx : 0 < x) : hh l x * x ≤ 2 / 5 * exp x := by
  rcases le_total x (5 / 4) with h | h
  · -- `H ≤ 5/4`
    have h1 : l * (2 / 7) ≤ rh l x := by
      have a : exp (-(5 / 4)) ≤ exp (-x) := exp_le_exp.2 (by linarith)
      have b : 2 / 7 ≤ exp (-(5 / 4)) := by
        rw [exp_neg, le_inv_comm₀ (by norm_num) (exp_pos _)]
        linarith [e54_lt]
      exact mul_le_mul_of_nonneg_left (b.trans a) hl.le
    have h2 := rh_le hl hx.le
    have h0 := rh_pos hl x
    have h3 : l / 4 ≤ et l x := by
      refine le_trans ?_ (le_log h0)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    have h4 : hh l x ≤ 83 / 80 := by
      rw [hh_eq hl]
      have h5 := ss_pos hl x
      have h6 := ss_le_one hl x
      have h7 : nu l - et l x ≤ 3 / 80 := by unfold nu; linarith
      nlinarith
    have h8 := e_mul_le x
    have h9 := mul_lt_mul_of_pos_right e_gt hx
    nlinarith
  · have h1 := hh_le hl hl' x
    have h2 : exp x = exp (5 / 4) * exp (x - 5 / 4) := by rw [← exp_add]; ring_nf
    have h3 := add_one_le_exp (x - 5 / 4)
    have h4 : 3.45 * (4 / 5 * x) ≤ exp x := by
      rw [h2]
      exact mul_le_mul e54_gt.le (by linarith) (by linarith) (exp_pos _).le
    nlinarith

/-! ## Derivatives -/

lemma hasDerivAt_rh (l x : ℝ) : HasDerivAt (rh l) (-rh l x) x := by
  have h : HasDerivAt (rh l) (l * (exp (-x) * -1)) x := ((hasDerivAt_neg x).exp).const_mul l
  refine h.congr_deriv ?_
  unfold rh; ring

lemma hasDerivAt_rr (hl : 0 < l) (x : ℝ) : HasDerivAt (rr l) (-(rr l x * (1 - rr l x))) x := by
  have h0 := rh_pos hl x
  have h1 : (1 + rh l x) ≠ 0 := by linarith
  have h : HasDerivAt (rr l) ((-rh l x * (1 + rh l x) - rh l x * -rh l x) / (1 + rh l x) ^ 2) x :=
    (hasDerivAt_rh l x).div ((hasDerivAt_rh l x).const_add 1) h1
  refine h.congr_deriv ?_
  rw [one_sub_rr hl]; unfold rr; field_simp; ring

lemma hasDerivAt_et (hl : 0 < l) (x : ℝ) : HasDerivAt (et l) (-rr l x) x := by
  have h0 := rh_pos hl x
  have h1 : (1 + rh l x) ≠ 0 := by linarith
  have h : HasDerivAt (et l) (-rh l x / (1 + rh l x)) x := ((hasDerivAt_rh l x).const_add 1).log h1
  refine h.congr_deriv ?_
  unfold rr; ring

/-- `s' = s ζ`, `ζ = s + r - 1`. -/
lemma hasDerivAt_ss (hl : 0 < l) (x : ℝ) :
    HasDerivAt (ss l) (ss l x * (ss l x + rr l x - 1)) x := by
  have h0 := et_pos hl x
  have h : HasDerivAt (ss l)
      ((-(rr l x * (1 - rr l x)) * et l x - rr l x * -rr l x) / et l x ^ 2) x :=
    (hasDerivAt_rr hl x).div (hasDerivAt_et hl x) h0.ne'
  refine h.congr_deriv ?_
  unfold ss; field_simp; ring

lemma hasDerivAt_hh (hl : 0 < l) (x : ℝ) : HasDerivAt (hh l)
    (rr l x * (1 - rr l x) + nu l * (ss l x * (ss l x + rr l x - 1))) x := by
  have h : HasDerivAt (hh l) (-(-(rr l x * (1 - rr l x))) + nu l * (ss l x * (ss l x + rr l x - 1))) x :=
    ((hasDerivAt_rr hl x).const_sub 1).add ((hasDerivAt_ss hl x).const_mul (nu l))
  refine h.congr_deriv ?_
  ring

/-- A function with nonnegative derivative on `[0,∞)`. -/
lemma zero_le_of_deriv {f f' : ℝ → ℝ} (h : ∀ x, 0 ≤ x → HasDerivAt f (f' x) x)
    (h' : ∀ x, 0 ≤ x → 0 ≤ f' x) (hx : 0 ≤ x) : f 0 ≤ f x := by
  have : MonotoneOn f (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) (fun y hy => (h y hy).continuousAt.continuousWithinAt)
      (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy
      exact (h y (le_of_lt hy)).differentiableAt.differentiableWithinAt
    · rw [interior_Ici] at hy
      rw [(h y (le_of_lt hy)).deriv]; exact h' y (le_of_lt hy)
  exact this (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 hx) hx

end FPL.Width
