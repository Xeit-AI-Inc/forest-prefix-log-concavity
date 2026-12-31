import FPL.Coin.LocalLimit
import FPL.Coin.Window

/-!
# 6.2: the pointwise minorant

`FPL.Coin.pointwise` is the one pointwise inequality, with a split `ρ₀` between "few coins" and the rest and a width
constant `Γ`, by Fourier inversion.  No Stirling formula, no monotonicity of `K` in `d` and no table of intervals is
used.

S is claimed, not established.
-/

namespace FPL.Coin

/-- `Λ = √(2πe) W^{5/2}`. -/
noncomputable def Lam (W : ℝ) : ℝ := √(2 * Real.pi * Real.exp 1) * (W ^ 2 * √W)

end FPL.Coin

namespace FPL.Coin

open Real MeasureTheory Set
open FPL.Coin (bin K Lam)

/-! ## The size of `K` when there are many coins -/

/-- `∫₀^π (1 - cos θ) e^{-λ(1 - cos θ)} dθ`. -/
lemma int_c_exp {l : ℝ} (hl : 0 < l) :
    ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-(l * (1 - cos θ)))
      ≤ √(π / 2) / (l * √l) * (1 / 2 + 3 / (8 * l)) + 4 * (π / 8 + 1 / 4) * exp (-l) := by
  -- `θ = 2φ`, `1 - cos θ = 2 sin² φ`
  set f : ℝ → ℝ := fun φ => sin φ ^ 2 * exp (-(2 * l * sin φ ^ 2)) with hf
  have cf : Continuous f := by rw [hf]; fun_prop
  have half : ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-(l * (1 - cos θ))) = 4 * ∫ φ in (0 : ℝ)..(π / 2), f φ := by
    have e : ∀ θ : ℝ, (1 - cos θ) * exp (-(l * (1 - cos θ))) = 2 * f (θ / 2) := by
      intro θ
      have h : 1 - cos θ = 2 * sin (θ / 2) ^ 2 := by
        have h1 := cos_two_mul (θ / 2)
        rw [show 2 * (θ / 2) = θ by ring] at h1
        have h2 := sin_sq_add_cos_sq (θ / 2)
        linear_combination -h1 - 2 * h2
      rw [h, hf]
      simp only
      rw [show l * (2 * sin (θ / 2) ^ 2) = 2 * l * sin (θ / 2) ^ 2 by ring]; ring
    simp only [e]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_comp_div _ (two_ne_zero), zero_div,
      smul_eq_mul]
    ring
  have pi0 := pi_pos
  have split : ∫ φ in (0 : ℝ)..(π / 2), f φ
      = (∫ φ in (0 : ℝ)..(π / 4), f φ) + ∫ φ in (π / 4)..(π / 2), f φ :=
    (intervalIntegral.integral_add_adjacent_intervals (cf.intervalIntegrable _ _)
      (cf.intervalIntegrable _ _)).symm
  -- near part: substitute `x = sin φ`
  have near : ∫ φ in (0 : ℝ)..(π / 4), f φ
      ≤ √(π / 2) / √(4 * l) / (4 * l) + 3 * (√(π / 2) / √(4 * l)) / (4 * l) ^ 2 := by
    set k : ℝ → ℝ := fun x => (x ^ 2 + x ^ 4) * g (4 * l) x with hk
    have ck : Continuous k := by rw [hk]; unfold g; fun_prop
    have step : ∫ φ in (0 : ℝ)..(π / 4), f φ ≤ ∫ φ in (0 : ℝ)..(π / 4), k (sin φ) * cos φ := by
      refine intervalIntegral.integral_mono_on (by positivity) (cf.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun φ => k (sin φ) * cos φ).intervalIntegrable _ _) (fun φ hφ => ?_)
      have c0 : 0 ≤ cos φ :=
        cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1], by linarith [hφ.2]⟩
      have s0 : 0 ≤ sin φ := sin_nonneg_of_nonneg_of_le_pi hφ.1 (by linarith [hφ.2])
      have s45 : sin φ ≤ sin (π / 4) :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith [hφ.1]) (by linarith) hφ.2
      have s2 : sin φ ^ 2 ≤ 1 / 2 := by
        have h := pow_le_pow_left₀ s0 s45 2
        rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      have one : 1 ≤ (1 + sin φ ^ 2) * cos φ := by
        have h := sin_sq_add_cos_sq φ
        have c2 : cos φ ^ 2 = 1 - sin φ ^ 2 := by linarith
        have big : 1 ^ 2 ≤ ((1 + sin φ ^ 2) * cos φ) ^ 2 := by
          rw [mul_pow, c2]
          have t : 0 ≤ sin φ ^ 2 * (1 - sin φ ^ 2 - (sin φ ^ 2) ^ 2) :=
            mul_nonneg (sq_nonneg _) (by nlinarith [sq_nonneg (sin φ)])
          nlinarith
        exact (abs_le_of_sq_le_sq' big (mul_nonneg (by positivity) c0)).2
      have eg : g (4 * l) (sin φ) = exp (-(2 * l * sin φ ^ 2)) := by unfold g; congr 1; ring
      rw [hf, hk]
      simp only [eg]
      have pos : 0 ≤ sin φ ^ 2 * exp (-(2 * l * sin φ ^ 2)) := by positivity
      have := mul_le_mul_of_nonneg_left one pos
      nlinarith
    refine step.trans ?_
    have sub : ∫ φ in (0 : ℝ)..(π / 4), k (sin φ) * cos φ = ∫ x in (0 : ℝ)..(sin (π / 4)), k x := by
      have h := intervalIntegral.integral_comp_mul_deriv (a := 0) (b := π / 4) (f := sin) (f' := cos)
        (g := k) (fun x _ => hasDerivAt_sin x) continuous_cos.continuousOn ck
      rwa [sin_zero] at h
    rw [sub]
    have l4 : 0 < 4 * l := by linarith
    have i2 := (integrable_pow_g l4 2).integrableOn (s := Ioi 0)
    have i4 := (integrable_pow_g l4 4).integrableOn (s := Ioi 0)
    have ik : IntegrableOn k (Ioi 0) := by
      have e : k = fun x => x ^ 2 * g (4 * l) x + x ^ 4 * g (4 * l) x := by
        funext x; rw [hk]; ring
      rw [e]; exact i2.add i4
    have s0 : 0 ≤ sin (π / 4) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
    have le : ∫ x in (0 : ℝ)..(sin (π / 4)), k x ≤ ∫ x in Ioi (0 : ℝ), k x := by
      rw [intervalIntegral.integral_of_le s0]
      refine setIntegral_mono_set ik (Filter.Eventually.of_forall fun x => ?_) Ioc_subset_Ioi_self.eventuallyLE
      simp only [Pi.zero_apply, hk]
      exact mul_nonneg (by positivity) (g_pos _ _).le
    refine le.trans (le_of_eq ?_)
    have e : ∫ x in Ioi (0 : ℝ), k x
        = (∫ x in Ioi (0 : ℝ), x ^ 2 * g (4 * l) x) + ∫ x in Ioi (0 : ℝ), x ^ 4 * g (4 * l) x := by
      rw [← integral_add i2 i4]; congr 1; funext x; rw [hk]; ring
    rw [e, M2 l4, M4 l4]
  -- far part: `sin² φ ≥ 1/2`
  have far : ∫ φ in (π / 4)..(π / 2), f φ ≤ (π / 8 + 1 / 4) * exp (-l) := by
    have step : ∫ φ in (π / 4)..(π / 2), f φ ≤ ∫ φ in (π / 4)..(π / 2), sin φ ^ 2 * exp (-l) := by
      refine intervalIntegral.integral_mono_on (by linarith) (cf.intervalIntegrable _ _)
        ((by fun_prop : Continuous fun φ => sin φ ^ 2 * exp (-l)).intervalIntegrable _ _) (fun φ hφ => ?_)
      have s45 : sin (π / 4) ≤ sin φ :=
        sin_le_sin_of_le_of_le_pi_div_two (by linarith) hφ.2 hφ.1
      have s0 : 0 ≤ sin (π / 4) := sin_nonneg_of_nonneg_of_le_pi (by positivity) (by linarith)
      have s2 : 1 / 2 ≤ sin φ ^ 2 := by
        have h := pow_le_pow_left₀ s0 s45 2
        rw [sin_pi_div_four, div_pow, sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)] at h
        linarith
      rw [hf]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) (sq_nonneg _)
      have := mul_le_mul_of_nonneg_left s2 (by linarith : (0 : ℝ) ≤ 2 * l)
      linarith
    refine step.trans (le_of_eq ?_)
    rw [intervalIntegral.integral_mul_const, integral_sin_sq, sin_pi_div_two, cos_pi_div_two,
      sin_pi_div_four, cos_pi_div_four]
    have : √2 / 2 * (√2 / 2) = 1 / 2 := by
      rw [div_mul_div_comm, mul_self_sqrt (by norm_num)]; norm_num
    rw [this]; ring
  -- assemble
  have r : √(4 * l) = 2 * √l := by
    rw [sqrt_mul (by norm_num), show √(4 : ℝ) = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]]
  have sl : 0 < √l := sqrt_pos.2 hl
  have main : 4 * (√(π / 2) / √(4 * l) / (4 * l) + 3 * (√(π / 2) / √(4 * l)) / (4 * l) ^ 2)
      = √(π / 2) / (l * √l) * (1 / 2 + 3 / (8 * l)) := by
    rw [r]; field_simp; ring
  rw [half, split, ← main]
  linarith

/-- `|K(m,d)| ≤ (11/25)/(λ√λ)` with `λ = κm ≥ 9`. -/
theorem abs_K_le {q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (m : ℕ) (d : ℤ) (hl : 9 ≤ q * (1 - q) * m) :
    |K q m d| ≤ 11 / 25 / (q * (1 - q) * m * √(q * (1 - q) * m)) := by
  set l := q * (1 - q) * m with hld
  have l0 : 0 < l := by linarith
  have pi0 := pi_pos
  have h1 : π * |K q m d| ≤ 2 * ∫ θ in (0 : ℝ)..π, (1 - cos θ) * exp (-(l * (1 - cos θ))) := by
    have e : π * |K q m d| = ‖∫ θ in (0 : ℝ)..π, 2 * (1 - cos θ) * F q m d θ‖ := by
      rw [integral_K, Real.norm_eq_abs, abs_mul, abs_of_pos pi0]
    rw [e, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.norm_integral_le_of_norm_le pi0.le ?_
      ((by fun_prop : Continuous fun θ => 2 * ((1 - cos θ) * exp (-(l * (1 - cos θ))))).intervalIntegrable _ _)
    refine Filter.Eventually.of_forall fun θ _ => ?_
    have c0 : 0 ≤ 1 - cos θ := by linarith [cos_le_one θ]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 2 * (1 - cos θ)), mul_assoc]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ c0) (by norm_num)
    refine (abs_F_le q m d θ).trans (le_of_eq ?_)
    rw [hld]; congr 1; ring
  have h2 := h1.trans (mul_le_mul_of_nonneg_left (int_c_exp l0) zero_le_two)
  set r := √l with hr
  have r0 : 0 < r := sqrt_pos.2 l0
  have r2 : r * r = l := mul_self_sqrt l0.le
  -- the constant
  have P : √(π / 2) ≤ 1.2534 := by
    rw [sqrt_le_left (by norm_num)]
    have := pi_lt_d4; norm_num at this ⊢; linarith
  have piu := pi_lt_d4
  have pil := pi_gt_d4
  have expo : l * r * exp (-l) ≤ 27 / 8000 := by
    have a : l ≤ 9 * exp ((l - 9) / 9) := by
      have := add_one_le_exp ((l - 9) / 9); linarith
    have b : r ≤ 3 * exp ((l - 9) / 18) := by
      have h : l ≤ (3 * exp ((l - 9) / 18)) ^ 2 := by
        have e : (3 * exp ((l - 9) / 18)) ^ 2 = 9 * exp ((l - 9) / 9) := by
          rw [mul_pow, ← exp_nat_mul]; norm_num; ring_nf
        rw [e]; exact a
      rw [hr, sqrt_le_left (by positivity)]; exact h
    have c : l * r ≤ 27 * exp ((l - 9) / 6) := by
      have h := mul_le_mul a b r0.le (by positivity)
      have e : 9 * exp ((l - 9) / 9) * (3 * exp ((l - 9) / 18)) = 27 * exp ((l - 9) / 6) := by
        rw [show (l - 9) / 6 = (l - 9) / 9 + (l - 9) / 18 by ring, exp_add]; ring
      linarith
    have e9 : exp (-9 : ℝ) ≤ 1 / 8000 := by
      rw [exp_neg, one_div]
      refine inv_anti₀ (by norm_num) ?_
      have h : exp 9 = exp 1 ^ 9 := by rw [← exp_nat_mul]; norm_num
      rw [h]
      have b : (2.718 : ℝ) ≤ exp 1 := by have := exp_one_gt_d9; linarith
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) b 9)
    have d := mul_le_mul_of_nonneg_right c (exp_pos (-l)).le
    have e : 27 * exp ((l - 9) / 6) * exp (-l) = 27 * exp ((l - 9) / 6 + -l) := by rw [mul_assoc, ← exp_add]
    have f : exp ((l - 9) / 6 + -l) ≤ exp (-9) := exp_le_exp.2 (by linarith)
    linarith [f.trans e9]
  have q1 : 1 / 2 + 3 / (8 * l) ≤ 13 / 24 := by
    have : 3 / (8 * l) ≤ 3 / (8 * 9) := div_le_div_of_nonneg_left (by norm_num) (by norm_num) (by linarith)
    norm_num at this ⊢; linarith
  have lr : 0 < l * r := mul_pos l0 r0
  rw [le_div_iff₀ lr]
  have h3 := mul_le_mul_of_nonneg_right h2 lr.le
  have h4 : 2 * (√(π / 2) / (l * r) * (1 / 2 + 3 / (8 * l)) + 4 * (π / 8 + 1 / 4) * exp (-l)) * (l * r)
      = 2 * (√(π / 2) * (1 / 2 + 3 / (8 * l))) + 8 * (π / 8 + 1 / 4) * (l * r * exp (-l)) := by
    field_simp; ring
  rw [h4] at h3
  have t1 : √(π / 2) * (1 / 2 + 3 / (8 * l)) ≤ 1.2534 * (13 / 24) :=
    mul_le_mul P q1 (by positivity) (by norm_num)
  have t2 : 8 * (π / 8 + 1 / 4) * (l * r * exp (-l)) ≤ 8 * (3.1416 / 8 + 1 / 4) * (27 / 8000) :=
    mul_le_mul (by linarith) expo (by positivity) (by norm_num)
  have h5 : π * (|K q m d| * (l * r)) ≤ π * (11 / 25) := by
    have e : π * |K q m d| * (l * r) = π * (|K q m d| * (l * r)) := by ring
    have n1 : 2 * (1.2534 * (13 / 24)) + 8 * (3.1416 / 8 + 1 / 4) * (27 / 8000) ≤ (3.1415 : ℝ) * (11 / 25) := by
      norm_num
    have n2 : (3.1415 : ℝ) * (11 / 25) ≤ π * (11 / 25) :=
      mul_le_mul_of_nonneg_right pil.le (by norm_num)
    linarith
  exact le_of_mul_le_mul_left h5 pi0

/-! ## Between `1/4` and `3/5`: the many-coins bound -/

/-- `(1-ρ)⁴(ρ-1/80)³` rises and then falls on `[1/4, 3/5]`: its derivative is `(1-ρ)³(ρ-1/80)²(61/20-7ρ)`.
So it is at least its value at one of the two ends. -/
lemma far_end {ρ : ℝ} (h1 : 1 / 4 ≤ ρ) (h2 : ρ ≤ 3 / 5) :
    1.82 ≤ 30 * (ρ - 1) ^ 2 * ((ρ - 1 / 80) * √(ρ - 1 / 80)) := by
  set f : ℝ → ℝ := fun x => (1 - x) ^ 4 * (x - 1 / 80) ^ 3 with hf
  have df : ∀ x, HasDerivAt f ((1 - x) ^ 3 * (x - 1 / 80) ^ 2 * (61 / 20 - 7 * x)) x := by
    intro x
    have a := ((hasDerivAt_id x).const_sub 1).pow 4
    have b := ((hasDerivAt_id x).sub_const (1 / 80)).pow 3
    refine (a.mul b).congr_deriv ?_
    simp only [id_eq, Pi.pow_apply]; push_cast; ring
  have cont : Continuous f := by rw [hf]; fun_prop
  have low : min (f (1 / 4)) (f (3 / 5)) ≤ f ρ := by
    rcases le_total ρ (61 / 140) with a | a
    · have mono : MonotoneOn f (Set.Icc (1 / 4 : ℝ) (61 / 140)) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn
          (fun x _ => (df x).hasDerivWithinAt) (fun x hx => ?_)
        rw [interior_Icc] at hx
        have x1 := hx.1
        have x2 := hx.2
        exact mul_nonneg (mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)) (by linarith)
      exact (min_le_left _ _).trans (mono (Set.left_mem_Icc.2 (by norm_num)) ⟨h1, a⟩ h1)
    · have anti : AntitoneOn f (Set.Icc (61 / 140 : ℝ) (3 / 5)) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn
          (fun x _ => (df x).hasDerivWithinAt) (fun x hx => ?_)
        rw [interior_Icc] at hx
        have x1 := hx.1
        have x2 := hx.2
        exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (pow_nonneg (by linarith) 3) (sq_nonneg _)) (by linarith)
      exact (min_le_right _ _).trans (anti ⟨a, h2⟩ (Set.right_mem_Icc.2 (by norm_num)) h2)
  have ends : (1.82 / 30) ^ 2 ≤ min (f (1 / 4)) (f (3 / 5)) := by
    refine le_min ?_ ?_ <;> rw [hf] <;> norm_num
  have v0 : 0 ≤ ρ - 1 / 80 := by linarith
  set y := (ρ - 1) ^ 2 * ((ρ - 1 / 80) * √(ρ - 1 / 80)) with hy
  have y0 : 0 ≤ y := mul_nonneg (sq_nonneg _) (mul_nonneg v0 (sqrt_nonneg _))
  have ysq : y ^ 2 = f ρ := by
    have e : y ^ 2 = (ρ - 1) ^ 4 * (ρ - 1 / 80) ^ 2 * (√(ρ - 1 / 80)) ^ 2 := by rw [hy]; ring
    rw [e, sq_sqrt v0, hf]; ring
  have h := ends.trans low
  rw [← ysq] at h
  have := (abs_le_of_sq_le_sq' h y0).2
  have e : 30 * (ρ - 1) ^ 2 * ((ρ - 1 / 80) * √(ρ - 1 / 80)) = 30 * y := by rw [hy]; ring
  rw [e]; linarith

/-! ## The central window -/

/-- `(β-1)²/β ≤ (36/5)(ρ-1)²/ρ` for `β = ρ^{-5/2}`, `ρ ∈ [3/5, 5/4]`; `r = √ρ`. -/
lemma beta_sq {r : ℝ} (h1 : 0.774 ≤ r) (h2 : r ≤ 1.1181) :
    ((r ^ 5)⁻¹ - 1) ^ 2 / (r ^ 5)⁻¹ ≤ 36 / 5 * (r ^ 2 - 1) ^ 2 / r ^ 2 := by
  have r0 : 0 < r := by linarith
  set v := r + r⁻¹ with hv
  have v2 : 2 ≤ v := by
    have e : v - 2 = (r - 1) ^ 2 / r := by rw [hv]; field_simp; ring
    have : 0 ≤ (r - 1) ^ 2 / r := div_nonneg (sq_nonneg _) r0.le
    linarith
  have v3 : v ≤ 2.067 := by
    have e : 2.067 - v = -(r ^ 2 - 2.067 * r + 1) / r := by rw [hv]; field_simp; ring
    have : r ^ 2 - 2.067 * r + 1 ≤ 0 := by
      nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2)]
    have : 0 ≤ -(r ^ 2 - 2.067 * r + 1) / r := div_nonneg (by linarith) r0.le
    linarith
  have key : 5 * (v ^ 2 + v - 1) ^ 2 ≤ 36 * (v + 2) := by
    have h : v ^ 2 + v - 1 ≤ 5.34 := by nlinarith
    have h0 : 0 ≤ v ^ 2 + v - 1 := by nlinarith
    have := pow_le_pow_left₀ h0 h 2
    nlinarith
  have id : 36 / 5 * (r ^ 2 - 1) ^ 2 / r ^ 2 - ((r ^ 5)⁻¹ - 1) ^ 2 / (r ^ 5)⁻¹
      = (r - 1) ^ 2 / (5 * r) * (36 * (v + 2) - 5 * (v ^ 2 + v - 1) ^ 2) := by
    rw [hv]; field_simp; ring
  have : 0 ≤ (r - 1) ^ 2 / (5 * r) * (36 * (v + 2) - 5 * (v ^ 2 + v - 1) ^ 2) :=
    mul_nonneg (div_nonneg (sq_nonneg _) (by linarith)) (by linarith)
  linarith

/-- `ρ⁵(27/2 - (45/2)ρ + 10ρ²)² ≥ 1` on `[3/5, 1]`: the derivative is `(45/2) ρ⁴ B(ρ) (1-ρ)(3-4ρ)`, where
`B(ρ) = 27/2 - (45/2)ρ + 10ρ²` is positive, so the left side rises up to `ρ = 3/4` and then falls to `1` at `ρ = 1`. -/
lemma beta_quad {ρ : ℝ} (h1 : 3 / 5 ≤ ρ) (h2 : ρ ≤ 1) :
    1 ≤ ρ ^ 5 * (27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2) ^ 2 := by
  set f : ℝ → ℝ := fun x => x ^ 5 * (27 / 2 - 45 / 2 * x + 10 * x ^ 2) ^ 2 with hf
  change 1 ≤ f ρ
  have df : ∀ x, HasDerivAt f
      (45 / 2 * x ^ 4 * (27 / 2 - 45 / 2 * x + 10 * x ^ 2) * ((1 - x) * (3 - 4 * x))) x := by
    intro x
    have b := (((hasDerivAt_id x).const_mul (45 / 2)).const_sub (27 / 2)).add ((hasDerivAt_pow 2 x).const_mul 10)
    refine ((hasDerivAt_pow 5 x).mul (b.pow 2)).congr_deriv ?_
    simp only [id_eq, Pi.add_apply, Pi.pow_apply]; push_cast; ring
  have cont : Continuous f := by rw [hf]; fun_prop
  have Bpos : ∀ x : ℝ, x ≤ 1 → 0 ≤ 27 / 2 - 45 / 2 * x + 10 * x ^ 2 := fun x hx => by
    nlinarith [mul_nonneg (sub_nonneg.2 hx) (show (0 : ℝ) ≤ 25 / 2 - 10 * x by linarith)]
  rcases le_total ρ (3 / 4) with a | a
  · have mono : MonotoneOn f (Set.Icc (3 / 5 : ℝ) (3 / 4)) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn
        (fun x _ => (df x).hasDerivWithinAt) (fun x hx => ?_)
      rw [interior_Icc] at hx
      have x1 := hx.1
      have x2 := hx.2
      exact mul_nonneg (mul_nonneg (by positivity) (Bpos x (by linarith)))
        (mul_nonneg (by linarith) (by linarith))
    have start : 1 ≤ f (3 / 5) := by rw [hf]; norm_num
    exact start.trans (mono (Set.left_mem_Icc.2 (by norm_num)) ⟨h1, a⟩ h1)
  · have anti : AntitoneOn f (Set.Icc (3 / 4 : ℝ) 1) := by
      refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) cont.continuousOn
        (fun x _ => (df x).hasDerivWithinAt) (fun x hx => ?_)
      rw [interior_Icc] at hx
      have x1 := hx.1
      have x2 := hx.2
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by positivity) (Bpos x x2.le))
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith))
    have h := anti ⟨a, h2⟩ (Set.right_mem_Icc.2 (by norm_num)) h2
    have one : f 1 = 1 := by rw [hf]; norm_num
    linarith

/-- `β = ρ^{-5/2} ≤ c` from a rational lower bound `b` of `√ρ₀`. -/
lemma beta_le {ρ r : ℝ} (hr : r ^ 2 = ρ) (r0 : 0 < r) (a b c : ℝ) (ha : a ≤ ρ) (hb : b ^ 2 ≤ a) (b0 : 0 < b)
    (hc : 1 ≤ c * b ^ 5) (c0 : 0 ≤ c) : (r ^ 5)⁻¹ ≤ c := by
  have br : b ≤ r := by
    have : b ^ 2 ≤ r ^ 2 := by rw [hr]; exact hb.trans ha
    exact (abs_le_of_sq_le_sq' this r0.le).2
  have p := pow_le_pow_left₀ b0.le br 5
  rw [inv_le_iff_one_le_mul₀ (pow_pos r0 5)]
  exact hc.trans (mul_le_mul_of_nonneg_left p c0)

/-- **W3.** The two inequalities on the factor `α = β n/(n-1)`, `β = ρ^{-5/2}`, on the window `[3/5, 5/4]`. -/
lemma alpha_window {ρ W ν β r : ℝ} (hr : r ^ 2 = ρ) (r0 : 0 < r) (hβ : β = (r ^ 5)⁻¹)
    (h1 : 3 / 5 ≤ ρ) (h2 : ρ ≤ 5 / 4) (hW : 40 ≤ W) (hs : 24 ≤ ρ * W)
    (ν1 : 1 ≤ ν) (ν2 : ν ≤ 96 / 95) (hsν : ρ * W * (ν - 1) ≤ 24 / 95) :
    5 / 2 * (β * ν - 1) ^ 2 / (β * ν) + 43 / 20 * (β * ν) / (ρ * W)
        ≤ 27 / 10 / (ρ * W) + 20 * (ρ - 1) ^ 2 / ρ ∧
      (5 / 4 < β * ν → 9 / 10 * (β * ν) + 0.9462 * (β * ν) / (ρ * W)
        ≤ 9 / 8 + 27 / 10 / (ρ * W) + 20 * (ρ - 1) ^ 2 / ρ) := by
  have ρ0 : 0 < ρ := by linarith
  have β0 : 0 < β := by rw [hβ]; positivity
  have ν0 : 0 < ν := by linarith
  have rl : 0.774 ≤ r := by
    by_contra h
    push Not at h
    nlinarith
  have ru : r ≤ 1.1181 := by
    by_contra h
    push Not at h
    nlinarith
  have bs : (β - 1) ^ 2 / β ≤ 36 / 5 * (ρ - 1) ^ 2 / ρ := by
    rw [hβ, ← hr]; exact beta_sq rl ru
  have α0 : 0 < β * ν := mul_pos β0 ν0
  have α95 : β * ν ≤ β * (96 / 95) := mul_le_mul_of_nonneg_left ν2 β0.le
  -- for `ρ ≤ 1`: a quadratic majorant of `β` and the tangent of `ρ^{5/2}`, in `η = 1 - ρ`
  have quad : ρ ≤ 1 → β ≤ 1 + 5 / 2 * (1 - ρ) + 10 * (1 - ρ) ^ 2 ∧ 1 - 5 / 2 * (1 - ρ) ≤ 1 / β := by
    intro hρ
    have e : 1 + 5 / 2 * (1 - ρ) + 10 * (1 - ρ) ^ 2 = 27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2 := by ring
    have B0 : 0 ≤ 27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2 := by
      nlinarith [mul_nonneg (sub_nonneg.2 hρ) (show (0 : ℝ) ≤ 25 / 2 - 10 * ρ by linarith)]
    have r50 : 0 < r ^ 5 := pow_pos r0 5
    have one : 1 ≤ r ^ 5 * (27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2) := by
      have h := beta_quad h1 hρ
      have sq : ρ ^ 5 * (27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2) ^ 2
          = (r ^ 5 * (27 / 2 - 45 / 2 * ρ + 10 * ρ ^ 2)) ^ 2 := by
        rw [← hr]; ring
      rw [sq] at h
      exact (abs_le_of_sq_le_sq' (by simpa using h) (mul_nonneg r50.le B0)).2
    refine ⟨?_, ?_⟩
    · rw [e, hβ, inv_le_iff_one_le_mul₀ r50, mul_comm]; exact one
    · have h := one_add_mul_self_le_rpow_one_add (s := ρ - 1) (by linarith) (p := 5 / 2) (by norm_num)
      have e5 : (1 + (ρ - 1)) ^ (5 / 2 : ℝ) = r ^ 5 := by
        rw [show 1 + (ρ - 1) = r ^ 2 by rw [hr]; ring, ← rpow_natCast r 2, ← rpow_mul r0.le,
          ← rpow_natCast r 5]
        norm_num
      rw [e5] at h
      rw [hβ, one_div, inv_inv]
      linarith
  set s := ρ * W with hsd
  have s0 : 0 < s := by linarith
  constructor
  · have id : (β * ν - 1) ^ 2 / (β * ν) = (β - 1) ^ 2 / β + (ν - 1) * (β - 1 / (β * ν)) := by
      field_simp; ring
    have gain : 2 * (ρ - 1) ^ 2 * W = 2 * (ρ - 1) ^ 2 / ρ * s := by
      rw [hsd]; field_simp
    have rest : 43 / 20 * (β * ν) + 5 / 2 * (s * (ν - 1) * (β - 1 / (β * ν)))
        ≤ 27 / 10 + 2 * (ρ - 1) ^ 2 * W := by
      have inv : 95 / 96 / β ≤ 1 / (β * ν) := by
        rw [div_le_div_iff₀ β0 α0]
        linarith
      have sν0 : 0 ≤ s * (ν - 1) := mul_nonneg s0.le (by linarith)
      have W0 : 0 ≤ 2 * (ρ - 1) ^ 2 * W := mul_nonneg (by positivity) (by linarith)
      have w40 := mul_le_mul_of_nonneg_left hW (show 0 ≤ 2 * (ρ - 1) ^ 2 by positivity)
      rcases le_or_gt ρ 1 with hρ | hρ
      · have β1 : 1 ≤ β := by
          have : r ≤ 1 := by
            have : r ^ 2 ≤ 1 ^ 2 := by rw [hr]; linarith
            exact (abs_le_of_sq_le_sq' this zero_le_one).2
          rw [hβ, one_le_inv₀ (pow_pos r0 5)]
          exact pow_le_one₀ r0.le this
        have pos : 0 ≤ β - 95 / 96 / β := by
          have : 95 / 96 / β ≤ 1 := (div_le_one β0).2 (by linarith)
          linarith
        have t : s * (ν - 1) * (β - 1 / (β * ν)) ≤ 24 / 95 * (β - 95 / 96 / β) := by
          refine (mul_le_mul_of_nonneg_left (show β - 1 / (β * ν) ≤ β - 95 / 96 / β by linarith) sν0).trans ?_
          exact mul_le_mul_of_nonneg_right hsν pos
        obtain ⟨up, low⟩ := quad hρ
        have e : 43 / 20 * (β * (96 / 95)) + 5 / 2 * (24 / 95 * (β - 95 / 96 / β))
            ≤ 2.8043 * β - 0.625 * (1 / β) := by
          have e1 : 5 / 2 * (24 / 95 * (β - 95 / 96 / β)) = 12 / 19 * β - 0.625 * (1 / β) := by
            field_simp; ring
          rw [e1]; norm_num; linarith
        -- one quadratic with negative discriminant
        have need : 2.8043 * β - 0.625 * (1 / β) ≤ 27 / 10 + 80 * (1 - ρ) ^ 2 := by
          norm_num at up low ⊢
          nlinarith [sq_nonneg (1 - ρ - 0.0825)]
        have sq : 80 * (1 - ρ) ^ 2 = 40 * (2 * (ρ - 1) ^ 2) := by ring
        linarith
      · have β1 : β ≤ 1 := by
          have : 1 ≤ r := by
            have : 1 ^ 2 ≤ r ^ 2 := by rw [hr]; linarith
            exact (abs_le_of_sq_le_sq' this r0.le).2
          rw [hβ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
        have t : s * (ν - 1) * (β - 1 / (β * ν)) ≤ 24 / 95 * (1 / 96) := by
          have u : β - 1 / (β * ν) ≤ 1 / 96 := by
            have h1 : 95 / 96 ≤ 95 / 96 / β := by
              rw [le_div_iff₀ β0]; linarith
            linarith
          refine (mul_le_mul_of_nonneg_left u sν0).trans ?_
          exact mul_le_mul_of_nonneg_right hsν (by norm_num)
        linarith
    have key : 5 / 2 * (β * ν - 1) ^ 2 / (β * ν) ≤ 18 * (ρ - 1) ^ 2 / ρ + 5 / 2 * ((ν - 1) * (β - 1 / (β * ν))) := by
      have e : 5 / 2 * (β * ν - 1) ^ 2 / (β * ν) = 5 / 2 * ((β * ν - 1) ^ 2 / (β * ν)) := by ring
      have e2 : 18 * (ρ - 1) ^ 2 / ρ = 5 / 2 * (36 / 5 * (ρ - 1) ^ 2 / ρ) := by ring
      rw [e, id, e2]; linarith
    have last : 5 / 2 * ((ν - 1) * (β - 1 / (β * ν))) + 43 / 20 * (β * ν) / s ≤ 27 / 10 / s + 2 * (ρ - 1) ^ 2 / ρ := by
      have h := div_le_div_of_nonneg_right rest s0.le
      have e1 : (43 / 20 * (β * ν) + 5 / 2 * (s * (ν - 1) * (β - 1 / (β * ν)))) / s
          = 5 / 2 * ((ν - 1) * (β - 1 / (β * ν))) + 43 / 20 * (β * ν) / s := by
        field_simp; ring
      have e2 : (27 / 10 + 2 * (ρ - 1) ^ 2 * W) / s = 27 / 10 / s + 2 * (ρ - 1) ^ 2 / ρ := by
        rw [gain]; field_simp
      linarith
    have e : 20 * (ρ - 1) ^ 2 / ρ = 18 * (ρ - 1) ^ 2 / ρ + 2 * (ρ - 1) ^ 2 / ρ := by ring
    linarith
  · intro big
    have β1 : 1.23 ≤ β := by norm_num; linarith
    have ρ1 : ρ ≤ 1 := by
      by_contra h
      push Not at h
      have : 1 ≤ r := by
        have : 1 ^ 2 ≤ r ^ 2 := by rw [hr]; linarith
        exact (abs_le_of_sq_le_sq' this r0.le).2
      have : β ≤ 1 := by rw [hβ]; exact inv_le_one_of_one_le₀ (one_le_pow₀ this)
      norm_num at β1; linarith
    have up := (quad ρ1).1
    have d0 : 20 * (ρ - 1) ^ 2 ≤ 20 * (ρ - 1) ^ 2 / ρ := by
      rw [le_div_iff₀ ρ0]; exact mul_le_of_le_one_right (by positivity) ρ1
    set M := max 0 (0.9565 * β - 2.7) with hM
    have M0 : 0 ≤ M := le_max_left _ _
    have M1 : 0.9565 * β - 2.7 ≤ M := le_max_right _ _
    -- two quadratics with negative discriminant
    have n : 0.9095 * β + M / 24 ≤ 9 / 8 + 20 * (ρ - 1) ^ 2 := by
      have sq : (ρ - 1) ^ 2 = (1 - ρ) ^ 2 := by ring
      rw [sq]
      rcases le_total (0.9565 * β - 2.7) 0 with m | m
      · rw [hM, max_eq_left m]
        norm_num at up ⊢
        nlinarith [sq_nonneg (1 - ρ - 0.104)]
      · rw [hM, max_eq_right m]
        norm_num at up ⊢
        nlinarith [sq_nonneg (1 - ρ - 0.113)]
    have t1 : 0.9462 * (β * ν) / s ≤ 27 / 10 / s + M / 24 := by
      have a : 0.9462 * (β * ν) ≤ 27 / 10 + M := by norm_num at M1 ⊢; linarith
      have b := div_le_div_of_nonneg_right a s0.le
      have c : M / s ≤ M / 24 := div_le_div_of_nonneg_left M0 (by norm_num) hs
      have e : (27 / 10 + M) / s = 27 / 10 / s + M / s := by ring
      linarith
    have t2 : 9 / 10 * (β * ν) ≤ 0.9095 * β := by norm_num; linarith
    linarith

/-- The inequality in the variable `y = 1 - z² + γz/σ`, for `ρ` in the window. -/
lemma window_y {s σ γ z gg α D y : ℝ} (s24 : 24 ≤ s) (σ0 : 0 < σ) (σ2 : σ ^ 2 = s) (γ1 : |γ| ≤ 1)
    (gg0 : 0 ≤ gg)
    (llt : |gg - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))| ≤ 0.841 / s)
    (hy : y = 1 - z ^ 2 + γ * z / σ) (α0 : 0 < α) (α4 : α ≤ 3.64) (gain0 : 0 ≤ D)
    (ai1 : 5 / 2 * (α - 1) ^ 2 / α + 43 / 20 * α / s ≤ 27 / 10 / s + D)
    (ai2 : 5 / 4 < α → 9 / 10 * α + 0.9462 * α / s ≤ 9 / 8 + 27 / 10 / s + D) :
    -(27 / 10 / s + D) ≤ y * (α * gg - 1) := by
  have s0 : 0 < s := by linarith
  have four : 0 ≤ 27 / 10 / s := div_nonneg (by norm_num) s0.le
  rcases le_or_gt (-1) y with A | B
  · have hc := core s24 σ0 σ2 γ1 llt (hy ▸ A)
    rw [← hy] at hc
    have h1 := mul_le_mul_of_nonneg_left hc α0.le
    have sq : -(5 / 2 * (α - 1) ^ 2 / α) ≤ α * (y ^ 2 / 10) + (α - 1) * y := by
      have e : α * (y ^ 2 / 10) + (α - 1) * y + 5 / 2 * (α - 1) ^ 2 / α
          = (α * y + 5 * (α - 1)) ^ 2 / (10 * α) := by field_simp; ring
      have : 0 ≤ (α * y + 5 * (α - 1)) ^ 2 / (10 * α) := div_nonneg (sq_nonneg _) (by linarith)
      linarith
    have e : y * (α * gg - 1) = α * (y * (gg - 1)) + (α - 1) * y := by ring
    have e2 : α * (y ^ 2 / 10 - 43 / 20 / s) = α * (y ^ 2 / 10) - 43 / 20 * α / s := by ring
    linarith
  · have ho := outer s24 σ0 σ2 γ1 llt (hy ▸ B)
    rw [← hy] at ho
    set h := exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ)) with hh
    rcases le_or_gt α (5 / 4) with small | big
    · have : α * gg ≤ 1 := by
        have := mul_le_mul small ho.1 gg0 (by norm_num : (0 : ℝ) ≤ 5 / 4)
        linarith
      have : 0 ≤ y * (α * gg - 1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
      linarith
    · have a2 := ai2 big
      have ny : 0 ≤ -y := by linarith
      have e1 : y * (α * gg - 1) = -y - α * -y * gg := by ring
      have p0 : 0 ≤ 0.9462 * α / s := div_nonneg (mul_nonneg (by norm_num) α0.le) s0.le
      rcases le_total (-y) (9 / 8) with Y | Y
      · -- `|y| ≤ 9/8`: `g ≤ 4/5`
        have t := mul_le_mul_of_nonneg_left ho.1 (mul_nonneg α0.le ny)
        have u : -y * (4 / 5 * α - 1) ≤ 9 / 8 * (4 / 5 * α - 1) :=
          mul_le_mul_of_nonneg_right Y (by linarith)
        rw [e1]
        linarith
      · have err := (abs_le.1 llt).2
        have gh : gg ≤ h + 0.841 / s := by linarith
        have t1 := mul_le_mul_of_nonneg_left gh (mul_nonneg α0.le ny)
        have t2 := mul_le_mul_of_nonneg_left ho.2 α0.le
        have e : α * (0.841 / s) = α * 0.841 / s := by ring
        have c1 : α * (0.841 / s) ≤ 1 := by
          rw [e, div_le_one s0]; norm_num at α4 ⊢; linarith
        have t3 := mul_le_mul_of_nonneg_left Y (show 0 ≤ 1 - α * (0.841 / s) by linarith)
        have e2 : α * -y * (h + 0.841 / s) = α * (-y * h) + (α * (0.841 / s)) * -y := by ring
        have e3 : 9 / 8 * (α * (0.841 / s)) ≤ 0.9462 * α / s := by
          have : 9 / 8 * (α * (0.841 / s)) = 9 / 8 * 0.841 * α / s := by ring
          rw [this]
          exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by norm_num) α0.le) s0.le
        rw [e1]
        linarith

/-- To the right of the window (`α ≤ 1`) the two window lemmas give the negative side at once. -/
lemma right_low {s σ γ z gg α y : ℝ} (s24 : 24 ≤ s) (σ0 : 0 < σ) (σ2 : σ ^ 2 = s) (γ1 : |γ| ≤ 1)
    (gg0 : 0 ≤ gg)
    (llt : |gg - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))| ≤ 0.841 / s)
    (hy : y = 1 - z ^ 2 + γ * z / σ) (α0 : 0 < α) (α1 : α ≤ 1) (yn : y ≤ 0) :
    -(27 / 10 / s) ≤ y * (α * gg - 1) := by
  have s0 : 0 < s := by linarith
  have four : 0 ≤ 27 / 10 / s := div_nonneg (by norm_num) s0.le
  rcases le_or_gt (-1) y with A | B
  · have hc := core s24 σ0 σ2 γ1 llt (hy ▸ A)
    rw [← hy] at hc
    have h1 := mul_le_mul_of_nonneg_left hc α0.le
    have h2 : 0 ≤ (α - 1) * y := mul_nonneg_of_nonpos_of_nonpos (by linarith) yn
    have h3 : 0 ≤ α * (y ^ 2 / 10) := by positivity
    have e : y * (α * gg - 1) = α * (y * (gg - 1)) + (α - 1) * y := by ring
    have e2 : α * (y ^ 2 / 10 - 43 / 20 / s) = α * (y ^ 2 / 10) - α * (43 / 20 / s) := by ring
    have c : 43 / 20 / s ≤ 27 / 10 / s := div_le_div_of_nonneg_right (by norm_num) s0.le
    have c0 : 0 ≤ 43 / 20 / s := div_nonneg (by norm_num) s0.le
    have h4 : α * (43 / 20 / s) ≤ 43 / 20 / s := mul_le_of_le_one_left c0 α1
    linarith
  · have ho := (outer s24 σ0 σ2 γ1 llt (hy ▸ B)).1
    have : α * gg ≤ 1 := (mul_le_mul α1 ho gg0 zero_le_one).trans (by norm_num)
    have : 0 ≤ y * (α * gg - 1) := mul_nonneg_of_nonpos_of_nonpos yn (by linarith)
    linarith

set_option maxHeartbeats 2000000 in
/-- **[6.2] Pointwise minorant.** `W′ = κ(X+2) ≥ 40`, `L = √(2πe)·W′^{5/2}`, `1/4 ≤ ρ₀ ≤ 3/5`, `Γ ≥ 20`, `Γ ≥ 30` if
`ρ₀ < 3/5`, `c(X+2) ≥ Γ`.  Then for all integers `m ≥ 0` and `d`:
`L·K(m,d) ≥ κm + 2κ - e² - (1-2q)e - cκ(m-X)² - (L+W′)·t^{m+2-ρ₀(X+2)} - 27/10`.
(Lean writes the first four terms as `κ(m+2) - e₁² + (1-2q)e₁` with `e₁ = (d+1) - (m+2)q`, which is the same.)
**The pointwise inequality.**  `W′ = q(1-q)(X+2) ≥ 40`.  A split `ρ₀ ∈ [1/4, 3/5]` and a width constant
`Γ ≥ 20`, with `Γ ≥ 30` when `ρ₀ < 3/5`, and `c(X+2) ≥ Γ`.  Then
`L K(m,d) ≥ Q - cκ(m-X)² - (L+W′) t^{m+2-ρ₀(X+2)} - 27/10`, where `Q = κ(m+2) - u² + (1-2q)u`. -/
theorem pointwise {q X c ρ₀ Γ : ℝ} (hq0 : 0 < q) (hq1 : q < 1)
    (hW : 40 ≤ q * (1 - q) * (X + 2)) (h14 : 1 / 4 ≤ ρ₀) (h35 : ρ₀ ≤ 3 / 5) (h20 : 20 ≤ Γ)
    (h30 : ρ₀ < 3 / 5 → 30 ≤ Γ) (hΓ : Γ ≤ c * (X + 2)) (m : ℕ) (d : ℤ) :
    q * (1 - q) * ((m : ℝ) + 2) - (((d : ℝ) + 1) - ((m : ℝ) + 2) * q) ^ 2
        + (1 - 2 * q) * (((d : ℝ) + 1) - ((m : ℝ) + 2) * q)
        - c * (q * (1 - q)) * ((m : ℝ) - X) ^ 2
        - (Lam (q * (1 - q) * (X + 2)) + q * (1 - q) * (X + 2))
            * (1 - q) ^ ((m : ℝ) + 2 - ρ₀ * (X + 2)) - 27 / 10
      ≤ Lam (q * (1 - q) * (X + 2)) * K q m d := by
  have hc : 20 ≤ c * (X + 2) := h20.trans hΓ
  set κ := q * (1 - q) with hκ
  set N := X + 2 with hN
  set W := κ * N with hWd
  set u := ((d : ℝ) + 1) - ((m : ℝ) + 2) * q with hu
  set γ := 1 - 2 * q with hγ
  set n := (m : ℝ) + 2 with hn
  set Q := κ * n - u ^ 2 + γ * u with hQ
  have h1q : 0 < 1 - q := by linarith
  have κ0 : 0 < κ := mul_pos hq0 h1q
  have κ4 : κ ≤ 1 / 4 := by rw [hκ]; exact kappa_le q
  have W0 : 0 < W := by linarith
  have N0 : 0 < N := by
    by_contra h
    have : κ * N ≤ 0 := mul_nonpos_of_nonneg_of_nonpos κ0.le (by linarith)
    linarith
  have γ1 : |γ| ≤ 1 := by rw [hγ, abs_le]; constructor <;> linarith
  have n2 : 2 ≤ n := by have : (0 : ℝ) ≤ m := m.cast_nonneg; linarith
  have n0 : 0 < n := by linarith
  have n1 : 0 < n - 1 := by linarith
  set ρ := n / N with hρ
  have ρ0 : 0 < ρ := div_pos n0 N0
  have nρ : n = ρ * N := by rw [hρ]; field_simp
  have mX : (m : ℝ) - X = (ρ - 1) * N := by
    have : (m : ℝ) - X = n - N := by rw [hn, hN]; ring
    rw [this, nρ]; ring
  have D : 20 * W * (ρ - 1) ^ 2 ≤ c * κ * ((m : ℝ) - X) ^ 2 := by
    have e : c * κ * ((m : ℝ) - X) ^ 2 = c * N * (W * (ρ - 1) ^ 2) := by rw [mX, hWd]; ring
    have := mul_le_mul_of_nonneg_right hc (show 0 ≤ W * (ρ - 1) ^ 2 by positivity)
    rw [e]; linarith
  have D0 : 0 ≤ c * κ * ((m : ℝ) - X) ^ 2 := le_trans (by positivity) D
  have Lnn : 0 ≤ Lam W := by unfold Lam; positivity
  set J := (Lam W + W) * (1 - q) ^ (n - ρ₀ * N) with hJ
  have J0 : 0 ≤ J := mul_nonneg (by linarith) (rpow_nonneg h1q.le _)
  -- the identity
  have ident : κ ^ 2 * (n * (n - 1)) * K q m d = bin q (m + 2) (d + 1) * Q := by
    have h := FPL.Coin.K_identity q m d
    have e : n * (n - 1) = ((m : ℝ) + 2) * ((m : ℝ) + 1) := by rw [hn]; ring
    rw [e]
    exact h
  have b0 := FPL.Coin.bin_nonneg hq0.le hq1.le (m + 2) (d + 1)
  have den : 0 < κ ^ 2 * (n * (n - 1)) := mul_pos (pow_pos κ0 2) (mul_pos n0 n1)
  have Qle : Q ≤ κ * n + 1 / 4 := by
    have h1 : γ ^ 2 ≤ 1 := by
      have := abs_le.1 γ1; nlinarith [this.1, this.2]
    rw [hQ]; nlinarith [sq_nonneg (u - γ / 2)]
  have κn : κ * n = ρ * W := by rw [nρ, hWd]; ring
  have goal : Q - c * κ * ((m : ℝ) - X) ^ 2 - J - 27 / 10 ≤ Lam W * K q m d := by
    rcases lt_or_ge ρ ρ₀ with few | some
    · -- few coins
      have nN : n - ρ₀ * N ≤ 0 := by
        have := mul_lt_mul_of_pos_right few N0
        rw [← nρ] at this; linarith
      have J1 : Lam W + W ≤ J :=
        le_mul_of_one_le_right (by linarith) (one_le_rpow_of_pos_of_le_one_of_nonpos h1q (by linarith) nN)
      have K1 : Lam W * (-1) ≤ Lam W * K q m d :=
        mul_le_mul_of_nonneg_left (FPL.Coin.neg_one_le_K hq0.le hq1.le m d) Lnn
      have : ρ * W ≤ 3 / 5 * W := mul_le_mul_of_nonneg_right (few.le.trans h35) W0.le
      linarith
    rcases lt_or_ge ρ (3 / 5) with mid | many
    · -- between the split and `3/5`: only for `ρ₀ < 3/5`, so `Γ ≥ 30`
      have few' : ρ₀ < 3 / 5 := lt_of_le_of_lt some mid
      have lo : 1 / 4 ≤ ρ := h14.trans some
      have D30 : 30 * W * (ρ - 1) ^ 2 ≤ c * κ * ((m : ℝ) - X) ^ 2 := by
        have e : c * κ * ((m : ℝ) - X) ^ 2 = c * N * (W * (ρ - 1) ^ 2) := by rw [mX, hWd]; ring
        have := mul_le_mul_of_nonneg_right ((h30 few').trans hΓ) (show 0 ≤ W * (ρ - 1) ^ 2 by positivity)
        rw [e]; linarith
      have gain : ρ ≤ 30 * (ρ - 1) ^ 2 := by
        have : 4 / 25 ≤ (ρ - 1) ^ 2 := by nlinarith
        linarith
      rcases le_or_gt 0 Q with Qp | Qn
      · have K0 : 0 ≤ K q m d := by
          have : 0 ≤ κ ^ 2 * (n * (n - 1)) * K q m d := by rw [ident]; exact mul_nonneg b0 Qp
          exact nonneg_of_mul_nonneg_right this den
        have : ρ * W ≤ 30 * (ρ - 1) ^ 2 * W := mul_le_mul_of_nonneg_right gain W0.le
        have := mul_nonneg Lnn K0
        linarith
      · have K0 : K q m d ≤ 0 := by
          have : κ ^ 2 * (n * (n - 1)) * K q m d ≤ 0 := by
            rw [ident]; exact mul_nonpos_of_nonneg_of_nonpos b0 Qn.le
          exact nonpos_of_mul_nonpos_right this den
        set v := ρ - 1 / 80 with hv
        have v0 : 0 < v := by rw [hv]; linarith
        have lam : W * v ≤ κ * m := by
          have e : κ * m = ρ * W - 2 * κ := by
            have : κ * m = κ * n - 2 * κ := by rw [hn]; ring
            rw [this, κn]
          rw [e, hv]; nlinarith
        have lam9 : 9 ≤ κ * m := by
          have : 40 * (1 / 4 - 1 / 80) ≤ W * v :=
            mul_le_mul hW (by rw [hv]; linarith) (by norm_num) W0.le
          linarith
        have kb := abs_K_le hq0 hq1 m d (by rw [← hκ]; exact lam9)
        rw [← hκ, abs_of_nonpos K0] at kb
        have sW : 0 < √W := sqrt_pos.2 W0
        have sv : 0 < √v := sqrt_pos.2 v0
        have low : W * √W * (v * √v) ≤ κ * m * √(κ * m) := by
          have e : W * √W * (v * √v) = W * v * √(W * v) := by rw [sqrt_mul W0.le]; ring
          rw [e]
          exact mul_le_mul lam (sqrt_le_sqrt lam) (sqrt_nonneg _) (by linarith)
        have kb' : -K q m d ≤ 11 / 25 / (W * √W * (v * √v)) :=
          kb.trans (div_le_div_of_nonneg_left (by norm_num)
            (mul_pos (mul_pos W0 sW) (mul_pos v0 sv)) low)
        have c2 : √(2 * π * exp 1) ≤ 4.133 := by
          rw [sqrt_le_left (by norm_num)]
          have a := pi_lt_d4
          have b := exp_one_lt_d9
          have : π * exp 1 ≤ 3.1416 * 2.7182818286 :=
            mul_le_mul a.le b.le (exp_pos _).le (by norm_num)
          norm_num at this ⊢; linarith
        have LK : Lam W * -K q m d ≤ 1.82 * W / (v * √v) := by
          refine (mul_le_mul_of_nonneg_left kb' Lnn).trans ?_
          unfold Lam
          have e : √(2 * π * exp 1) * (W ^ 2 * √W) * (11 / 25 / (W * √W * (v * √v)))
              = (√(2 * π * exp 1) * (11 / 25)) * W / (v * √v) := by field_simp
          rw [e]
          refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ W0.le) (mul_pos v0 sv).le
          norm_num at c2 ⊢; linarith
        have fp := far_end lo mid.le
        rw [← hv] at fp
        have : 1.82 * W / (v * √v) ≤ 30 * (ρ - 1) ^ 2 * W := by
          rw [div_le_iff₀ (mul_pos v0 sv)]
          have := mul_le_mul_of_nonneg_right fp W0.le
          linarith
        linarith
    have w1 := many
    · -- from `3/5` on
      set s := ρ * W with hs
      have s24 : 24 ≤ s := by
        have : 3 / 5 * 40 ≤ ρ * W := mul_le_mul w1 hW (by norm_num) ρ0.le
        linarith
      have s0 : 0 < s := by linarith
      set σ := √s with hσ
      have σ0 : 0 < σ := sqrt_pos.2 s0
      have σ2 : σ ^ 2 = s := sq_sqrt s0.le
      set z := u / σ with hz
      have uz : u = z * σ := by rw [hz]; field_simp
      -- the normalised weight
      set gg := √(2 * π * exp 1) * σ * bin q (m + 2) (d + 1) with hgg
      have gg0 : 0 ≤ gg := by rw [hgg]; positivity
      have llt : |gg - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))| ≤ 0.841 / s := by
        have ns : ((m + 2 : ℕ) : ℝ) * (q * (1 - q)) = s := by
          push_cast; rw [← hn, ← hκ, mul_comm, κn]
        have uj : ((d + 1 : ℤ) : ℝ) - ((m + 2 : ℕ) : ℝ) * q = u := by push_cast; rw [hu, hn]
        have h := local_limit hq0 hq1 (m + 2) (d + 1) (by rw [ns]; exact s24)
        rw [ns, uj, ← hσ, ← hz, ← hγ] at h
        have se : √(exp 1) = exp (1 / 2) := by rw [sqrt_eq_rpow, ← exp_one_rpow (1 / 2)]
        have split : √(2 * π * exp 1) = exp (1 / 2) * √(2 * π) := by
          rw [sqrt_mul (by positivity), se, mul_comm]
        have eexp : exp ((1 - z ^ 2) / 2) = exp (1 / 2) * exp (-(z ^ 2) / 2) := by
          rw [← exp_add]; congr 1; ring
        have diff : gg - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))
            = exp (1 / 2) * (√(2 * π) * σ * bin q (m + 2) (d + 1)
              - exp (-(z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))) := by
          rw [hgg, split, eexp]; ring
        rw [diff, abs_mul, abs_of_pos (exp_pos _)]
        have e12 : exp (1 / 2 : ℝ) ≤ 1.6488 := by
          have h2 : exp (1 / 2 : ℝ) ^ 2 = exp 1 := by rw [← exp_nat_mul]; norm_num
          have a := exp_one_lt_d9
          have b := (exp_pos (1 / 2 : ℝ)).le
          nlinarith
        refine (mul_le_mul e12 h (abs_nonneg _) (by norm_num)).trans ?_
        have e : (1.6488 : ℝ) * (51 / 100 / s) = 1.6488 * (51 / 100) / s := by ring
        rw [e]
        exact div_le_div_of_nonneg_right (by norm_num) s0.le
      set ν := n / (n - 1) with hν
      set r := √ρ with hr
      have r0 : 0 < r := sqrt_pos.2 ρ0
      have r2 : r ^ 2 = ρ := sq_sqrt ρ0.le
      set β := (r ^ 5)⁻¹ with hβ
      set α := β * ν with hα
      have β0 : 0 < β := by rw [hβ]; positivity
      have n96 : 4 * s ≤ n := by
        have h := mul_le_mul_of_nonneg_left κ4 n0.le
        have : n * κ = s := by rw [mul_comm, κn]
        linarith
      have ν1 : 1 ≤ ν := by rw [hν, le_div_iff₀ n1]; linarith
      have ν2 : ν ≤ 96 / 95 := by rw [hν, div_le_iff₀ n1]; linarith
      have sν : ρ * W * (ν - 1) ≤ 24 / 95 := by
        have e : ν - 1 = 1 / (n - 1) := by rw [hν]; field_simp; ring
        rw [← hs, e, mul_one_div, div_le_iff₀ n1]
        linarith
      have α0 : 0 < α := mul_pos β0 (by linarith)
      -- `L K = α g y`
      set y := 1 - z ^ 2 + γ * z / σ with hy
      have Qsy : Q = s * y := by
        have h1 : κ * n = σ ^ 2 := by rw [σ2, κn]
        rw [hQ, h1, hy, uz, ← σ2]; field_simp
      have LKe : Lam W * K q m d = α * gg * Q := by
        have Kv : K q m d = bin q (m + 2) (d + 1) * Q / (κ ^ 2 * (n * (n - 1))) := by
          rw [eq_div_iff den.ne', mul_comm]; exact ident
        have Wr : W = σ ^ 2 / r ^ 2 := by
          rw [σ2, r2, hs]; field_simp
        have sW : √W = σ / r := by
          rw [Wr, ← div_pow, sqrt_sq (div_nonneg σ0.le r0.le)]
        have nk : n = σ ^ 2 / κ := by
          rw [σ2, eq_div_iff κ0.ne', mul_comm, κn]
        have L1 : Lam W = √(2 * π * exp 1) * (σ ^ 5 / r ^ 5) := by
          unfold Lam
          rw [sW, Wr]; field_simp
        have n1' : σ ^ 2 - κ ≠ 0 := by
          have h : n - 1 = (σ ^ 2 - κ) / κ := by rw [nk]; field_simp
          intro hz0
          rw [hz0, zero_div] at h
          linarith
        rw [Kv, hα, hβ, hν, hgg, L1, nk]
        field_simp
      rw [LKe]
      have gain : 20 * (ρ - 1) ^ 2 * W = 20 * (ρ - 1) ^ 2 / ρ * s := by rw [hs]; field_simp
      have gain0 : 0 ≤ 20 * (ρ - 1) ^ 2 * W := by positivity
      have e1 : s * (y * (α * gg - 1)) = α * gg * Q - Q := by rw [Qsy]; ring
      rcases le_or_gt ρ (5 / 4) with w2 | w2
      · -- the window
        have ai := alpha_window (ρ := ρ) (W := W) (ν := ν) (β := β) (r := r) r2 r0 hβ w1 w2 hW s24 ν1 ν2 sν
        rw [← hs, ← hα] at ai
        have rl : 0.7745 ≤ r := by
          refine le_sqrt_of_sq_le ?_; norm_num; linarith
        have b6 : β ≤ 18 / 5 := by
          have p := pow_le_pow_left₀ (by norm_num) rl 5
          rw [hβ, inv_le_iff_one_le_mul₀ (pow_pos r0 5)]
          have : (1 : ℝ) ≤ 18 / 5 * 0.7745 ^ 5 := by norm_num
          exact this.trans (mul_le_mul_of_nonneg_left p (by norm_num))
        have α4 : α ≤ 3.64 := by
          have := mul_le_mul b6 ν2 (by linarith) (by norm_num : (0 : ℝ) ≤ 18 / 5)
          rw [hα]; exact this.trans (by norm_num)
        have core' := window_y s24 σ0 σ2 γ1 gg0 llt hy α0 α4 (div_nonneg (by positivity) ρ0.le) ai.1 ai.2
        have fin := mul_le_mul_of_nonneg_left core' s0.le
        have e2 : s * -(27 / 10 / s + 20 * (ρ - 1) ^ 2 / ρ) = -(27 / 10) - 20 * (ρ - 1) ^ 2 / ρ * s := by
          field_simp; ring
        linarith
      · rcases le_or_gt y 0 with yn | yp
        · -- many coins, negative side
          have β1 : β ≤ 0.6 := by
            have h := beta_le r2 r0 (5 / 4) 1.118 0.6 w2.le (by norm_num) (by norm_num) (by norm_num) (by norm_num)
            rw [hβ]; exact h
          have α1 : α ≤ 1 := by
            have := mul_le_mul β1 ν2 (by linarith) (by norm_num : (0 : ℝ) ≤ 0.6)
            rw [hα]; exact this.trans (by norm_num)
          have core' := right_low s24 σ0 σ2 γ1 gg0 llt hy α0 α1 yn
          have fin := mul_le_mul_of_nonneg_left core' s0.le
          have e2 : s * -(27 / 10 / s) = -(27 / 10) := by field_simp
          linarith
        · -- many coins, positive side: the right side is negative
          have Qp : 0 ≤ Q := by rw [Qsy]; exact mul_nonneg s0.le yp.le
          have pos : 0 ≤ α * gg * Q := mul_nonneg (mul_nonneg α0.le gg0) Qp
          have g2 : ρ ≤ 20 * (ρ - 1) ^ 2 := by
            linarith only [mul_nonneg (show (0 : ℝ) ≤ ρ - 5 / 4 by linarith only [w2])
              (show (0 : ℝ) ≤ ρ - 4 / 5 by linarith only [w2])]
          have := mul_le_mul_of_nonneg_right g2 W0.le
          linarith
  linarith

end FPL.Coin

#print axioms FPL.Coin.abs_K_le
#print axioms FPL.Coin.pointwise
