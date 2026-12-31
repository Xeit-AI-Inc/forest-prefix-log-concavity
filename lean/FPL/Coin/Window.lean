import Mathlib

/-!
# 6.2: the one-variable inequalities of the central window

`s = σ² ≥ 24`, `w = 1 - z²`, `p = γz/σ`, `y = w + p`, and `h = e^{w/2} (1 - p(2+w)/6)` is the normalised weight of the
local limit law.  `g` is the true normalised weight, within `0.841/s` of `h`.

S is claimed, not established.
-/

namespace FPL.Coin

open Real

/-- `e^{w/2} - 1 ≤ (7/20) w` for `w ∈ [-3/2, 0]` (the chord of `exp`). -/
lemma exp_half_chord {w : ℝ} (h1 : -(3 / 2) ≤ w) (h2 : w ≤ 0) : exp (w / 2) ≤ 1 + 7 / 20 * w := by
  have c := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-(3 / 4) : ℝ))
    (show (0 : ℝ) ≤ 1 + 2 * w / 3 by linarith) (show (0 : ℝ) ≤ -(2 * w / 3) by linarith) (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one] at c
  rw [show -(2 * w / 3) * -(3 / 4) = w / 2 by ring] at c
  have e : exp (-(3 / 4) : ℝ) ≤ 19 / 40 := by
    have a : (40 / 19 : ℝ) ≤ exp (3 / 4) := by
      have := sum_le_exp_of_nonneg (x := (3 / 4 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    rw [exp_neg]
    refine (inv_anti₀ (by norm_num) a).trans (by norm_num)
  have := mul_le_mul_of_nonneg_left e (show 0 ≤ -(2 * w / 3) by linarith)
  linarith

lemma Fa {w : ℝ} (h1 : -(3 / 2) ≤ w) (_h2 : w ≤ 1) : 7 / 20 * w ^ 2 ≤ w * (exp (w / 2) - 1) := by
  rcases le_total w 0 with h | h
  · have := exp_half_chord h1 h
    have := mul_le_mul_of_nonpos_left (show exp (w / 2) - 1 ≤ 7 / 20 * w by linarith) h
    nlinarith
  · have := add_one_le_exp (w / 2)
    have := mul_le_mul_of_nonneg_left (show w / 2 ≤ exp (w / 2) - 1 by linarith) h
    nlinarith [sq_nonneg w]

/-- The coefficient of the cross term. -/
noncomputable def Fw (w : ℝ) : ℝ := exp (w / 2) * (6 - 2 * w - w ^ 2) / 6 - 1

lemma hasDerivAt_Fw (w : ℝ) : HasDerivAt Fw (exp (w / 2) * (2 - 6 * w - w ^ 2) / 12) w := by
  have h1 := ((hasDerivAt_id w).div_const 2).exp
  have h2 := (((hasDerivAt_id w).const_mul 2).const_sub 6).sub (hasDerivAt_pow 2 w)
  have h := ((h1.mul h2).div_const 6).sub_const 1
  refine h.congr_deriv ?_
  simp only [id_eq, Pi.sub_apply]; push_cast; ring

lemma Fw_zero : Fw 0 = 0 := by simp [Fw]

lemma Fw_abs {w : ℝ} (h1 : -(3 / 2) ≤ w) (h2 : w ≤ 1) : |Fw w| ≤ 9 / 25 * |w| := by
  have cont : Continuous Fw := by unfold Fw; fun_prop
  rcases le_total w 0 with h | h
  · have up : Fw w ≤ 0 := by
      have mono : MonotoneOn Fw (Set.Icc (-(3 / 2) : ℝ) 0) := by
        refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) cont.continuousOn
          (fun x _ => (hasDerivAt_Fw x).hasDerivWithinAt) (fun x hx => ?_)
        rw [interior_Icc] at hx
        have : 0 ≤ 2 - 6 * x - x ^ 2 := by nlinarith [hx.1, hx.2]
        exact div_nonneg (mul_nonneg (exp_pos _).le this) (by norm_num)
      have := mono ⟨h1, h⟩ (Set.right_mem_Icc.2 (by norm_num)) h
      rwa [Fw_zero] at this
    have low : 9 / 25 * w ≤ Fw w := by
      have anti : AntitoneOn (fun x => Fw x - 9 / 25 * x) (Set.Icc (-(3 / 2) : ℝ) 0) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (cont.sub (by fun_prop)).continuousOn
          (fun x _ => ((hasDerivAt_Fw x).sub ((hasDerivAt_id x).const_mul (9 / 25))).hasDerivWithinAt)
          (fun x hx => ?_)
        rw [interior_Icc] at hx
        have x1 := hx.1
        have x2 := hx.2
        have e := sum_le_exp_of_nonneg (x := -x / 2) (by linarith) 4
        norm_num [Finset.sum_range_succ, Nat.factorial] at e
        have pos : 0 ≤ 2 - 6 * x - x ^ 2 := by nlinarith
        have key : 2 - 6 * x - x ^ 2 ≤ 108 / 25 * (1 + (-x / 2) + (-x / 2) ^ 2 / 2 + (-x / 2) ^ 3 / 6) := by
          nlinarith [sq_nonneg (x + 5 / 4), sq_nonneg (x + 1), mul_nonneg (sq_nonneg x) (show 0 ≤ -x by linarith),
            mul_nonneg (sq_nonneg (x + 5 / 4)) (show 0 ≤ -x by linarith)]
        have key2 : 2 - 6 * x - x ^ 2 ≤ 108 / 25 * exp (-x / 2) := by
          refine key.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          linarith
        have m := mul_le_mul_of_nonneg_left key2 (exp_pos (x / 2)).le
        have one : exp (x / 2) * exp (-x / 2) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
        have : exp (x / 2) * (108 / 25 * exp (-x / 2)) = 108 / 25 := by
          rw [mul_left_comm, one, mul_one]
        linarith
      have := anti ⟨h1, h⟩ (Set.right_mem_Icc.2 (by norm_num)) h
      simp only [Fw_zero, mul_zero, sub_zero] at this
      linarith
    rw [abs_of_nonpos up, abs_of_nonpos h]; linarith
  · have up : Fw w ≤ w / 6 := by
      have anti : AntitoneOn (fun x => Fw x - x / 6) (Set.Icc (0 : ℝ) 1) := by
        refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
          (cont.sub (by fun_prop)).continuousOn
          (fun x _ => ((hasDerivAt_Fw x).sub ((hasDerivAt_id x).div_const 6)).hasDerivWithinAt)
          (fun x hx => ?_)
        rw [interior_Icc] at hx
        have x1 := hx.1
        have x2 := hx.2
        have e := add_one_le_exp (-(x / 2))
        have key : 2 - 6 * x - x ^ 2 ≤ 2 * exp (-(x / 2)) := by nlinarith
        have m := mul_le_mul_of_nonneg_left key (exp_pos (x / 2)).le
        have one : exp (x / 2) * exp (-(x / 2)) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
        have : exp (x / 2) * (2 * exp (-(x / 2))) = 2 := by rw [mul_left_comm, one, mul_one]
        linarith
      have := anti (Set.left_mem_Icc.2 zero_le_one) ⟨h, h2⟩ h
      simp only [Fw_zero] at this
      linarith
    have low : -(9 / 25 * w) ≤ Fw w := by
      have e := quadratic_le_exp_of_nonneg (x := w / 2) (by linarith)
      have pos : 0 ≤ 6 - 2 * w - w ^ 2 := by nlinarith
      have m := mul_le_mul_of_nonneg_right e pos
      unfold Fw
      have w3 : w ^ 3 ≤ w := by
        have := pow_le_pow_of_le_one h h2 (show 1 ≤ 3 by norm_num); simpa using this
      have w4 : w ^ 4 ≤ w := by
        have := pow_le_pow_of_le_one h h2 (show 1 ≤ 4 by norm_num); simpa using this
      have w2 : w ^ 2 ≤ w := by
        have := pow_le_pow_of_le_one h h2 (show 1 ≤ 2 by norm_num); simpa using this
      nlinarith
    rw [abs_of_nonneg h, abs_le]; exact ⟨by linarith, by linarith⟩

/-- `z² e^{w/2} (2+w) ≤ 2` with `z² = 1 - w`. -/
lemma skew_sq (w : ℝ) : (1 - w) * (exp (w / 2) * (2 + w)) ≤ 2 := by
  have e := add_one_le_exp (-(w / 2))
  have k : (1 - w) * (2 + w) ≤ 2 * exp (-(w / 2)) := by nlinarith [sq_nonneg w]
  have m := mul_le_mul_of_nonneg_left k (exp_pos (w / 2)).le
  have one : exp (w / 2) * exp (-(w / 2)) = 1 := by rw [← exp_add]; ring_nf; exact exp_zero
  have : exp (w / 2) * (2 * exp (-(w / 2))) = 2 := by rw [mul_left_comm, one, mul_one]
  linarith

/-- **W1, case `y ≥ -1`.** The weight crosses `1` where `y` changes sign, with a quadratic gain. -/
lemma core {s σ γ z g : ℝ} (hs : 24 ≤ s) (hσ : 0 < σ) (hσs : σ ^ 2 = s) (hγ : |γ| ≤ 1)
    (hg : |g - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))| ≤ 0.841 / s)
    (hy : -1 ≤ 1 - z ^ 2 + γ * z / σ) :
    (1 - z ^ 2 + γ * z / σ) ^ 2 / 10 - 43 / 20 / s ≤ (1 - z ^ 2 + γ * z / σ) * (g - 1) := by
  set p := γ * z / σ with hp
  set w := 1 - z ^ 2 with hw
  have s0 : 0 < s := by linarith
  have σ48 : (4.89 : ℝ) ≤ σ := by nlinarith
  have γ2 : γ ^ 2 ≤ 1 := by
    have := abs_le.1 hγ; nlinarith [this.1, this.2]
  have p2 : p ^ 2 * s ≤ z ^ 2 := by
    have : p ^ 2 * s = γ ^ 2 * z ^ 2 := by rw [hp, ← hσs]; field_simp
    rw [this]; exact mul_le_of_le_one_left (sq_nonneg z) γ2
  have z2 : z ^ 2 ≤ 2.32 := by
    have pb : p ≤ |z| / σ := by
      refine (le_abs_self p).trans ?_
      rw [hp, abs_div, abs_mul, abs_of_pos hσ]
      exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hγ) hσ.le
    have h1 : z ^ 2 ≤ 2 + |z| / σ := by linarith
    have h2 : |z| / σ ≤ |z| / 4.89 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) σ48
    have h3 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    have h4 := abs_nonneg z
    nlinarith
  have w1 : w ≤ 1 := by rw [hw]; linarith [sq_nonneg z]
  have w32 : -(3 / 2) ≤ w := by rw [hw]; linarith
  have p2' : p ^ 2 ≤ 2.32 / s := by
    rw [le_div_iff₀ s0]; linarith
  set E := exp (w / 2) with hE
  have eh : γ * (z ^ 3 - 3 * z) / (6 * σ) = -(p * (2 + w)) / 6 := by
    rw [hp, hw]; field_simp; ring
  have id1 : (w + p) * (E * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ)) - 1)
      = w * (E - 1) + p * Fw w - p ^ 2 * (E * (2 + w) / 6) := by
    rw [eh]; unfold Fw; rw [← hE]; ring
  have a := Fa w32 w1
  rw [← hE] at a
  have b : -(9 / 25 * (|p| * |w|)) ≤ p * Fw w := by
    have h := mul_le_mul_of_nonneg_left (Fw_abs w32 w1) (abs_nonneg p)
    have h' := neg_abs_le (p * Fw w)
    rw [abs_mul] at h'
    nlinarith
  have c : p ^ 2 * (E * (2 + w) / 6) ≤ 1 / 3 / s := by
    have h0 : 0 ≤ E * (2 + w) := mul_nonneg (exp_pos _).le (by linarith)
    have h1 := skew_sq w
    rw [← hE] at h1
    have h2 := mul_le_mul_of_nonneg_right p2 h0
    have h3 : z ^ 2 = 1 - w := by rw [hw]; ring
    rw [h3] at h2
    rw [le_div_iff₀ s0]
    linarith
  have main : (w + p) ^ 2 / 10 - 0.4136 * p ^ 2 - 1 / 3 / s
      ≤ (w + p) * (E * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ)) - 1) := by
    rw [id1]
    have cross : p * w ≤ |p| * |w| := by rw [← abs_mul]; exact le_abs_self _
    have e1 : |w| ^ 2 = w ^ 2 := sq_abs w
    have e2 : |p| ^ 2 = p ^ 2 := sq_abs p
    have sq := sq_nonneg (|w| / 2 - 14 / 25 * |p|)
    have ex : (|w| / 2 - 14 / 25 * |p|) ^ 2 = w ^ 2 / 4 - 14 / 25 * (|p| * |w|) + 196 / 625 * p ^ 2 := by
      rw [← e1, ← e2]; ring
    rw [ex] at sq
    have ex2 : (w + p) ^ 2 / 10 = w ^ 2 / 10 + p * w / 5 + p ^ 2 / 10 := by ring
    rw [ex2]
    norm_num
    linarith
  have yb : |w + p| ≤ 1.0105 := by
    rw [abs_le]
    refine ⟨by linarith, ?_⟩
    have h : (w + p) ≤ 1 + γ ^ 2 / (4 * s) := by
      have e : 1 + γ ^ 2 / (4 * s) - (w + p) = (z - γ / (2 * σ)) ^ 2 := by
        rw [hw, hp, ← hσs]; field_simp; ring
      have := sq_nonneg (z - γ / (2 * σ))
      linarith
    have : γ ^ 2 / (4 * s) ≤ 1 / (4 * 24) := by
      refine div_le_div₀ zero_le_one γ2 (by norm_num) (by linarith)
    norm_num at this
    linarith
  have err : -(1.0105 * (0.841 / s)) ≤ (w + p) * (g - E * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))) := by
    have h := mul_le_mul yb hg (abs_nonneg _) (by norm_num)
    rw [← abs_mul] at h
    exact neg_le_of_abs_le h
  have split : (w + p) * (g - 1) = (w + p) * (E * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ)) - 1)
      + (w + p) * (g - E * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))) := by ring
  rw [split]
  have tot : 0.4136 * p ^ 2 + 1 / 3 / s + 1.0105 * (0.841 / s) ≤ 43 / 20 / s := by
    have e : 0.4136 * (2.32 / s) + 1 / 3 / s + 1.0105 * (0.841 / s)
        = (0.4136 * 2.32 + 1 / 3 + 1.0105 * 0.841) / s := by ring
    have h : (0.4136 * 2.32 + 1 / 3 + 1.0105 * 0.841) / s ≤ 43 / 20 / s :=
      div_le_div_of_nonneg_right (by norm_num) s0.le
    have h2 : (0.4136 : ℝ) * p ^ 2 ≤ 0.4136 * (2.32 / s) := mul_le_mul_of_nonneg_left p2' (by norm_num)
    linarith
  linarith

lemma quintic {W : ℝ} (h1 : 0.72 ≤ W) (h2 : W ≤ 3) : (1 + W) * (6 + 2 * W - W ^ 2) ^ 2 ≤ 125 := by
  have h0 : 0 ≤ W := by linarith
  have cub : 0 ≤ -W ^ 3 - 0.256 * W ^ 2 + 13.8 * W + 29.6 := by
    nlinarith [mul_nonneg h0 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h2)]
  have := mul_nonneg (sq_nonneg (W - 1.628)) cub
  nlinarith [mul_nonneg h0 (sub_nonneg.2 h2), mul_nonneg (mul_nonneg h0 h0) (sub_nonneg.2 h2), pow_nonneg h0 3]

/-- `0.72 ≤ W ≤ 3`. -/
lemma outer_near {W p : ℝ} (W72 : 0.72 ≤ W) (W3 : W ≤ 3) (p2 : p ^ 2 ≤ (1 + W) / 24) :
    exp (-(W / 2)) * (1 - p * (2 - W) / 6) ≤ 0.764 ∧
      (W - p) * (exp (-(W / 2)) * (1 - p * (2 - W) / 6)) ≤ 9 / 10 := by
  have W0 : 0 ≤ W := by linarith
  have p41 : |p| ≤ 0.41 := by
    refine abs_le_of_sq_le_sq ?_ (by norm_num)
    norm_num; linarith
  have E0 : 0 < exp (-(W / 2)) := exp_pos _
  have small : |p * (2 - W)| ≤ 0.41 * 1.28 := by
    rw [abs_mul]
    refine mul_le_mul p41 ?_ (abs_nonneg _) (by norm_num)
    rw [abs_le]
    constructor
    · norm_num; linarith
    · norm_num; linarith
  have su : p * (2 - W) ≤ 0.5248 := (le_abs_self _).trans (small.trans (by norm_num))
  have sl : -0.5248 ≤ p * (2 - W) := neg_le_of_abs_le (small.trans (by norm_num))
  constructor
  · have a : exp (-(W / 2)) ≤ 0.698 := by
      have b : exp (-(0.36 : ℝ)) ≤ 0.698 := by
        have c : (1.433 : ℝ) ≤ exp 0.36 := by
          have := sum_le_exp_of_nonneg (x := (0.36 : ℝ)) (by norm_num) 5
          norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
          linarith
        rw [exp_neg]
        exact (inv_anti₀ (by norm_num) c).trans (by norm_num)
      refine (exp_le_exp.2 ?_).trans b
      norm_num at W72 ⊢; linarith
    have d : 1 - p * (2 - W) / 6 ≤ 1.0875 := by
      norm_num at sl ⊢; linarith
    have d0 : 0 ≤ 1 - p * (2 - W) / 6 := by
      norm_num at su; linarith
    exact (mul_le_mul a d d0 (by norm_num)).trans (by norm_num)
  · have e : (W - p) * (exp (-(W / 2)) * (1 - p * (2 - W) / 6))
        = exp (-(W / 2)) * (W - p * (6 + 2 * W - W ^ 2) / 6 + p ^ 2 * (2 - W) / 6) := by ring
    have pos : 0 ≤ 6 + 2 * W - W ^ 2 := by nlinarith
    have t1 : |p| * (6 + 2 * W - W ^ 2) / 6 ≤ 0.3805 := by
      refine le_of_sq_le_sq ?_ (by norm_num)
      have poly := quintic W72 W3
      have h2 := mul_le_mul_of_nonneg_right p2 (sq_nonneg (6 + 2 * W - W ^ 2))
      have h3 : (|p| * (6 + 2 * W - W ^ 2) / 6) ^ 2 = p ^ 2 * (6 + 2 * W - W ^ 2) ^ 2 / 36 := by
        rw [div_pow, mul_pow, sq_abs]; norm_num
      rw [h3]
      norm_num
      linarith
    have t2 : p ^ 2 * (2 - W) / 6 ≤ 0.0157 := by
      rcases le_total W 2 with W2 | W2
      · have h2 := mul_le_mul_of_nonneg_right p2 (show 0 ≤ 2 - W by linarith)
        have h3 : (1 + W) * (2 - W) ≤ 9 / 4 := by nlinarith [sq_nonneg (W - 1 / 2)]
        norm_num; linarith
      · have : p ^ 2 * (2 - W) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg p) (by linarith)
        norm_num; linarith
    have inner : W - p * (6 + 2 * W - W ^ 2) / 6 + p ^ 2 * (2 - W) / 6 ≤ W + 2 / 5 := by
      have h2 := mul_le_mul_of_nonneg_right (neg_le_abs p) pos
      norm_num at t1 t2; linarith
    rw [e]
    refine (mul_le_mul_of_nonneg_left inner E0.le).trans ?_
    -- tangent line of `exp` at `W = 8/5`
    have c : (20 / 9 : ℝ) ≤ exp (4 / 5) := by
      have := sum_le_exp_of_nonneg (x := (4 / 5 : ℝ)) (by norm_num) 6
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have t := add_one_le_exp (W / 2 - 4 / 5)
    have t' : (W + 2 / 5) / 2 ≤ exp (W / 2 - 4 / 5) := by linarith
    have u := mul_le_mul c t' (by linarith) (exp_pos _).le
    have v : exp (4 / 5) * exp (W / 2 - 4 / 5) = exp (W / 2) := by rw [← exp_add]; ring_nf
    rw [exp_neg, inv_mul_le_iff₀ (exp_pos _)]
    linarith

lemma cubic_cmp {x : ℝ} (x0 : 0 ≤ x) :
    8 * (3 + 2 * x) / 7 * (1 + (3 + 2 * x) * (3 + 2 * x - 2) / 42)
      ≤ 9 / 10 * (4.48 * (1 + x + x ^ 2 / 2 + x ^ 3 / 6)) := by
  have x2 := pow_nonneg x0 2
  have x3 := pow_nonneg x0 3
  norm_num
  nlinarith

/-- `W > 3`. -/
lemma outer_far {W p : ℝ} (W3 : 3 < W) (p2 : p ^ 2 ≤ (1 + W) / 24) :
    exp (-(W / 2)) * (1 - p * (2 - W) / 6) ≤ 0.764 ∧
      (W - p) * (exp (-(W / 2)) * (1 - p * (2 - W) / 6)) ≤ 9 / 10 := by
  have W0 : 0 < W := by linarith
  have pW : |p| ≤ W / 7 := by
    refine abs_le_of_sq_le_sq ?_ (by linarith)
    have : 49 * (1 + W) ≤ 24 * W ^ 2 := by nlinarith
    rw [div_pow]; norm_num; linarith
  have Wm : 0 ≤ W - 2 := by linarith
  set E := exp (-(W / 2)) with hE
  have E0 : 0 < E := exp_pos _
  set h := E * (1 - p * (2 - W) / 6) with hh
  have e : p * (W - 2) = -(p * (2 - W)) := by ring
  have up := mul_le_mul_of_nonneg_right ((le_abs_self p).trans pW) Wm
  have dn := mul_le_mul_of_nonneg_right ((neg_le_abs p).trans pW) Wm
  have hb : h ≤ E * (1 + W * (W - 2) / 42) := by
    refine mul_le_mul_of_nonneg_left ?_ E0.le
    linarith
  have y1 : W - p ≤ 8 * W / 7 := by
    have := neg_le_abs p; linarith
  have y2 : 6 * W / 7 ≤ W - p := by
    have := le_abs_self p; linarith
  -- the model weight may be negative far out; then there is nothing to prove
  rcases le_or_gt h 0 with hneg | hpos
  · refine ⟨hneg.trans (by norm_num), ?_⟩
    have : (W - p) * h ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) hneg
    exact this.trans (by norm_num)
  have h0 : 0 ≤ h := hpos.le
  have big : (W - p) * h ≤ 9 / 10 := by
    have step : (W - p) * h ≤ 8 * W / 7 * (E * (1 + W * (W - 2) / 42)) :=
      mul_le_mul y1 hb h0 (by linarith)
    refine step.trans ?_
    set x := (W - 3) / 2 with hx
    have x0 : 0 ≤ x := by rw [hx]; linarith
    have Wx : W = 3 + 2 * x := by rw [hx]; ring
    have c : (4.48 : ℝ) ≤ exp (3 / 2) := by
      have := sum_le_exp_of_nonneg (x := (3 / 2 : ℝ)) (by norm_num) 9
      norm_num [Finset.sum_range_succ, Nat.factorial] at this ⊢
      linarith
    have t := sum_le_exp_of_nonneg x0 4
    norm_num [Finset.sum_range_succ, Nat.factorial] at t
    have u := mul_le_mul c t (by positivity) (exp_pos _).le
    have v : exp (3 / 2) * exp x = exp (W / 2) := by rw [← exp_add]; congr 1; rw [hx]; ring
    have poly := cubic_cmp x0
    rw [← Wx] at poly
    rw [hE, exp_neg]
    have e2 : 8 * W / 7 * ((exp (W / 2))⁻¹ * (1 + W * (W - 2) / 42))
        = (8 * W / 7 * (1 + W * (W - 2) / 42)) / exp (W / 2) := by ring
    rw [e2, div_le_iff₀ (exp_pos _)]
    linarith
  refine ⟨?_, big⟩
  have a := mul_le_mul_of_nonneg_right y2 h0
  have b : 6 * 3 / 7 * h ≤ 6 * W / 7 * h := mul_le_mul_of_nonneg_right (by linarith) h0
  norm_num at b ⊢; linarith

/-- **Case `y < -1`.** The weight is at most `4/5`, and `|y|` times the model weight at most `9/10`. -/
lemma outer {s σ γ z g : ℝ} (hs : 24 ≤ s) (hσ : 0 < σ) (hσs : σ ^ 2 = s) (hγ : |γ| ≤ 1)
    (hg : |g - exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))| ≤ 0.841 / s)
    (hy : 1 - z ^ 2 + γ * z / σ < -1) :
    g ≤ 4 / 5 ∧ -(1 - z ^ 2 + γ * z / σ) * (exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ)))
      ≤ 9 / 10 := by
  set p := γ * z / σ with hp
  have s0 : 0 < s := by linarith
  have σ48 : (4.89 : ℝ) ≤ σ := by nlinarith
  have γ2 : γ ^ 2 ≤ 1 := by
    have := abs_le.1 hγ; nlinarith [this.1, this.2]
  have pz : |p| ≤ |z| / σ := by
    rw [hp, abs_div, abs_mul, abs_of_pos hσ]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_left (abs_nonneg _) hγ) hσ.le
  have p2 : p ^ 2 ≤ (1 + (z ^ 2 - 1)) / 24 := by
    have e : p ^ 2 * s = γ ^ 2 * z ^ 2 := by rw [hp, ← hσs]; field_simp
    have h : γ ^ 2 * z ^ 2 ≤ z ^ 2 := mul_le_of_le_one_left (sq_nonneg z) γ2
    have h2 := mul_le_mul_of_nonneg_left hs (sq_nonneg p)
    linarith
  have W72 : (0.72 : ℝ) ≤ z ^ 2 - 1 := by
    have h1 : 2 - |z| / σ < z ^ 2 := by
      have := neg_abs_le p
      linarith
    have h2 : |z| / σ ≤ |z| / 4.89 := div_le_div_of_nonneg_left (abs_nonneg _) (by norm_num) σ48
    have h3 : z ^ 2 = |z| ^ 2 := (sq_abs z).symm
    have h4 := abs_nonneg z
    have : (1.314 : ℝ) < |z| := by
      by_contra h
      push Not at h
      have := mul_le_mul h h h4 (by norm_num : (0 : ℝ) ≤ 1.314)
      nlinarith
    have := mul_le_mul this.le this.le (by norm_num) h4
    nlinarith
  have neg : -(1 - z ^ 2 + p) = (z ^ 2 - 1) - p := by ring
  have e : exp ((1 - z ^ 2) / 2) * (1 + γ * (z ^ 3 - 3 * z) / (6 * σ))
      = exp (-((z ^ 2 - 1) / 2)) * (1 - p * (2 - (z ^ 2 - 1)) / 6) := by
    have a : (1 - z ^ 2) / 2 = -((z ^ 2 - 1) / 2) := by ring
    have b : 1 + γ * (z ^ 3 - 3 * z) / (6 * σ) = 1 - p * (2 - (z ^ 2 - 1)) / 6 := by
      rw [hp]; field_simp; ring
    rw [a, b]
  have main : exp (-((z ^ 2 - 1) / 2)) * (1 - p * (2 - (z ^ 2 - 1)) / 6) ≤ 0.764 ∧
      ((z ^ 2 - 1) - p) * (exp (-((z ^ 2 - 1) / 2)) * (1 - p * (2 - (z ^ 2 - 1)) / 6)) ≤ 9 / 10 := by
    rcases le_or_gt (z ^ 2 - 1) 3 with h3 | h3
    · exact outer_near W72 h3 p2
    · exact outer_far h3 p2
  rw [neg, e]
  rw [e] at hg
  refine ⟨?_, main.2⟩
  have a := (abs_le.1 hg).2
  have b : 0.841 / s ≤ 0.841 / 24 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hs
  have := main.1
  norm_num at a b this ⊢
  linarith

end FPL.Coin

#print axioms FPL.Coin.core
#print axioms FPL.Coin.outer
