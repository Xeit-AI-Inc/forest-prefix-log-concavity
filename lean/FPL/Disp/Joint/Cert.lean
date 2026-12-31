import FPL.Disp.Joint.Parts
import FPL.Disp.Cert.PolyPos

/-!
# 5.6(a): a kernel certificate for one scalar inequality

Every condition of `FPL.Disp.Joint.ThetaCond` and of `W1`, `W2`, `W3` (`FPL/Disp/Joint/Core.lean`) has the form

`αm η + gm r (c - w) + Hm (r (c - w))² / η ≤ m p - p (1 - r) (c - w)² + αp Y + gp w + Hp w² / Y`  for all `w`

with `c = 0` or `1`.  The message data `αm, gm, Hm` are taken at `x`, the price data `αp, gp, Hp` at `p = (1-x) r`.
`goal_of_int` and `goal_of_tail` derive it, for all `λ` of a closed piece and all `Y` with `e^{-Y}` in an interval,
from the positivity of four explicit polynomials on `[0,1]³`, which `FPL.Disp.Poly.check_sound` decides in the kernel.
The three variables are: `s` (position of `λ` in the piece), `σ` (position of `e^{-Y}`), `t = x (1+λ+λe^{-Y}) / λ`.

S is claimed, not established.
-/

open Finset

noncomputable section

namespace FPL.Disp.Joint

open FPL

/-! ## Scalar facts -/

lemma quad_nonneg {a b c w : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : b ^ 2 ≤ a * c) : 0 ≤ a * w ^ 2 + 2 * b * w + c := by
  rcases ha.eq_or_lt with h0 | h0
  · have : b = 0 := by
      have : b ^ 2 ≤ 0 := by rw [← h0] at h; simpa using h
      exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
    rw [this, ← h0]; simpa using hc
  · have e : a * (a * w ^ 2 + 2 * b * w + c) = (a * w + b) ^ 2 + (a * c - b ^ 2) := by ring
    have : 0 ≤ a * (a * w ^ 2 + 2 * b * w + c) := by
      rw [e]; exact add_nonneg (sq_nonneg _) (by linarith)
    exact nonneg_of_mul_nonneg_right this h0

lemma concave_nonneg {c0 c1 c2 a b y : ℝ} (h2 : 0 ≤ c2) (hay : a ≤ y) (hyb : y ≤ b)
    (ha : 0 ≤ c0 + c1 * a - c2 * a ^ 2) (hb : 0 ≤ c0 + c1 * b - c2 * b ^ 2) :
    0 ≤ c0 + c1 * y - c2 * y ^ 2 := by
  rcases eq_or_lt_of_le (le_trans hay hyb) with h | h
  · have : y = a := le_antisymm (by linarith) hay
    rw [this]; exact ha
  have key : (c0 + c1 * y - c2 * y ^ 2) * (b - a)
      = (c0 + c1 * a - c2 * a ^ 2) * (b - y) + (c0 + c1 * b - c2 * b ^ 2) * (y - a)
        + c2 * (b - y) * (y - a) * (b - a) := by ring
  have : 0 ≤ (c0 + c1 * y - c2 * y ^ 2) * (b - a) := by
    rw [key]
    have h1 : 0 ≤ b - y := by linarith
    have h3 : 0 ≤ y - a := by linarith
    have h4 : 0 ≤ b - a := by linarith
    positivity
  exact nonneg_of_mul_nonneg_left this (by linarith)

/-- The reduction after `η` has been replaced by its bounds: `F(w) ≥ M + αp Y + 2 B w + (Hp / Y - k) w²`. -/
lemma reduce {m p αm η ηh ηl gm r c Hm αp Y gp Hp w k M B : ℝ} (hη : 0 < η) (h1 : η ≤ ηh) (h2 : ηl ≤ η)
    (hl0 : 0 < ηl) (hαm : 0 ≤ αm) (hHm : 0 ≤ Hm) (hk : k = Hm * (r ^ 2 / ηl) + p * (1 - r))
    (hM : M = m * p - αm * ηh - gm * r * c - k * c ^ 2) (hB : B = k * c + (gp + gm * r) / 2)
    (h : 0 ≤ M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2)) :
    αm * η + gm * (r * (c - w)) + Hm * ((r * (c - w)) ^ 2 / η) ≤
      m * p - p * (1 - r) * (c - w) ^ 2 + (αp * Y + gp * w + Hp * (w ^ 2 / Y)) := by
  have a1 : αm * η ≤ αm * ηh := mul_le_mul_of_nonneg_left h1 hαm
  have a2 : Hm * ((r * (c - w)) ^ 2 / η) ≤ Hm * (r ^ 2 / ηl) * (c - w) ^ 2 := by
    have e : (r * (c - w)) ^ 2 / η = r ^ 2 / η * (c - w) ^ 2 := by ring
    have : r ^ 2 / η ≤ r ^ 2 / ηl := div_le_div_of_nonneg_left (sq_nonneg _) hl0 h2
    rw [e, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right this (sq_nonneg _)) hHm
  have e : M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2)
      = m * p - αm * ηh - gm * (r * (c - w)) - (Hm * (r ^ 2 / ηl) + p * (1 - r)) * (c - w) ^ 2
        + (αp * Y + gp * w + Hp * (w ^ 2 / Y)) := by
    rw [hM, hB, hk]; ring
  rw [e] at h
  nlinarith [a1, a2]

/-- The quadratic in `w` on an interval `Ylo ≤ Y ≤ Yhi`. -/
lemma core_int {M αp B Hp k Y Ylo Yhi w : ℝ} (hαp : 0 ≤ αp) (hk : 0 ≤ k) (hY : 0 ≤ Y)
    (hw : Y = 0 → w = 0) (hlo : Ylo ≤ Y) (hhi : Y ≤ Yhi)
    (P1 : 0 ≤ M + αp * Ylo) (P2 : 0 ≤ Hp - k * Yhi)
    (P3 : 0 ≤ (M + αp * Ylo) * (Hp - k * Ylo) - B ^ 2 * Ylo)
    (P4 : 0 ≤ (M + αp * Yhi) * (Hp - k * Yhi) - B ^ 2 * Yhi) :
    0 ≤ M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2) := by
  have c0 : 0 ≤ M + αp * Y := by nlinarith [mul_le_mul_of_nonneg_left hlo hαp]
  rcases hY.eq_or_lt with h | h
  · rw [hw h.symm]; simpa using c0
  have a : 0 ≤ Hp - k * Y := by nlinarith [mul_le_mul_of_nonneg_left hhi hk]
  have det : 0 ≤ (M + αp * Y) * (Hp - k * Y) - B ^ 2 * Y := by
    have e : ∀ y, (M + αp * y) * (Hp - k * y) - B ^ 2 * y
        = M * Hp + (αp * Hp - M * k - B ^ 2) * y - (αp * k) * y ^ 2 := fun y => by ring
    rw [e] at P3 P4 ⊢
    exact concave_nonneg (mul_nonneg hαp hk) hlo hhi P3 P4
  have q := quad_nonneg (w := w) (b := B * Y) (c := Y * (M + αp * Y)) a (mul_nonneg h.le c0)
    (by nlinarith [mul_nonneg h.le det])
  have e : (Hp - k * Y) * w ^ 2 + 2 * (B * Y) * w + Y * (M + αp * Y)
      = Y * (M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2)) := by
    field_simp; ring
  rw [e] at q
  exact nonneg_of_mul_nonneg_right q h

/-- The quadratic in `w` for large `Y`; here `k Y ≤ Hp - H'`. -/
lemma core_tail {M αp B Hp H' k Y Y1 w : ℝ} (hαp : 0 ≤ αp) (hY1 : 0 < Y1) (hY : Y1 ≤ Y)
    (hH : H' ≤ Hp - k * Y) (P2 : 0 ≤ H') (P1 : 0 ≤ M + αp * Y1) (P3 : 0 ≤ αp * H' - B ^ 2)
    (P4 : 0 ≤ (M + αp * Y1) * H' - B ^ 2 * Y1) :
    0 ≤ M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2) := by
  have h : 0 < Y := lt_of_lt_of_le hY1 hY
  have c0 : 0 ≤ M + αp * Y := by nlinarith [mul_le_mul_of_nonneg_left hY hαp]
  have det : 0 ≤ (M + αp * Y) * H' - B ^ 2 * Y := by
    have e : (M + αp * Y) * H' - B ^ 2 * Y = ((M + αp * Y1) * H' - B ^ 2 * Y1) + (αp * H' - B ^ 2) * (Y - Y1) := by
      ring
    rw [e]; exact add_nonneg P4 (mul_nonneg P3 (by linarith))
  have q := quad_nonneg (w := w) (b := B * Y) (c := Y * (M + αp * Y)) P2 (mul_nonneg h.le c0)
    (by nlinarith [mul_nonneg h.le det])
  have e : Y * (M + αp * Y + 2 * B * w + (Hp * (w ^ 2 / Y) - k * w ^ 2))
      = (Hp - k * Y - H') * w ^ 2 + (H' * w ^ 2 + 2 * (B * Y) * w + Y * (M + αp * Y)) := by
    field_simp; ring
  refine nonneg_of_mul_nonneg_right (a := Y) ?_ h
  rw [e]
  exact add_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) q

/-! ## Bounds for logarithms -/

lemma le_of_deriv {U U' : ℝ → ℝ} (h0 : U 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt U (U' x) x)
    (hu : ∀ x, 0 ≤ x → 1 / (1 + x) ≤ U' x) {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ U x := by
  have D : ∀ y, 0 ≤ y → HasDerivAt (fun t => U t - Real.log (1 + t)) (U' y - 1 / (1 + y)) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
    exact (hd y hy).sub (h1.log (by linarith))
  have M : MonotoneOn (fun t => U t - Real.log (1 + t)) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => U' y - 1 / (1 + y)) (convex_Ici 0)
      (fun y hy => (D y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy; exact (D y (le_of_lt hy)).hasDerivWithinAt
    · rw [interior_Ici] at hy; have := hu y (le_of_lt hy); linarith
  have := M (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_refl (0:ℝ)) (show x ∈ Set.Ici (0:ℝ) from hx) hx
  simp [h0] at this
  linarith

lemma ge_of_deriv {U U' : ℝ → ℝ} (h0 : U 0 = 0) (hd : ∀ x, 0 ≤ x → HasDerivAt U (U' x) x)
    (hu : ∀ x, 0 ≤ x → U' x ≤ 1 / (1 + x)) {x : ℝ} (hx : 0 ≤ x) : U x ≤ Real.log (1 + x) := by
  have D : ∀ y, 0 ≤ y → HasDerivAt (fun t => Real.log (1 + t) - U t) (1 / (1 + y) - U' y) y := by
    intro y hy
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
    exact (h1.log (by linarith)).sub (hd y hy)
  have M : MonotoneOn (fun t => Real.log (1 + t) - U t) (Set.Ici 0) := by
    refine monotoneOn_of_hasDerivWithinAt_nonneg (f' := fun y => 1 / (1 + y) - U' y) (convex_Ici 0)
      (fun y hy => (D y hy).continuousAt.continuousWithinAt) (fun y hy => ?_) (fun y hy => ?_)
    · rw [interior_Ici] at hy; exact (D y (le_of_lt hy)).hasDerivWithinAt
    · rw [interior_Ici] at hy; have := hu y (le_of_lt hy); linarith
  have := M (show (0:ℝ) ∈ Set.Ici (0:ℝ) from le_refl (0:ℝ)) (show x ∈ Set.Ici (0:ℝ) from hx) hx
  simp [h0] at this
  linarith

/-- Upper bound `[2/1]`. -/
lemma log_up1 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x * (2 + x) / (2 + 2 * x) := by
  refine le_of_deriv (U := fun x => x * (2 + x) / (2 + 2 * x))
    (U' := fun x => ((1 * (2 + x) + x * 1) * (2 + 2 * x) - x * (2 + x) * 2) / (2 + 2 * x) ^ 2)
    (by simp) (fun y hy => ?_) (fun y hy => ?_) hx
  · have n : HasDerivAt (fun t : ℝ => t * (2 + t)) (1 * (2 + y) + y * 1) y :=
      (hasDerivAt_id y).mul ((hasDerivAt_id y).const_add 2)
    have d : HasDerivAt (fun t : ℝ => 2 + 2 * t) 2 y := by
      simpa using ((hasDerivAt_id y).const_mul (2:ℝ)).const_add 2
    exact n.div d (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg y, pow_nonneg hy 3, mul_nonneg hy (sq_nonneg y)]

/-- Upper bound `[2/1]` of Padé type. -/
lemma log_up2 {x : ℝ} (hx : 0 ≤ x) : Real.log (1 + x) ≤ x * (6 + x) / (6 + 4 * x) := by
  refine le_of_deriv (U := fun x => x * (6 + x) / (6 + 4 * x))
    (U' := fun x => ((1 * (6 + x) + x * 1) * (6 + 4 * x) - x * (6 + x) * 4) / (6 + 4 * x) ^ 2)
    (by simp) (fun y hy => ?_) (fun y hy => ?_) hx
  · have n : HasDerivAt (fun t : ℝ => t * (6 + t)) (1 * (6 + y) + y * 1) y :=
      (hasDerivAt_id y).mul ((hasDerivAt_id y).const_add 6)
    have d : HasDerivAt (fun t : ℝ => 6 + 4 * t) 4 y := by
      simpa using ((hasDerivAt_id y).const_mul (4:ℝ)).const_add 6
    exact n.div d (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg y, pow_nonneg hy 3, pow_nonneg hy 4]

/-- Upper bound `[3/2]`. -/
lemma log_up3 {x : ℝ} (hx : 0 ≤ x) :
    Real.log (1 + x) ≤ x * (30 + 21 * x + x * x) / (30 + 36 * x + 9 * (x * x)) := by
  refine le_of_deriv (U := fun x => x * (30 + 21 * x + x * x) / (30 + 36 * x + 9 * (x * x)))
    (U' := fun x => ((1 * (30 + 21 * x + x * x) + x * (21 + (1 * x + x * 1))) * (30 + 36 * x + 9 * (x * x))
      - x * (30 + 21 * x + x * x) * (36 + 9 * (1 * x + x * 1))) / (30 + 36 * x + 9 * (x * x)) ^ 2)
    (by simp) (fun y hy => ?_) (fun y hy => ?_) hx
  · have i := hasDerivAt_id y
    have a : HasDerivAt (fun t : ℝ => 30 + 21 * t + t * t) (21 + (1 * y + y * 1)) y := by
      have h1 : HasDerivAt (fun t : ℝ => 30 + 21 * t) 21 y := by simpa using (i.const_mul (21:ℝ)).const_add 30
      exact h1.add (i.mul i)
    have d : HasDerivAt (fun t : ℝ => 30 + 36 * t + 9 * (t * t)) (36 + 9 * (1 * y + y * 1)) y := by
      have h1 : HasDerivAt (fun t : ℝ => 30 + 36 * t) 36 y := by simpa using (i.const_mul (36:ℝ)).const_add 30
      exact h1.add ((i.mul i).const_mul 9)
    have p : (0:ℝ) < 30 + 36 * y + 9 * (y * y) := by nlinarith [sq_nonneg y]
    exact (i.mul a).div d p.ne'
  · have p : (0:ℝ) < 30 + 36 * y + 9 * (y * y) := by nlinarith [sq_nonneg y]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have : 0 ≤ 9 * y ^ 5 * y ^ 0 := by positivity
    nlinarith [pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5, pow_nonneg hy 6]

/-- Lower bound `[1/1]`. -/
lemma log_low1 {x : ℝ} (hx : 0 ≤ x) : x * 2 / (2 + x) ≤ Real.log (1 + x) := by
  refine ge_of_deriv (U := fun x => x * 2 / (2 + x))
    (U' := fun x => ((1 * 2) * (2 + x) - x * 2 * 1) / (2 + x) ^ 2)
    (by simp) (fun y hy => ?_) (fun y hy => ?_) hx
  · have n : HasDerivAt (fun t : ℝ => t * 2) (1 * 2) y := (hasDerivAt_id y).mul_const 2
    have d : HasDerivAt (fun t : ℝ => 2 + t) 1 y := (hasDerivAt_id y).const_add 2
    exact n.div d (by positivity)
  · rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [sq_nonneg y]

/-- Lower bound `[2/2]`. -/
lemma log_low2 {x : ℝ} (hx : 0 ≤ x) : x * (6 + 3 * x) / (6 + 6 * x + x * x) ≤ Real.log (1 + x) := by
  refine ge_of_deriv (U := fun x => x * (6 + 3 * x) / (6 + 6 * x + x * x))
    (U' := fun x => ((1 * (6 + 3 * x) + x * 3) * (6 + 6 * x + x * x)
      - x * (6 + 3 * x) * (6 + (1 * x + x * 1))) / (6 + 6 * x + x * x) ^ 2)
    (by simp) (fun y hy => ?_) (fun y hy => ?_) hx
  · have i := hasDerivAt_id y
    have a : HasDerivAt (fun t : ℝ => 6 + 3 * t) 3 y := by simpa using (i.const_mul (3:ℝ)).const_add 6
    have d : HasDerivAt (fun t : ℝ => 6 + 6 * t + t * t) (6 + (1 * y + y * 1)) y := by
      have h1 : HasDerivAt (fun t : ℝ => 6 + 6 * t) 6 y := by simpa using (i.const_mul (6:ℝ)).const_add 6
      exact h1.add (i.mul i)
    have p : (0:ℝ) < 6 + 6 * y + y * y := by nlinarith [sq_nonneg y]
    exact (i.mul a).div d p.ne'
  · have p : (0:ℝ) < 6 + 6 * y + y * y := by nlinarith [sq_nonneg y]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_nonneg hy 3, pow_nonneg hy 4, pow_nonneg hy 5]

/-! ### Logarithms of the rational cut points, decided in the kernel -/

/-- `∑_{i < n} h^i / i!`, with the last term. -/
def expSum (h : ℚ) : ℕ → ℚ × ℚ
  | 0 => (0, 1)
  | n + 1 => let p := expSum h n; (p.1 + p.2, p.2 * h / (n + 1))

lemma expSum_spec (h : ℚ) (n : ℕ) :
    ((expSum h n).1 : ℝ) = ∑ i ∈ range n, (h:ℝ) ^ i / (i.factorial : ℝ) ∧
      ((expSum h n).2 : ℝ) = (h:ℝ) ^ n / (n.factorial : ℝ) := by
  induction n with
  | zero => simp [expSum]
  | succ n ih =>
    constructor
    · rw [sum_range_succ, ← ih.1, ← ih.2]; simp [expSum]
    · have e : ((expSum h (n+1)).2 : ℝ) = ((expSum h n).2 : ℝ) * h / (n + 1) := by simp [expSum]
      rw [e, ih.2, pow_succ, Nat.factorial_succ]
      push_cast
      have : (n.factorial : ℝ) ≠ 0 := by positivity
      field_simp

/-- `-log x ≤ h`. -/
def logHi (x h : ℚ) : Bool := decide (0 < x ∧ 0 ≤ h ∧ 1 / x ≤ (expSum h 40).1)

lemma logHi_sound {x h : ℚ} (c : logHi x h = true) : -Real.log (x:ℝ) ≤ (h:ℝ) := by
  obtain ⟨hx, h0, hs⟩ := of_decide_eq_true c
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have h0' : (0:ℝ) ≤ h := by exact_mod_cast h0
  have hs' : 1 / (x:ℝ) ≤ ((expSum h 40).1 : ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hs
    push_cast at this ⊢; exact this
  rw [(expSum_spec h 40).1] at hs'
  have h1 : 1 / (x:ℝ) ≤ Real.exp h := hs'.trans (Real.sum_le_exp_of_nonneg h0' 40)
  have h2 : Real.log (1 / (x:ℝ)) ≤ h := (Real.log_le_iff_le_exp (by positivity)).2 h1
  rwa [one_div, Real.log_inv] at h2

/-- `c ≤ -log x`. -/
def logLo (x c : ℚ) : Bool :=
  decide (0 < x ∧ 0 ≤ c ∧ c ≤ 16 ∧ ((expSum (c / 16) 12).1 + (expSum (c / 16) 12).2 * (13 / 12)) ^ 16 ≤ 1 / x)

lemma logLo_sound {x c : ℚ} (k : logLo x c = true) : (c:ℝ) ≤ -Real.log (x:ℝ) := by
  obtain ⟨hx, c0, c16, hs⟩ := of_decide_eq_true k
  have hx' : (0:ℝ) < x := by exact_mod_cast hx
  have c0' : (0:ℝ) ≤ c := by exact_mod_cast c0
  have c16' : (c:ℝ) ≤ 16 := by exact_mod_cast c16
  have b := Real.exp_bound' (x := (c:ℝ) / 16) (by linarith) (by linarith) (n := 12) (by norm_num)
  have hs' : (((expSum (c / 16) 12).1 : ℝ) + ((expSum (c / 16) 12).2 : ℝ) * (13 / 12)) ^ 16 ≤ 1 / (x:ℝ) := by
    have := (Rat.cast_le (K := ℝ)).2 hs
    push_cast at this ⊢; exact this
  rw [(expSum_spec _ 12).1, (expSum_spec _ 12).2] at hs'
  have e : ((c / 16 : ℚ) : ℝ) = (c:ℝ) / 16 := by push_cast; ring
  rw [e] at hs'
  have b' : Real.exp ((c:ℝ) / 16) ≤ (∑ i ∈ range 12, ((c:ℝ) / 16) ^ i / (i.factorial : ℝ))
      + ((c:ℝ) / 16) ^ 12 / ((12:ℕ).factorial : ℝ) * (13 / 12) := by
    refine b.trans (le_of_eq ?_)
    push_cast; ring
  have h1 : Real.exp (c:ℝ) ≤ 1 / (x:ℝ) := by
    have : Real.exp (c:ℝ) = Real.exp ((c:ℝ) / 16) ^ 16 := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    rw [this]
    exact (pow_le_pow_left₀ (Real.exp_pos _).le b' 16).trans hs'
  have h2 : (c:ℝ) ≤ Real.log (1 / (x:ℝ)) := (Real.le_log_iff_exp_le (by positivity)).2 h1
  rwa [one_div, Real.log_inv] at h2

/-- The chord of the convex function `-log`. -/
lemma chord_le {a b s h1 h2 : ℝ} (ha : 0 < a) (hb : 0 < b) (s0 : 0 ≤ s) (s1 : s ≤ 1)
    (A : -Real.log a ≤ h1) (B : -Real.log b ≤ h2) :
    -Real.log ((1 - s) * a + s * b) ≤ h1 * (1 - s) + h2 * s := by
  have c := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.2 ha) (Set.mem_Ioi.2 hb)
    (show (0 : ℝ) ≤ 1 - s by linarith) s0 (by ring)
  simp only [smul_eq_mul] at c
  nlinarith [mul_le_mul_of_nonneg_right A (show 0 ≤ 1 - s by linarith),
    mul_le_mul_of_nonneg_right B s0]

/-- The tangent of `-log` at `m`. -/
lemma tang_le {E m c : ℝ} (hE : 0 < E) (hm : 0 < m) (hc : c ≤ -Real.log m) :
    c + 1 - E / m ≤ -Real.log E := by
  have := Real.log_le_sub_one_of_pos (div_pos hE hm)
  rw [Real.log_div hE.ne' hm.ne'] at this
  linarith

end FPL.Disp.Joint
