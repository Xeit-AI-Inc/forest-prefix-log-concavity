import FPL.Disp.Joint.Cert
import FPL.Disp.Mixed.Core

/-!
# 5.6(b): the 2×2 pointwise facts

After the message has been bounded, each condition of `FPL.Disp.mixed_of_cond` at `Y > 0` reads

`0 ≤ M + al·Y + 2 (b₁w₁ + b₂w₂) + wᵀ (Hp / Y - k) w`   for all `w ∈ ℝ²`,

with `k` positive semidefinite.  `core_int` reduces it, on `Ylo ≤ Y ≤ Yhi`, to four polynomial inequalities
(`S₁₁ > 0`, `det S > 0` at `Yhi`, one determinant at each end); `core_tail` does the same for `Y ≥ Y1`.

S is claimed, not established.
-/

noncomputable section

namespace FPL.Disp.Mixed

open FPL

/-- The quadratic form of a symmetric `2 × 2` matrix. -/
def q2 (s11 s12 s22 v1 v2 : ℝ) : ℝ := s11 * v1 ^ 2 + 2 * s12 * v1 * v2 + s22 * v2 ^ 2

/-- `bᵀ adj(S) b`. -/
def adj2 (s11 s12 s22 b1 b2 : ℝ) : ℝ := b1 ^ 2 * s22 - 2 * b1 * b2 * s12 + b2 ^ 2 * s11

lemma quad2 {s11 s12 s22 b1 b2 M v1 v2 : ℝ} (h1 : 0 < s11) (hd : 0 < s11 * s22 - s12 ^ 2)
    (h : adj2 s11 s12 s22 b1 b2 ≤ M * (s11 * s22 - s12 ^ 2)) :
    0 ≤ M + 2 * (b1 * v1 + b2 * v2) + q2 s11 s12 s22 v1 v2 := by
  set d := s11 * s22 - s12 ^ 2 with hd'
  have e : d * s11 * (M + 2 * (b1 * v1 + b2 * v2) + q2 s11 s12 s22 v1 v2)
      = d * (s11 * v1 + s12 * v2 + b1) ^ 2 + (d * v2 + (s11 * b2 - s12 * b1)) ^ 2
        + s11 * (M * d - adj2 s11 s12 s22 b1 b2) := by
    unfold q2 adj2; rw [hd']; ring
  have h0 : 0 ≤ d * s11 * (M + 2 * (b1 * v1 + b2 * v2) + q2 s11 s12 s22 v1 v2) := by
    rw [e]
    exact add_nonneg (add_nonneg (mul_nonneg hd.le (sq_nonneg _)) (sq_nonneg _))
      (mul_nonneg h1.le (by linarith))
  exact nonneg_of_mul_nonneg_right h0 (mul_pos hd h1)

lemma adj2_nonneg {s11 s12 s22 b1 b2 : ℝ} (h1 : 0 < s11) (hd : 0 ≤ s11 * s22 - s12 ^ 2) :
    0 ≤ adj2 s11 s12 s22 b1 b2 := by
  have e : s11 * adj2 s11 s12 s22 b1 b2 = (s11 * b2 - s12 * b1) ^ 2 + b1 ^ 2 * (s11 * s22 - s12 ^ 2) := by
    unfold adj2; ring
  have : 0 ≤ s11 * adj2 s11 s12 s22 b1 b2 := by
    rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _) hd)
  exact nonneg_of_mul_nonneg_right this h1

/-- `S(Y) = S(Yhi) + (Yhi - Y) k` stays positive definite. -/
lemma pd_add {s11 s12 s22 k11 k12 k22 t : ℝ} (h1 : 0 < s11) (hd : 0 < s11 * s22 - s12 ^ 2) (ht : 0 ≤ t)
    (k1 : 0 ≤ k11) (k2 : 0 ≤ k22) (kd : 0 ≤ k11 * k22 - k12 ^ 2) :
    0 < s11 + t * k11 ∧ 0 < (s11 + t * k11) * (s22 + t * k22) - (s12 + t * k12) ^ 2 := by
  refine ⟨by nlinarith [mul_nonneg ht k1], ?_⟩
  -- the mixed term is nonnegative
  have mixed : 0 ≤ s11 * k22 + s22 * k11 - 2 * s12 * k12 := by
    have s2 : 0 < s22 := by
      have : 0 < s11 * s22 := by nlinarith [sq_nonneg s12]
      exact pos_of_mul_pos_right this h1.le
    have a : 0 ≤ s11 * k22 + s22 * k11 := add_nonneg (mul_nonneg h1.le k2) (mul_nonneg s2.le k1)
    have sq : (2 * s12 * k12) ^ 2 ≤ (s11 * k22 + s22 * k11) ^ 2 := by
      have p : s12 ^ 2 * k12 ^ 2 ≤ (s11 * s22) * (k11 * k22) :=
        mul_le_mul (by linarith) (by linarith) (sq_nonneg _) (mul_nonneg h1.le s2.le)
      nlinarith [sq_nonneg (s11 * k22 - s22 * k11)]
    have := abs_le_abs_of_nonneg a (le_of_eq rfl)
    have h2 := (abs_le_of_sq_le_sq' sq a).2
    linarith
  have e : (s11 + t * k11) * (s22 + t * k22) - (s12 + t * k12) ^ 2
      = (s11 * s22 - s12 ^ 2) + t * (s11 * k22 + s22 * k11 - 2 * s12 * k12) + t ^ 2 * (k11 * k22 - k12 ^ 2) := by
    ring
  rw [e]
  have := mul_nonneg ht mixed
  have := mul_nonneg (sq_nonneg t) kd
  linarith

/-- **The interval case.**  `Hp` is the price form, `k` the form of the message and of `B`. -/
theorem core_int {M al b1 b2 h11 h12 h22 k11 k12 k22 Y Ylo Yhi w1 w2 : ℝ}
    (k1 : 0 ≤ k11) (k2 : 0 ≤ k22) (kd : 0 ≤ k11 * k22 - k12 ^ 2)
    (lo0 : 0 ≤ Ylo) (hlo : Ylo ≤ Y) (hhi : Y ≤ Yhi) (hw : Y = 0 → w1 = 0 ∧ w2 = 0)
    (P1 : 0 < h11 - Yhi * k11)
    (P2 : 0 < (h11 - Yhi * k11) * (h22 - Yhi * k22) - (h12 - Yhi * k12) ^ 2)
    (P3 : Ylo * adj2 (h11 - Ylo * k11) (h12 - Ylo * k12) (h22 - Ylo * k22) b1 b2
      ≤ (M + al * Ylo) * ((h11 - Ylo * k11) * (h22 - Ylo * k22) - (h12 - Ylo * k12) ^ 2))
    (P4 : Yhi * adj2 (h11 - Yhi * k11) (h12 - Yhi * k12) (h22 - Yhi * k22) b1 b2
      ≤ (M + al * Yhi) * ((h11 - Yhi * k11) * (h22 - Yhi * k22) - (h12 - Yhi * k12) ^ 2)) :
    0 ≤ M + al * Y + 2 * (b1 * w1 + b2 * w2)
      + (q2 h11 h12 h22 w1 w2 / Y - q2 k11 k12 k22 w1 w2) := by
  have pd : ∀ Y0, Y0 ≤ Yhi → 0 < h11 - Y0 * k11 ∧
      0 < (h11 - Y0 * k11) * (h22 - Y0 * k22) - (h12 - Y0 * k12) ^ 2 := by
    intro Y0 h0
    have := pd_add P1 P2 (sub_nonneg.2 h0) k1 k2 kd
    have e1 : h11 - Yhi * k11 + (Yhi - Y0) * k11 = h11 - Y0 * k11 := by ring
    have e2 : h12 - Yhi * k12 + (Yhi - Y0) * k12 = h12 - Y0 * k12 := by ring
    have e3 : h22 - Yhi * k22 + (Yhi - Y0) * k22 = h22 - Y0 * k22 := by ring
    rwa [e1, e2, e3] at this
  -- the value at an end, for a fixed `z = w / Y`
  have ends : ∀ Y0 z1 z2, 0 ≤ Y0 → Y0 ≤ Yhi →
      Y0 * adj2 (h11 - Y0 * k11) (h12 - Y0 * k12) (h22 - Y0 * k22) b1 b2
        ≤ (M + al * Y0) * ((h11 - Y0 * k11) * (h22 - Y0 * k22) - (h12 - Y0 * k12) ^ 2) →
      0 ≤ M + (al + 2 * (b1 * z1 + b2 * z2) + q2 h11 h12 h22 z1 z2) * Y0 - q2 k11 k12 k22 z1 z2 * Y0 ^ 2 := by
    intro Y0 z1 z2 y0 yh P
    obtain ⟨s1, sd⟩ := pd Y0 yh
    have e : M + (al + 2 * (b1 * z1 + b2 * z2) + q2 h11 h12 h22 z1 z2) * Y0 - q2 k11 k12 k22 z1 z2 * Y0 ^ 2
        = (M + al * Y0) + 2 * ((Y0 * b1) * z1 + (Y0 * b2) * z2)
          + q2 (Y0 * (h11 - Y0 * k11)) (Y0 * (h12 - Y0 * k12)) (Y0 * (h22 - Y0 * k22)) z1 z2 := by
      unfold q2; ring
    rcases y0.eq_or_lt with z | z
    · subst z
      have a := adj2_nonneg (b1 := b1) (b2 := b2) s1 sd.le
      simp only [zero_mul, mul_zero, sub_zero, add_zero] at P sd ⊢
      have : 0 ≤ M := nonneg_of_mul_nonneg_left P sd
      simpa using this
    rw [e]
    have det : Y0 * (h11 - Y0 * k11) * (Y0 * (h22 - Y0 * k22)) - (Y0 * (h12 - Y0 * k12)) ^ 2
        = Y0 ^ 2 * ((h11 - Y0 * k11) * (h22 - Y0 * k22) - (h12 - Y0 * k12) ^ 2) := by ring
    refine quad2 (mul_pos z s1) (by rw [det]; exact mul_pos (pow_pos z 2) sd) ?_
    rw [det]
    have a : adj2 (Y0 * (h11 - Y0 * k11)) (Y0 * (h12 - Y0 * k12)) (Y0 * (h22 - Y0 * k22)) (Y0 * b1) (Y0 * b2)
        = Y0 ^ 2 * (Y0 * adj2 (h11 - Y0 * k11) (h12 - Y0 * k12) (h22 - Y0 * k22) b1 b2) := by
      unfold adj2; ring
    rw [a, show (M + al * Y0) * (Y0 ^ 2 * ((h11 - Y0 * k11) * (h22 - Y0 * k22) - (h12 - Y0 * k12) ^ 2))
      = Y0 ^ 2 * ((M + al * Y0) * ((h11 - Y0 * k11) * (h22 - Y0 * k22) - (h12 - Y0 * k12) ^ 2)) by ring]
    exact mul_le_mul_of_nonneg_left P (sq_nonneg _)
  set z1 := w1 / Y with hz1
  set z2 := w2 / Y with hz2
  have kz : 0 ≤ q2 k11 k12 k22 z1 z2 := by
    rcases k1.eq_or_lt with z | z
    · have : k12 = 0 := by
        have : k12 ^ 2 ≤ 0 := by rw [← z] at kd; linarith
        exact pow_eq_zero_iff (n := 2) two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))
      unfold q2; rw [← z, this]; simpa using mul_nonneg k2 (sq_nonneg z2)
    have e : k11 * q2 k11 k12 k22 z1 z2 = (k11 * z1 + k12 * z2) ^ 2 + (k11 * k22 - k12 ^ 2) * z2 ^ 2 := by
      unfold q2; ring
    have : 0 ≤ k11 * q2 k11 k12 k22 z1 z2 := by
      rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg kd (sq_nonneg _))
    exact nonneg_of_mul_nonneg_right this z
  have A := ends Ylo z1 z2 lo0 (hlo.trans hhi) P3
  have B := ends Yhi z1 z2 (lo0.trans (hlo.trans hhi)) le_rfl P4
  have C := Joint.concave_nonneg kz hlo hhi A B
  have Y0 : 0 ≤ Y := lo0.trans hlo
  have e : M + al * Y + 2 * (b1 * w1 + b2 * w2) + (q2 h11 h12 h22 w1 w2 / Y - q2 k11 k12 k22 w1 w2)
      = M + (al + 2 * (b1 * z1 + b2 * z2) + q2 h11 h12 h22 z1 z2) * Y - q2 k11 k12 k22 z1 z2 * Y ^ 2 := by
    rcases Y0.eq_or_lt with z | z
    · obtain ⟨a, b⟩ := hw z.symm
      simp [q2, a, b, ← z]
    · rw [hz1, hz2]; unfold q2; field_simp; ring
  rw [e]; exact C

/-- **Large `Y`.**  `h'` is a form below `Hp - Y k` for every `Y ≥ Y1`. -/
theorem core_tail {M al b1 b2 h11 h12 h22 k11 k12 k22 a11 a12 a22 Y Y1 w1 w2 : ℝ}
    (hY1 : 0 < Y1) (hY : Y1 ≤ Y)
    (below : ∀ v1 v2, q2 a11 a12 a22 v1 v2 ≤ q2 h11 h12 h22 v1 v2 - Y * q2 k11 k12 k22 v1 v2)
    (P1 : 0 < a11) (P2 : 0 < a11 * a22 - a12 ^ 2)
    (P3 : adj2 a11 a12 a22 b1 b2 ≤ al * (a11 * a22 - a12 ^ 2))
    (P4 : Y1 * adj2 a11 a12 a22 b1 b2 ≤ (M + al * Y1) * (a11 * a22 - a12 ^ 2)) :
    0 ≤ M + al * Y + 2 * (b1 * w1 + b2 * w2)
      + (q2 h11 h12 h22 w1 w2 / Y - q2 k11 k12 k22 w1 w2) := by
  have y : 0 < Y := hY1.trans_le hY
  have det : Y * adj2 a11 a12 a22 b1 b2 ≤ (M + al * Y) * (a11 * a22 - a12 ^ 2) := by
    have e : (M + al * Y) * (a11 * a22 - a12 ^ 2) - Y * adj2 a11 a12 a22 b1 b2
        = ((M + al * Y1) * (a11 * a22 - a12 ^ 2) - Y1 * adj2 a11 a12 a22 b1 b2)
          + (al * (a11 * a22 - a12 ^ 2) - adj2 a11 a12 a22 b1 b2) * (Y - Y1) := by ring
    have := mul_nonneg (sub_nonneg.2 P3) (sub_nonneg.2 hY)
    linarith
  have d : a11 / Y * (a22 / Y) - (a12 / Y) ^ 2 = (a11 * a22 - a12 ^ 2) / Y ^ 2 := by
    field_simp
  have Q : 0 ≤ (M + al * Y) + 2 * (b1 * w1 + b2 * w2) + q2 (a11 / Y) (a12 / Y) (a22 / Y) w1 w2 := by
    refine quad2 (div_pos P1 y) (by rw [d]; exact div_pos P2 (pow_pos y 2)) ?_
    rw [d]
    have a : adj2 (a11 / Y) (a12 / Y) (a22 / Y) b1 b2 = (Y * adj2 a11 a12 a22 b1 b2) / Y ^ 2 := by
      unfold adj2; field_simp
    rw [a, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right det (sq_nonneg _)
  have b := below (w1 / Y) (w2 / Y)
  have e1 : q2 (a11 / Y) (a12 / Y) (a22 / Y) w1 w2 = Y * q2 a11 a12 a22 (w1 / Y) (w2 / Y) := by
    unfold q2; field_simp
  have e2 : q2 h11 h12 h22 w1 w2 / Y - q2 k11 k12 k22 w1 w2
      = Y * (q2 h11 h12 h22 (w1 / Y) (w2 / Y) - Y * q2 k11 k12 k22 (w1 / Y) (w2 / Y)) := by
    unfold q2; field_simp
  rw [e2]; rw [e1] at Q
  have := mul_le_mul_of_nonneg_left b y.le
  linarith

end FPL.Disp.Mixed

#print axioms FPL.Disp.Mixed.core_int
#print axioms FPL.Disp.Mixed.core_tail
