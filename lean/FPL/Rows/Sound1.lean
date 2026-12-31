import FPL.Rows.Defs
import FPL.Rows.Kernel2

/-!
# 7.2 (checker): the two analytic steps, for real numbers

The tail condition and the condition at the two ends of a cell.

S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-- The part of `𝔉` without `J t^m`, with `a` replaced by `a'`. -/
noncomputable def PK (f : Form) (a' q : ℝ) (m : ℕ) (d : ℤ) : ℝ :=
  a' * ((d : ℝ) - m * q) ^ 2 + f.Λ * ((d : ℝ) - m * q) - f.χ * (q * (1 - q)) * ((d : ℝ) - m * q) * ((m : ℝ) - f.X0)
    + (f.g2 * (q * (1 - q)) + f.b) * ((m : ℝ) - f.X0) ^ 2 + f.A * ((m : ℝ) - f.X0) + f.v * Kt f.τ q m d

lemma F_eq (f : Form) (q : ℝ) (m : ℕ) (d : ℤ) : f.F q m d = PK f f.a q m d + f.J * (1 - q) ^ m := by
  unfold Form.F PK; ring

lemma PK_a (f : Form) (c q : ℝ) (m : ℕ) (d : ℤ) :
    PK f (f.a - c) q m d = PK f f.a q m d - c * ((d : ℝ) - m * q) ^ 2 := by
  unfold PK; ring

/-- Interpolation for `𝔉`: two ends of the interval are enough. -/
lemma two_ends (f : Form) (ha : 0 ≤ f.a) (hχ : 0 ≤ f.χ) (hg : 0 ≤ f.g2) {q1 q2 N D w L : ℝ} (m : ℕ) (d : ℤ)
    (h12 : q1 ≤ q2) (hN : |(m : ℝ) - f.X0| ≤ N) (hD1 : |1 - 2 * q1| ≤ D) (hD2 : |1 - 2 * q2| ≤ D) (hw : 0 ≤ w)
    (hK : ∀ q, q1 ≤ q → q ≤ q2 → f.v * ((m : ℝ) * (m - 1) * K2 f.τ q (m - 2) d) ≤ w)
    (H : ∀ q, q = q1 ∨ q = q2 → L + (q2 - q1) ^ 2 / 8 * (2 * f.a * m ^ 2 + 2 * f.χ * N * (D + (q2 - q1)) * m + f.χ * N + w)
      ≤ PK f (f.a - (q2 - q1) ^ 2 / 8 * f.χ * N) q m d) {q : ℝ} (hq1 : q1 ≤ q) (hq2 : q ≤ q2) :
    L ≤ PK f f.a q m d := by
  obtain ⟨K', hK1, hK2⟩ := Kt_derivs f.τ m d
  set ν := (m : ℝ) - f.X0 with hν
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hN0 : 0 ≤ N := (abs_nonneg _).trans hN
  have hD0 : 0 ≤ D := (abs_nonneg _).trans hD1
  set E := max |(d : ℝ) - m * q1| |(d : ℝ) - m * q2| with hE
  have hE0 : 0 ≤ E := (abs_nonneg _).trans (le_max_left _ _)
  have hχN : 0 ≤ f.χ * N := mul_nonneg hχ hN0
  have de : ∀ q : ℝ, HasDerivAt (fun q : ℝ => (d : ℝ) - m * q) (-m) q := fun q => by
    simpa using ((hasDerivAt_id q).const_mul (m : ℝ)).const_sub (d : ℝ)
  have dk : ∀ q : ℝ, HasDerivAt (fun q : ℝ => q * (1 - q)) (1 - 2 * q) q := fun q => by
    convert! (hasDerivAt_id q).mul ((hasDerivAt_id q).const_sub 1) using 1; simp only [id]; ring
  have dl : ∀ q : ℝ, HasDerivAt (fun q : ℝ => 1 - 2 * q) (-2) q := fun q => by
    simpa using ((hasDerivAt_id q).const_mul (2 : ℝ)).const_sub (1 : ℝ)
  refine interp (f := fun q => PK f f.a q m d)
    (f' := fun q => f.a * (2 * ((d : ℝ) - m * q) * (-m)) + f.Λ * (-m)
      - f.χ * ν * ((1 - 2 * q) * ((d : ℝ) - m * q) + (q * (1 - q)) * (-m)) + f.g2 * (1 - 2 * q) * ν ^ 2 + f.v * K' q)
    (f'' := fun q => 2 * f.a * m ^ 2 + 2 * f.χ * ν * (((d : ℝ) - m * q) + m * (1 - 2 * q)) - 2 * f.g2 * ν ^ 2
      + f.v * ((m : ℝ) * (m - 1) * K2 f.τ q (m - 2) d))
    (S := 2 * f.a * m ^ 2 + 2 * (f.χ * N) * (E + m * D) + w) (q1 := q1) (q2 := q2) (by positivity) ?_ ?_ ?_ ?_ ?_ hq1 hq2
  · intro q
    have h := (((((de q).pow 2).const_mul f.a).add ((de q).const_mul f.Λ)).sub
      ((((dk q).mul (de q)).const_mul (f.χ * ν)))).add ((((dk q).const_mul f.g2).add_const f.b).mul_const (ν ^ 2))
    have h := (h.add_const (f.A * ν)).add ((hK1 q).const_mul f.v)
    convert! h using 1
    · funext q; simp only [PK, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]; ring
    · simp
  · intro q
    have h := ((((de q).const_mul (2 * f.a * -m)).add_const (f.Λ * (-m))).sub
      ((((dl q).mul (de q)).add ((dk q).mul_const (-(m : ℝ)))).const_mul (f.χ * ν))).add
      (((dl q).const_mul f.g2).mul_const (ν ^ 2))
    have h := h.add ((hK2 q).const_mul f.v)
    convert! h using 1
    · funext q; simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]; ring
    · ring
  · intro q h1 h2
    have e1 : |(d : ℝ) - m * q| ≤ E := by
      have a1 : m * q1 ≤ m * q := mul_le_mul_of_nonneg_left h1 hm
      have a2 : m * q ≤ m * q2 := mul_le_mul_of_nonneg_left h2 hm
      rw [abs_le]; constructor
      · have := neg_abs_le ((d : ℝ) - m * q2); have := le_max_right |(d : ℝ) - m * q1| |(d : ℝ) - m * q2|; linarith
      · have := le_abs_self ((d : ℝ) - m * q1); have := le_max_left |(d : ℝ) - m * q1| |(d : ℝ) - m * q2|; linarith
    have e2 : |1 - 2 * q| ≤ D := by
      rw [abs_le] at *; constructor <;> linarith [hD1.1, hD1.2, hD2.1, hD2.2]
    have e3 : ν * (((d : ℝ) - m * q) + m * (1 - 2 * q)) ≤ N * (E + m * D) := by
      refine (le_abs_self _).trans ?_
      rw [abs_mul]
      refine mul_le_mul hN ((abs_add_le _ _).trans (add_le_add e1 ?_)) (abs_nonneg _) hN0
      rw [abs_mul, abs_of_nonneg hm]; exact mul_le_mul_of_nonneg_left e2 hm
    have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ 2 * f.χ by linarith)
    have e5 := hK q h1 h2
    have e6 : 0 ≤ f.g2 * ν ^ 2 := by positivity
    linarith
  all_goals
    have hh : 0 ≤ q2 - q1 := by linarith
  · have h := H q1 (Or.inl rfl)
    have e1 : E ≤ |(d : ℝ) - m * q1| + m * (q2 - q1) := by
      refine max_le (by have := mul_nonneg hm hh; linarith) ?_
      have : (d : ℝ) - m * q2 = ((d : ℝ) - m * q1) + -(m * (q2 - q1)) := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_
      rw [abs_neg, abs_of_nonneg (mul_nonneg hm hh)]
    have e2 : 2 * |(d : ℝ) - m * q1| ≤ 1 + ((d : ℝ) - m * q1) ^ 2 := by
      rw [← sq_abs ((d : ℝ) - m * q1)]; nlinarith [sq_nonneg (|(d : ℝ) - m * q1| - 1)]
    have e3 : 2 * E ≤ 1 + ((d : ℝ) - m * q1) ^ 2 + 2 * (m * (q2 - q1)) := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ (q2 - q1) ^ 2 / 8 * (f.χ * N) by positivity)
    rw [PK_a] at h
    linarith
  · have h := H q2 (Or.inr rfl)
    have e1 : E ≤ |(d : ℝ) - m * q2| + m * (q2 - q1) := by
      refine max_le ?_ (by have := mul_nonneg hm hh; linarith)
      have : (d : ℝ) - m * q1 = ((d : ℝ) - m * q2) + (m * (q2 - q1)) := by ring
      rw [this]; refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg (mul_nonneg hm hh)]
    have e2 : 2 * |(d : ℝ) - m * q2| ≤ 1 + ((d : ℝ) - m * q2) ^ 2 := by
      rw [← sq_abs ((d : ℝ) - m * q2)]; nlinarith [sq_nonneg (|(d : ℝ) - m * q2| - 1)]
    have e3 : 2 * E ≤ 1 + ((d : ℝ) - m * q2) ^ 2 + 2 * (m * (q2 - q1)) := by linarith
    have e4 := mul_le_mul_of_nonneg_left e3 (show 0 ≤ (q2 - q1) ^ 2 / 8 * (f.χ * N) by positivity)
    rw [PK_a] at h
    linarith

set_option maxHeartbeats 1000000 in
/-- The tail `m ≥ M`. -/
lemma tail (f : Form) (ha : 0 < f.a) (hχ : 0 ≤ f.χ) (hg : 0 ≤ f.g2) (hτ : 1 ≤ f.τ) (hv : 0 ≤ f.v) (hJ : 0 ≤ f.J)
    {q kl kh x T : ℝ} {M : ℕ} (h0 : 0 < q) (h1 : q < 1) (hkl0 : 0 < kl) (hkl : kl ≤ q * (1 - q)) (hkh : q * (1 - q) ≤ kh)
    (hx : 0 < x) (hxM : 1 ≤ x ^ 2 * (0.20264 * kl * M)) (α2 α1 : ℝ)
    (hα2 : α2 = f.g2 * kl + f.b - f.χ ^ 2 * kh ^ 2 / (4 * f.a))
    (hα1 : α1 = f.A + min (f.χ * kl * f.Λ) (f.χ * kh * f.Λ) / (2 * f.a))
    (hn : 0 < M - f.X0) (h2 : 0 ≤ α2) (h3 : 0 ≤ 2 * α2 * (M - f.X0) + α1)
    (h4 : T ≤ α2 * (M - f.X0) ^ 2 + α1 * (M - f.X0) - f.Λ ^ 2 / (4 * f.a)
      - f.v * (0.1411 * x ^ 3 + (f.τ - 1) * 0.31832 * x ^ 2 + tt f.τ * 0.2821 * x))
    (m : ℕ) (hm : M ≤ m) (d : ℤ) : T ≤ f.F q m d := by
  have hmM : (M : ℝ) ≤ m := by exact_mod_cast hm
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set κ := q * (1 - q) with hκ
  set n := (M : ℝ) - f.X0 with hn'
  set ν := (m : ℝ) - f.X0 with hν
  have hnν : n ≤ ν := by linarith
  have hκ0 : 0 < κ := by linarith
  have hK := Kt_abs hτ h0.le h1.le m d hx (hxM.trans (by
    have : 0.20264 * kl * M ≤ 0.20264 * κ * m := by gcongr
    have := mul_le_mul_of_nonneg_left this (sq_nonneg x); simpa [hκ, mul_assoc] using this))
  have hK' := mul_le_mul_of_nonneg_left (neg_le_of_abs_le hK) hv
  have hJ' : 0 ≤ f.J * (1 - q) ^ m := mul_nonneg hJ (pow_nonneg (by linarith) _)
  -- completing the square
  have hsq : -(f.Λ - f.χ * κ * ν) ^ 2 / (4 * f.a) ≤ f.a * ((d : ℝ) - m * q) ^ 2 + (f.Λ - f.χ * κ * ν) * ((d : ℝ) - m * q) := by
    rw [div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (2 * f.a * ((d : ℝ) - m * q) + (f.Λ - f.χ * κ * ν))]
  have e : -(f.Λ - f.χ * κ * ν) ^ 2 / (4 * f.a) =
      -f.Λ ^ 2 / (4 * f.a) + f.χ * κ * f.Λ / (2 * f.a) * ν - f.χ ^ 2 * κ ^ 2 / (4 * f.a) * ν ^ 2 := by
    field_simp; ring
  have b2 : α2 ≤ f.g2 * κ + f.b - f.χ ^ 2 * κ ^ 2 / (4 * f.a) := by
    rw [hα2]
    have i1 : f.g2 * kl ≤ f.g2 * κ := by gcongr
    have i2 : f.χ ^ 2 * κ ^ 2 / (4 * f.a) ≤ f.χ ^ 2 * kh ^ 2 / (4 * f.a) := by gcongr
    linarith
  have b1 : α1 ≤ f.A + f.χ * κ * f.Λ / (2 * f.a) := by
    rw [hα1]
    have : min (f.χ * kl * f.Λ) (f.χ * kh * f.Λ) ≤ f.χ * κ * f.Λ := by
      rcases le_total 0 f.Λ with h | h
      · refine (min_le_left _ _).trans ?_; gcongr
      · refine (min_le_right _ _).trans ?_
        have : f.χ * κ ≤ f.χ * kh := by gcongr
        exact mul_le_mul_of_nonpos_right this h
    have : min (f.χ * kl * f.Λ) (f.χ * kh * f.Λ) / (2 * f.a) ≤ f.χ * κ * f.Λ / (2 * f.a) := by gcongr
    linarith
  have hν0 : 0 < ν := by linarith
  have c1 := mul_le_mul_of_nonneg_right b2 (sq_nonneg ν)
  have c2 := mul_le_mul_of_nonneg_right b1 hν0.le
  have c3 : α2 * n ^ 2 + α1 * n ≤ α2 * ν ^ 2 + α1 * ν := by
    have : 0 ≤ (ν - n) * (α2 * (ν + n) + α1) := by
      refine mul_nonneg (by linarith) ?_
      have := mul_le_mul_of_nonneg_left (show 2 * n ≤ ν + n by linarith) h2
      linarith
    have e : (ν - n) * (α2 * (ν + n) + α1) = α2 * ν ^ 2 + α1 * ν - (α2 * n ^ 2 + α1 * n) := by ring
    rw [e] at this; linarith
  have hF : f.F q m d = f.a * ((d : ℝ) - m * q) ^ 2 + (f.Λ - f.χ * κ * ν) * ((d : ℝ) - m * q)
      + (f.g2 * κ + f.b) * ν ^ 2 + f.A * ν + f.v * Kt f.τ q m d + f.J * (1 - q) ^ m := by
    unfold Form.F; ring
  rw [hF]
  have e' : -f.Λ ^ 2 / (4 * f.a) = -(f.Λ ^ 2 / (4 * f.a)) := by ring
  rw [e, e'] at hsq
  linarith

/-- `q(1-q)` on an interval. -/
lemma kappa_lo {q1 q2 q : ℝ} (h1 : q1 ≤ q) (h2 : q ≤ q2) : min (q1 * (1 - q1)) (q2 * (1 - q2)) ≤ q * (1 - q) := by
  rcases le_total (q + q1) 1 with h | h
  · refine (min_le_left _ _).trans ?_; nlinarith
  · refine (min_le_right _ _).trans ?_; nlinarith

lemma kappa_hi {q1 q2 q : ℝ} (h1 : q1 ≤ q) (h2 : q ≤ q2) :
    q * (1 - q) ≤ max (q1 * (1 - q1)) (q2 * (1 - q2)) + (q2 - q1) ^ 2 / 4 := by
  have a := le_max_left (q1 * (1 - q1)) (q2 * (1 - q2))
  have b := le_max_right (q1 * (1 - q1)) (q2 * (1 - q2))
  rcases le_total (q + q1) 1 with h | h
  · rcases le_total (q + q2) 1 with h' | h'
    · nlinarith [sq_nonneg (q2 - q1)]
    · -- here `q ≤ 1/2 + (q₂-q₁)/2` and so on
      nlinarith [sq_nonneg (q2 - q1), sq_nonneg (2 * q - 1), sq_nonneg (q1 + q2 - 1), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 h2),
        sq_nonneg (q - q1 - (q2 - q))]
  · nlinarith [sq_nonneg (q2 - q1)]

end FPL.Rows
