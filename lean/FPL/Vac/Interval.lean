import FPL.Vac.Dense.Closed
import FPL.Rows.Defs

/-!
# Rational bounds of the two exponents of 5.5(c) on an interval of `q`

5.5(c) says `E t^m ≤ exp(-a(q) X - c(q) N₃)` with `a(q) = aex (ϑ q) q`, `c(q) = cex (ϑ q) q ≥ 0` and the closed
`ϑ(q) = (1-q)(√(1+q²+2q³) - 1 + q)/q`.  A checker that works on an interval `[lo, hi]` of `q` needs numbers below
`a(q)` and `c(q)` there.  They are bounds by monotonicity:

* `λ₀ ≤ (√(1+q²+2q³) - 1)/q ≤ λ₁` follows from `2λ₀ ≤ 2 lo² + (1-λ₀²) lo` and `2 hi² + (1-λ₁²) hi ≤ 2λ₁`
  (square the root; the left sides of the two resulting quadratics increase with `q`), and `ϑ = (1-q)(1 + that)`;
* `Lq ≤ log(1+q) ≤ Uq` and `M ≤ -log(1-q)` from partial sums of `artanh`;
* `a(q) = ϑ (1+q) log(1+q) ≥ (1-hi²)(1+λ₀) Lq`;
* `c(q) = log(1+q) - ϑ (2 log(1+q) + log(1-q)/(1+q)) ≥ Lq - (1-lo)(1+λ₁)(2 Uq - M/(1+hi))`.

`pieceOK` is this list of rational inequalities and `piece_sound` its meaning.  The checker of the rows
(`FPL/Rows/High/Check.lean`) calls it on the parts of `[q₁, q₂]` that it cuts.  No activity of the theorem is read from
a table of these numbers.  S is claimed, not established.
-/

open Real Finset

namespace FPL.Vac
open FPL

/-- One part `[lo, hi]` of an interval of `q` (`lo` is the end of the part before it). -/
structure VPiece where
  hi : ℚ
  lam0 : ℚ
  lam1 : ℚ
  Lq : ℚ
  Uq : ℚ
  M : ℚ

/-- Partial sum of `artanh`. -/
def ser (z : ℚ) (n : ℕ) : ℚ := ∑ k ∈ Finset.range n, z ^ (2 * k + 1) / (2 * k + 1)

/-- The rational inequalities of one part. -/
def pieceOK (lo : ℚ) (p : VPiece) (a c : ℚ) : Bool :=
  decide (0 < lo ∧ lo ≤ p.hi ∧ p.hi < 1) &&
  decide (0 ≤ p.lam0 ∧ p.lam0 ≤ 1 ∧ 0 ≤ p.lam1 ∧ p.lam1 ≤ 1) &&
  decide (2 * p.lam0 ≤ 2 * lo ^ 2 + (1 - p.lam0 ^ 2) * lo) &&
  decide (2 * p.hi ^ 2 + (1 - p.lam1 ^ 2) * p.hi ≤ 2 * p.lam1) &&
  decide (0 ≤ p.Lq ∧ p.Lq ≤ 2 * ser (lo / (2 + lo)) 4) &&
  decide (2 * (ser (p.hi / (2 + p.hi)) 4 + (p.hi / (2 + p.hi)) ^ 9 / (1 - (p.hi / (2 + p.hi)) ^ 2)) ≤ p.Uq) &&
  decide (p.M ≤ 2 * ser (lo / (2 - lo)) 8) &&
  decide (0 ≤ 2 * p.Uq - p.M / (1 + p.hi)) &&
  decide (a ≤ (1 - p.hi ^ 2) * (1 + p.lam0) * p.Lq) &&
  decide (c ≤ p.Lq - (1 - lo) * (1 + p.lam1) * (2 * p.Uq - p.M / (1 + p.hi)))

lemma ser_cast (z : ℚ) (n : ℕ) :
    ((ser z n : ℚ) : ℝ) = ∑ k ∈ Finset.range n, (z : ℝ) ^ (2 * k + 1) / (2 * k + 1) := by
  unfold ser; push_cast; rfl

/-- The bounds of `a(q)` and `c(q)` on one part. -/
theorem piece_sound {lo a c : ℚ} {p : VPiece} (h : pieceOK lo p a c = true) {q : ℝ} (h1 : (lo : ℝ) ≤ q)
    (h2 : q ≤ p.hi) : (a : ℝ) ≤ aex (th q) q ∧ (c : ℝ) ≤ cex (th q) q := by
  simp only [pieceOK, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨lo0, lohi, hi1⟩, l00, l01, l10, l11⟩, c0⟩, c1⟩, Lq0, LqS⟩, UqS⟩, MS⟩, W0⟩, ha⟩, hc⟩ := h
  have lo0' : (0 : ℝ) < lo := by exact_mod_cast lo0
  have hi1' : (p.hi : ℝ) < 1 := by exact_mod_cast hi1
  have q0 : 0 < q := lt_of_lt_of_le lo0' h1
  have q1 : q < 1 := lt_of_le_of_lt h2 hi1'
  have hi0 : (0 : ℝ) < p.hi := lt_of_lt_of_le q0 h2
  have l00' : (0 : ℝ) ≤ p.lam0 := by exact_mod_cast l00
  have l01' : (p.lam0 : ℝ) ≤ 1 := by exact_mod_cast l01
  have l10' : (0 : ℝ) ≤ p.lam1 := by exact_mod_cast l10
  have l11' : (p.lam1 : ℝ) ≤ 1 := by exact_mod_cast l11
  have c0' : 2 * (p.lam0 : ℝ) ≤ 2 * (lo : ℝ) ^ 2 + (1 - (p.lam0 : ℝ) ^ 2) * lo := by
    have := (Rat.cast_le (K := ℝ)).2 c0; push_cast at this; exact this
  have c1' : 2 * (p.hi : ℝ) ^ 2 + (1 - (p.lam1 : ℝ) ^ 2) * p.hi ≤ 2 * p.lam1 := by
    have := (Rat.cast_le (K := ℝ)).2 c1; push_cast at this; exact this
  -- the root
  have s0 : (0 : ℝ) ≤ 1 + q ^ 2 + 2 * q ^ 3 := by positivity
  have r2 : rr q ^ 2 = 1 + q ^ 2 + 2 * q ^ 3 := sq_sqrt s0
  have rnn : 0 ≤ rr q := sqrt_nonneg _
  have low : 1 + p.lam0 * q ≤ rr q := by
    have k : 2 * (p.lam0 : ℝ) ≤ 2 * q ^ 2 + (1 - (p.lam0 : ℝ) ^ 2) * q := by
      have t : 0 ≤ 1 - (p.lam0 : ℝ) ^ 2 := sub_nonneg.2 (pow_le_one₀ l00' l01')
      have m1 := mul_le_mul_of_nonneg_left h1 t
      have m2 : (lo : ℝ) ^ 2 ≤ q ^ 2 := pow_le_pow_left₀ lo0'.le h1 2
      linarith
    have sq : (1 + p.lam0 * q) ^ 2 ≤ rr q ^ 2 := by
      rw [r2]; linear_combination q * k
    exact (abs_le_of_sq_le_sq' sq rnn).2
  have up : rr q ≤ 1 + p.lam1 * q := by
    have k : 2 * q ^ 2 + (1 - (p.lam1 : ℝ) ^ 2) * q ≤ 2 * p.lam1 := by
      have t : 0 ≤ 1 - (p.lam1 : ℝ) ^ 2 := sub_nonneg.2 (pow_le_one₀ l10' l11')
      have m1 := mul_le_mul_of_nonneg_left h2 t
      have m2 : q ^ 2 ≤ (p.hi : ℝ) ^ 2 := pow_le_pow_left₀ q0.le h2 2
      linarith
    have nn : (0 : ℝ) ≤ 1 + p.lam1 * q := by positivity
    have sq : rr q ^ 2 ≤ (1 + p.lam1 * q) ^ 2 := by
      rw [r2]; linear_combination q * k
    exact (abs_le_of_sq_le_sq' sq nn).2
  have thlo : (1 - q) * (1 + p.lam0) ≤ th q := by
    unfold th; rw [le_div_iff₀ q0]
    have := mul_le_mul_of_nonneg_left (show (p.lam0 : ℝ) * q + q ≤ rr q - 1 + q by linarith) (by linarith : (0:ℝ) ≤ 1 - q)
    exact le_trans (le_of_eq (by ring)) this
  have thhi : th q ≤ (1 - q) * (1 + p.lam1) := by
    unfold th; rw [div_le_iff₀ q0]
    have := mul_le_mul_of_nonneg_left (show rr q - 1 + q ≤ (p.lam1 : ℝ) * q + q by linarith) (by linarith : (0:ℝ) ≤ 1 - q)
    exact le_trans this (le_of_eq (by ring))
  have th0 : 0 ≤ th q := le_trans (mul_nonneg (by linarith) (by linarith)) thlo
  -- the logarithms
  have zlo : (0 : ℝ) ≤ (lo / (2 + lo) : ℚ) := by push_cast; positivity
  have zlo1 : ((lo / (2 + lo) : ℚ) : ℝ) < 1 := by
    push_cast; rw [div_lt_one (by positivity)]; linarith
  have Llo : (p.Lq : ℝ) ≤ log (1 + q) := by
    have h3 := log_lower (r := (p.Lq : ℝ)) zlo zlo1 4 (by
      rw [← ser_cast]; exact_mod_cast LqS)
    have e : (1 + ((lo / (2 + lo) : ℚ) : ℝ)) / (1 - ((lo / (2 + lo) : ℚ) : ℝ)) = 1 + lo := by
      push_cast
      have a1 : (2 : ℝ) + lo ≠ 0 := by positivity
      have a2 : (1 : ℝ) - lo / (2 + lo) = 2 / (2 + lo) := by field_simp; ring
      rw [a2]; field_simp; ring
    rw [e] at h3
    exact h3.trans (log_le_log (by linarith) (by linarith))
  have zhi : (0 : ℝ) ≤ (p.hi / (2 + p.hi) : ℚ) := by push_cast; positivity
  have zhi1 : ((p.hi / (2 + p.hi) : ℚ) : ℝ) < 1 := by
    push_cast; rw [div_lt_one (by positivity)]; linarith
  have Lhi : log (1 + q) ≤ p.Uq := by
    have h3 := log_upper (r := (p.Uq : ℝ)) zhi zhi1 4 (by
      have := (Rat.cast_le (K := ℝ)).2 UqS
      rw [Rat.cast_mul, Rat.cast_add, ser_cast] at this
      push_cast at this ⊢
      exact this)
    have e : (1 + ((p.hi / (2 + p.hi) : ℚ) : ℝ)) / (1 - ((p.hi / (2 + p.hi) : ℚ) : ℝ)) = 1 + p.hi := by
      push_cast
      have a1 : (2 : ℝ) + p.hi ≠ 0 := by positivity
      have a2 : (1 : ℝ) - p.hi / (2 + p.hi) = 2 / (2 + p.hi) := by field_simp; ring
      rw [a2]; field_simp; ring
    rw [e] at h3
    exact (log_le_log (by linarith) (by linarith)).trans h3
  have wlo : (0 : ℝ) ≤ (lo / (2 - lo) : ℚ) := by
    push_cast; exact div_nonneg lo0'.le (by linarith)
  have wlo1 : ((lo / (2 - lo) : ℚ) : ℝ) < 1 := by
    push_cast; rw [div_lt_one (by linarith)]; linarith
  have Mlo : (p.M : ℝ) ≤ -log (1 - q) := by
    have h3 := log_lower (r := (p.M : ℝ)) wlo wlo1 8 (by
      rw [← ser_cast]; exact_mod_cast MS)
    have e : (1 + ((lo / (2 - lo) : ℚ) : ℝ)) / (1 - ((lo / (2 - lo) : ℚ) : ℝ)) = (1 - (lo : ℝ))⁻¹ := by
      push_cast
      have a1 : (2 : ℝ) - lo ≠ 0 := by linarith
      have a3 : (1 : ℝ) - lo ≠ 0 := by linarith
      have a2 : (1 : ℝ) - lo / (2 - lo) = 2 * (1 - lo) / (2 - lo) := by field_simp; ring
      rw [a2]; field_simp; ring
    rw [e, log_inv] at h3
    have := log_le_log (by linarith : (0:ℝ) < 1 - q) (by linarith : 1 - q ≤ 1 - (lo:ℝ))
    linarith
  -- the two numbers
  have Lq0' : (0 : ℝ) ≤ p.Lq := by exact_mod_cast Lq0
  have L0 : 0 ≤ log (1 + q) := Lq0'.trans Llo
  have W0' : (0 : ℝ) ≤ 2 * p.Uq - p.M / (1 + p.hi) := by
    have := (Rat.cast_le (K := ℝ)).2 W0; push_cast at this; exact this
  constructor
  · have ha' : (a : ℝ) ≤ (1 - (p.hi : ℝ) ^ 2) * (1 + p.lam0) * p.Lq := by
      have := (Rat.cast_le (K := ℝ)).2 ha; push_cast at this; exact this
    have e : aex (th q) q = th q * ((1 + q) * log (1 + q)) := rfl
    rw [e]
    refine ha'.trans ?_
    have m1 : (1 - (p.hi : ℝ) ^ 2) * (1 + p.lam0) ≤ (1 - q ^ 2) * (1 + p.lam0) :=
      mul_le_mul_of_nonneg_right (sub_le_sub_left (pow_le_pow_left₀ q0.le h2 2) 1) (by linarith)
    have m2 : (0 : ℝ) ≤ (1 - q ^ 2) * (1 + p.lam0) := mul_nonneg (sub_nonneg.2 (pow_le_one₀ q0.le q1.le)) (by linarith)
    have m3 := mul_le_mul m1 Llo Lq0' m2
    have m4 := mul_le_mul_of_nonneg_right thlo (mul_nonneg (by linarith : (0:ℝ) ≤ 1 + q) L0)
    calc (1 - (p.hi : ℝ) ^ 2) * (1 + p.lam0) * p.Lq ≤ (1 - q ^ 2) * (1 + p.lam0) * log (1 + q) := m3
      _ = (1 - q) * (1 + p.lam0) * ((1 + q) * log (1 + q)) := by ring
      _ ≤ _ := m4
  · have hc' : (c : ℝ) ≤ p.Lq - (1 - (lo : ℝ)) * (1 + p.lam1) * (2 * p.Uq - p.M / (1 + p.hi)) := by
      have := (Rat.cast_le (K := ℝ)).2 hc; push_cast at this; exact this
    have e : cex (th q) q = log (1 + q) - th q * (2 * log (1 + q) - (-log (1 - q)) / (1 + q)) := by
      have a1 : (1 : ℝ) + q ≠ 0 := by positivity
      have a2 : q ≠ 0 := q0.ne'
      have k : q / (1 + q) * (2 * g1 q - g0 q) = 2 * log (1 + q) - (-log (1 - q)) / (1 + q) := by
        unfold g1 KK g0
        generalize log (1 + q) = L
        generalize log (1 - q) = M
        field_simp
      unfold cex
      rw [mul_assoc, k]
    rw [e]
    have W : 2 * log (1 + q) - (-log (1 - q)) / (1 + q) ≤ 2 * p.Uq - p.M / (1 + p.hi) := by
      have d : (p.M : ℝ) / (1 + p.hi) ≤ (-log (1 - q)) / (1 + q) := by
        have mnn : 0 ≤ -log (1 - q) := by
          have := log_nonpos (by linarith : (0:ℝ) ≤ 1 - q) (by linarith : 1 - q ≤ 1)
          linarith
        rcases le_total (p.M : ℝ) 0 with s | s
        · exact (div_nonpos_of_nonpos_of_nonneg s (by positivity)).trans (div_nonneg mnn (by positivity))
        · exact div_le_div₀ mnn Mlo (by positivity) (by linarith)
      linarith
    have t1 : th q ≤ (1 - (lo : ℝ)) * (1 + p.lam1) :=
      thhi.trans (mul_le_mul_of_nonneg_right (by linarith) (by linarith))
    have := mul_le_mul_of_nonneg_left W th0
    have := mul_le_mul_of_nonneg_right t1 W0'
    linarith

end FPL.Vac

#print axioms FPL.Vac.piece_sound
