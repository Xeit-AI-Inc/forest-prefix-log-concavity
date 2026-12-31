import FPL.Rows.Sound1

/-!
# The criterion for one cell, behind 7.2 and 7.4

`FPL.Rows.valid_on_cell`: on one cell `[q₁,q₂]` of the `q`-range of a row, a tail condition (S1) for
`m ≥ M` and a condition (S2) at the two ends of the cell for `m < M` give `𝔉(q,m,d) ≥ T` for all `q` of the cell,
all `m` and all `d`.  It is the mathematical content of the row checker, without any rounding: the soundness theorem
of the checker (`FPL.Rows.Dual.cellK_sound`, `FPL/Rows/Check.lean`) is this theorem applied to the tests that the
checker runs, so all four tables rest on it.  No integer arithmetic occurs.  S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-- **Criterion for one cell.**  `PK f a' q m d` is `𝔉` without the term `J(1-q)^m` and with `a'` for `𝖺`. -/
theorem valid_on_cell (f : Form) (ha : 0 < f.a) (hχ : 0 ≤ f.χ) (hg : 0 ≤ f.g2) (hτ : 1 ≤ f.τ) (hv : 0 ≤ f.v)
    (hJ : 0 ≤ f.J) {q1 q2 T : ℝ} (h01 : 0 < q1) (h12 : q1 ≤ q2) (h21 : q2 < 1)
    -- bounds of `κ = q(1-q)` on the cell
    {kl kh : ℝ} (hkl0 : 0 < kl) (hkl : ∀ q, q1 ≤ q → q ≤ q2 → kl ≤ q * (1 - q))
    (hkh : ∀ q, q1 ≤ q → q ≤ q2 → q * (1 - q) ≤ kh)
    -- (S1): the cut `M` and the tail
    {M : ℕ} {x α2 α1 : ℝ} (hx : 0 < x) (hxM : 1 ≤ x ^ 2 * (0.20264 * kl * M))
    (hα2 : α2 = f.g2 * kl + f.b - f.χ ^ 2 * kh ^ 2 / (4 * f.a))
    (hα1 : α1 = f.A + min (f.χ * kl * f.Λ) (f.χ * kh * f.Λ) / (2 * f.a))
    (hn : 0 < M - f.X0) (h2 : 0 ≤ α2) (h3 : 0 ≤ 2 * α2 * (M - f.X0) + α1)
    (h4 : T ≤ α2 * (M - f.X0) ^ 2 + α1 * (M - f.X0) - f.Λ ^ 2 / (4 * f.a)
      - f.v * (0.1411 * x ^ 3 + (f.τ - 1) * 0.31832 * x ^ 2 + (f.τ - 1) ^ 2 / f.τ * 0.2821 * x))
    -- (S2): the two ends of the cell, `m < M`
    {D : ℝ} (hD1 : |1 - 2 * q1| ≤ D) (hD2 : |1 - 2 * q2| ≤ D) {N w : ℕ → ℝ}
    (hN : ∀ m < M, |(m : ℝ) - f.X0| ≤ N m) (hw : ∀ m < M, 0 ≤ w m)
    (hK : ∀ m < M, ∀ q, q1 ≤ q → q ≤ q2 → ∀ d : ℤ, f.v * ((m : ℝ) * (m - 1) * K2 f.τ q (m - 2) d) ≤ w m)
    (S2 : ∀ m < M, ∀ q, q = q1 ∨ q = q2 → ∀ d : ℤ,
      T - f.J * (1 - q2) ^ m + (q2 - q1) ^ 2 / 8 *
          (2 * f.a * m ^ 2 + 2 * f.χ * N m * (D + (q2 - q1)) * m + f.χ * N m + w m)
        ≤ PK f (f.a - (q2 - q1) ^ 2 / 8 * f.χ * N m) q m d) :
    ∀ q, q1 ≤ q → q ≤ q2 → ∀ (m : ℕ) (d : ℤ), T ≤ f.F q m d := by
  intro q hq1 hq2 m d
  have hq0 : 0 < q := h01.trans_le hq1
  have hq1' : q < 1 := hq2.trans_lt h21
  rcases lt_or_ge m M with hm | hm
  · have key := two_ends f ha.le hχ hg (q1 := q1) (q2 := q2) (N := N m) (D := D) (w := w m)
      (L := T - f.J * (1 - q2) ^ m) m d h12 (hN m hm) hD1 hD2 (hw m hm)
      (fun q a b => hK m hm q a b d) (fun q h => S2 m hm q h d) hq1 hq2
    have mono : f.J * (1 - q2) ^ m ≤ f.J * (1 - q) ^ m :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) (by linarith) m) hJ
    rw [F_eq]; linarith
  · exact tail f ha hχ hg hτ hv hJ hq0 hq1' hkl0 (hkl q hq1 hq2) (hkh q hq1 hq2) hx hxM α2 α1 hα2 hα1
      hn h2 h3 h4 m hm d

end FPL.Rows

#print axioms FPL.Rows.valid_on_cell
