import FPL.Disp.Mixed.Window
import FPL.Disp.Mixed.Low

/-!
# 5.6(b): the mixed bound (M), one line

`mixed_line`: for every forest with a vertex, every heaviest `A` and every activity `121/100 ≤ l ≤ 251/100`

  `θ + (7/50) ω - R/4 ≤ 557/1000 + (l - 9/5)² / 4`.

It follows from two certificates: `FPL.Disp.Mixed.Low.mixed_low` on `[121/100, 161/100]` and
`FPL.Disp.Mixed.Window.mixed_window` on `[161/100, 251/100]`.

S is claimed, not established.
-/

open Finset
open scoped Classical
namespace FPL.Disp.Mixed
open FPL

/-- The bound, a parabola in the activity. -/
noncomputable def M (l : ℝ) : ℝ := 557 / 1000 + (l - 9 / 5) ^ 2 / 4

/-- The certificate's bound is below the parabola: after clearing `4 (1 + l)` a cubic with no zero in the window. -/
lemma cert_le {l : ℝ} (h0 : 161 / 100 ≤ l) (h1 : l ≤ 251 / 100) :
    (324689 : ℝ) / 500000 + (l - 2) * ((72309 : ℝ) / 1000000 + (l - 2) * ((260071 : ℝ) / 1000000))
      - 1 / (4 * (1 + l)) ≤ M l := by
  have u : (0 : ℝ) < 4 * (1 + l) := by linarith
  have e : M l - ((324689 : ℝ) / 500000 + (l - 2) * ((72309 : ℝ) / 1000000 + (l - 2) * ((260071 : ℝ) / 1000000))
      - 1 / (4 * (1 + l)))
      = ((M l - ((324689 : ℝ) / 500000 + (l - 2) * ((72309 : ℝ) / 1000000 + (l - 2) * ((260071 : ℝ) / 1000000))))
          * (4 * (1 + l)) + 1) / (4 * (1 + l)) := by
    field_simp
    ring
  have key : 0 ≤ (M l - ((324689 : ℝ) / 500000 + (l - 2) * ((72309 : ℝ) / 1000000
      + (l - 2) * ((260071 : ℝ) / 1000000)))) * (4 * (1 + l)) + 1 := by
    unfold M
    nlinarith [mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h0),
      mul_nonneg (mul_nonneg (sub_nonneg.2 h0) (sub_nonneg.2 h1)) (sub_nonneg.2 h1)]
  have := div_nonneg key u.le
  rw [← e] at this
  linarith

/-- The bound of the certificate on `[121/100, 161/100]` is below the parabola. -/
lemma cert_low_le {l : ℝ} (h0 : 121 / 100 ≤ l) (h1 : l ≤ 161 / 100) :
    (64983 : ℝ) / 100000 + (l - 2) * ((7173 : ℝ) / 100000 + (l - 2) * ((5229 : ℝ) / 20000))
      - 1 / (4 * (1 + l)) ≤ M l := by
  have u : (0 : ℝ) < 4 * (1 + l) := by linarith
  have e : M l - ((64983 : ℝ) / 100000 + (l - 2) * ((7173 : ℝ) / 100000 + (l - 2) * ((5229 : ℝ) / 20000))
      - 1 / (4 * (1 + l)))
      = ((M l - ((64983 : ℝ) / 100000 + (l - 2) * ((7173 : ℝ) / 100000 + (l - 2) * ((5229 : ℝ) / 20000))))
          * (4 * (1 + l)) + 1) / (4 * (1 + l)) := by
    field_simp
    ring
  have key : 0 ≤ (M l - ((64983 : ℝ) / 100000 + (l - 2) * ((7173 : ℝ) / 100000
      + (l - 2) * ((5229 : ℝ) / 20000)))) * (4 * (1 + l)) + 1 := by
    unfold M
    have a := sub_nonneg.2 h0
    have b := sub_nonneg.2 h1
    nlinarith [mul_nonneg (mul_nonneg a a) a, mul_nonneg (mul_nonneg a a) b,
      mul_nonneg (mul_nonneg a b) b, mul_nonneg (mul_nonneg b b) b]
  have := div_nonneg key u.le
  rw [← e] at this
  linarith

/-- **5.6(b) in one line**, on `121/100 ≤ λ ≤ 251/100`. -/
theorem mixed_line {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V)
    {l : ℝ} (h0 : 121 / 100 ≤ l) (h1 : l ≤ 251 / 100) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 7 / 50 * omega G l A - 1 / 4 * RR G l A ≤ 557 / 1000 + (l - 9 / 5) ^ 2 / 4 := by
  rcases le_total l (161 / 100) with c | c
  · exact le_trans (Mixed.Low.mixed_low G hG hn h0 c A hA) (cert_low_le h0 c)
  · exact le_trans (Mixed.Window.mixed_window G hG hn c h1 A hA) (cert_le c h1)

/-- The parabola on an interval is at most its value at one of the ends. -/
lemma M_le {a b l B : ℝ} (h0 : a ≤ l) (h1 : l ≤ b) (ha : M a ≤ B) (hb : M b ≤ B) : M l ≤ B := by
  unfold M at *
  rcases le_total l (9 / 5) with c | c
  · nlinarith [mul_nonneg (sub_nonneg.2 h0) (show 0 ≤ 9 / 5 - l + (9 / 5 - a) by linarith)]
  · nlinarith [mul_nonneg (sub_nonneg.2 h1) (show 0 ≤ l - 9 / 5 + (b - 9 / 5) by linarith)]

end FPL.Disp.Mixed
#print axioms FPL.Disp.Mixed.mixed_line
