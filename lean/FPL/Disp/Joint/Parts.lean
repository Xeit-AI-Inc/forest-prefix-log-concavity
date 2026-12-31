import FPL.Disp.Joint.Core
import FPL.Disp.Potential

/-!
# 5.6(a): `θ ≤ a` and `ω ≤ b` from scalar data

* `theta_le`: `θ ≤ a` (the variance of `|S|`), from the displacement theorem without labels
  `FPL.Disp.var_le_of_potential` (5.1 without labels);
* `omega_le`: `ω ≤ b` (the variance of the width), from 5.1 (`FPL.Disp.var_two_le`) with value `1` on `A`
  and `0` off `A`.

S is claimed, not established.
-/

open Finset

noncomputable section

namespace FPL.Disp.Joint

open FPL FPL.Coins

/-- The conditions for `θ ≤ a` (label-free data): signs, root, and one inequality with three numbers `Y, x, w`. -/
structure ThetaCond (g0 g H θ : ℝ → ℝ) (l K : ℝ) : Prop where
  H_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ H y
  θ_nonneg : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ θ y
  root : ∀ Y z, 0 ≤ Y → 0 ≤ FPL.Disp.msg g0 g H 0 (etaY l Y) (rY l Y) z
  step : ∀ Y x w m, 0 ≤ Y → (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y →
    (m = θ (pY l x Y) ∨ m = K - θ x) →
    FPL.Disp.msg g0 g H x (etaY l Y) (rY l Y) (1 - w) ≤
      m * pY l x Y - pY l x Y * (1 - rY l Y) * (1 - w) ^ 2 + FPL.Disp.price g0 g H (pY l x Y) Y w

variable {V : Type} [Fintype V]

theorem theta_le {g0 g H θ : ℝ → ℝ} {l a : ℝ} (hl : 0 < l) (h : ThetaCond g0 g H θ l ((1 + a) / (1 + l)))
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A ≤ a := by
  have v := FPL.Disp.var_le_of_potential g0 g H θ (K := (1 + a) / (1 + l)) hl h.H_nonneg h.θ_nonneg h.root h.step G hG A hA
  obtain ⟨-, hW, -⟩ := s3_pos G hn hl A hA
  rw [(FPL.Coins.e3_1 G hn hl A hA).2.1, FPL.Coins.one_sub_qq hl] at v
  have h2 : 0 < 1 / (1 + l) * wt G l A := by positivity
  rw [show (1 + a) / (1 + l) * wt G l A = (1 + a) * (1 / (1 + l) * wt G l A) by ring] at v
  linarith [le_of_mul_le_mul_right v h2]

theorem omega_le {D : Data} {l b : ℝ} (hl : 0 < l) (hS : Side D l ((1 + b * l) / (1 + l)) 1)
    (h1 : W1 D l ((1 + b * l) / (1 + l)) 1) (h2 : W2 D l 0) (h3 : W3 D l ((1 + b * l) / (1 + l)) 0)
    (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    omega G l A ≤ b := by
  have v := var_two_le (a := 1) (b := 0) hl hS h1 h2 h3 G hG A hA
  obtain ⟨hX, -, -⟩ := s3_pos G hn hl A hA
  have v' : var (hc G l) (nA A) ≤ (1 + b * l) / (1 + l) * wt G l A := by
    have e : (0:ℝ) ^ 2 * var (hc G l) szS + 2 * 0 * (1 - 0) * cov (hc G l) (nA A) szS
        + (1 - 0) ^ 2 * var (hc G l) (nA A) = var (hc G l) (nA A) := by ring
    rwa [e] at v
  have hq := qq_pos hl
  rw [(FPL.Coins.e3_1 G hn hl A hA).2.2.1, s3_1b G hl A hA.1] at v'
  have e2 : (1 + b * l) / (1 + l) * (qq l * XA G l A)
      = (1 - qq l) * (qq l * XA G l A) + qq l ^ 2 * XA G l A * b := by
    unfold qq; have : (0:ℝ) < 1 + l := by linarith
    field_simp
    ring
  rw [e2] at v'
  have h4 : 0 < qq l ^ 2 * XA G l A := by positivity
  have h5 : qq l ^ 2 * XA G l A * omega G l A ≤ qq l ^ 2 * XA G l A * b := by linarith
  exact le_of_mul_le_mul_left h5 h4

end FPL.Disp.Joint

#print axioms FPL.Disp.Joint.theta_le
#print axioms FPL.Disp.Joint.omega_le
