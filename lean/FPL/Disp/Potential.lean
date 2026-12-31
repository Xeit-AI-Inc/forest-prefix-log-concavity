import FPL.Disp.Joint.Core

/-!
# 5.1 without labels

The case of 5.1 (`FPL.Disp.var_two_le`, `FPL/Disp/Joint/Core.lean`) that 5.2 and 5.6(a) use for `θ`: `Var|S|` is `Var(a·n_A + b·n_N)` with `a = b = 1`, and the data do not look at the labels.
(W1), (W2) and (W3) are (E), and (root) at `x = 0`; `K ≥ t` is (root) with (E) at a vertex without children.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Disp

variable {V : Type} [Fintype V]

/-- **[5.1, without labels] Displacement theorem for `Var|S|`.** Let `l > 0` and `K` be given, and functions `g0, g, H, θ`
with `H ≥ 0` and `θ ≥ 0` on `[0,q]`. With `msg x s r z = g0(x) s + g(x) rz + H(x)(rz)²/s` and
`price x Y w = g0(x) Y + g(x) w + H(x) w²/Y` suppose
(root) `msg 0 η r z ≥ 0` for all `Y ≥ 0` and `z`;
(E) for all `Y ≥ 0`, `0 ≤ x ≤ xmax`, `w` (with `w = 0` if `Y = 0`) and both `m = θ(p)` and `m = K - θ(x)`:
`msg x η r (1-w) ≤ m p - p(1-r)(1-w)² + price p Y w`.
Then `Var|S| ≤ K · W` for every forest and every heaviest set. -/
theorem var_le_of_potential (g0 g H θ : ℝ → ℝ) {l K : ℝ} (hl : 0 < l)
    (hH : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ H y) (hθ : ∀ y, 0 ≤ y → y ≤ qq l → 0 ≤ θ y)
    (hroot : ∀ Y z, 0 ≤ Y → 0 ≤ msg g0 g H 0 (etaY l Y) (rY l Y) z)
    (hE : ∀ Y x w m, 0 ≤ Y → (Y = 0 → w = 0) → 0 ≤ x → x ≤ xmax l Y → (m = θ (pY l x Y) ∨ m = K - θ x) →
      msg g0 g H x (etaY l Y) (rY l Y) (1 - w) ≤
        m * pY l x Y - pY l x Y * (1 - rY l Y) * (1 - w) ^ 2 + price g0 g H (pY l x Y) Y w)
    (G : SimpleGraph V) (hG : G.IsAcyclic) (A : Finset V) (hA : Heaviest G l A) :
    var (hc G l) szS ≤ K * wt G l A := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  have er : rY l 0 = qq l := by simp [rY, rhoY, qq]
  have ep : pY l 0 0 = qq l := by simp [pY, er]
  -- a vertex without children and without a parent
  have hK : 1 - qq l ≤ K := by
    have h1 := hroot 0 1 le_rfl
    have h2 := hE 0 0 0 (K - θ 0) le_rfl (fun _ => rfl) le_rfl
      (by unfold xmax; rw [er]; exact div_nonneg (mul_nonneg hl.le (by linarith)) (by nlinarith)) (.inr rfl)
    rw [show price g0 g H (pY l 0 0) 0 0 = 0 by simp [price], ep, er, sub_zero] at h2
    rw [er] at h1
    have h3 := nonneg_of_mul_nonneg_right (show 0 ≤ qq l * (K - θ 0 - (1 - qq l)) by nlinarith [h1.trans h2]) q0
    linarith [hθ 0 le_rfl q0.le]
  have h := var_two_le (D := ⟨fun _ => g0, fun _ => g, fun _ => H, θ, θ⟩) (a := 1) (b := 1) (K := K) hl
    ⟨by linarith, fun _ => hH, hθ, by linarith⟩
    (fun Y x w hY hw hx hx' m hm => hE Y x w m hY hw hx hx' hm)
    (fun Y x w hY hw hx hx' => by
      have e := hE Y x w _ hY hw hx hx' (.inl rfl)
      exact ⟨e, by rintro rfl; exact (hroot Y _ hY).trans e⟩)
    (fun Y x w hY hw hx hx' g' hg => by
      rcases hg with rfl | rfl
      · have e := hE Y x w _ hY hw hx hx' (.inr rfl)
        rw [sub_zero, mul_zero, add_zero]; exact e
      · have e := hE Y x w _ hY hw hx hx' (.inl rfl)
        rw [sub_self, mul_zero, zero_add]; exact e)
    G hG A hA
  linarith

end FPL.Disp

#print axioms FPL.Disp.var_le_of_potential
