import FPL.HardCore.TwoState
import FPL.Width.Main

/-!
# 5.3 (width) from the two-state comparison 3.7

mean to bound     `∑ p_v γ_v`,  `γ_v = χ_v - (1 - r_v) a_v²`      (the sum is `W(A) - Var N_A`, by 3.3)
lower bound       `Λ_v = μ η_v + ν (r_v a_v)²/η_v ≥ 0`
one vertex        `Λ_v ≤ r_v γ_v + (1 - r_v) ∑_{children} Λ + r_v ∑_{grandchildren} Λ`   (`local_ineq`, (E5.6) of the text)

What is used from the earlier files: the one-vertex inequality `local_ineq`, the variance identity 3.3 (`s6_1`), the
choice of roots (`good_rooting`, `childless_mem`), the dictionary 3.1 and `FPL.HardCore.two_state`.
The statements of `width_of_rooting` and `width` are those of the file it replaces.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Width

open FPL FPL.HardCore FPL.HardCore.Forest FPL.HardCore.Telescope

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- `Var N_A ≤ W(A)`, by the two-state comparison 3.7 with `γ_v = χ_v - (1 - r_v) a_v²` and the lower bound `Λ_v`. -/
theorem width_of_rooting (R : Rooting G) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (A : Finset V) (hA : IsInd G A)
    (hch : ∀ v, R.ch v = ∅ → v ∈ A) : var (hc G l) (nA A) ≤ wt G l A := by
  have h1 : var (hc G l) (nA A) = ∑ v, pv G l v * (1 - R.r l v) * aa R l A v ^ 2 := by
    have e : nA A = fun T => ∑ v ∈ T, chi A v := by
      funext T; simp [nA, chi, Finset.sum_ite_mem]
    rw [var, e, FPL.HardCore.s6_1 G R hl]
    exact Finset.sum_congr rfl fun v _ => by unfold aa; ring
  have h2 : wt G l A = ∑ v, pv G l v * chi A v := by simp [wt, chi, Finset.sum_ite_mem]
  have key := two_state R hl (fun v => chi A v - (1 - R.r l v) * aa R l A v ^ 2) (Lb R l A)
    (fun v => by have := local_ineq R hl hl' A hA hch v; unfold Sb at this; linarith)
  have pos : 0 ≤ ∑ v, (if R.par v = none then Lb R l A v else 0) :=
    Finset.sum_nonneg fun v _ => by split; exacts [Lb_nonneg R hl A v, le_rfl]
  have e : ∑ v, pv G l v * (chi A v - (1 - R.r l v) * aa R l A v ^ 2) =
      ∑ v, pv G l v * chi A v - ∑ v, pv G l v * (1 - R.r l v) * aa R l A v ^ 2 := by
    rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun v _ => by ring
  rw [e, ← h1, ← h2] at key
  linarith

/-- The width theorem, statement 5.3. -/
theorem width (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ} (hl : 0 < l)
    (hl' : l ≤ 1 / 4) (A : Finset V) (hA : ClassL G A) :
    var (hc G l) (fun T => (mA G A T : ℝ)) ≤ XA G l A := by
  obtain ⟨R, hR⟩ := good_rooting hG A
  have h1 := width_of_rooting R hl hl' A hA.ind (childless_mem hA R hR)
  have h2 := (FPL.Coins.s3_1c G hl A hA.ind 0).2.1
  have h3 := FPL.Coins.s3_1b G hl A hA.ind
  have hq : 0 < qq l := by unfold qq; positivity
  rw [h2, h3, VA] at h1
  have h4 : 0 ≤ qq l ^ 2 * (XA G l A - var (hc G l) (fun T => (mA G A T : ℝ))) := by linarith
  linarith [nonneg_of_mul_nonneg_right h4 (by positivity)]

end FPL.Width

#print axioms FPL.Width.width_of_rooting
#print axioms FPL.Width.width
