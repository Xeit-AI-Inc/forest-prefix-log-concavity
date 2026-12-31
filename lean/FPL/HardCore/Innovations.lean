import FPL.HardCore.Subtree
import FPL.Setting
import FPL.HardCore.Core.Variance

/-!
# 3.3: the sum over the non-roots

The sum over the vertices with a parent, and the variance identity of 3.3 in that form (`FPL.HardCore.s6_1`).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A sum over the non-roots, grouped by the parent. -/
lemma sum_nonroot (R : Rooting G) (f : V → V → ℝ) :
    ∑ x, ∑ v ∈ R.ch x, f x v = ∑ v, (match R.par v with | none => 0 | some x => f x v) := by
  rw [Core.sum_children]
  exact sum_congr rfl fun v _ => by cases R.par v <;> rfl

lemma pi_of_ch (R : Rooting G) (l : ℝ) {x v : V} (h : v ∈ R.ch x) : R.pi l v = pv G l x := Core.pi_of_ch R l h

/-- 6.1 -/
theorem _root_.FPL.HardCore.s6_1 (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (c c' : V → ℝ) :
    cov (hc G l) (fun T => ∑ v ∈ T, c v) (fun T => ∑ v ∈ T, c' v) =
      ∑ v, pv G l v * (1 - R.r l v) * R.dcoef l c v * R.dcoef l c' v :=
  Core.cov_eq_sum R hl c c'

end FPL.HardCore.Forest

#print axioms FPL.HardCore.s6_1
