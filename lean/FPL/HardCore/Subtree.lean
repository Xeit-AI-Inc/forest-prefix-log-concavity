import FPL.HardCore.Recursion
import FPL.HardCore.Core.Recursion

/-!
# 3.1(c): `p_v = (1 - π_v) r_v`

The occupation probabilities along a rooting, and the bounds that follow.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V}

lemma pv_eq (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : pv G l v = (1 - R.pi l v) * R.r l v :=
  Core.pv_eq R hl v

lemma pi_nonneg (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : 0 ≤ R.pi l v := Core.pi_nonneg R hl v

lemma pv_le_r (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : pv G l v ≤ R.r l v := Core.pv_le_r R hl v

lemma pi_lt_one (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) : R.pi l v < 1 := Core.pi_lt_one R hl v

/-- **[3.1(c)]** `p_v = (1 - π_v) r_v`; also `p_v/ρ_v = (1-π_v)(1-r_v) = 1 - π_v - p_v`, and `0 < p_v ≤ r_v ≤ q`. -/
theorem _root_.FPL.HardCore.marginal_eq (G : SimpleGraph V) (R : Rooting G) {l : ℝ} (hl : 0 < l) (v : V) :
    pv G l v = (1 - R.pi l v) * R.r l v ∧ pv G l v / R.rho l v = (1 - R.pi l v) * (1 - R.r l v) ∧
      pv G l v / R.rho l v = 1 - R.pi l v - pv G l v ∧
      0 < pv G l v ∧ pv G l v ≤ R.r l v ∧ R.r l v ≤ qq l := by
  have h1 := pv_eq R hl v
  have h2 : pv G l v / R.rho l v = (1 - R.pi l v) * (1 - R.r l v) := by
    rw [div_eq_iff (Core.rho_pos R hl v).ne', h1]
    nth_rewrite 1 [Core.r_eq_rho_mul R hl v]
    ring
  refine ⟨h1, h2, ?_, Core.pv_pos G hl v, pv_le_r R hl v, Core.r_le_qq R hl v⟩
  rw [h2, h1]; ring

end FPL.HardCore.Forest

#print axioms FPL.HardCore.marginal_eq
