import FPL.HardCore.Telescope
import FPL.HardCore.Subtree
import FPL.HardCore.Innovations

/-!
# 3.7: the two-state comparison lemma

On a rooted forest let `γ` and `L` be numbers at the vertices with
`L v ≤ r v γ v + (1 - r v) ∑_{children} L + r v ∑_{grandchildren} L` at every vertex.
Then `∑_{roots} L ≤ ∑ p v γ v`, the mean of `∑_{v ∈ S} γ v`.

The reason: `L v` is then a lower bound of the mean of `∑ γ` over the part of `S` in the subtree of `v`, given that the
parent of `v` is not in `S`; that mean obeys the recursion with equality.  The proof here is 3.6 (`transfer`) with
`Φ v = (1 - π_v) L v + π_v ∑_{children} L`, the mean of the bound over the two states of the parent.

5.3 is its use (`FPL/Width/Telescoped.lean`).  S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore

open FPL FPL.HardCore FPL.HardCore.Forest FPL.HardCore.Telescope

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- A lower bound that obeys the two-state recursion at every vertex bounds the mean of `∑_{v ∈ S} γ v`. -/
theorem two_state (R : Rooting G) {l : ℝ} (hl : 0 < l) (γ L : V → ℝ)
    (h : ∀ v, L v ≤ R.r l v * γ v + (1 - R.r l v) * ∑ i ∈ R.ch v, L i
      + R.r l v * ∑ i ∈ R.ch v, ∑ j ∈ R.ch i, L j) :
    ∑ v, (if R.par v = none then L v else 0) ≤ ∑ v, pv G l v * γ v := by
  have key : 0 ≤ ∑ v, (pv G l v * γ v - if R.par v = none then L v else 0) := by
    refine transfer R.par _ (fun v => if R.par v = none then 0 else
      (1 - R.pi l v) * L v + R.pi l v * ∑ j ∈ R.ch v, L j) ?_ ?_
    · intro v hv; simp [hv]
    · intro v
      have hchv : Telescope.ch R.par v = R.ch v := by
        ext c; simp [Telescope.ch, mem_ch]
      have hsum : ∑ i ∈ Telescope.ch R.par v, (if R.par i = none then 0 else
          (1 - R.pi l i) * L i + R.pi l i * ∑ j ∈ R.ch i, L j) =
          (1 - pv G l v) * ∑ i ∈ R.ch v, L i + pv G l v * ∑ i ∈ R.ch v, ∑ j ∈ R.ch i, L j := by
        rw [hchv, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i hi => ?_
        have hp : R.par i ≠ none := by rw [(mem_ch R).1 hi]; simp
        rw [ite_eq_right hp, pi_of_ch R l hi]
      rw [hsum]
      have h' := mul_le_mul_of_nonneg_left (h v)
        (show 0 ≤ 1 - R.pi l v by linarith [pi_lt_one R hl v])
      by_cases hv : R.par v = none
      · have hπ : R.pi l v = 0 := by unfold Rooting.pi; rw [hv]
        rw [ite_eq_left hv, ite_eq_left hv, pv_eq R hl v]
        rw [hπ] at h' ⊢
        linarith
      · rw [ite_eq_right hv, ite_eq_right hv, pv_eq R hl v]
        linarith
  rw [Finset.sum_sub_distrib] at key
  linarith

end FPL.HardCore

#print axioms FPL.HardCore.two_state
