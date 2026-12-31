import Mathlib

/-!
# 3.6: telescoping

`FPL.HardCore.Telescope.transfer`: potentials on the edges of a rooted forest that satisfy one inequality at every
vertex bound the sum of the charges.  `FPL.telescope` is statement 3.6.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Telescope

/-! ## 1. Soundness, on a forest given by a parent map -/

section Forest

variable {V : Type*} [Fintype V]

/-- The children of `v`. -/
noncomputable def ch (par : V → Option V) (v : V) : Finset V := univ.filter fun c => par c = some v

/-- A sum over all children of all vertices is a sum over the vertices that have a parent. -/
lemma sum_ch (par : V → Option V) (Φ : V → ℝ) :
    ∑ v, ∑ i ∈ ch par v, Φ i = ∑ i, if par i = none then 0 else Φ i := by
  simp only [ch, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  cases h : par i with
  | none => simp
  | some u => simp

/-- **Transfer.**  `c v` is the charge of `v` and `Φ v` the potential on the edge from `v` to its parent.  If
`Φ v ≤ c v + ∑ Φ (children)` at every vertex, then the potentials of the roots are at most the total charge. -/
theorem transfer_roots (par : V → Option V) (c Φ : V → ℝ)
    (hloc : ∀ v, Φ v ≤ c v + ∑ i ∈ ch par v, Φ i) :
    ∑ v ∈ univ.filter (fun v => par v = none), Φ v ≤ ∑ v, c v := by
  have h := Finset.sum_le_sum fun v (_ : v ∈ univ) => hloc v
  rw [Finset.sum_add_distrib, sum_ch] at h
  have e : ∑ v, Φ v = ∑ v ∈ univ.filter (fun v => par v = none), Φ v + ∑ i, (if par i = none then 0 else Φ i) := by
    rw [Finset.sum_filter, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun v _ => ?_
    split_ifs <;> simp
  linarith

theorem transfer (par : V → Option V) (c Φ : V → ℝ) (hroot : ∀ v, par v = none → 0 ≤ Φ v)
    (hloc : ∀ v, Φ v ≤ c v + ∑ i ∈ ch par v, Φ i) : 0 ≤ ∑ v, c v :=
  le_trans (Finset.sum_nonneg fun v hv => hroot v (mem_filter.1 hv).2) (transfer_roots par c Φ hloc)

end Forest

end FPL.HardCore.Telescope

namespace FPL

/-- **[3.6] Telescoping.** In a rooted forest, given by its parent map, let `c v` be a number at each vertex and
`Φ v` a number at each vertex (the potential of the edge from `v` to its parent).  If `Φ v ≤ c v + ∑ Φ i` over the
children `i` of `v`, for every `v`, and `Φ v ≥ 0` at every root, then `∑ c v ≥ 0`: each `Φ` occurs once with
each sign. -/
theorem telescope {V : Type*} [Fintype V] (par : V → Option V) (c Φ : V → ℝ)
    (hroot : ∀ v, par v = none → 0 ≤ Φ v) (hloc : ∀ v, Φ v ≤ c v + ∑ i ∈ HardCore.Telescope.ch par v, Φ i) :
    0 ≤ ∑ v, c v :=
  HardCore.Telescope.transfer par c Φ hroot hloc

end FPL

#print axioms FPL.HardCore.Telescope.transfer
#print axioms FPL.telescope
