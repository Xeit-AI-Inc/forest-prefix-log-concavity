import FPL.Width.Tree
import FPL.HardCore.Rooting
import FPL.Coins.Tower
import FPL.Setting
import FPL.Size.Defs

/-!
# 5.3: the choice of roots

A rooting with every root outside `A` where that is possible, so that for `A` in class L every vertex without children
is in `A`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Width

open FPL.HardCore FPL.HardCore.Forest

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- One root in every component, outside `A` where that is possible. -/
lemma good_rooting (hG : G.IsAcyclic) (A : Finset V) :
    ∃ R : Rooting G, ∀ v, R.isRoot v → v ∈ A → ∀ u, G.Reachable v u → u ∈ A := by
  have hex : ∀ c : G.ConnectedComponent, ∃ o, G.connectedComponentMk o = c ∧
      (o ∈ A → ∀ u, G.connectedComponentMk u = c → u ∈ A) := by
    intro c
    by_cases h : ∃ u, G.connectedComponentMk u = c ∧ u ∉ A
    · obtain ⟨u, hu, huA⟩ := h
      exact ⟨u, hu, fun h => absurd h huA⟩
    · push Not at h
      obtain ⟨o, ho⟩ := c.exists_rep
      exact ⟨o, ho, fun _ => h⟩
  choose o ho1 ho2 using hex
  obtain ⟨R, hR⟩ := s2_rooting G hG o ho1
  refine ⟨R, fun v hv hvA u hu => ?_⟩
  have h := (hR v).1 hv
  rw [h] at hvA
  exact ho2 _ hvA u (SimpleGraph.ConnectedComponent.sound hu.symm)

/-- A component that contains three different vertices has size at least three. -/
lemma three_le {a b c v : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (ha : G.Reachable v a)
    (hb : G.Reachable v b) (hc : G.Reachable v c) : 3 ≤ compSize G v := by
  have h : ({a, b, c} : Finset V) ⊆ univ.filter fun u => G.Reachable v u := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    refine mem_filter.2 ⟨mem_univ _, ?_⟩
    rcases hx with rfl | rfl | rfl <;> assumption
  have := card_le_card h
  rwa [card_eq_three.2 ⟨a, b, c, hab, hac, hbc, rfl⟩] at this

/-- Every vertex without children is in `A`. -/
lemma childless_mem {A : Finset V} (hA : ClassL G A) (R : Rooting G)
    (hR : ∀ v, R.isRoot v → v ∈ A → ∀ u, G.Reachable v u → u ∈ A) (v : V) (hv : R.ch v = ∅) :
    v ∈ A := by
  have hnc : ∀ u, R.par u ≠ some v := fun u hu => by
    have : u ∈ R.ch v := (mem_ch R).2 hu
    rw [hv] at this; exact absurd this (Finset.notMem_empty u)
  have hadj : ∀ u, G.Adj v u ↔ R.par v = some u := fun u => by
    rw [R.adj_iff]; exact ⟨fun h => h.resolve_right (hnc u), Or.inl⟩
  cases hp : R.par v with
  | none =>
    -- an isolated vertex
    refine hA.isolated v (card_eq_one.2 ⟨v, ?_⟩)
    ext u
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    refine ⟨fun h => ?_, fun h => h ▸ SimpleGraph.Reachable.refl _⟩
    obtain ⟨p⟩ := h
    cases p with
    | nil => rfl
    | cons h _ => rw [hadj, hp] at h; simp at h
  | some u =>
    have hvu : G.Adj v u := (hadj u).2 hp
    have hN : ∀ x, G.Adj v x ↔ x = u := fun x => by
      rw [hadj, hp, Option.some.injEq]; exact eq_comm
    have hdeg : deg G v = 1 := by
      refine card_eq_one.2 ⟨u, ?_⟩
      ext x; simp [hN]
    by_cases h3 : 3 ≤ compSize G v
    · exact hA.leaf v h3 hdeg
    · -- a component with two vertices; its root is `u`
      have h2 : compSize G v = 2 := by
        have h : ({v, u} : Finset V) ⊆ univ.filter fun x => G.Reachable v x := by
          intro x hx
          simp only [mem_insert, mem_singleton] at hx
          refine mem_filter.2 ⟨mem_univ _, ?_⟩
          rcases hx with rfl | rfl
          exacts [SimpleGraph.Reachable.refl _, hvu.reachable]
        have := card_le_card h
        rw [card_pair hvu.ne] at this
        change 2 ≤ compSize G v at this
        omega
      have hroot : R.isRoot u := by
        cases hq : R.par u with
        | none => exact hq
        | some w =>
          have huw : G.Adj u w := (R.adj_iff u w).2 (Or.inl hq)
          have hwv : v ≠ w := fun h => hnc u (h ▸ hq)
          exact absurd (three_le hvu.ne hwv huw.ne (SimpleGraph.Reachable.refl v) hvu.reachable
            (hvu.reachable.trans huw.reachable)) h3
      rw [hA.pair v u hvu h2]
      exact fun hu => hA.ind v (hR u hroot hu v hvu.symm.reachable) u hu hvu

end FPL.Width
