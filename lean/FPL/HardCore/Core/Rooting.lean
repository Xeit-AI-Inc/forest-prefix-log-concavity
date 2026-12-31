import FPL.HardCore.Core.Defs

/-!
# 3.1: a forest can be rooted

For a forest `G` and one chosen vertex `o c` in every component `c` there is a rooting whose roots are exactly the
chosen vertices.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.HardCore.Core

variable {V : Type} [Fintype V]

omit [Fintype V] in
/-- In a forest the neighbour that is nearer to `r` is unique. -/
lemma nearer_unique (G : SimpleGraph V) (hG : G.IsAcyclic) {r v u u' : V}
    (h : G.Adj v u) (h' : G.Adj v u') (hr : G.Reachable u r) (hr' : G.Reachable u' r)
    (hd : G.dist u r + 1 = G.dist v r) (hd' : G.dist u' r + 1 = G.dist v r) : u = u' := by
  have key : ∀ x, ∀ hx : G.Adj v x, G.Reachable x r → G.dist x r + 1 = G.dist v r →
      ∃ p : G.Walk v r, p.IsPath ∧ p.snd = x := by
    intro x hx hxr hxd
    obtain ⟨q, hq, hql⟩ := hxr.exists_path_of_dist
    refine ⟨q.cons hx, (SimpleGraph.Walk.cons_isPath_iff _ _).2 ⟨hq, fun hv => ?_⟩, by simp⟩
    have h1 := SimpleGraph.dist_le (q.dropUntil v hv)
    have h2 := q.length_dropUntil_le_length hv
    omega
  obtain ⟨p, hp, hpu⟩ := key u h hr hd
  obtain ⟨p', hp', hpu'⟩ := key u' h' hr' hd'
  have : p = p' := congrArg Subtype.val ((hG.subsingleton_path v r).elim ⟨p, hp⟩ ⟨p', hp'⟩)
  rw [← hpu, ← hpu', this]

omit [Fintype V] in
lemma nearer_exists (G : SimpleGraph V) {r v : V} (hr : G.Reachable v r) (hne : v ≠ r) :
    ∃ u, G.Adj v u ∧ G.dist u r + 1 = G.dist v r := by
  obtain ⟨p, hp⟩ := hr.exists_walk_length_eq_dist
  cases p with
  | nil => exact absurd rfl hne
  | @cons _ u _ h q =>
    refine ⟨u, h, ?_⟩
    have h1 := SimpleGraph.dist_le q
    obtain ⟨q', hq'⟩ := q.reachable.exists_walk_length_eq_dist
    have h2 := SimpleGraph.dist_le (q'.cons h)
    simp only [SimpleGraph.Walk.length_cons] at hp h2
    omega

/-- **Roots can be chosen freely**, one in every component of a forest: the parent of `v` is its neighbour
nearer to the root of its component, and the rank is the distance to that root. -/
theorem exists_rooting (G : SimpleGraph V) (hG : G.IsAcyclic) (o : G.ConnectedComponent → V)
    (ho : ∀ c, G.connectedComponentMk (o c) = c) :
    ∃ R : Rooting G, ∀ v, R.isRoot v ↔ v = o (G.connectedComponentMk v) := by
  set ro : V → V := fun v => o (G.connectedComponentMk v) with hro
  have hreach : ∀ v, G.Reachable v (ro v) := fun v =>
    SimpleGraph.ConnectedComponent.exact (ho (G.connectedComponentMk v)).symm
  have hadj : ∀ u v, G.Adj u v → ro u = ro v := fun u v h =>
    congrArg o (SimpleGraph.ConnectedComponent.sound h.reachable)
  let near : V → V → Prop := fun v u => G.Adj v u ∧ G.dist u (ro v) + 1 = G.dist v (ro v)
  let par : V → Option V := fun v => if h : ∃ u, near v u then some h.choose else none
  have hpar : ∀ v u, par v = some u ↔ near v u := by
    intro v u
    by_cases h : ∃ u, near v u
    · have hc := h.choose_spec
      have e : par v = some h.choose := dite_eq_left h
      rw [e, Option.some.injEq]
      refine ⟨fun h' => h' ▸ hc, fun h' => ?_⟩
      have r1 : ∀ x, G.Adj v x → G.Reachable x (ro v) := fun x hx => hx.symm.reachable.trans (hreach v)
      exact nearer_unique G hG hc.1 h'.1 (r1 _ hc.1) (r1 _ h'.1) hc.2 h'.2
    · have e : par v = none := dite_eq_right h
      rw [e]
      exact ⟨fun h' => by simp at h', fun h' => absurd ⟨u, h'⟩ h⟩
  refine ⟨⟨par, fun v => G.dist v (ro v), fun u v => ?_, fun u v h => ?_⟩, fun v => ?_⟩
  · rw [hpar, hpar]
    constructor
    · intro h
      have h1 := hG.dist_eq_dist_add_one_of_adj_of_reachable (ro u) h (hreach u).symm
      rw [SimpleGraph.dist_comm, SimpleGraph.dist_comm (v := v)] at h1
      rcases h1 with h1 | h1
      · exact Or.inl ⟨h, h1.symm⟩
      · exact Or.inr ⟨h.symm, by rw [← hadj u v h]; exact h1.symm⟩
    · rintro (h | h)
      · exact h.1
      · exact h.1.symm
  · obtain ⟨h1, h2⟩ := (hpar v u).1 h
    rw [← hadj v u h1]
    omega
  · change par v = none ↔ v = ro v
    constructor
    · intro h
      by_contra hne
      obtain ⟨u, hu⟩ := nearer_exists G (hreach v) hne
      have := (hpar v u).2 hu
      rw [h] at this; simp at this
    · intro h
      rw [Option.eq_none_iff_forall_ne_some]
      intro u hu
      have h2 := ((hpar v u).1 hu).2
      rw [← h, SimpleGraph.dist_self] at h2
      omega

end FPL.HardCore.Core

#print axioms FPL.HardCore.Core.exists_rooting
