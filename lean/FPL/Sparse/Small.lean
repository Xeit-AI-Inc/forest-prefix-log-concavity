import FPL.Sparse.IndepPoly
/-!
# 4.5: components with at most two vertices

Statement 4.5: if every component of a forest has at most two vertices, `i_{k-1} i_{k+1} < i_k²`
for `0 < k < α`.  The independence polynomial is a product of factors `1 + x` and `1 + 2x`, and the product lemma 4.A
(for polynomials: `LC.mul`) multiplies them one at a time.

S is claimed, not established.
-/

open Finset Polynomial
open scoped Classical

namespace FPL.Sparse
open LogConcave Census

namespace Small

/-- A factor `1 + c x` keeps "no gaps, and strictly log-concave up to every `K`" (4.A). -/
lemma factor {p : ℕ[X]} (h : DownClosed p ∧ ∀ K, LC K p) (c : ℕ) :
    DownClosed ((1 + C c * X) * p) ∧ ∀ K, LC K ((1 + C c * X) * p) := by
  have e : ∀ j, (1 + C c * X : ℕ[X]).coeff (j + 2) = 0 := fun j => by simp [coeff_one]
  have d : DownClosed (1 + C c * X : ℕ[X]) := fun j h => by
    rcases j with _ | j
    · simp
    · exact absurd (e j) h
  refine ⟨d.mul h.1, fun K => LC.mul d h.1 (fun k h1 _ h0 => ?_) (h.2 K)⟩
  obtain _ | _ | k := k
  · omega
  · rw [show 0 + 1 + 1 = 0 + 2 from rfl, e, mul_zero]; exact pow_pos (Nat.pos_of_ne_zero h0) 2
  · exact absurd (e k) h0

variable {V : Type} [Fintype V] (G : SimpleGraph V)

/-- If every vertex has at most one neighbour, removing an isolated vertex or an edge removes a factor `1 + x` or
`1 + 2x`. -/
lemma ipoly_good (hnb : ∀ v u w, G.Adj v u → G.Adj v w → u = w) (U : Finset V) :
    DownClosed (ipoly G U) ∧ ∀ K, LC K (ipoly G U) := by
  induction U using Finset.strongInduction with
  | _ U ih =>
    rcases U.eq_empty_or_nonempty with rfl | ⟨v, hv⟩
    · rw [ipoly_empty]; exact ⟨DownClosed.one, LC.one⟩
    by_cases hw : ∃ w ∈ U, G.Adj v w
    · obtain ⟨w, hwU, hvw⟩ := hw
      have hw' : w ∈ U.erase v := mem_erase.2 ⟨hvw.ne', hwU⟩
      have e1 : (U.filter fun u => u ≠ v ∧ ¬ G.Adj v u) = (U.erase v).erase w := by
        ext u; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨fun e => h.2.2 (e ▸ hvw), h.2.1, h.1⟩, fun h => ⟨h.2.2, h.2.1, fun a => h.1 (hnb v u w a hvw)⟩⟩
      have e2 : ((U.erase v).filter fun u => u ≠ w ∧ ¬ G.Adj w u) = (U.erase v).erase w := by
        ext u; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, fun a => h.2.1 (hnb w u v a hvw.symm)⟩⟩
      have := factor (ih _ ((erase_ssubset hw').trans (erase_ssubset hv))) 2
      rwa [show (1 + C 2 * X) * ipoly G ((U.erase v).erase w) = ipoly G U by
        rw [ipoly_vertex G hv, e1, ipoly_vertex G hw', e2, show (C 2 : ℕ[X]) = 2 from rfl]; ring] at this
    · push Not at hw
      have e1 : (U.filter fun u => u ≠ v ∧ ¬ G.Adj v u) = U.erase v := by
        ext u; simp only [mem_filter, mem_erase]
        exact ⟨fun h => ⟨h.2.1, h.1⟩, fun h => ⟨h.2, h.1, hw u h.2⟩⟩
      have := factor (ih _ (erase_ssubset hv)) 1
      rwa [show (1 + C 1 * X) * ipoly G (U.erase v) = ipoly G U by
        rw [ipoly_vertex G hv, e1, C_1]; ring] at this

end Small

/-- 4.5 -/
theorem s4_5 {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic) (h : ∀ v, compSize G v ≤ 2) (k : ℕ)
    (hk : 0 < k) (hk' : k < alpha G) : cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have hnb : ∀ v u w, G.Adj v u → G.Adj v w → u = w := fun v u w hu hw => by
    by_contra hne
    have h3 : ({v, u, w} : Finset V).card = 3 := card_eq_three.2 ⟨v, u, w, hu.ne, hw.ne, hne, rfl⟩
    have h4 : ({v, u, w} : Finset V) ⊆ univ.filter fun x => G.Reachable v x := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rw [mem_filter]
      rcases hx with rfl | rfl | rfl
      · exact ⟨mem_univ _, .refl _⟩
      · exact ⟨mem_univ _, hu.reachable⟩
      · exact ⟨mem_univ _, hw.reachable⟩
    have := (h3 ▸ card_le_card h4).trans (h v)
    omega
  have := (Small.ipoly_good G hnb univ).2 k k hk le_rfl
  simp only [coeff_ipoly_univ] at this
  exact this ((cnt_pos_iff G k).2 hk'.le).ne'

end FPL.Sparse

#print axioms FPL.Sparse.s4_5
