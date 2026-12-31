import FPL.Sparse.Slab2

/-!
# 4.1, part 3: the slab inequality

The choice of the roots and the final algebra: the slab inequality 4.1.

S is claimed, not established.
-/

namespace FPL.Sparse

open Finset
open scoped Classical

variable {V : Type} [Fintype V]

namespace Slab

/-- One root in every component, with the largest value of `N` in its component. -/
theorem exists_roots (G : SimpleGraph V) (N : V → ℕ) :
    ∃ r : V → V, (∀ v, G.Reachable (r v) v) ∧ (∀ a b, G.Adj a b → r a = r b) ∧ (∀ v, N v ≤ N (r v)) ∧
      ∀ v, r (r v) = r v := by
  have h : ∀ c : G.ConnectedComponent, ∃ v, G.connectedComponentMk v = c ∧
      ∀ u, G.connectedComponentMk u = c → N u ≤ N v := fun c => by
    have hne : (univ.filter fun v => G.connectedComponentMk v = c).Nonempty :=
      ⟨c.out, mem_filter.2 ⟨mem_univ _, Quot.out_eq c⟩⟩
    obtain ⟨v, hv, hm⟩ := Finset.exists_max_image _ N hne
    exact ⟨v, by simpa using hv, fun u hu => hm u (by simpa using hu)⟩
  choose f hf hm using h
  refine ⟨fun v => f (G.connectedComponentMk v), fun v => SimpleGraph.ConnectedComponent.exact (hf _),
    fun a b hab => ?_, fun v => hm _ v rfl, fun v => ?_⟩
  · have : G.connectedComponentMk a = G.connectedComponentMk b :=
      SimpleGraph.ConnectedComponent.sound hab.reachable
    simp only [this]
  · simp only [hf]

/-- `k i_k ≤ n ∑ h`: Step 7. -/
theorem roots_count {D : V → V → Prop} (r : V → V) (k : ℕ)
    (hN : ∀ v, ((II D k).filter fun J => v ∈ J).card ≤ ((II D k).filter fun J => r v ∈ J).card)
    (hrr : ∀ v, r (r v) = r v) (hroot : ∀ a b, r a = a → ¬ D a b) :
    k * (II D k).card ≤ Fintype.card V * ∑ J ∈ II D k, rr D J := by
  set N : V → ℕ := fun v => ((II D k).filter fun J => v ∈ J).card with hNdef
  have h1 : ∑ v, N v = k * (II D k).card := by
    have : ∑ v, N v = ∑ J ∈ II D k, J.card := by
      simp only [hNdef, Finset.card_filter]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun J _ => by simp
    rw [this, Finset.sum_congr rfl fun J hJ => (mem_II.1 hJ).1, Finset.sum_const, smul_eq_mul, mul_comm]
  have h2 : ∑ v ∈ univ.filter (fun v => r v = v), N v ≤ ∑ J ∈ II D k, rr D J := by
    have : ∑ v ∈ univ.filter (fun v => r v = v), N v = ∑ J ∈ II D k, (J.filter fun v => r v = v).card := by
      simp only [hNdef, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun J _ => ?_
      rw [Finset.sum_filter, ← Finset.sum_filter_add_sum_filter_not univ (fun v => v ∈ J)]
      have : ∑ v ∈ univ.filter (fun v => ¬ v ∈ J), (if r v = v then if v ∈ J then 1 else 0 else 0) = 0 :=
        Finset.sum_eq_zero fun v hv => by simp [(mem_filter.1 hv).2]
      rw [this, add_zero, Finset.filter_mem_eq_inter, Finset.univ_inter]
      exact Finset.sum_congr rfl fun v hv => by simp [hv]
    rw [this]
    refine Finset.sum_le_sum fun J _ => Finset.card_le_card fun v hv => ?_
    rw [mem_filter] at hv ⊢
    exact ⟨hv.1, fun u => hroot v u hv.2⟩
  have h3 : ∀ v, N v ≤ ∑ v ∈ univ.filter (fun v => r v = v), N v := fun v =>
    (hN v).trans (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (by simp [hrr]))
  calc k * (II D k).card = ∑ v, N v := h1.symm
    _ ≤ ∑ _v : V, ∑ v ∈ univ.filter (fun v => r v = v), N v := Finset.sum_le_sum fun v _ => h3 v
    _ = Fintype.card V * ∑ v ∈ univ.filter (fun v => r v = v), N v := by simp
    _ ≤ _ := Nat.mul_le_mul_left _ h2

/-- The final algebra. `S = ∑ s` over `I_(k-1)`, `S'` over `I_k`, `H = ∑ h` over `I_k`. -/
theorem algebra (n K P Q R S S' H : ℝ) (hn : 0 < n) (hK : 3 ≤ K) (hP : 0 < P) (hS0 : 0 ≤ S)
    (h1 : K * Q = (n - 3 * (K - 1)) * P + S) (h2 : (K + 1) * R = (n - 3 * K) * Q + S')
    (h3 : (K - 2) * S' + 2 * H ≤ (n - K + 1) * S) (h4 : K * Q ≤ n * H) (h5 : K * Q ≤ (n - K + 1) * P)
    (x σ M : ℝ) (hx : x = K * Q / P) (hσ : σ = x - (n - 3 * K + 3))
    (hM : M = K ^ 2 * (K + 1) * (Q ^ 2 - P * R) / P ^ 2) :
    0 ≤ σ ∧ σ ≤ 2 * K - 2 ∧
      x * ((K - 2) * (n + 3) - (K + 2) * σ + 2 * K ^ 2 / n) - K ^ 2 * σ * (2 * K - 2 - σ) ≤ (K - 2) * M := by
  have hσ' : σ = S / P := by
    rw [hσ, hx, h1]; field_simp; ring
  refine ⟨hσ' ▸ div_nonneg hS0 hP.le, ?_, ?_⟩
  · have : x ≤ n - K + 1 := by rw [hx, div_le_iff₀ hP]; exact h5
    linarith
  · have h6 : K * Q / n ≤ H := by rw [div_le_iff₀ hn]; linarith
    have h7 : 0 ≤ K ^ 2 * P * ((n - K + 1) * S - (K - 2) * S' - 2 * (K * Q / n)) :=
      mul_nonneg (by positivity) (by linarith)
    have hS : S = K * Q - (n - 3 * (K - 1)) * P := by linarith
    have hS' : S' = (K + 1) * R - (n - 3 * K) * Q := by linarith
    rw [← sub_nonneg, hM, hσ', hx]
    have e : (K - 2) * (K ^ 2 * (K + 1) * (Q ^ 2 - P * R) / P ^ 2) -
        (K * Q / P * ((K - 2) * (n + 3) - (K + 2) * (S / P) + 2 * K ^ 2 / n) -
          K ^ 2 * (S / P) * (2 * K - 2 - S / P)) =
        K ^ 2 * P * ((n - K + 1) * S - (K - 2) * S' - 2 * (K * Q / n)) / P ^ 2 := by
      rw [hS, hS']; field_simp; ring
    rw [e]
    exact div_nonneg h7 (by positivity)

end Slab

/-- 4.1, the slab inequality (E4.1). -/
theorem s4_1 (G : SimpleGraph V) (hG : G.IsAcyclic) (k : ℕ) (hk : 3 ≤ k)
    (h1 : 0 < cnt G (k - 1)) (h2 : 0 < cnt G k) (n x σ M : ℝ) (hn : n = Fintype.card V)
    (hx : x = k * cnt G k / cnt G (k - 1)) (hσ : σ = x - (n - 3 * k + 3))
    (hM : M = k ^ 2 * (k + 1) * ((cnt G k : ℝ) ^ 2 - cnt G (k - 1) * cnt G (k + 1)) / cnt G (k - 1) ^ 2) :
    0 ≤ σ ∧ σ ≤ 2 * k - 2 ∧
      x * ((k - 2) * (n + 3) - (k + 2) * σ + 2 * k ^ 2 / n) - k ^ 2 * σ * (2 * k - 2 - σ) ≤ (k - 2) * M := by
  obtain ⟨r, hr1, hr2, hr3, hr4⟩ := Slab.exists_roots G
    (fun v => ((univ.filter fun T : Finset V => IsInd G T ∧ T.card = k).filter fun J => v ∈ J).card)
  obtain ⟨D, hD, ha, hf, hroot⟩ := Slab.exists_orientation G hG r hr1 hr2
  have hII : (univ.filter fun T : Finset V => IsInd G T ∧ T.card = k) = Slab.II D k := by
    ext T
    simp only [mem_filter, mem_univ, true_and, Slab.mem_II]
    rw [and_comm]
    refine and_congr_right fun _ => ⟨fun h a ha b hb hab => h a ha b hb ((hD a b).2 (Or.inl hab)),
      fun h a ha b hb hab => ?_⟩
    rcases (hD a b).1 hab with h' | h'
    · exact h a ha b hb h'
    · exact h b hb a ha h'
  rw [hII] at hr3
  have hc := Slab.roots_count (D := D) r k hr3 hr4 hroot
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at h1 hx hM
  simp only [Slab.cnt_eq G hD] at h1 h2 hx hM
  have hnpos : 0 < n := by
    have hne : (Slab.II D (j + 1)).Nonempty := Finset.card_pos.1 h2
    obtain ⟨T, hT⟩ := hne
    have : 0 < T.card := by rw [(Slab.mem_II.1 hT).1]; omega
    have : 0 < Fintype.card V := this.trans_le (Finset.card_le_univ T)
    rw [hn]; exact_mod_cast this
  have a0 := Slab.ext_count (D := D) ha j
  have a1 := Slab.sum_Ad ha hf j
  have a2 := Slab.sum_Ad ha hf (j + 1)
  have a3 := Slab.S_step ha hf j
  have a5 : (j + 1) * ((Slab.II D (j + 1)).card : ℝ) ≤ (n - j) * (Slab.II D j).card := by
    have h : ∑ T ∈ Slab.II D j, ((Slab.Ad D T).card : ℤ) ≤ ∑ _T ∈ Slab.II D j, ((Fintype.card V : ℤ) - j) :=
      Finset.sum_le_sum fun T hT => Slab.Ad_le' j T hT
    rw [Finset.sum_const, nsmul_eq_mul] at h
    have a0' : ∑ T ∈ Slab.II D j, ((Slab.Ad D T).card : ℤ) = (j + 1) * (Slab.II D (j + 1)).card := by
      exact_mod_cast a0
    rw [a0'] at h
    have h' : (((j + 1) * (Slab.II D (j + 1)).card : ℤ) : ℝ) ≤
        (((Slab.II D j).card * ((Fintype.card V : ℤ) - j) : ℤ) : ℝ) := by exact_mod_cast h
    push_cast at h'
    rw [hn]; linarith
  rw [a0] at a1
  rw [Slab.ext_count ha (j + 1)] at a2
  have a1' : ((j : ℝ) + 1) * (Slab.II D (j + 1)).card + 3 * j * (Slab.II D j).card =
      n * (Slab.II D j).card + ((∑ T ∈ Slab.II D j, Slab.ss D T : ℕ) : ℝ) := by
    rw [hn]; exact_mod_cast a1
  have a2' : ((j : ℝ) + 1 + 1) * (Slab.II D (j + 1 + 1)).card + 3 * (j + 1) * (Slab.II D (j + 1)).card =
      n * (Slab.II D (j + 1)).card + ((∑ T ∈ Slab.II D (j + 1), Slab.ss D T : ℕ) : ℝ) := by
    rw [hn]; exact_mod_cast a2
  have a3' : ((j : ℝ) - 1) * ((∑ T ∈ Slab.II D (j + 1), Slab.ss D T : ℕ) : ℝ) +
      2 * ((∑ T ∈ Slab.II D (j + 1), Slab.rr D T : ℕ) : ℝ) ≤
      (n - j) * ((∑ T ∈ Slab.II D j, Slab.ss D T : ℕ) : ℝ) := by
    rw [hn]; exact_mod_cast a3
  have hc' : ((j : ℝ) + 1) * (Slab.II D (j + 1)).card ≤
      n * ((∑ T ∈ Slab.II D (j + 1), Slab.rr D T : ℕ) : ℝ) := by
    rw [hn]; exact_mod_cast hc
  have hj : (3 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast hk
  refine Slab.algebra n ((j + 1 : ℕ) : ℝ) (Slab.II D j).card (Slab.II D (j + 1)).card
    (Slab.II D (j + 1 + 1)).card ((∑ T ∈ Slab.II D j, Slab.ss D T : ℕ) : ℝ)
    ((∑ T ∈ Slab.II D (j + 1), Slab.ss D T : ℕ) : ℝ) ((∑ T ∈ Slab.II D (j + 1), Slab.rr D T : ℕ) : ℝ)
    hnpos hj (by exact_mod_cast h1) (Nat.cast_nonneg _) ?_ ?_ ?_ ?_ ?_ x σ M hx hσ hM <;> push_cast at *
  · linarith
  · linarith
  · linarith
  · linarith
  · linarith

end FPL.Sparse

#print axioms FPL.Sparse.s4_1
