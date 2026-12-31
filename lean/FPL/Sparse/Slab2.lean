import FPL.Sparse.Slab1

/-!
# 4.1, part 2: extensions and deletions

The slab inequality, second part: counting the extensions and the deletions of an independent set.

S is claimed, not established.
-/

namespace FPL.Sparse.Slab

open Finset
open scoped Classical

variable {V : Type} [Fintype V] {D : V → V → Prop}

/-! ### Extension counts -/

theorem extension (ha : ∀ a b, D a b → ¬ D b a) (j : ℕ) (f : Finset V → ℕ) :
    ∑ T ∈ II D j, (Ad D T).card * f T = ∑ J ∈ II D (j + 1), ∑ i ∈ J, f (J.erase i) := by
  have h1 : ∀ T ∈ II D j, (Ad D T).card * f T = ∑ _v ∈ Ad D T, f T := fun T _ => by simp
  rw [Finset.sum_congr rfl h1, Finset.sum_sigma', Finset.sum_sigma']
  have hirr : ∀ a, ¬ D a a := fun a h => ha a a h h
  refine Finset.sum_bij' (fun x _ => ⟨insert x.2 x.1, x.2⟩) (fun x _ => ⟨x.1.erase x.2, x.2⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, mem_II, Ad, mem_filter, mem_univ, true_and, tt_zero, zz_zero] at h ⊢
    obtain ⟨⟨hc, hI⟩, hv, ht, hz⟩ := h
    refine ⟨⟨by rw [card_insert_of_notMem hv, hc], ?_⟩, mem_insert_self _ _⟩
    intro a hha b hhb hab
    rw [mem_insert] at hha hhb
    rcases hha with rfl | haT <;> rcases hhb with rfl | hbT
    · exact hirr _ hab
    · exact hz b hbT hab
    · exact ht a haT hab
    · exact hI a haT b hbT hab
  · rintro ⟨J, i⟩ h
    simp only [mem_sigma, mem_II, Ad, mem_filter, mem_univ, true_and, tt_zero, zz_zero] at h ⊢
    obtain ⟨⟨hc, hI⟩, hi⟩ := h
    refine ⟨⟨by rw [card_erase_of_mem hi, hc]; rfl, ?_⟩, notMem_erase _ _, ?_, ?_⟩
    · exact fun a hha b hhb => hI a (mem_of_mem_erase hha) b (mem_of_mem_erase hhb)
    · exact fun w hw => hI w (mem_of_mem_erase hw) i hi
    · exact fun w hw => hI i hi w (mem_of_mem_erase hw)
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, Ad, mem_filter] at h
    simp only [erase_insert h.2.2.1]
  · rintro ⟨J, i⟩ h
    simp only [mem_sigma] at h
    simp only [insert_erase h.2]
  · rintro ⟨T, v⟩ h
    simp only [mem_sigma, Ad, mem_filter] at h
    simp only [erase_insert h.2.2.1]

theorem ext_count (ha : ∀ a b, D a b → ¬ D b a) (j : ℕ) :
    ∑ T ∈ II D j, (Ad D T).card = (j + 1) * (II D (j + 1)).card := by
  have h := extension ha j (fun _ => 1)
  simp only [mul_one, Finset.sum_const, smul_eq_mul] at h
  rw [h, Finset.sum_congr rfl (fun J hJ => (mem_II.1 hJ).1), Finset.sum_const, smul_eq_mul,
    mul_comm]

/-! ### Deletions -/

omit [Fintype V] in
theorem card_filter_erase (J : Finset V) (p : V → Prop) [DecidablePred p] (i : V) (hi : i ∈ J) :
    (((J.erase i).filter p).card : ℤ) = (J.filter p).card - if p i then 1 else 0 := by
  rw [Finset.filter_erase]
  split_ifs with h
  · have hm : i ∈ J.filter p := mem_filter.2 ⟨hi, h⟩
    rw [← card_erase_add_one hm]; push_cast; ring
  · rw [erase_eq_of_notMem (fun hm => h (mem_filter.1 hm).2)]; ring

omit [Fintype V] in
theorem deletion_vertex (ha : ∀ a b, D a b → ¬ D b a) (hf : ∀ a b c, D a b → D a c → b = c)
    (J : Finset V) (v : V) :
    ((J.card : ℤ) - 2) * g (tt D J v) (zz D J v)
      ≤ ∑ i ∈ J, (g (tt D (J.erase i) v) (zz D (J.erase i) v) : ℤ) := by
  have hz := zz_le hf J v
  set t := tt D J v with ht
  set z := zz D J v with hzz
  have key : ∀ i ∈ J, (g (tt D (J.erase i) v) (zz D (J.erase i) v) : ℤ)
      = g t z - (if D i v then 1 else 0) * ((g t z : ℤ) - g (t - 1) z)
        - (if D v i then 1 else 0) * ((g t z : ℤ) - g t 0) := by
    intro i hi
    have h1 := card_filter_erase J (fun w => D w v) i hi
    have h2 := card_filter_erase J (fun w => D v w) i hi
    change ((tt D (J.erase i) v : ℕ) : ℤ) = (t : ℤ) - _ at h1
    change ((zz D (J.erase i) v : ℕ) : ℤ) = (z : ℤ) - _ at h2
    by_cases c1 : D i v
    · have c2 : ¬ D v i := ha _ _ c1
      simp only [c1, c2, ite_true, ite_false] at h1 h2 ⊢
      have e1 : tt D (J.erase i) v = t - 1 := by omega
      have e2 : zz D (J.erase i) v = z := by omega
      rw [e1, e2]; ring
    · by_cases c2 : D v i
      · simp only [c1, c2, ite_true, ite_false] at h1 h2 ⊢
        have e1 : tt D (J.erase i) v = t := by omega
        have e2 : zz D (J.erase i) v = 0 := by omega
        rw [e1, e2]; ring
      · simp only [c1, c2, ite_false] at h1 h2 ⊢
        have e1 : tt D (J.erase i) v = t := by omega
        have e2 : zz D (J.erase i) v = z := by omega
        rw [e1, e2]; ring
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
    ← Finset.sum_mul, ← Finset.sum_mul, Finset.sum_const, nsmul_eq_mul]
  have e1 : ∑ i ∈ J, (if D i v then (1 : ℤ) else 0) = t := by
    rw [ht, tt, Finset.card_filter]; push_cast; rfl
  have e2 : ∑ i ∈ J, (if D v i then (1 : ℤ) else 0) = z := by
    rw [hzz, zz, Finset.card_filter]; push_cast; rfl
  rw [e1, e2]
  linarith [g_table t z hz]

theorem deletion (ha : ∀ a b, D a b → ¬ D b a) (hf : ∀ a b c, D a b → D a c → b = c)
    (J : Finset V) :
    ((J.card : ℤ) - 2) * ss D J + 2 * rr D J ≤ ∑ i ∈ J, (ss D (J.erase i) : ℤ) := by
  have h1 : ∑ i ∈ J, (rr D (J.erase i) : ℤ) = ((J.card : ℤ) - 1) * rr D J := by
    have : ∀ i ∈ J, (rr D (J.erase i) : ℤ)
        = rr D J - if (∀ u, ¬ D i u) then 1 else 0 := fun i hi =>
      card_filter_erase J (fun i => ∀ u, ¬ D i u) i hi
    rw [Finset.sum_congr rfl this, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
    have e : ∑ i ∈ J, (if (∀ u, ¬ D i u) then (1 : ℤ) else 0) = rr D J := by
      rw [rr, Finset.card_filter]; push_cast; rfl
    rw [e]; ring
  have h2 := Finset.sum_le_sum fun v (_ : v ∈ (univ : Finset V)) => deletion_vertex ha hf J v
  rw [Finset.sum_comm, ← Finset.mul_sum] at h2
  have h3 : ∑ i ∈ J, (ss D (J.erase i) : ℤ) = 2 * ∑ i ∈ J, (rr D (J.erase i) : ℤ)
      + ∑ i ∈ J, ∑ v, (g (tt D (J.erase i) v) (zz D (J.erase i) v) : ℤ) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by simp only [ss]; push_cast; rfl
  have h4 : (ss D J : ℤ) = 2 * rr D J + ∑ v, (g (tt D J v) (zz D J v) : ℤ) := by
    simp only [ss]; push_cast; rfl
  rw [h3, h1, h4]
  linarith

theorem Ad_le (T : Finset V) : (Ad D T).card + T.card ≤ Fintype.card V := by
  have hd : Disjoint (Ad D T) T := by
    rw [Finset.disjoint_left]
    intro v hv
    simp only [Ad, mem_filter] at hv
    exact hv.2.1
  rw [← card_union_of_disjoint hd]
  exact card_le_univ _

theorem Ad_le' (j : ℕ) (T : Finset V) (hT : T ∈ II D j) :
    ((Ad D T).card : ℤ) ≤ (Fintype.card V : ℤ) - j := by
  have h := Ad_le (D := D) T
  rw [(mem_II.1 hT).1] at h
  have : (((Ad D T).card + j : ℕ) : ℤ) ≤ (Fintype.card V : ℤ) := by exact_mod_cast h
  push_cast at this; linarith

/-- `(k-2) S_k + 2 ∑ h ≤ (n-k+1) S_(k-1)`, with `k = j+1`. -/
theorem S_step (ha : ∀ a b, D a b → ¬ D b a) (hf : ∀ a b c, D a b → D a c → b = c) (j : ℕ) :
    ((j : ℤ) - 1) * ∑ J ∈ II D (j + 1), (ss D J : ℤ) + 2 * ∑ J ∈ II D (j + 1), (rr D J : ℤ)
      ≤ ((Fintype.card V : ℤ) - j) * ∑ T ∈ II D j, (ss D T : ℤ) := by
  have h1 : ((j : ℤ) - 1) * ∑ J ∈ II D (j + 1), (ss D J : ℤ) + 2 * ∑ J ∈ II D (j + 1), (rr D J : ℤ)
      ≤ ∑ J ∈ II D (j + 1), ∑ i ∈ J, (ss D (J.erase i) : ℤ) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun J hJ => ?_
    have h := deletion ha hf J
    rw [(mem_II.1 hJ).1] at h
    push_cast at h
    linarith
  have h2 : ∑ T ∈ II D j, ((Ad D T).card : ℤ) * (ss D T : ℤ)
      = ∑ J ∈ II D (j + 1), ∑ i ∈ J, (ss D (J.erase i) : ℤ) := by
    exact_mod_cast extension ha j (ss D)
  have h3 : ∑ T ∈ II D j, ((Ad D T).card : ℤ) * (ss D T : ℤ)
      ≤ ((Fintype.card V : ℤ) - j) * ∑ T ∈ II D j, (ss D T : ℤ) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun T hT => mul_le_mul_of_nonneg_right (Ad_le' j T hT) (Int.natCast_nonneg _)
  linarith

theorem cnt_eq (G : SimpleGraph V) (hD : ∀ a b, G.Adj a b ↔ D a b ∨ D b a) (j : ℕ) :
    cnt G j = (II D j).card := by
  unfold cnt
  congr 1
  ext T
  simp only [mem_filter, mem_univ, true_and, mem_II]
  rw [and_comm]
  refine and_congr_right fun _ => ⟨fun h a ha b hb hab => h a ha b hb ((hD a b).2 (Or.inl hab)),
    fun h a ha b hb hab => ?_⟩
  rcases (hD a b).1 hab with h' | h'
  · exact h a ha b hb h'
  · exact h b hb a ha h'

end FPL.Sparse.Slab
