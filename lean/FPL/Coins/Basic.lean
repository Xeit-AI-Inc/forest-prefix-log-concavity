import FPL.Defs

/-!
# 2.1 and 2.3: coins, in counting form

Fix an independent set `A`.  An independent set is the same thing as an independent set `U` missing `A`, together with
any subset of the vertices of `A` that `U` leaves free.  This identity, and nothing about forests, turns log-concavity
into a statement about binomials (`FPL.cnt_eq_sum_choose`).

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL

variable {V : Type} [Fintype V]

/-- The vertices of `A` with no neighbour in `U` (the *coins* left by `U`). -/
def free (G : SimpleGraph V) (A U : Finset V) : Finset V := A.filter fun a => ∀ u ∈ U, ¬ G.Adj a u

/-- The independent sets that do not meet `A`. -/
def outside (G : SimpleGraph V) (A : Finset V) : Finset (Finset V) := (indSets G).filter fun U => Disjoint U A

lemma disjoint_of_subset_free {G : SimpleGraph V} {A U B : Finset V} (hU : Disjoint U A)
    (hB : B ⊆ free G A U) : Disjoint U B :=
  hU.mono_right (hB.trans (Finset.filter_subset _ _))

lemma isInd_union_of_free {G : SimpleGraph V} {A U B : Finset V} (hA : IsInd G A) (hU : IsInd G U)
    (hB : B ⊆ free G A U) : IsInd G (U ∪ B) := by
  intro u hu v hv huv
  have mixed : ∀ x ∈ B, ∀ y ∈ U, ¬ G.Adj x y := fun x hx y hy => by
    have := hB hx
    simp only [free, Finset.mem_filter] at this
    exact this.2 y hy
  rcases Finset.mem_union.1 hu with hu | hu <;> rcases Finset.mem_union.1 hv with hv | hv
  · exact hU u hu v hv huv
  · exact mixed v hv u hu huv.symm
  · exact mixed u hu v hv huv
  · exact hA u (Finset.mem_filter.1 (hB hu)).1 v (Finset.mem_filter.1 (hB hv)).1 huv

/-- **[2.1], as a rule for sums.** A sum over all independent sets is a sum over the independent sets `U`
missing `A` and, for each, over all subsets of the free vertices of `A`. -/
theorem sum_indSets_eq_coins {M : Type*} [AddCommMonoid M] {G : SimpleGraph V} {A : Finset V}
    (hA : IsInd G A) (f : Finset V → M) :
    ∑ T ∈ indSets G, f T = ∑ U ∈ outside G A, ∑ B ∈ (free G A U).powerset, f (U ∪ B) := by
  rw [Finset.sum_sigma' (outside G A) (fun U => (free G A U).powerset) (fun U B => f (U ∪ B))]
  refine Finset.sum_nbij' (fun T => ⟨T \ A, T ∩ A⟩) (fun x => x.1 ∪ x.2) ?_ ?_ ?_ ?_ ?_
  · intro T hT
    have hTi := mem_indSets.1 hT
    simp only [Finset.mem_sigma, outside, Finset.mem_filter, mem_indSets, Finset.mem_powerset]
    refine ⟨⟨hTi.mono Finset.sdiff_subset, Finset.sdiff_disjoint⟩, fun a ha => ?_⟩
    obtain ⟨haT, haA⟩ := Finset.mem_inter.1 ha
    simp only [free, Finset.mem_filter]
    exact ⟨haA, fun u hu => hTi a haT u (Finset.mem_sdiff.1 hu).1⟩
  · rintro ⟨U, B⟩ hx
    simp only [Finset.mem_sigma, outside, Finset.mem_filter, mem_indSets, Finset.mem_powerset] at hx
    exact mem_indSets.2 (isInd_union_of_free hA hx.1.1 hx.2)
  · intro T _
    exact Finset.sdiff_union_inter T A
  · rintro ⟨U, B⟩ hx
    simp only [Finset.mem_sigma, outside, Finset.mem_filter, mem_indSets, Finset.mem_powerset] at hx
    obtain ⟨⟨_, hd⟩, hB⟩ := hx
    have hBA : B ⊆ A := hB.trans (Finset.filter_subset _ _)
    have h1 : (U ∪ B) \ A = U := by
      rw [Finset.union_sdiff_distrib, Finset.sdiff_eq_self_of_disjoint hd,
        Finset.sdiff_eq_empty_iff_subset.2 hBA, Finset.union_empty]
    have h2 : (U ∪ B) ∩ A = B := by
      rw [Finset.union_inter_distrib_right, Finset.disjoint_iff_inter_eq_empty.1 hd,
        Finset.empty_union, Finset.inter_eq_left.2 hBA]
    simp only [h1, h2]
  · intro T _
    rw [Finset.sdiff_union_inter]

/-- Binomial coefficient with an integer lower entry, `0` below `0`. -/
def chooseZ (m : ℕ) (d : ℤ) : ℕ := if 0 ≤ d then m.choose d.toNat else 0

/-- **[2.1] The coin identity.** `i_j = ∑_U C(m(U), j - |U|)`: the counting form of "given the rest, `|S ∩ A|` is binomial". -/
theorem cnt_eq_sum_choose {G : SimpleGraph V} {A : Finset V} (hA : IsInd G A) (j : ℕ) :
    cnt G j = ∑ U ∈ outside G A, chooseZ (free G A U).card ((j : ℤ) - U.card) := by
  have h := sum_indSets_eq_coins (M := ℕ) hA (fun T => if T.card = j then 1 else 0)
  rw [cnt_eq, Finset.card_filter, h]
  refine Finset.sum_congr rfl fun U hU => ?_
  have hd : Disjoint U A := (Finset.mem_filter.1 hU).2
  have hc : ∀ B ∈ (free G A U).powerset, (U ∪ B).card = U.card + B.card := fun B hB =>
    Finset.card_union_of_disjoint (disjoint_of_subset_free hd (Finset.mem_powerset.1 hB))
  unfold chooseZ
  split_ifs with hz
  · have hle : U.card ≤ j := by omega
    have ht : ((j : ℤ) - U.card).toNat = j - U.card := by omega
    rw [ht, ← Finset.card_powersetCard, Finset.powersetCard_eq_filter, Finset.card_filter]
    refine Finset.sum_congr rfl fun B hB => ?_
    rw [hc B hB]
    exact if_congr (by omega) rfl rfl
  · refine Finset.sum_eq_zero fun B hB => ?_
    rw [hc B hB, if_neg (by omega)]

/-- The weight `λ^{|U|} b(m, d)` without the common factor `(1+λ)^m`: `C(m,d) λ^d`. -/
def bterm (l : ℝ) (m : ℕ) (d : ℤ) : ℝ := chooseZ m d * l ^ d

/-- `i_j λ^j = ∑_U λ^{|U|} C(m, j-|U|) λ^{j-|U|}`, that is `Z · P(|S| = j) = E[Z b_m(j - |U|)]`. -/
theorem cnt_mul_pow {G : SimpleGraph V} {A : Finset V} (hA : IsInd G A) (l : ℝ) (hl : l ≠ 0) (j : ℕ) :
    (cnt G j : ℝ) * l ^ j
      = ∑ U ∈ outside G A, l ^ U.card * bterm l (free G A U).card ((j : ℤ) - U.card) := by
  rw [cnt_eq_sum_choose hA j, Nat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  have h : l ^ U.card * l ^ ((j : ℤ) - U.card) = l ^ j := by
    rw [← zpow_natCast l U.card, ← zpow_add₀ hl, ← zpow_natCast l j]
    congr 1
    omega
  rw [bterm, ← h]
  ring

/-- The arithmetic-geometric mean step: a positive tilted second difference gives strict log-concavity. -/
theorem sq_gt_of_tilted {a b c l τ : ℝ} (ha : 0 ≤ a) (hc : 0 ≤ c) (hl : 0 < l) (hτ : 0 < τ) (k : ℕ)
    (hk : 1 ≤ k)
    (h : τ * (a * l ^ (k - 1)) + τ⁻¹ * (c * l ^ (k + 1)) < 2 * (b * l ^ k)) : a * c < b ^ 2 := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simp only [Nat.add_sub_cancel] at h
  set x := τ * (a * l ^ n) with hx
  set y := τ⁻¹ * (c * l ^ (n + 1 + 1)) with hy
  have hx0 : 0 ≤ x := by positivity
  have hy0 : 0 ≤ y := by positivity
  have hxy : x * y = a * c * (l ^ (n + 1)) ^ 2 := by
    rw [hx, hy]; field_simp; ring
  have h4 : 4 * (x * y) < (2 * (b * l ^ (n + 1))) ^ 2 := by
    nlinarith [sq_nonneg (x - y), mul_self_lt_mul_self (add_nonneg hx0 hy0) h]
  rw [hxy] at h4
  have hpos : 0 < (l ^ (n + 1)) ^ 2 := by positivity
  have h5 : a * c * (l ^ (n + 1)) ^ 2 < b ^ 2 * (l ^ (n + 1)) ^ 2 := by nlinarith [h4]
  exact lt_of_mul_lt_mul_right h5 hpos.le

/-- **[2.3] The coin criterion.** with all definitions unfolded to finite sums:
if `Z · E K_τ(m, d) > 0` for some independent set `A`, some `λ > 0` and `τ > 0`, then `S_k` holds strictly. -/
theorem logConcave_of_coins {G : SimpleGraph V} {A : Finset V} (hA : IsInd G A) {l τ : ℝ} (hl : 0 < l)
    (hτ : 0 < τ) {k : ℕ} (hk : 1 ≤ k)
    (h : 0 < ∑ U ∈ outside G A, l ^ U.card *
          (2 * bterm l (free G A U).card ((k : ℤ) - U.card)
            - τ * bterm l (free G A U).card ((k : ℤ) - U.card - 1)
            - τ⁻¹ * bterm l (free G A U).card ((k : ℤ) - U.card + 1))) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  have e1 : ∀ U : Finset V, ((k - 1 : ℕ) : ℤ) - U.card = (k : ℤ) - U.card - 1 := fun U => by omega
  have e2 : ∀ U : Finset V, ((k + 1 : ℕ) : ℤ) - U.card = (k : ℤ) - U.card + 1 := fun U => by omega
  have h1 := cnt_mul_pow hA l hl.ne' (k - 1)
  have h2 := cnt_mul_pow hA l hl.ne' k
  have h3 := cnt_mul_pow hA l hl.ne' (k + 1)
  simp only [e1] at h1
  simp only [e2] at h3
  have hsum : τ * ((cnt G (k - 1) : ℝ) * l ^ (k - 1)) + τ⁻¹ * ((cnt G (k + 1) : ℝ) * l ^ (k + 1))
      < 2 * ((cnt G k : ℝ) * l ^ k) := by
    rw [h1, h2, h3, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← sub_pos,
      ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine lt_of_lt_of_eq h (Finset.sum_congr rfl fun U _ => ?_)
    ring
  have := sq_gt_of_tilted (a := (cnt G (k - 1) : ℝ)) (b := (cnt G k : ℝ)) (c := (cnt G (k + 1) : ℝ))
    (Nat.cast_nonneg _) (Nat.cast_nonneg _) hl hτ k hk hsum
  exact_mod_cast this

end FPL

#print axioms FPL.sum_indSets_eq_coins
#print axioms FPL.cnt_eq_sum_choose
#print axioms FPL.logConcave_of_coins
