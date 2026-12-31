import Mathlib

/-!
# 6.1: the exact identity of the coin step

`bin q m j` is the binomial weight and `K q m d = 2 b_m(d) - b_m(d-1) - b_m(d+1)` the second difference used in the
coin step.

* `K_identity`: `κ² N (N-1) K(m,d) = b_N(j) (κ N - u² + D u)` with `N = m+2`, `j = d+1`, `u = j - N q`,
  `κ = q(1-q)`, `D = 1-2q`;
* `neg_one_le_K`.

S is claimed, not established.
-/

namespace FPL.Coin

/-- Binomial weight `b_m(j)`, zero outside `0 ≤ j ≤ m`. -/
def bin (q : ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ m then (m.choose j.toNat : ℝ) * q ^ j.toNat * (1 - q) ^ (m - j.toNat) else 0

/-- `K(m,d) = 2 b_m(d) - b_m(d-1) - b_m(d+1)`. -/
def K (q : ℝ) (m : ℕ) (d : ℤ) : ℝ := 2 * bin q m d - bin q m (d - 1) - bin q m (d + 1)

lemma bin_of_nat (q : ℝ) {m k : ℕ} (h : k ≤ m) :
    bin q m (k : ℤ) = (m.choose k : ℝ) * q ^ k * (1 - q) ^ (m - k) := by
  unfold bin
  rw [if_pos ⟨by positivity, by exact_mod_cast h⟩, Int.toNat_natCast]

lemma bin_neg (q : ℝ) (m : ℕ) {j : ℤ} (h : j < 0) : bin q m j = 0 := by
  unfold bin; rw [if_neg]; rintro ⟨h1, _⟩; omega

lemma bin_gt (q : ℝ) (m : ℕ) {j : ℤ} (h : (m : ℤ) < j) : bin q m j = 0 := by
  unfold bin; rw [if_neg]; rintro ⟨_, h2⟩; omega

lemma bin_nonneg {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (j : ℤ) : 0 ≤ bin q m j := by
  unfold bin
  split_ifs
  · have : 0 ≤ 1 - q := by linarith
    positivity
  · exact le_rfl

/-- Raising `m` by one, keeping `j`: `b_{m+1}(j) (m+1-j) = (m+1) (1-q) b_m(j)`. -/
lemma bin_succ_keep (q : ℝ) (m : ℕ) (j : ℤ) :
    bin q (m + 1) j * ((m : ℝ) + 1 - j) = ((m : ℝ) + 1) * (1 - q) * bin q m j := by
  rcases lt_trichotomy j 0 with h | h | h
  · rw [bin_neg q _ h, bin_neg q _ h]; ring
  all_goals
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rcases lt_trichotomy k (m + 1) with hk | hk | hk
    · have hkm : k ≤ m := by omega
      rw [bin_of_nat q (by omega : k ≤ m + 1), bin_of_nat q hkm]
      have hc : (m.choose k : ℝ) * ((m : ℝ) + 1) = ((m + 1).choose k : ℝ) * ((m : ℝ) + 1 - k) := by
        have := Nat.choose_mul_succ_eq m k
        have h2 := congrArg (Nat.cast : ℕ → ℝ) this
        push_cast [Nat.cast_sub (by omega : k ≤ m + 1)] at h2
        exact h2
      have hp : (1 - q) ^ (m + 1 - k) = (1 - q) ^ (m - k) * (1 - q) := by
        rw [← pow_succ]; congr 1; omega
      rw [hp]; push_cast
      linear_combination (-(q ^ k * (1 - q) ^ (m - k) * (1 - q))) * hc
    · subst hk
      rw [bin_gt q m (by push_cast; omega)]
      push_cast; ring
    · rw [bin_gt q m (by exact_mod_cast (by omega : m < k)),
        bin_gt q (m + 1) (by exact_mod_cast hk)]
      ring

/-- Raising `m` and `j` by one: `b_{m+1}(j+1) (j+1) = (m+1) q b_m(j)`. -/
lemma bin_succ_shift (q : ℝ) (m : ℕ) (j : ℤ) :
    bin q (m + 1) (j + 1) * ((j : ℝ) + 1) = ((m : ℝ) + 1) * q * bin q m j := by
  rcases lt_or_ge j 0 with h | h
  · rw [bin_neg q m h, mul_zero]
    rcases lt_or_ge (j + 1) 0 with h' | h'
    · rw [bin_neg q _ h', zero_mul]
    · have : j = -1 := by omega
      subst this; simp
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = k := ⟨j.toNat, by omega⟩
    rcases le_or_gt k m with hk | hk
    · have e : ((k : ℤ) + 1) = ((k + 1 : ℕ) : ℤ) := by push_cast; ring
      rw [e, bin_of_nat q (by omega : k + 1 ≤ m + 1), bin_of_nat q hk]
      have hc : ((m : ℝ) + 1) * (m.choose k : ℝ) = ((m + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
        have := Nat.add_one_mul_choose_eq m k
        exact_mod_cast this
      have hp : (m + 1 - (k + 1)) = m - k := by omega
      rw [hp, pow_succ]; push_cast
      linear_combination (-(q ^ k * q * (1 - q) ^ (m - k))) * hc
    · rw [bin_gt q m (by exact_mod_cast hk), bin_gt q (m + 1) (by push_cast; omega)]
      ring

/-- **[6.1] Identity.** `κ²(m+1)(m+2) K(m,d) = b_{m+2}(d+1) · (κ(m+2) - e(e + 1 - 2q))` with `e = d - qm`: the kernel
is a binomial weight times a quadratic. -/
theorem K_identity (q : ℝ) (m : ℕ) (d : ℤ) :
    (q * (1 - q)) ^ 2 * (((m : ℝ) + 2) * ((m : ℝ) + 1)) * K q m d
      = bin q (m + 2) (d + 1) *
        (q * (1 - q) * ((m : ℝ) + 2) - (((d : ℝ) + 1) - ((m : ℝ) + 2) * q) ^ 2
          + (1 - 2 * q) * (((d : ℝ) + 1) - ((m : ℝ) + 2) * q)) := by
  -- the three weights of size `m` expressed through `b_{m+2}(d+1)`
  have k1 := bin_succ_keep q (m + 1) (d + 1)
  have k0 := bin_succ_keep q m (d + 1)
  have s1 := bin_succ_shift q (m + 1) d
  have s0 := bin_succ_shift q m d
  have k0' := bin_succ_keep q m d
  have s0' := bin_succ_shift q m (d - 1)
  have k1' := bin_succ_keep q (m + 1) (d + 1)
  have s1'' := bin_succ_shift q (m + 1) d
  rw [show d - 1 + 1 = d by ring] at s0'
  have e2 : m + 1 + 1 = m + 2 := by omega
  rw [e2] at k1 s1 k1' s1''
  push_cast at k1 k0 s1 s0 k0' s0' k1' s1''
  -- b_m(d+1)
  have A : bin q m (d + 1) * (((m : ℝ) + 2) * ((m : ℝ) + 1) * (1 - q) ^ 2)
      = bin q (m + 2) (d + 1) * (((m : ℝ) + 1 - d) * ((m : ℝ) - d)) := by
    linear_combination (-((m : ℝ) - d)) * k1 - ((m : ℝ) + 2) * (1 - q) * k0
  -- b_m(d)
  have B : bin q m d * (((m : ℝ) + 2) * ((m : ℝ) + 1) * (q * (1 - q)))
      = bin q (m + 2) (d + 1) * (((d : ℝ) + 1) * ((m : ℝ) + 1 - d)) := by
    linear_combination (-((m : ℝ) + 1 - d)) * s1 - ((m : ℝ) + 2) * q * k0'
  -- b_m(d-1)
  have s0'' := bin_succ_shift q m (d - 1)
  rw [show d - 1 + 1 = d by ring] at s0''
  push_cast at s0''
  have C : bin q m (d - 1) * (((m : ℝ) + 2) * ((m : ℝ) + 1) * q ^ 2)
      = bin q (m + 2) (d + 1) * (((d : ℝ) + 1) * d) := by
    have s1d := bin_succ_shift q (m + 1) d
    rw [e2] at s1d
    push_cast at s1d
    linear_combination (-(d : ℝ)) * s1d - ((m : ℝ) + 2) * q * s0''
  unfold K
  linear_combination (2 * q * (1 - q)) * B - q ^ 2 * A - (1 - q) ^ 2 * C

/-- Two different weights add up to at most `1`. -/
lemma bin_add_bin_le_one {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) {i j : ℤ} (hij : i ≠ j) :
    bin q m i + bin q m j ≤ 1 := by
  have h1q : 0 ≤ 1 - q := by linarith
  have total : ∑ k ∈ Finset.range (m + 1), bin q m (k : ℤ) = 1 := by
    have h := add_pow q (1 - q) m
    rw [add_sub_cancel, one_pow] at h
    rw [h]
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [bin_of_nat q (by simpa [Nat.lt_succ_iff] using hk)]; ring
  have one : ∀ z : ℤ, bin q m z ≤ 1 ∧ (bin q m z ≠ 0 → ∃ k ∈ Finset.range (m + 1), (k : ℤ) = z) := by
    intro z
    have hsup : bin q m z ≠ 0 → ∃ k ∈ Finset.range (m + 1), (k : ℤ) = z := by
      intro hz
      rcases lt_or_ge z 0 with h | h
      · exact absurd (bin_neg q m h) hz
      rcases lt_or_ge (m : ℤ) z with h' | h'
      · exact absurd (bin_gt q m h') hz
      exact ⟨z.toNat, by simp; omega, by omega⟩
    refine ⟨?_, hsup⟩
    by_cases hz : bin q m z = 0
    · rw [hz]; norm_num
    obtain ⟨k, hk, rfl⟩ := hsup hz
    rw [← total]
    exact Finset.single_le_sum (f := fun k : ℕ => bin q m (k : ℤ))
      (fun _ _ => bin_nonneg h0 h1 _ _) hk
  by_cases hi : bin q m i = 0
  · rw [hi, zero_add]; exact (one j).1
  by_cases hj : bin q m j = 0
  · rw [hj, add_zero]; exact (one i).1
  obtain ⟨a, ha, rfl⟩ := (one i).2 hi
  obtain ⟨b, hb, rfl⟩ := (one j).2 hj
  have hab : a ≠ b := fun h => hij (by rw [h])
  rw [← total, ← Finset.sum_pair (f := fun k : ℕ => bin q m (k : ℤ)) hab]
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => bin_nonneg h0 h1 _ _)
  intro x hx
  rcases Finset.mem_insert.1 hx with rfl | hx
  · exact ha
  · rw [Finset.mem_singleton.1 hx]; exact hb

lemma neg_one_le_K {q : ℝ} (h0 : 0 ≤ q) (h1 : q ≤ 1) (m : ℕ) (d : ℤ) : -1 ≤ K q m d := by
  have h := bin_add_bin_le_one h0 h1 m (show d - 1 ≠ d + 1 by omega)
  have h' := bin_nonneg h0 h1 m d
  unfold K; linarith

end FPL.Coin

#print axioms FPL.Coin.K_identity
#print axioms FPL.Coin.neg_one_le_K
