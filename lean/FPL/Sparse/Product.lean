import Mathlib
/-!
# 4.A: the product lemma

Statement 4.A: a sequence `(a_j)` is *strictly log-concave up to `K`* if `a_{k-1} a_{k+1} < a_k²` at
every `1 ≤ k ≤ K` with `a_k > 0`. Non-negative sequences without gaps that are strictly log-concave up to `K` have a
convolution that is non-negative, without gaps and strictly log-concave up to `K`.

The statement is `product_lemma`; its three parts are `conv_nonneg`, `noGaps_conv` and `Strict.conv`.
`Strict.logConcave` is the weak inequality at every rank up to `K`.  Both 4.4 (the census) and 4.5 use this lemma, and
no other product lemma is in the project.

The proof is one identity, `2(c_k² - c_{k-1}c_{k+1}) = ∑∑ (a_i a_{j-1} - a_{i-1} a_j)(g_{ij} - g_{ji})` with
`g_{ij} = b_{k-i} b_{k+1-j}`: every term is non-negative, and the term `j = i+1` is the product of the two log-concavity
defects, of `a` at `i` and of `b` at `k - i`.

S is claimed, not established.
-/

open Finset

namespace FPL

/-- No gaps: a positive term has positive terms before it. -/
def NoGaps (a : ℕ → ℝ) : Prop := ∀ j, 0 < a (j + 1) → 0 < a j

/-- Log-concavity at the ranks `1, …, K`. -/
def LogConcaveUpTo (K : ℕ) (a : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → k ≤ K → a (k - 1) * a (k + 1) ≤ a k ^ 2

/-- The convolution (Cauchy product) `c_n = ∑_{i+j=n} a_i b_j`. -/
def conv (a b : ℕ → ℝ) (n : ℕ) : ℝ := ∑ p ∈ antidiagonal n, a p.1 * b p.2

variable {a b : ℕ → ℝ} {K : ℕ}

lemma conv_nonneg (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (n : ℕ) : 0 ≤ conv a b n :=
  sum_nonneg fun _ _ => mul_nonneg (ha _) (hb _)

lemma noGaps_conv (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (ga : NoGaps a) (gb : NoGaps b) :
    NoGaps (conv a b) := by
  intro n h
  obtain ⟨⟨i, j⟩, hij, h0⟩ := exists_ne_zero_of_sum_ne_zero h.ne'
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  have hi : 0 < a i := (ha i).lt_of_ne' (left_ne_zero_of_mul h0)
  have hj : 0 < b j := (hb j).lt_of_ne' (right_ne_zero_of_mul h0)
  have term : ∀ x y, x + y = n → 0 < a x → 0 < b y → 0 < conv a b n := fun x y hxy hx hy =>
    sum_pos' (fun _ _ => mul_nonneg (ha _) (hb _))
      ⟨(x, y), HasAntidiagonal.mem_antidiagonal.2 hxy, mul_pos hx hy⟩
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    exact term 0 j' (by omega) hi (gb _ hj)
  · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    exact term i' j (by omega) (ga _ hi) hj

/-! ## The sequence on `ℤ` -/

/-- The sequence, zero at negative places. -/
def ext (a : ℕ → ℝ) (i : ℤ) : ℝ := if 0 ≤ i then a i.toNat else 0

lemma ext_nat (a : ℕ → ℝ) (n : ℕ) : ext a n = a n := by simp [ext]
lemma ext_neg (a : ℕ → ℝ) {i : ℤ} (h : i < 0) : ext a i = 0 := by simp [ext, not_le.2 h]
lemma ext_nonneg (ha : ∀ j, 0 ≤ a j) (i : ℤ) : 0 ≤ ext a i := by
  unfold ext; split_ifs
  exacts [ha _, le_rfl]

/-- **(E4.2)** `a_{s-1} a_{t+1} ≤ a_s a_t` for `s ≤ t ≤ K`. -/
lemma cross (ha : ∀ j, 0 ≤ a j) (ga : NoGaps a) (lc : LogConcaveUpTo K a) (s t : ℕ) (hst : s ≤ t)
    (ht : t ≤ K) : ext a (s - 1) * ext a (t + 1) ≤ ext a s * ext a t := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · rw [ext_neg a (by norm_num), zero_mul]
    exact mul_nonneg (ext_nonneg ha _) (ext_nonneg ha _)
  obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
  have key : ∀ t, s + 1 ≤ t → t ≤ K → a s * a (t + 1) ≤ a (s + 1) * a t := by
    intro t h1
    induction t, h1 using Nat.le_induction with
    | base =>
      intro h
      have := lc (s + 1) (by omega) h
      rwa [sq, Nat.add_sub_cancel] at this
    | succ t h1 ih =>
      intro h
      rcases (ha (t + 1 + 1)).eq_or_lt with h0 | h0
      · rw [← h0, mul_zero]; exact mul_nonneg (ha _) (ha _)
      have ht1 : 0 < a (t + 1) := ga _ h0
      have ht0 : 0 < a t := ga _ ht1
      have A := ih (by omega)
      have B := lc (t + 1) (by omega) h
      rw [Nat.add_sub_cancel, sq] at B
      refine le_of_mul_le_mul_right ?_ (mul_pos ht0 ht1)
      calc a s * a (t + 1 + 1) * (a t * a (t + 1))
          = (a s * a (t + 1)) * (a t * a (t + 1 + 1)) := by ring
        _ ≤ (a (s + 1) * a t) * (a (t + 1) * a (t + 1)) :=
            mul_le_mul A B (mul_nonneg (ha _) (ha _)) (mul_nonneg (ha _) (ha _))
        _ = a (s + 1) * a (t + 1) * (a t * a (t + 1)) := by ring
  have h := key t hst ht
  have e1 : ((s + 1 : ℕ) : ℤ) - 1 = (s : ℤ) := by push_cast; ring
  have e2 : (t : ℤ) + 1 = ((t + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, ext_nat, ext_nat, ext_nat, ext_nat]
  exact h

/-- A coefficient of the convolution as a sum over `range N`. -/
lemma ext_conv (a b : ℕ → ℝ) (n : ℤ) (N : ℕ) (hN : n < N) :
    ext (conv a b) n = ∑ i ∈ range N, ext a i * ext b (n - i) := by
  rcases lt_or_ge n 0 with hn | hn
  · rw [ext_neg _ hn]
    exact (sum_eq_zero fun i _ => by rw [ext_neg b (by omega), mul_zero]).symm
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le hn
  have hm : m + 1 ≤ N := by omega
  rw [ext_nat, conv, Nat.sum_antidiagonal_eq_sum_range_succ_mk, ← sum_subset (range_mono hm)]
  · refine sum_congr rfl fun i hi => ?_
    have hi' : i ≤ m := by simpa [Nat.lt_succ_iff] using hi
    rw [ext_nat, show (m : ℤ) - i = ((m - i : ℕ) : ℤ) by omega, ext_nat]
  · intro i _ hi
    rw [mem_range] at hi
    rw [ext_neg b (by omega), mul_zero]

/-- The product lemma at one rank `k`: `c_{k-1} c_{k+1} ≤ c_k²`, with `<` as soon as `a` is strictly log-concave at some
`i ≤ k` and `b` at `k - i`. -/
theorem conv_at (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (ga : NoGaps a) (gb : NoGaps b)
    (la : LogConcaveUpTo K a) (lb : LogConcaveUpTo K b) (k : ℕ) (hk : 1 ≤ k) (hkK : k ≤ K) :
    conv a b (k - 1) * conv a b (k + 1) ≤ conv a b k ^ 2 ∧
      ∀ i ≤ k, ext a ((i : ℤ) - 1) * ext a ((i : ℤ) + 1) < ext a i ^ 2 →
        ext b ((k : ℤ) - i - 1) * ext b ((k : ℤ) - i + 1) < ext b ((k : ℤ) - i) ^ 2 →
          conv a b (k - 1) * conv a b (k + 1) < conv a b k ^ 2 := by
  set N := k + 2 with hN
  -- the four coefficients as sums over the same range
  have e1 : ext (conv a b) k = ∑ i ∈ range N, ext a i * ext b (k - i) := ext_conv a b k N (by omega)
  have e2 : ext (conv a b) (k + 1) = ∑ i ∈ range N, ext a i * ext b (k + 1 - i) :=
    ext_conv a b (k + 1) N (by omega)
  have shift : ∀ n : ℤ, n < N → ext (conv a b) (n - 1) = ∑ i ∈ range N, ext a (i - 1) * ext b (n - i) := by
    intro n hn
    have z : ext a (((0 : ℕ) : ℤ) - 1) = 0 := ext_neg a (by norm_num)
    have e : ∑ i ∈ range N, ext a (i - 1) * ext b (n - i) =
        ∑ i ∈ range (k + 1), ext a (((i + 1 : ℕ) : ℤ) - 1) * ext b (n - ((i + 1 : ℕ) : ℤ)) := by
      rw [show N = (k + 1) + 1 by omega, sum_range_succ', z, zero_mul, add_zero]
    rw [e, ext_conv a b (n - 1) (k + 1) (by omega)]
    refine sum_congr rfl fun i _ => ?_
    push_cast
    rw [add_sub_cancel_right]
    congr 2
    ring
  have e3 : ext (conv a b) (k - 1) = ∑ i ∈ range N, ext a (i - 1) * ext b (k - i) := shift k (by omega)
  have e4 : ext (conv a b) k = ∑ i ∈ range N, ext a (i - 1) * ext b (k + 1 - i) := by
    have := shift (k + 1) (by omega)
    rwa [add_sub_cancel_right] at this
  -- `c_k² - c_{k-1} c_{k+1} = ∑∑ m_{ij} g_{ij}` with `m` antisymmetric
  set m : ℕ → ℕ → ℝ := fun i j => ext a i * ext a (j - 1) - ext a (i - 1) * ext a j with hm
  set g : ℕ → ℕ → ℝ := fun i j => ext b (k - i) * ext b (k + 1 - j) with hg
  have D : ext (conv a b) k * ext (conv a b) k - ext (conv a b) (k - 1) * ext (conv a b) (k + 1) =
      ∑ i ∈ range N, ∑ j ∈ range N, m i j * g i j := by
    conv_lhs => arg 1; arg 1; rw [e1]
    conv_lhs => arg 1; arg 2; rw [e4]
    rw [e3, e2, sum_mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    simp only [hm, hg]; ring
  have anti : ∀ i j, m j i = -m i j := fun i j => by simp only [hm]; ring
  have D2 : 2 * (∑ i ∈ range N, ∑ j ∈ range N, m i j * g i j) =
      ∑ i ∈ range N, ∑ j ∈ range N, m i j * (g i j - g j i) := by
    have sw : ∑ i ∈ range N, ∑ j ∈ range N, m i j * g i j =
        -∑ i ∈ range N, ∑ j ∈ range N, m i j * g j i := by
      rw [sum_comm, ← sum_neg_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [anti]; ring
    rw [two_mul]
    conv_lhs => arg 2; rw [sw]
    rw [← sub_eq_add_neg, ← sum_sub_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun j _ => by ring
  -- each term is non-negative
  have pos : ∀ i j : ℕ, i < j → j < N → 0 ≤ m i j ∧ 0 ≤ g i j - g j i := by
    intro i j hij hj
    constructor
    · have h := cross ha ga la i (j - 1) (by omega) (by omega)
      have e : (((j - 1 : ℕ)) : ℤ) = (j : ℤ) - 1 := by omega
      rw [e, sub_add_cancel] at h
      simp only [hm]; linarith
    · have h := cross hb gb lb (k + 1 - j) (k - i) (by omega) (by omega)
      have a1 : (((k + 1 - j : ℕ)) : ℤ) = (k : ℤ) + 1 - j := by omega
      have a2 : (((k - i : ℕ)) : ℤ) = (k : ℤ) - i := by omega
      rw [a1, a2, show (k : ℤ) + 1 - j - 1 = k - j by ring, show (k : ℤ) - i + 1 = k + 1 - i by ring] at h
      simp only [hg]
      rw [mul_comm (ext b (k - i))]
      linarith
  have nonneg : 0 ≤ ∑ i ∈ range N, ∑ j ∈ range N, m i j * (g i j - g j i) := by
    refine sum_nonneg fun i hi => sum_nonneg fun j hj => ?_
    rw [mem_range] at hi hj
    rcases lt_trichotomy i j with h | rfl | h
    · exact mul_nonneg (pos i j h hj).1 (pos i j h hj).2
    · simp
    · have := pos j i h hi
      rw [anti j i, show g i j - g j i = -(g j i - g i j) by ring, neg_mul_neg]
      exact mul_nonneg this.1 this.2
  have a1 : (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) := by omega
  have a2 : (k : ℤ) + 1 = ((k + 1 : ℕ) : ℤ) := by omega
  have back : ext (conv a b) k * ext (conv a b) k - ext (conv a b) (k - 1) * ext (conv a b) (k + 1) =
      conv a b k ^ 2 - conv a b (k - 1) * conv a b (k + 1) := by
    rw [a1, a2, ext_nat, ext_nat, ext_nat, sq]
  refine ⟨by linarith, fun i hik sa sb => ?_⟩
  -- the term `(i, i+1)`
  have tm : 0 < m i (i + 1) := by
    simp only [hm]
    have e : (((i + 1 : ℕ)) : ℤ) - 1 = i := by omega
    rw [e, Nat.cast_add, Nat.cast_one, ← sq]
    exact sub_pos.2 sa
  have tg : 0 < g i (i + 1) - g (i + 1) i := by
    simp only [hg]
    have e1 : (k : ℤ) + 1 - ((i + 1 : ℕ) : ℤ) = k - i := by omega
    have e2 : (k : ℤ) - ((i + 1 : ℕ) : ℤ) = k - i - 1 := by omega
    have e3 : (k : ℤ) + 1 - (i : ℤ) = k - i + 1 := by ring
    rw [e1, e2, e3, ← sq]
    exact sub_pos.2 sb
  have termNN : ∀ x ∈ range N, ∀ y ∈ range N, 0 ≤ m x y * (g x y - g y x) := by
    intro x hx y hy
    rw [mem_range] at hx hy
    rcases lt_trichotomy x y with h | rfl | h
    · exact mul_nonneg (pos x y h hy).1 (pos x y h hy).2
    · simp
    · have := pos y x h hx
      rw [anti y x, show g x y - g y x = -(g y x - g x y) by ring, neg_mul_neg]
      exact mul_nonneg this.1 this.2
  have strict : 0 < ∑ x ∈ range N, ∑ y ∈ range N, m x y * (g x y - g y x) :=
    sum_pos' (fun x hx => sum_nonneg (termNN x hx))
      ⟨i, mem_range.2 (by omega),
        sum_pos' (termNN i (mem_range.2 (by omega))) ⟨i + 1, mem_range.2 (by omega), mul_pos tm tg⟩⟩
  linarith

/-- Strictly log-concave up to `K`: `a_{k-1} a_{k+1} < a_k²` for `1 ≤ k ≤ K` with `a_k > 0`. -/
def Strict (K : ℕ) (a : ℕ → ℝ) : Prop := ∀ k, 1 ≤ k → k ≤ K → 0 < a k → a (k - 1) * a (k + 1) < a k ^ 2

/-- Without gaps, the strict property gives the weak inequality at every rank up to `K`. -/
lemma Strict.logConcave (ha : ∀ j, 0 ≤ a j) (ga : NoGaps a) (h : Strict K a) : LogConcaveUpTo K a := by
  intro k h1 h2
  rcases (ha k).eq_or_lt with h0 | h0
  · have : a (k + 1) = 0 := by
      by_contra hne
      exact absurd (ga k ((ha _).lt_of_ne' hne)) (by rw [← h0]; exact lt_irrefl _)
    rw [this, mul_zero]; exact sq_nonneg _
  · exact (h k h1 h2 h0).le

lemma Strict.ext (h : Strict K a) (i : ℕ) (hi : i ≤ K) (h0 : 0 < a i) :
    FPL.ext a ((i : ℤ) - 1) * FPL.ext a ((i : ℤ) + 1) < FPL.ext a i ^ 2 := by
  have e : (i : ℤ) + 1 = ((i + 1 : ℕ) : ℤ) := by omega
  rw [e, ext_nat, ext_nat]
  rcases Nat.eq_zero_or_pos i with rfl | hi0
  · rw [ext_neg a (by norm_num), zero_mul]; exact pow_pos h0 2
  rw [show (i : ℤ) - 1 = ((i - 1 : ℕ) : ℤ) by omega, ext_nat]
  exact h i hi0 hi h0

/-- **[4.A], the third part.** Non-negative sequences without gaps that are strictly log-concave up to `K` have a
convolution that is strictly log-concave up to `K`. -/
theorem Strict.conv (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (ga : NoGaps a) (gb : NoGaps b)
    (sa : Strict K a) (sb : Strict K b) : Strict K (FPL.conv a b) := by
  intro k h1 h2 h0
  obtain ⟨⟨i, j⟩, hij, hne⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
  rw [HasAntidiagonal.mem_antidiagonal] at hij
  simp only at hij hne
  have hi : 0 < a i := (ha i).lt_of_ne' (left_ne_zero_of_mul hne)
  have hj : 0 < b j := (hb j).lt_of_ne' (right_ne_zero_of_mul hne)
  have s := sb.ext j (by omega) hj
  rw [show (j : ℤ) = (k : ℤ) - i by omega] at s
  exact (conv_at ha hb ga gb (sa.logConcave ha ga) (sb.logConcave hb gb) k h1 h2).2 i (by omega)
    (sa.ext i (by omega) hi) s

/-- **[4.A] Product lemma.** The convolution of two non-negative sequences without gaps that are strictly log-concave
up to `K` is non-negative, has no gaps and is strictly log-concave up to `K`. -/
theorem product_lemma (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j) (ga : NoGaps a) (gb : NoGaps b)
    (sa : Strict K a) (sb : Strict K b) :
    (∀ n, 0 ≤ FPL.conv a b n) ∧ NoGaps (FPL.conv a b) ∧ Strict K (FPL.conv a b) :=
  ⟨conv_nonneg ha hb, noGaps_conv ha hb ga gb, Strict.conv ha hb ga gb sa sb⟩

end FPL

#print axioms FPL.product_lemma
#print axioms FPL.Strict.conv
#print axioms FPL.Strict.logConcave
#print axioms FPL.noGaps_conv
#print axioms FPL.conv_nonneg
