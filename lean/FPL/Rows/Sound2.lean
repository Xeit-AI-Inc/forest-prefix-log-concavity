import FPL.Rows.Core
import FPL.Rows.Kernel2

/-!
# 7.2 (checker): soundness of the integer loop

The lists of binomial weights and the scan.

S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-! ## The weights -/

/-- The entry at `j` of a list that starts at `lo`; `0` outside. -/
def bget (lo : ℕ) (l : List ℕ) (j : ℤ) : ℕ := if j < lo then 0 else l.getD (j - lo).toNat 0

/-- The list approximates `2^60 b_m` with error at most `δ`, for every index. -/
def Apx (q : ℝ) (m : ℕ) (δ lo : ℕ) (l : List ℕ) : Prop :=
  ∀ j : ℤ, |((bget lo l j : ℕ) : ℝ) - 2 ^ 60 * bin q m j| ≤ (δ : ℝ)

/-- The exact value (before dropping) of the new entry with index `i`. -/
def newv (Q T prev : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => (T * l.getD 0 0 + Q * prev) >>> 30
  | i + 1 => (T * l.getD (i + 1) 0 + Q * l.getD i 0) >>> 30

lemma pasc_get (Q T θ : ℕ) : ∀ (l : List ℕ) (prev i : ℕ),
    (pasc Q T θ prev l).getD i 0 ≤ newv Q T prev l i ∧ newv Q T prev l i ≤ (pasc Q T θ prev l).getD i 0 + θ := by
  intro l
  induction l with
  | nil =>
    intro prev i
    simp only [pasc]
    cases i with
    | zero =>
      split_ifs with h
      · simpa [newv] using h
      · simp [newv]
    | succ i => split_ifs with h <;> simp [newv]
  | cons a l ih =>
    intro prev i
    simp only [pasc]
    cases i with
    | zero => simp [newv]
    | succ i =>
      have h := ih a i
      cases i with
      | zero => simpa [newv] using h
      | succ i => simpa [newv] using h

lemma trim_get (θ lo : ℕ) (l : List ℕ) (j : ℤ) :
    bget (trim θ lo l).1 (trim θ lo l).2 j ≤ bget lo l j ∧ bget lo l j ≤ bget (trim θ lo l).1 (trim θ lo l).2 j + θ := by
  cases l with
  | nil => simp [trim]
  | cons a l =>
    simp only [trim]
    split_ifs with h
    · unfold bget
      rcases lt_trichotomy j lo with h1 | h1 | h1
      · rw [ite_eq_left (by push_cast; omega), ite_eq_left h1]; simp
      · subst h1; simpa using h
      · have e : (j - (lo : ℤ)).toNat = (j - ((lo + 1 : ℕ) : ℤ)).toNat + 1 := by push_cast; omega
        rw [ite_eq_right (by push_cast; omega), ite_eq_right (by omega), e]; simp
    · simp

lemma apx_step {q : ℝ} {m δ lo Q θ : ℕ} {l : List ℕ} (hQ : Q ≤ 2 ^ 30) (hq : q = Q / 2 ^ 30) (h : Apx q m δ lo l) :
    Apx q (m + 1) (δ + 1 + 2 * θ) (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).1 (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).2 := by
  intro j
  obtain ⟨t1, t2⟩ := trim_get θ lo (pasc Q (2 ^ 30 - Q) θ 0 l) j
  -- the exact integer before dropping
  have key : ∃ x : ℕ, x = ((2 ^ 30 - Q) * bget lo l j + Q * bget lo l (j - 1)) / 2 ^ 30 ∧
      bget lo (pasc Q (2 ^ 30 - Q) θ 0 l) j ≤ x ∧ x ≤ bget lo (pasc Q (2 ^ 30 - Q) θ 0 l) j + θ := by
    refine ⟨_, rfl, ?_⟩
    rcases lt_or_ge j lo with h1 | h1
    · have a1 : bget lo l j = 0 := by unfold bget; rw [ite_eq_left h1]
      have a2 : bget lo l (j - 1) = 0 := by unfold bget; rw [ite_eq_left (by omega)]
      have a3 : bget lo (pasc Q (2 ^ 30 - Q) θ 0 l) j = 0 := by unfold bget; rw [ite_eq_left h1]
      rw [a1, a2, a3]; simp
    · have hp := pasc_get Q (2 ^ 30 - Q) θ l 0 (j - lo).toNat
      have e : newv Q (2 ^ 30 - Q) 0 l (j - lo).toNat =
          ((2 ^ 30 - Q) * bget lo l j + Q * bget lo l (j - 1)) / 2 ^ 30 := by
        rw [← Nat.shiftRight_eq_div_pow]
        unfold bget
        rw [ite_eq_right (by omega)]
        rcases eq_or_lt_of_le h1 with h2 | h2
        · subst h2; simp [newv]
        · rw [ite_eq_right (by omega)]
          have e : (j - (lo : ℤ)).toNat = (j - 1 - (lo : ℤ)).toNat + 1 := by omega
          rw [e]; simp [newv]
      rw [e] at hp
      have a3 : bget lo (pasc Q (2 ^ 30 - Q) θ 0 l) j = (pasc Q (2 ^ 30 - Q) θ 0 l).getD (j - lo).toNat 0 := by
        unfold bget; rw [ite_eq_right (by omega)]
      rw [a3]; exact hp
  obtain ⟨x, hx, k1, k2⟩ := key
  set A := bget lo l j
  set B := bget lo l (j - 1)
  have hA : |(A : ℝ) - 2 ^ 60 * bin q m j| ≤ (δ : ℝ) := h j
  have hB : |(B : ℝ) - 2 ^ 60 * bin q m (j - 1)| ≤ (δ : ℝ) := h (j - 1)
  have f1 : x * 2 ^ 30 ≤ (2 ^ 30 - Q) * A + Q * B := by rw [hx]; exact Nat.div_mul_le_self _ _
  have f2 : (2 ^ 30 - Q) * A + Q * B < (x + 1) * 2 ^ 30 := by
    rw [hx]; have := Nat.lt_div_mul_add (a := (2 ^ 30 - Q) * A + Q * B) (b := 2 ^ 30) (by norm_num); linarith
  have hT : (((2 ^ 30 - Q : ℕ)) : ℝ) = 2 ^ 30 * (1 - q) := by
    rw [Nat.cast_sub hQ, hq]; push_cast; ring
  have hQ' : (Q : ℝ) = 2 ^ 30 * q := by rw [hq]; ring
  have g1 : (x : ℝ) ≤ (1 - q) * A + q * B := by
    have : ((x * 2 ^ 30 : ℕ) : ℝ) ≤ (((2 ^ 30 - Q) * A + Q * B : ℕ) : ℝ) := by exact_mod_cast f1
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hT, hQ'] at this; push_cast at this; linarith
  have g2 : (1 - q) * A + q * B ≤ x + 1 := by
    have : (((2 ^ 30 - Q) * A + Q * B : ℕ) : ℝ) < (((x + 1) * 2 ^ 30 : ℕ) : ℝ) := by exact_mod_cast f2
    rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hT, hQ'] at this; push_cast at this; linarith
  have q0 : 0 ≤ q := by rw [hq]; positivity
  have q1 : 0 ≤ 1 - q := by
    have : (0 : ℝ) ≤ ((2 ^ 30 - Q : ℕ) : ℝ) := Nat.cast_nonneg _
    rw [hT] at this; linarith
  rw [abs_le] at hA hB ⊢
  have r1 : ((bget (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).1 (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).2 j : ℕ) : ℝ) ≤ x := by
    exact_mod_cast t1.trans k1
  have r2 : (x : ℝ) ≤ (bget (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).1 (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).2 j : ℕ) + 2 * θ := by
    have : x ≤ bget (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).1 (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).2 j + 2 * θ := by omega
    exact_mod_cast this
  generalize bget (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).1 (trim θ lo (pasc Q (2 ^ 30 - Q) θ 0 l)).2 j = z at r1 r2 ⊢
  rw [bin_succ]; push_cast
  have s1 := mul_le_mul_of_nonneg_left hA.1 q1
  have s2 := mul_le_mul_of_nonneg_left hA.2 q1
  have s3 := mul_le_mul_of_nonneg_left hB.1 q0
  have s4 := mul_le_mul_of_nonneg_left hB.2 q0
  constructor <;> linarith

lemma apx_init (q : ℝ) : Apx q 0 0 0 [2 ^ 60] := by
  intro j
  rw [bin_zero]
  unfold bget
  rcases lt_trichotomy j 0 with h | h | h
  · rw [ite_eq_left (by simpa using h), ite_eq_right (by omega)]; simp
  · subst h; norm_num
  · rw [ite_eq_right (by simpa using h.le), ite_eq_right (by omega)]
    have : (j - ((0 : ℕ) : ℤ)).toNat = (j.toNat - 1) + 1 := by omega
    rw [this]; simp

/-! ## The scan -/

/-- What the test at one `d` says. -/
def OkP (C0 C1 C2 : ℕ) (VB u : ℤ) (p c n : ℕ) : Prop :=
  VB ≤ u ∨ ((C1 * p + C2 * n : ℕ) : ℤ) ≤ u + ((C0 * c : ℕ) : ℤ)

lemma okAt_iff (C0 C1 C2 : ℕ) (VB u : ℤ) (p c n : ℕ) : okAt C0 C1 C2 VB u p c n = true ↔ OkP C0 C1 C2 VB u p c n := by
  simp [okAt, OkP]

/-- The weights seen by the scan. -/
def seq3 (p c : ℕ) (l : List ℕ) : ℕ → ℕ
  | 0 => p
  | 1 => c
  | i + 2 => l.getD i 0

lemma scan_sound (C0 C1 C2 : ℕ) (VB A2 : ℤ) (hA : 0 ≤ A2) : ∀ (l : List ℕ) (p c : ℕ) (u du : ℤ),
    scan C0 C1 C2 VB (2 * A2) p c l u du = true → ∀ i : ℕ,
      OkP C0 C1 C2 VB (u + i * du + i * (i - 1) * A2) (seq3 p c l i) (seq3 p c l (i + 1)) (seq3 p c l (i + 2)) := by
  intro l
  induction l with
  | nil =>
    intro p c u du h i
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq, okAt_iff] at h
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h
    match i with
    | 0 => simpa [seq3] using h1
    | 1 => simpa [seq3] using h2
    | i + 2 =>
      right
      have : (0 : ℤ) ≤ u + ((i + 2 : ℕ) : ℤ) * du + ((i + 2 : ℕ) : ℤ) * (((i + 2 : ℕ) : ℤ) - 1) * A2 := by
        induction i with
        | zero => push_cast; linarith
        | succ i ih =>
          have hi : (0 : ℤ) ≤ i := Int.natCast_nonneg i
          have : 0 ≤ (i : ℤ) * A2 := mul_nonneg hi hA
          push_cast at ih ⊢; nlinarith
      simpa [seq3] using this
  | cons a l ih =>
    intro p c u du h i
    simp only [scan, Bool.and_eq_true, okAt_iff] at h
    cases i with
    | zero => simpa [seq3] using h.1
    | succ i =>
      have := ih c a _ _ h.2 i
      have e : u + du + (i : ℤ) * (du + 2 * A2) + i * (i - 1) * A2 = u + ((i + 1 : ℕ) : ℤ) * du + ((i + 1 : ℕ) : ℤ) * (((i + 1 : ℕ) : ℤ) - 1) * A2 := by
        push_cast; ring
      rw [e] at this
      have s1 : seq3 p c (a :: l) (i + 1) = seq3 c a l i := by
        match i with
        | 0 => rfl
        | 1 => rfl
        | i + 2 => simp [seq3]
      have s2 : seq3 p c (a :: l) (i + 1 + 1) = seq3 c a l (i + 1) := by
        cases i <;> simp [seq3]
      have s3 : seq3 p c (a :: l) (i + 1 + 2) = seq3 c a l (i + 2) := by simp [seq3]
      rw [s1, s2, s3]; exact this

/-- Soundness of the test at one end of the cell, for one `m`. `r2, r1, r0` are the true coefficients
(times `2^80`) in `x = d+1`, `K d` is `2^80 v K_τ(m,d)`. -/
lemma node_sound (p : Par) (n : Node) (m W VB J δ lo : ℕ) (l : List ℕ) (hA2 : 0 < n.A2) (r2 r1 r0 : ℝ) (K : ℤ → ℝ)
    (h2 : (n.A2 : ℝ) ≤ r2) (h2' : r2 ≤ n.A2 + 1)
    (h1 : ((n.F11 * m + n.F10 : ℤ) : ℝ) ≤ r1) (h1' : r1 ≤ ((n.F11 * m + n.F10 : ℤ) : ℝ) + m + 1)
    (h0 : (((n.F02 * m + n.F01) * m + n.F00 + J - W : ℤ) : ℝ) ≤ r0)
    (hVB : ∀ d, -(VB : ℝ) ≤ K d)
    (hK : ∀ d, (p.C0 : ℝ) * bget lo l d - p.C1 * bget lo l (d - 1) - p.C2 * bget lo l (d + 1)
      - (p.C0 + p.C1 + p.C2) * δ ≤ K d)
    (h : nodeOK p n m W VB J δ lo l = true) (d : ℤ) :
    0 ≤ r2 * ((d : ℝ) + 1) ^ 2 + r1 * ((d : ℝ) + 1) + r0 + K d := by
  set A1 := n.F11 * m + n.F10 with hA1
  set A0 := (n.F02 * m + n.F01) * m + n.F00 + J - W with hA0
  have hA2' : (0 : ℝ) < n.A2 := by exact_mod_cast hA2
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  -- the discriminant test
  have disc : ∀ V : ℤ, 0 ≤ V → (((A1.natAbs + m + 1) * (A1.natAbs + m + 1) : ℕ) : ℤ) ≤ 4 * n.A2 * V → ∀ x : ℝ,
      0 ≤ r2 * x ^ 2 + r1 * x + V := by
    intro V hV hd x
    have hd' : ((|(A1 : ℝ)| + m + 1) * (|(A1 : ℝ)| + m + 1)) ≤ 4 * n.A2 * V := by
      have : (((((A1.natAbs + m + 1) * (A1.natAbs + m + 1) : ℕ) : ℤ)) : ℝ) ≤ ((4 * n.A2 * V : ℤ) : ℝ) := by exact_mod_cast hd
      have e : ((A1.natAbs : ℕ) : ℝ) = |(A1 : ℝ)| := by rw [Nat.cast_natAbs]; simp
      push_cast at this; rw [← e]; simpa using this
    set a := |(A1 : ℝ)| + m + 1 with ha
    have ha0 : 0 ≤ a := by positivity
    have hr1 : |r1| ≤ a := by
      rw [abs_le]; have := neg_abs_le (A1 : ℝ); have := le_abs_self (A1 : ℝ); constructor <;> linarith
    have i1 : -(a * |x|) ≤ r1 * x := by
      have := neg_abs_le (r1 * x); rw [abs_mul] at this
      have := mul_le_mul_of_nonneg_right hr1 (abs_nonneg x); linarith
    have i2 : (n.A2 : ℝ) * |x| ^ 2 ≤ r2 * x ^ 2 := by rw [sq_abs]; exact mul_le_mul_of_nonneg_right h2 (sq_nonneg x)
    have i3 : 0 ≤ 4 * (n.A2 : ℝ) * (n.A2 * |x| ^ 2 - a * |x| + V) := by nlinarith [sq_nonneg (2 * n.A2 * |x| - a)]
    have i4 : 0 ≤ n.A2 * |x| ^ 2 - a * |x| + V := by
      by_contra hc; push Not at hc
      have := mul_neg_of_pos_of_neg (show (0 : ℝ) < 4 * n.A2 by positivity) hc; linarith
    linarith
  unfold nodeOK at h
  simp only [← hA1, ← hA0] at h
  split_ifs at h with hs
  · have := disc _ hs.1 hs.2 ((d : ℝ) + 1)
    have hv := hVB d
    push_cast at this; linarith
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨hl, hsc⟩ := h
  have hsc := scan_sound _ _ _ _ _ hA2.le l 0 0 _ _ hsc
  set pad := ((p.C0 + p.C1 + p.C2) * δ : ℕ) with hpad
  have hpadR : (pad : ℝ) = (p.C0 + p.C1 + p.C2) * δ := by rw [hpad]; push_cast; ring
  have hpad0 : (0 : ℝ) ≤ pad := Nat.cast_nonneg _
  have hVB0 : (0 : ℤ) ≤ VB := Int.natCast_nonneg _
  have blo : ∀ j : ℤ, j < lo → bget lo l j = 0 := fun j hj => by unfold bget; rw [ite_eq_left hj]
  rcases lt_or_ge (d + 1) lo with hd | hd
  · -- left of the list
    have k := hK d
    rw [blo d (by omega), blo (d - 1) (by omega), blo (d + 1) hd] at k
    have hKd : -(pad : ℝ) ≤ K d := by rw [hpadR]; push_cast at k; linarith
    rcases hl with hl | ⟨hl1, hl2⟩
    · have u0 := hsc 0
      have u1 : 0 ≤ (n.A2 * lo + A1) * lo + (A0 - pad) := by
        rcases u0 with u0 | u0 <;> simp [seq3] at u0
        · linarith
        · have : (0 : ℤ) ≤ p.C2 * (l[0]?.getD 0 : ℕ) := by positivity
          linarith
      have u2 : (0 : ℝ) ≤ (n.A2 * lo + A1) * lo + (A0 - pad) := by exact_mod_cast u1
      have l1 : 2 * ((n.A2 : ℝ) + 1) * lo + A1 + m + 1 ≤ 0 := by exact_mod_cast hl
      have hdR : (d : ℝ) + 1 ≤ lo := by exact_mod_cast hd.le
      have hlo : (0 : ℝ) ≤ lo := Nat.cast_nonneg _
      set x := (d : ℝ) + 1
      have r2p : 0 ≤ r2 := by linarith
      have z1 : r2 * (x + lo) + r1 ≤ 0 := by
        have a1 : r2 * (x + lo) ≤ r2 * (2 * lo) := mul_le_mul_of_nonneg_left (by linarith) r2p
        have a2 : r2 * (2 * lo) ≤ (n.A2 + 1) * (2 * lo) := mul_le_mul_of_nonneg_right h2' (by linarith)
        linarith
      have z2 : 0 ≤ (x - lo) * (r2 * (x + lo) + r1) := mul_nonneg_of_nonpos_of_nonpos (by linarith) z1
      have z3 : (n.A2 : ℝ) * lo ^ 2 ≤ r2 * lo ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      have z4 : (A1 : ℝ) * lo ≤ r1 * lo := mul_le_mul_of_nonneg_right h1 hlo
      nlinarith
    · have := disc _ hl1 hl2 ((d : ℝ) + 1)
      push_cast at this; linarith
  · -- in the list and right of it
    obtain ⟨i, hi⟩ := Int.eq_ofNat_of_zero_le (show 0 ≤ d + 1 - lo by omega)
    have hdi : d = lo + i - 1 := by omega
    have s := hsc i
    have b0 : seq3 0 0 l i = bget lo l (d - 1) := by
      match i with
      | 0 => rw [blo _ (by omega)]; rfl
      | 1 => rw [blo _ (by omega)]; rfl
      | i + 2 =>
        unfold bget; rw [ite_eq_right (by omega)]
        have : (d - 1 - (lo : ℤ)).toNat = i := by omega
        rw [this]; rfl
    have b1 : seq3 0 0 l (i + 1) = bget lo l d := by
      match i with
      | 0 => rw [blo _ (by omega)]; rfl
      | i + 1 =>
        unfold bget; rw [ite_eq_right (by omega)]
        have : (d - (lo : ℤ)).toNat = i := by omega
        rw [this]; rfl
    have b2 : seq3 0 0 l (i + 2) = bget lo l (d + 1) := by
      unfold bget; rw [ite_eq_right (by omega)]
      have : (d + 1 - (lo : ℤ)).toNat = i := by omega
      rw [this]; rfl
    rw [b0, b1, b2] at s
    set U := (n.A2 * lo + A1) * lo + (A0 - pad) + i * (n.A2 * (2 * lo + 1) + A1) + i * (i - 1) * n.A2 with hU
    have hx : (d : ℝ) + 1 = lo + i := by rw [hdi]; push_cast; ring
    have hx0 : (0 : ℝ) ≤ (d : ℝ) + 1 := by rw [hx]; positivity
    have hUR : (U : ℝ) = n.A2 * ((d : ℝ) + 1) ^ 2 + A1 * ((d : ℝ) + 1) + (A0 - pad) := by
      rw [hU, hx]; push_cast; ring
    have z3 : (n.A2 : ℝ) * ((d : ℝ) + 1) ^ 2 ≤ r2 * ((d : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
    have z4 : (A1 : ℝ) * ((d : ℝ) + 1) ≤ r1 * ((d : ℝ) + 1) := mul_le_mul_of_nonneg_right h1 hx0
    rcases s with s | s
    · have s' : (VB : ℝ) ≤ U := by exact_mod_cast s
      have := hVB d; linarith
    · have s' : ((p.C1 * bget lo l (d - 1) + p.C2 * bget lo l (d + 1) : ℕ) : ℝ) ≤ U + ((p.C0 * bget lo l d : ℕ) : ℝ) := by
        exact_mod_cast s
      push_cast at s'
      have := hK d; linarith

end FPL.Rows
