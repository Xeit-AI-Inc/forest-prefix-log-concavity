import FPL.Setting

/-!
# 4.2(b) and (c): the number `n₀(k)`

`n₀(k)` exists, its values and its size: the discriminant condition of the text, and monotonicity of `𝓡_k`.

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Sparse

/-- `n` satisfies the condition in the definition of `n₀(k)`. -/
def Good (k n : ℕ) : Prop := 3 * k ≤ n ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 2 * k - 2 → 0 < Rk k n s

lemma n0_le {k n : ℕ} (h : Good k n) : n0 k ≤ n := Nat.sInf_le h

lemma n0_good {k n : ℕ} (h : Good k n) : Good k (n0 k) := Nat.sInf_mem (s := {n | Good k n}) ⟨n, h⟩

/-- `𝓡_k` without the term `2k²/n`. -/
noncomputable def R0 (k n s : ℝ) : ℝ :=
  (n - 3 * k + 3 + s) * ((k - 2) * (n + 3) - (k + 2) * s) - k ^ 2 * s * (2 * k - 2 - s)

/-- The discriminant condition of the text. -/
def Disc (k n : ℝ) : Prop :=
  (2 * k ^ 3 - 5 * k ^ 2 - 6 * k + 12 + 4 * n) ^ 2 < 4 * (k - 2) ^ 2 * (k + 1) * (n - 3 * k + 3) * (n + 3)

lemma R0_pos {k n : ℝ} (hk : 2 < k) (hd : Disc k n) (s : ℝ) : 0 < R0 k n s := by
  unfold Disc at hd
  have ha : 0 < 4 * ((k - 2) * (k + 1)) := by
    have : 0 < (k - 2) * (k + 1) := mul_pos (by linarith) (by linarith)
    linarith
  refine (mul_pos_iff_of_pos_left ha).1 ?_
  have e : 4 * ((k - 2) * (k + 1)) * R0 k n s =
      (2 * ((k - 2) * (k + 1)) * s - (2 * k ^ 3 - 5 * k ^ 2 - 6 * k + 12 + 4 * n)) ^ 2 +
      (4 * (k - 2) ^ 2 * (k + 1) * (n - 3 * k + 3) * (n + 3) -
        (2 * k ^ 3 - 5 * k ^ 2 - 6 * k + 12 + 4 * n) ^ 2) := by
    unfold R0; ring
  rw [e]
  have := sq_nonneg (2 * ((k - 2) * (k + 1)) * s - (2 * k ^ 3 - 5 * k ^ 2 - 6 * k + 12 + 4 * n))
  linarith

/-- `𝓡⁰_k(·,s)` increases for real `n ≥ 3k`. -/
lemma R0_mono {k x n s : ℝ} (hk : 4 ≤ k) (hx : 3 * k ≤ x) (hxn : x ≤ n) (h1 : s ≤ 2 * k - 2) :
    R0 k x s ≤ R0 k n s := by
  have e : R0 k n s - R0 k x s = (n - x) * ((k - 2) * (n + x - 3 * k + 6) - 4 * s) := by
    unfold R0; ring
  have h2 : 0 ≤ (k - 2) * (n + x - 3 * k + 6) - 4 * s := by
    have : (k - 2) * (3 * k + 6) ≤ (k - 2) * (n + x - 3 * k + 6) :=
      mul_le_mul_of_nonneg_left (by linarith) (by linarith)
    nlinarith
  have := mul_nonneg (sub_nonneg.2 hxn) h2
  linarith

lemma Rk_ge_R0 {k : ℕ} {n s : ℝ} (hk : (4 : ℝ) ≤ k) (hn : 3 * (k : ℝ) ≤ n) (h0 : 0 ≤ s) :
    R0 k n s ≤ Rk k n s := by
  have e : Rk k n s - R0 k n s = (n - 3 * k + 3 + s) * (2 * k ^ 2 / n) := by unfold R0 Rk; ring
  have : 0 ≤ (n - 3 * k + 3 + s) * (2 * k ^ 2 / n) :=
    mul_nonneg (by linarith) (div_nonneg (by positivity) (by linarith))
  linarith

lemma good_of_disc {k n : ℕ} {x : ℝ} (hk : 4 ≤ k) (hx : 3 * (k : ℝ) ≤ x) (hxn : x ≤ n)
    (hd : Disc k x) : Good k n := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by exact_mod_cast hx.trans hxn, fun s h0 h1 => ?_⟩
  exact ((R0_pos (by linarith) hd s).trans_le (R0_mono hk' hx hxn h1)).trans_le
    (Rk_ge_R0 hk' (hx.trans hxn) h0)

lemma n0_lt_of_disc {k : ℕ} {x : ℝ} (hk : 4 ≤ k) (hx : 3 * (k : ℝ) ≤ x) (hd : Disc k x) :
    (n0 k : ℝ) - 1 < x := by
  have h1 : n0 k ≤ ⌈x⌉₊ := n0_le (good_of_disc hk hx (Nat.le_ceil x) hd)
  have h2 : (⌈x⌉₊ : ℝ) < x + 1 := Nat.ceil_lt_add_one (by linarith [Nat.cast_nonneg (α := ℝ) k])
  have h3 : (n0 k : ℝ) ≤ ⌈x⌉₊ := by exact_mod_cast h1
  linarith

/-- The polynomial of the text at `n_* = u³ + 3u²/2 + u`. -/
lemma disc_one {u : ℝ} (hu : 2 ≤ u) : Disc (u ^ 2) (u ^ 3 + 3 / 2 * u ^ 2 + u) := by
  unfold Disc
  rw [← sub_pos]
  have e : 4 * (u ^ 2 - 2) ^ 2 * (u ^ 2 + 1) * (u ^ 3 + 3 / 2 * u ^ 2 + u - 3 * u ^ 2 + 3) *
      (u ^ 3 + 3 / 2 * u ^ 2 + u + 3) -
      (2 * (u ^ 2) ^ 3 - 5 * (u ^ 2) ^ 2 - 6 * u ^ 2 + 12 + 4 * (u ^ 3 + 3 / 2 * u ^ 2 + u)) ^ 2 =
      u ^ 4 * (7 * u ^ 6 + 8 * u ^ 5 - 18 * u ^ 4 - 24 * u ^ 3 - 24 * u ^ 2 - 32 * u - 24) := by ring
  rw [e]
  obtain ⟨t, rfl⟩ : ∃ t, u = 2 + t := ⟨u - 2, by ring⟩
  have ht : 0 ≤ t := by linarith
  have e2 : 7 * (2 + t) ^ 6 + 8 * (2 + t) ^ 5 - 18 * (2 + t) ^ 4 - 24 * (2 + t) ^ 3 - 24 * (2 + t) ^ 2
      - 32 * (2 + t) - 24 = 40 + 992 * t + 1720 * t ^ 2 + 1272 * t ^ 3 + 482 * t ^ 4
        + 92 * t ^ 5 + 7 * t ^ 6 := by ring
  rw [e2]; positivity

/-- 4.2 (c) -/
theorem s4_2c (k : ℕ) (hk : 4 ≤ k) :
    (n0 k : ℝ) - 1 < k * Real.sqrt k + 3 / 2 * k + Real.sqrt k := by
  have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk
  have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
  have hu : 2 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
  have hd := disc_one hu
  rw [hs] at hd
  have hx : 3 * (k : ℝ) ≤ Real.sqrt k ^ 3 + 3 / 2 * (k : ℝ) + Real.sqrt k := by
    nlinarith [sq_nonneg (Real.sqrt k - 3 / 4)]
  refine (n0_lt_of_disc hk hx hd).trans_eq ?_
  linear_combination Real.sqrt k * hs

/-! ## Computation C2 -/

/-- `𝓡_k(n,s)` does not decrease from `n` to `n + 1`. -/
lemma Rk_succ (k n : ℕ) (hk : 3 ≤ k) (hn : 3 * k ≤ n) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 2 * k - 2) :
    Rk k n s ≤ Rk k ((n + 1 : ℕ) : ℝ) s := by
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  have hn' : 3 * (k : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by linarith
  have e : Rk k ((n + 1 : ℕ) : ℝ) s - Rk k n s =
      ((k - 2) * (2 * n - 3 * k + 7) - 4 * s) + 2 * k ^ 2 * ((3 * k - 3 - s) / (n * (n + 1))) := by
    unfold Rk; push_cast; field_simp; ring
  have h2 : 0 ≤ 2 * (k : ℝ) ^ 2 * ((3 * k - 3 - s) / (n * (n + 1))) := by
    have : 0 ≤ 3 * (k : ℝ) - 3 - s := by linarith
    positivity
  have h3 : 0 ≤ ((k : ℝ) - 2) * (2 * n - 3 * k + 7) - 4 * s := by nlinarith
  linarith

lemma Good.succ {k n : ℕ} (hk : 3 ≤ k) (h : Good k n) : Good k (n + 1) :=
  ⟨h.1.trans n.le_succ, fun s h0 h1 => (h.2 s h0 h1).trans_le (Rk_succ k n hk h.1 s h0 h1)⟩

lemma Good.mono {k n m : ℕ} (hk : 3 ≤ k) (h : Good k n) (hm : n ≤ m) : Good k m := by
  induction m, hm using Nat.le_induction with
  | base => exact h
  | succ m _ ih => exact ih.succ hk

/-- A sufficient condition in integers for `Good k n`: `n ≥ 3k`, and the discriminant of `n 𝓡_k(n,·)` is
negative. -/
def okB (k n : ℤ) : Bool :=
  decide (3 * k ≤ n) &&
  decide ((((k - 2) * (n + 3) - (k + 2) * (n - 3 * k + 3) - k ^ 2 * (2 * k - 2)) * n + 2 * k ^ 2) ^ 2 <
    4 * ((k - 2) * (k + 1) * n) * ((n - 3 * k + 3) * ((k - 2) * (n + 3) * n + 2 * k ^ 2)))

lemma good_of_okB {k n : ℕ} (hk : 3 ≤ k) (h : okB k n = true) : Good k n := by
  simp only [okB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h1, h2⟩ := h
  have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
  refine ⟨by exact_mod_cast h1, fun s _ _ => ?_⟩
  have h1' : 3 * (k : ℝ) ≤ n := by exact_mod_cast h1
  have hn : (0 : ℝ) < n := by linarith
  have h2' : ((((k : ℝ) - 2) * (n + 3) - (k + 2) * (n - 3 * k + 3) - k ^ 2 * (2 * k - 2)) * n + 2 * k ^ 2) ^ 2 <
      4 * ((k - 2) * (k + 1) * n) * ((n - 3 * k + 3) * ((k - 2) * (n + 3) * n + 2 * k ^ 2)) := by
    exact_mod_cast h2
  have ha : 0 < 4 * (((k : ℝ) - 2) * (k + 1) * n) * n := by
    have : 0 < ((k : ℝ) - 2) * (k + 1) := mul_pos (by linarith) (by linarith)
    positivity
  refine (mul_pos_iff_of_pos_left ha).1 ?_
  have e : 4 * (((k : ℝ) - 2) * (k + 1) * n) * n * Rk k n s =
      (2 * ((k - 2) * (k + 1) * n) * s +
        ((((k : ℝ) - 2) * (n + 3) - (k + 2) * (n - 3 * k + 3) - k ^ 2 * (2 * k - 2)) * n + 2 * k ^ 2)) ^ 2 +
      (4 * ((k - 2) * (k + 1) * n) * ((n - 3 * k + 3) * ((k - 2) * (n + 3) * n + 2 * k ^ 2)) -
        ((((k : ℝ) - 2) * (n + 3) - (k + 2) * (n - 3 * k + 3) - k ^ 2 * (2 * k - 2)) * n + 2 * k ^ 2) ^ 2) := by
    unfold Rk; field_simp; ring
  rw [e]
  have := sq_nonneg (2 * (((k : ℝ) - 2) * (k + 1) * n) * s +
        (((k - 2) * (n + 3) - (k + 2) * (n - 3 * k + 3) - k ^ 2 * (2 * k - 2)) * n + 2 * k ^ 2))
  linarith

/-- `n₀(k) = n + 1` from the condition at `n + 1` and a point `s` where it fails at `n`. -/
lemma n0_eq {k n : ℕ} (hk : 3 ≤ k) (hg : Good k (n + 1)) (s : ℝ) (h0 : 0 ≤ s) (h1 : s ≤ 2 * k - 2)
    (hs : Rk k n s ≤ 0) : n0 k = n + 1 := by
  refine le_antisymm (n0_le hg) (not_lt.1 fun hlt => ?_)
  have := ((n0_good hg).mono hk (Nat.lt_succ_iff.1 hlt)).2 s h0 h1
  linarith

/-- For `k = 3` the vertex of the quadratic lies to the right of `[0,4]`. -/
lemma good_three : Good 3 16 := by
  refine ⟨by norm_num, fun s h0 h1 => ?_⟩
  have h1' : s ≤ 4 := by norm_num at h1; linarith
  unfold Rk
  norm_num
  nlinarith

/-- `n₀(k)` is well defined. -/
theorem s4_n0_spec (k : ℕ) (hk : 3 ≤ k) :
    3 * k ≤ n0 k ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 2 * k - 2 → 0 < Rk k (n0 k) s := by
  rcases Nat.eq_or_lt_of_le hk with rfl | hk4
  · exact n0_good good_three
  · have hk' : (4 : ℝ) ≤ k := by exact_mod_cast hk4
    have hs : Real.sqrt k ^ 2 = k := Real.sq_sqrt (by linarith)
    have hu : 2 ≤ Real.sqrt k := Real.le_sqrt_of_sq_le (by linarith)
    refine n0_good (good_of_disc (n := ⌈Real.sqrt k ^ 3 + 3 / 2 * (k : ℝ) + Real.sqrt k⌉₊) hk4 ?_
      (Nat.le_ceil _) ?_)
    · nlinarith [sq_nonneg (Real.sqrt k - 3 / 4)]
    · have := disc_one hu; rwa [hs] at this

/-- Computation C2, proved by hand: a discriminant, and a point `s` where the condition fails before. -/
theorem C2 : n0 3 = 16 ∧ n0 4 = 15 ∧ n0 5 = 19 ∧ n0 6 = 24 ∧ n0 7 = 29 ∧ n0 8 = 35 ∧ n0 9 = 40 ∧
    n0 10 = 47 ∧ n0 11 = 53 ∧ n0 12 = 60 ∧ n0 13 = 66 ∧ n0 14 = 73 ∧ n0 208 = 3313 ∧ n0 209 = 3336 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact n0_eq (n := 15) (by norm_num) good_three 4 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 14) (by norm_num) (good_of_okB (by norm_num) (by decide)) 4 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 18) (by norm_num) (good_of_okB (by norm_num) (by decide)) 5 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 23) (by norm_num) (good_of_okB (by norm_num) (by decide)) 6 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 28) (by norm_num) (good_of_okB (by norm_num) (by decide)) 6 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 34) (by norm_num) (good_of_okB (by norm_num) (by decide)) 7 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 39) (by norm_num) (good_of_okB (by norm_num) (by decide)) 8 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 46) (by norm_num) (good_of_okB (by norm_num) (by decide)) 9 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 52) (by norm_num) (good_of_okB (by norm_num) (by decide)) 10 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 59) (by norm_num) (good_of_okB (by norm_num) (by decide)) 11 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 65) (by norm_num) (good_of_okB (by norm_num) (by decide)) 12 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 72) (by norm_num) (good_of_okB (by norm_num) (by decide)) 13 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 3312) (by norm_num) (good_of_okB (by norm_num) (by decide)) 207 (by norm_num) (by norm_num) (by norm_num [Rk])
  · exact n0_eq (n := 3335) (by norm_num) (good_of_okB (by norm_num) (by decide)) 208 (by norm_num) (by norm_num) (by norm_num [Rk])

end FPL.Sparse

#print axioms FPL.Sparse.C2
#print axioms FPL.Sparse.s4_n0_spec
#print axioms FPL.Sparse.s4_2c
