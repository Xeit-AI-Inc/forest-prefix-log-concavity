import Mathlib
import FPL.Rows.Vec

/-!
# 7.2 (checker): the packed loop is sound

`runV p M = true` implies `FPL.Rows.run p M = true`.

S is claimed, not established.
-/

set_option maxRecDepth 20000

namespace FPL.Rows.Vec
open Finset

/-! ## Lanes -/

/-- `∑ lᵢ 2^(256 i)`. -/
def pack : List ℕ → ℕ
  | [] => 0
  | a :: l => a + 2 ^ 256 * pack l

/-- All entries fit in a lane. -/
def Fits (l : List ℕ) : Prop := ∀ a ∈ l, a < 2 ^ 256

lemma Fits.cons {a : ℕ} {l : List ℕ} : Fits (a :: l) ↔ a < 2 ^ 256 ∧ Fits l := List.forall_mem_cons

lemma testBit_pack_cons {a b : ℕ} (ha : a < 2 ^ 256) (i : ℕ) :
    (a + 2 ^ 256 * b).testBit i = if i < 256 then a.testBit i else b.testBit (i - 256) := by
  rw [add_comm, Nat.testBit_two_pow_mul_add _ ha]

/-- Bit `j` of lane `k`. -/
lemma testBit_pack {l : List ℕ} (h : Fits l) (k j : ℕ) (hj : j < 256) :
    (pack l).testBit (256 * k + j) = (l.getD k 0).testBit j := by
  induction l generalizing k with
  | nil => simp [pack]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := Fits.cons.1 h
    rw [pack, testBit_pack_cons ha]
    cases k with
    | zero => simp [hj]
    | succ k =>
      rw [if_neg (by omega), show 256 * (k + 1) + j - 256 = 256 * k + j by omega, ih hl]
      rfl

lemma pack_shiftRight {l : List ℕ} (h : Fits l) : ∀ k, pack l >>> (256 * k) = pack (l.drop k) := by
  intro k
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp [pack]
    | cons a l =>
      obtain ⟨ha, hl⟩ := Fits.cons.1 h
      rw [show 256 * (k + 1) = 256 + 256 * k by ring, Nat.shiftRight_add, List.drop_succ_cons, ← ih hl]
      congr 1
      rw [pack, Nat.shiftRight_eq_div_pow, Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt ha, zero_add]

lemma pack_lt {l : List ℕ} (h : Fits l) : pack l < 2 ^ (256 * l.length) := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    obtain ⟨ha, hl⟩ := Fits.cons.1 h
    have := ih hl
    rw [pack, List.length_cons, show 256 * (l.length + 1) = 256 + 256 * l.length by ring, pow_add]
    calc a + 2 ^ 256 * pack l < 2 ^ 256 * 1 + 2 ^ 256 * pack l := by omega
      _ = 2 ^ 256 * (pack l + 1) := by ring
      _ ≤ 2 ^ 256 * 2 ^ (256 * l.length) := Nat.mul_le_mul_left _ this

lemma pack_append (l m : List ℕ) : pack (l ++ m) = pack l + 2 ^ (256 * l.length) * pack m := by
  induction l with
  | nil => simp [pack]
  | cons a l ih =>
    rw [List.cons_append, pack, ih, pack, List.length_cons,
      show 256 * (l.length + 1) = 256 + 256 * l.length by ring, pow_add]
    ring

lemma pack_mod {l : List ℕ} (h : Fits l) (k : ℕ) : pack l % 2 ^ (256 * k) = pack (l.take k) := by
  have ht : Fits (l.take k) := fun a ha => h a (List.mem_of_mem_take ha)
  have hlt : pack (l.take k) < 2 ^ (256 * k) :=
    (pack_lt ht).trans_le (Nat.pow_le_pow_right (by norm_num) (by rw [List.length_take]; omega))
  conv_lhs => rw [← List.take_append_drop k l]
  rw [pack_append]
  rcases le_or_gt l.length k with hk | hk
  · rw [List.drop_eq_nil_of_le hk, pack, mul_zero, add_zero, Nat.mod_eq_of_lt hlt]
  · rw [List.length_take, min_eq_left hk.le, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-! ## The constants -/

lemma ones_identity (N : ℕ) : pack (List.replicate N 1) * (2 ^ 256 - 1) + 1 = 2 ^ (256 * N) := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    rw [List.replicate_succ, pack, show 256 * (N + 1) = 256 + 256 * N by ring, pow_add, ← ih]
    have : (1 : ℕ) ≤ 2 ^ 256 := Nat.one_le_two_pow
    obtain ⟨x, hx⟩ : ∃ x, 2 ^ 256 = x + 1 := ⟨2 ^ 256 - 1, by omega⟩
    rw [hx, Nat.add_sub_cancel]; ring

lemma ones_eq (N : ℕ) : ones N = pack (List.replicate N 1) := by
  have h := ones_identity N
  change (1 <<< (256 * N) - 1) / (1 <<< 256 - 1) = _
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft, ← h, Nat.add_sub_cancel]
  exact Nat.mul_div_cancel _ (by norm_num)

/-- Summation by parts, in the integers. -/
lemma by_parts (x : ℤ) (f : ℕ → ℤ) (h0 : f 0 = 0) (N : ℕ) :
    (x - 1) * ∑ k ∈ range N, f k * x ^ k = f (N - 1) * x ^ N - ∑ k ∈ range N, (f k - f (k - 1)) * x ^ k := by
  induction N with
  | zero => simp [h0]
  | succ N ih =>
    rw [sum_range_succ, sum_range_succ, mul_add, ih, Nat.add_sub_cancel, pow_succ]
    ring

lemma pack_range (f : ℕ → ℕ) (N : ℕ) :
    ((pack ((List.range N).map f) : ℕ) : ℤ) = ∑ k ∈ range N, (f k : ℤ) * (2 ^ 256) ^ k := by
  induction N with
  | zero => simp [pack]
  | succ N ih =>
    have e : pack ((List.range (N + 1)).map f) = pack ((List.range N).map f) + 2 ^ (256 * N) * f N := by
      rw [List.range_succ, List.map_append, pack_append]
      simp [pack]
    rw [e, sum_range_succ, ← ih, pow_mul]
    push_cast; ring

lemma ones_int (N : ℕ) : ((ones N : ℕ) : ℤ) = ∑ k ∈ range N, ((2 : ℤ) ^ 256) ^ k := by
  have : List.replicate N 1 = (List.range N).map fun _ => 1 := by
    rw [List.map_const', List.length_range]
  rw [ones_eq, this, pack_range]
  simp

lemma ones_pos (N : ℕ) (h : 0 < N) : 1 ≤ ones N := by
  cases N with
  | zero => omega
  | succ N => rw [ones_eq, List.replicate_succ, pack]; omega

lemma idx_eq (N : ℕ) : idx N = pack ((List.range N).map id) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rfl
  have key := by_parts ((2 : ℤ) ^ 256) (fun k => (k : ℤ)) (by simp) N
  have e1 : ∑ k ∈ range N, ((k : ℤ) - ((k - 1 : ℕ) : ℤ)) * ((2 : ℤ) ^ 256) ^ k =
      (ones N : ℤ) - 1 := by
    rw [ones_int]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ']
    have : ∀ k : ℕ, (((k + 1 : ℕ)) : ℤ) - ((k + 1 - 1 : ℕ) : ℤ) = 1 := fun k => by
      rw [Nat.add_sub_cancel]; push_cast; ring
    simp [this]
  rw [e1, ← pack_range (fun k => k)] at key
  change (((N - 1) * (1 <<< (256 * N))) - (ones N - 1)) / (1 <<< 256 - 1) = pack ((List.range N).map fun k => k)
  rw [Nat.one_shiftLeft, Nat.one_shiftLeft]
  have h1 := ones_pos N hN
  have e2 : (N - 1) * 2 ^ (256 * N) - (ones N - 1) = pack ((List.range N).map fun k => k) * (2 ^ 256 - 1) := by
    have z : (((pack ((List.range N).map fun k => k) * (2 ^ 256 - 1) + (ones N - 1) : ℕ)) : ℤ) =
        (((N - 1) * 2 ^ (256 * N) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1, Nat.cast_sub Nat.one_le_two_pow,
        Nat.cast_pow, Nat.cast_pow, pow_mul, mul_comm, Nat.cast_one, Nat.cast_ofNat, key]
      ring
    have := Int.ofNat_inj.1 z
    omega
  rw [e2]
  exact Nat.mul_div_cancel _ (by norm_num)

lemma choose_two_step (k : ℕ) : ((k.choose 2 : ℕ) : ℤ) - (((k - 1).choose 2 : ℕ) : ℤ) = ((k - 1 : ℕ) : ℤ) := by
  cases k with
  | zero => simp
  | succ k =>
    rw [Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.choose_one_right]
    push_cast; ring

lemma tri_eq (N : ℕ) : tri N = pack ((List.range N).map fun k => k.choose 2) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · rfl
  have key := by_parts ((2 : ℤ) ^ 256) (fun k => ((k.choose 2 : ℕ) : ℤ)) (by simp) N
  have h1 := ones_pos N hN
  have e1 : ∑ k ∈ range N, (((k.choose 2 : ℕ) : ℤ) - (((k - 1).choose 2 : ℕ) : ℤ)) * ((2 : ℤ) ^ 256) ^ k =
      (idx N : ℤ) - ((ones N : ℤ) - 1) := by
    have a : ((idx N : ℕ) : ℤ) = ∑ k ∈ range N, (k : ℤ) * ((2 : ℤ) ^ 256) ^ k := by
      rw [idx_eq, pack_range]; rfl
    rw [a, ones_int]
    obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
    simp only [choose_two_step]
    rw [sum_range_succ', sum_range_succ' (fun k => (k : ℤ) * ((2 : ℤ) ^ 256) ^ k),
      sum_range_succ' (fun k => ((2 : ℤ) ^ 256) ^ k)]
    simp only [Nat.zero_sub, Nat.cast_zero, zero_mul, add_zero, pow_zero, add_sub_cancel_right,
      Nat.add_sub_cancel]
    rw [← sum_sub_distrib]
    exact sum_congr rfl fun k _ => by push_cast; ring
  rw [e1, ← pack_range (fun k => k.choose 2)] at key
  have hc : Nat.div (Nat.mul (N - 1) (N - 2)) 2 = (N - 1).choose 2 := by
    rw [Nat.choose_two_right, show N - 1 - 1 = N - 2 by omega]; rfl
  change (((Nat.div (Nat.mul (N - 1) (N - 2)) 2) * (1 <<< (256 * N)) + (ones N - 1)) - idx N) /
    (1 <<< 256 - 1) = pack ((List.range N).map fun k => k.choose 2)
  rw [hc, Nat.one_shiftLeft, Nat.one_shiftLeft]
  have e2 : (N - 1).choose 2 * 2 ^ (256 * N) + (ones N - 1) - idx N =
      pack ((List.range N).map fun k => k.choose 2) * (2 ^ 256 - 1) := by
    have z : (((pack ((List.range N).map fun k => k.choose 2) * (2 ^ 256 - 1) + idx N : ℕ)) : ℤ) =
        (((N - 1).choose 2 * 2 ^ (256 * N) + (ones N - 1) : ℕ) : ℤ) := by
      rw [Nat.cast_add, Nat.cast_add, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1,
        Nat.cast_sub Nat.one_le_two_pow, Nat.cast_pow, Nat.cast_pow, pow_mul,
        mul_comm ((pack _ : ℕ) : ℤ), Nat.cast_one, Nat.cast_ofNat, key]
      ring
    have := Int.ofNat_inj.1 z
    omega
  rw [e2]
  exact Nat.mul_div_cancel _ (by norm_num)

/-! ## Names of the operations (kept as rewriting rules so that nothing is evaluated) -/

lemma nshl (a b : ℕ) : Nat.shiftLeft a b = a <<< b := rfl
lemma nshr (a b : ℕ) : Nat.shiftRight a b = a >>> b := rfl
lemma nand (a b : ℕ) : Nat.land a b = a &&& b := rfl
lemma nor' (a b : ℕ) : Nat.lor a b = a ||| b := rfl
lemma nadd (a b : ℕ) : Nat.add a b = a + b := rfl
lemma nsub (a b : ℕ) : Nat.sub a b = a - b := rfl
lemma nmul (a b : ℕ) : Nat.mul a b = a * b := rfl

/-! ## Pascal's rule -/

/-- The lanes of `T * v + Q * (v <<< 256)`. -/
def conv (Q T : ℕ) : ℕ → List ℕ → List ℕ
  | prev, [] => [Q * prev]
  | prev, a :: l => (T * a + Q * prev) :: conv Q T a l

lemma conv_length (Q T prev : ℕ) (l : List ℕ) : (conv Q T prev l).length = l.length + 1 := by
  induction l generalizing prev with
  | nil => rfl
  | cons a l ih => simp [conv, ih]

lemma pack_conv (Q T : ℕ) : ∀ (l : List ℕ) (prev : ℕ),
    pack (conv Q T prev l) = T * pack l + Q * (prev + 2 ^ 256 * pack l)
  | [], prev => by simp [conv, pack]
  | a :: l, prev => by
    rw [conv, pack, pack_conv Q T l a, pack]; ring

/-- Weights: at most `2^60`. -/
def Small (l : List ℕ) : Prop := ∀ a ∈ l, a ≤ 2 ^ 60

lemma Small.fits {l : List ℕ} (h : Small l) : Fits l := fun a ha => (h a ha).trans_lt (by norm_num)

lemma conv_bound {Q T prev : ℕ} (hQ : T + Q = 2 ^ 30) {l : List ℕ} (hp : prev ≤ 2 ^ 60) (hl : Small l) :
    ∀ x ∈ conv Q T prev l, x ≤ 2 ^ 90 := by
  induction l generalizing prev with
  | nil =>
    intro x hx
    simp only [conv, List.mem_singleton] at hx
    subst hx
    calc Q * prev ≤ 2 ^ 30 * 2 ^ 60 := Nat.mul_le_mul (by omega) hp
      _ = 2 ^ 90 := by rw [← pow_add]
  | cons a l ih =>
    intro x hx
    have ha : a ≤ 2 ^ 60 := hl a List.mem_cons_self
    rcases List.mem_cons.1 hx with rfl | hx
    · calc T * a + Q * prev ≤ T * 2 ^ 60 + Q * 2 ^ 60 :=
            Nat.add_le_add (Nat.mul_le_mul_left _ ha) (Nat.mul_le_mul_left _ hp)
        _ = 2 ^ 30 * 2 ^ 60 := by rw [← Nat.add_mul, hQ]
        _ = 2 ^ 90 := by rw [← pow_add]
    · exact ih ha (fun y hy => hl y (List.mem_cons_of_mem _ hy)) x hx

/-- Shifting all lanes down by 30 bits and cutting off what came from the next lane. -/
lemma shift_mask {z : List ℕ} (h : Fits z) :
    (pack z >>> 30) &&& (pack (List.replicate z.length 1) * (2 ^ 226 - 1)) = pack (z.map (· >>> 30)) := by
  have mask : ∀ N, pack (List.replicate N 1) * (2 ^ 226 - 1) = pack (List.replicate N (2 ^ 226 - 1)) := by
    intro N
    induction N with
    | zero => simp [pack]
    | succ N ih => rw [List.replicate_succ, List.replicate_succ, pack, pack, ← ih]; ring
  rw [mask]
  induction z with
  | nil => simp [pack]
  | cons a z ih =>
    obtain ⟨ha, hz⟩ := Fits.cons.1 h
    have e1 : pack (a :: z) >>> 30 = a >>> 30 + 2 ^ 226 * pack z := by
      rw [pack, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        show (2 : ℕ) ^ 256 * pack z = 2 ^ 30 * (2 ^ 226 * pack z) by rw [← mul_assoc, ← pow_add],
        Nat.add_mul_div_left _ _ (by positivity)]
    have ha' : a >>> 30 < 2 ^ 226 := by
      rw [Nat.shiftRight_eq_div_pow]
      exact Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact ha)
    rw [e1, List.map_cons, List.length_cons, List.replicate_succ, pack, pack, ← ih hz]
    refine Nat.eq_of_testBit_eq fun i => ?_
    have hm : (2 : ℕ) ^ 226 - 1 < 2 ^ 256 := by norm_num
    have ha'' : a >>> 30 < 2 ^ 256 := ha'.trans (by norm_num)
    rw [Nat.testBit_and, testBit_pack_cons hm, testBit_pack_cons ha'', add_comm (a >>> 30),
      Nat.testBit_two_pow_mul_add _ ha', Nat.testBit_two_pow_sub_one]
    by_cases h1 : i < 226
    · simp [h1, show i < 256 by omega]
    by_cases h2 : i < 256
    · have : (a >>> 30).testBit i = false :=
        Nat.testBit_lt_two_pow (ha'.trans_le (Nat.pow_le_pow_right (by norm_num) (by omega)))
      simp [h1, h2, this]
    · rw [if_neg h1, if_neg h2, if_neg h2, Nat.testBit_and, Nat.testBit_shiftRight,
        show 30 + (i - 256) = i - 226 by omega]

lemma pasc_eq (Q T θ : ℕ) : ∀ (l : List ℕ) (prev : ℕ),
    pasc Q T θ prev l =
      if ((conv Q T prev l).map (· >>> 30)).getD l.length 0 ≤ θ then
        ((conv Q T prev l).map (· >>> 30)).take l.length
      else (conv Q T prev l).map (· >>> 30)
  | [], prev => by simp [pasc, conv]
  | a :: l, prev => by
    rw [pasc, pasc_eq Q T θ l a]
    simp only [conv, List.map_cons, List.length_cons, List.getD_cons_succ, List.take_succ_cons]
    split_ifs <;> rfl

/-- The packed form of a list of weights. -/
def mk (l : List ℕ) : Pk := ⟨l.length, pack l⟩

/-- The last step of a Pascal step, with every number abstract. -/
lemma pasc_step (n θ r : ℕ) (w res : List ℕ) (h1 : r = pack w) (h2 : pack w >>> (256 * n) = w.getD n 0)
    (h3 : pack w &&& (1 <<< (256 * n) - 1) = pack (w.take n))
    (h4 : res = if w.getD n 0 ≤ θ then w.take n else w) (h5 : w.length = n + 1) :
    (cond (Nat.ble (r >>> (256 * n)) θ) (⟨n, r &&& (1 <<< (256 * n) - 1)⟩ : Pk) ⟨n + 1, r⟩) =
      ⟨res.length, pack res⟩ := by
  subst h1
  rw [h2, h3, h4]
  by_cases h : w.getD n 0 ≤ θ
  · rw [show Nat.ble (w.getD n 0) θ = true by rw [Nat.ble_eq]; exact h, Bool.cond_true, if_pos h,
      List.length_take, h5, min_eq_left (Nat.le_succ n)]
  · rw [show Nat.ble (w.getD n 0) θ = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h, Bool.cond_false,
      if_neg h, h5]

lemma pascV_eq {Q T θ : ℕ} (hQ : T + Q = 2 ^ 30) {l : List ℕ} (hl : Small l) :
    pascV Q T θ (mk l) = mk (pasc Q T θ 0 l) ∧ Small (pasc Q T θ 0 l) := by
  set z := conv Q T 0 l with hz
  have hb : ∀ x ∈ z, x ≤ 2 ^ 90 := conv_bound hQ (Nat.zero_le _) hl
  have hf : Fits z := fun x hx => (hb x hx).trans_lt (by norm_num)
  set w := z.map (· >>> 30) with hw
  have hw60 : Small w := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    rw [Nat.shiftRight_eq_div_pow]
    exact Nat.div_le_of_le_mul (by rw [← pow_add]; exact hb y hy)
  have hwlen : w.length = l.length + 1 := by rw [hw, List.length_map, hz, conv_length]
  have hv : T * pack l + Q * (pack l <<< 256) = pack z := by
    rw [hz, pack_conv, Nat.shiftLeft_eq, zero_add, mul_comm (pack l)]
  have hr : ((T * pack l + Q * (pack l <<< 256)) >>> 30) &&&
      (ones (l.length + 1) * (1 <<< 226 - 1)) = pack w := by
    rw [hv, ones_eq, Nat.one_shiftLeft, hw, ← shift_mask hf, hz, conv_length]
  have htop : pack w >>> (256 * l.length) = w.getD l.length 0 := by
    have hdrop : w.drop l.length = [w.getD l.length 0] := by
      rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_nil_of_le (by omega),
        List.getD_eq_getElem w 0 (by omega)]
    rw [pack_shiftRight hw60.fits, hdrop, pack, pack, mul_zero, add_zero]
  have hmod : pack w &&& (1 <<< (256 * l.length) - 1) = pack (w.take l.length) := by
    rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pack_mod hw60.fits]
  have hp := pasc_eq Q T θ l 0
  rw [← hz, ← hw] at hp
  constructor
  · unfold pascV mk
    simp only [nshl, nshr, nand, nadd, nsub, nmul]
    exact pasc_step l.length θ _ w _ hr htop hmod hp hwlen
  · rw [hp]
    split_ifs
    · exact fun x hx => hw60 x (List.mem_of_mem_take hx)
    · exact hw60

lemma fN_eq (a : ℕ) (k : ℕ → Bool) : fN a k = k a := by cases a <;> rfl

lemma fZ_eq (a : ℤ) (k : ℤ → Bool) : fZ a k = k a := by
  cases a <;> simp [fZ, fN_eq]

lemma trimV_eq (θ lo : ℕ) {l : List ℕ} (hl : Small l) (k : ℕ → Pk → Bool) :
    trimV θ lo (mk l) k = k (trim θ lo l).1 (mk (trim θ lo l).2) ∧ Small (trim θ lo l).2 := by
  unfold trimV mk
  simp only [fN_eq]
  cases l with
  | nil => simp [trim, pack, hl]
  | cons a l =>
    have hl' : Small l := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hlane : Nat.land (pack (a :: l)) (Nat.sub (Nat.shiftLeft 1 256) 1) = a := by
      simp only [nshl, nand, nsub]
      rw [Nat.one_shiftLeft, Nat.and_two_pow_sub_one_eq_mod, pack, Nat.add_mul_mod_self_left,
        Nat.mod_eq_of_lt (hl.fits a List.mem_cons_self)]
    have hshift : Nat.shiftRight (pack (a :: l)) 256 = pack l := by
      rw [nshr, show (256 : ℕ) = 256 * 1 by norm_num, pack_shiftRight hl.fits 1]
      rfl
    have h0 : Nat.beq (a :: l).length 0 = false := rfl
    rw [h0, cond_false, hlane]
    by_cases h : a ≤ θ
    · rw [show Nat.ble a θ = true by simpa using h, cond_true, hshift]
      simp only [trim, if_pos h]
      exact ⟨rfl, hl'⟩
    · rw [show Nat.ble a θ = false by rw [← Bool.not_eq_true, Nat.ble_eq]; exact h, cond_false]
      simp only [trim, if_neg h]
      exact ⟨trivial, hl⟩

/-! ## The test of all `d` -/

/-- The scan as a statement about all places. -/
lemma scan_iff (C0 C1 C2 : ℕ) (VB dd : ℤ) : ∀ (l : List ℕ) (p c : ℕ) (u du : ℤ),
    (∀ k < l.length + 2, okAt C0 C1 C2 VB (u + k * du + (k.choose 2) * dd) ((p :: c :: l).getD k 0)
      ((c :: l).getD k 0) (l.getD k 0) = true) →
    0 ≤ (u + l.length * du + (l.length.choose 2) * dd) + (du + l.length * dd) + ((du + l.length * dd) + dd) →
    0 ≤ (du + l.length * dd) + dd + dd →
    scan C0 C1 C2 VB dd p c l u du = true
  | [], p, c, u, du, h, h1, h2 => by
    have a := h 0 (by simp)
    have b := h 1 (by simp)
    simp at a b h1 h2
    simp only [scan, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨a, b⟩, h1, h2⟩
  | n :: l, p, c, u, du, h, h1, h2 => by
    have a := h 0 (by simp)
    simp at a
    have step : ∀ k : ℕ, u + du + k * (du + dd) + (k.choose 2) * dd =
        u + ((k + 1 : ℕ) : ℤ) * du + ((k + 1).choose 2) * dd := by
      intro k
      rw [Nat.choose_succ_succ, Nat.choose_one_right]; push_cast; ring
    simp only [scan, Bool.and_eq_true]
    refine ⟨a, scan_iff C0 C1 C2 VB dd l c n (u + du) (du + dd) (fun k hk => ?_) ?_ ?_⟩
    · have := h (k + 1) (by simp only [List.length_cons]; omega)
      rw [step]
      simpa only [List.getD_cons_succ] using this
    · rw [step]
      simp only [List.length_cons] at h1
      have e : du + dd + (l.length : ℤ) * dd = du + ((l.length + 1 : ℕ) : ℤ) * dd := by push_cast; ring
      rw [e]; exact h1
    · simp only [List.length_cons] at h2
      have e : du + dd + (l.length : ℤ) * dd = du + ((l.length + 1 : ℕ) : ℤ) * dd := by push_cast; ring
      rw [e]; exact h2

/-- A number whose lanes are given by an integer function. -/
lemma toNat_lanes (N : ℕ) (f : ℕ → ℤ) (D : ℤ) (hf : ∀ k < N, 0 ≤ f k ∧ f k < 2 ^ 256)
    (hD : D = ∑ k ∈ range N, f k * (2 ^ 256) ^ k) :
    D.toNat = pack ((List.range N).map fun k => (f k).toNat) ∧
      Fits ((List.range N).map fun k => (f k).toNat) := by
  refine ⟨?_, ?_⟩
  · have : D = ((pack ((List.range N).map fun k => (f k).toNat) : ℕ) : ℤ) := by
      rw [hD, pack_range]
      exact sum_congr rfl fun k hk => by rw [Int.toNat_of_nonneg (hf k (mem_range.1 hk)).1]
    rw [this, Int.toNat_natCast]
  · intro a ha
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 ha
    have := hf k (List.mem_range.1 hk)
    exact (Int.toNat_lt this.1).2 (by exact_mod_cast this.2)

lemma pack_int_getD (l : List ℕ) (N : ℕ) (h : l.length ≤ N) :
    ((pack l : ℕ) : ℤ) = ∑ k ∈ range N, ((l.getD k 0 : ℕ) : ℤ) * (2 ^ 256) ^ k := by
  have e : pack l = pack ((List.range N).map fun k => l.getD k 0) := by
    have : (List.range N).map (fun k => l.getD k 0) = l ++ List.replicate (N - l.length) 0 := by
      refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
      simp only [List.getElem_map, List.getElem_range, List.getElem_append, List.getElem_replicate]
      split_ifs with hi
      · exact List.getD_eq_getElem l 0 hi
      · exact List.getD_eq_default l 0 (by omega)
    have z : ∀ m, pack (List.replicate m 0) = 0 := fun m => by
      induction m with
      | zero => rfl
      | succ m ih => simp [List.replicate_succ, pack, ih]
    rw [this, pack_append, z, mul_zero, add_zero]
  rw [e, pack_range]

/-- **The packed test implies the test entry by entry.** -/
lemma scanV_scan (C0 C1 C2 : ℕ) (VB u0 du dd : ℤ) {l : List ℕ} (hl : Small l)
    (h : scanV C0 C1 C2 VB u0 du dd (mk l) = true) : scan C0 C1 C2 VB dd 0 0 l u0 du = true := by
  unfold scanV mk at h
  simp only [fN_eq, Bool.and_eq_true, decide_eq_true_eq, nadd, nmul] at h
  obtain ⟨⟨⟨hleg, htest⟩, h1⟩, h2⟩ := h
  set n := l.length with hn
  change scan C0 C1 C2 VB dd 0 0 l u0 du = true
  have hch : n * (n - 1) / 2 = n.choose 2 := (Nat.choose_two_right n).symm
  rw [hch] at h1
  -- the values at the places
  set u : ℕ → ℤ := fun k => u0 + k * du + (k.choose 2) * dd with hu
  set a : ℕ → ℕ := fun k => (0 :: 0 :: l).getD k 0 with ha
  set b : ℕ → ℕ := fun k => (0 :: l).getD k 0 with hb
  set c : ℕ → ℕ := fun k => l.getD k 0 with hc
  have small : ∀ (m : List ℕ), Small m → ∀ k, m.getD k 0 ≤ 2 ^ 60 := by
    intro m hm k
    rcases lt_or_ge k m.length with hk | hk
    · rw [List.getD_eq_getElem m 0 hk]; exact hm _ (List.getElem_mem hk)
    · rw [List.getD_eq_default m 0 hk]; exact Nat.zero_le _
  have s1 : Small (0 :: l) := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.zero_le _
    · exact hl x hx
  have s2 : Small (0 :: 0 :: l) := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact Nat.zero_le _
    · exact s1 x hx
  -- the two numbers, lane by lane
  have hH : (hbit : ℕ) = 2 ^ 255 := by rw [hbit]; exact Nat.one_shiftLeft 255
  have leg : ∀ k < n + 2, (u k).natAbs + C0 * b k + C1 * a k + C2 * c k + VB.natAbs < 2 ^ 255 := by
    intro k hk
    have e1 : (u k).natAbs ≤ u0.natAbs + du.natAbs * (n + 2) + dd.natAbs * ((n + 2) * (n + 2)) := by
      refine (Int.natAbs_add_le _ _).trans (Nat.add_le_add ((Int.natAbs_add_le _ _).trans ?_) ?_)
      · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        exact Nat.add_le_add_left (Nat.mul_le_mul_left _ hk.le) _
      · rw [Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
        refine Nat.mul_le_mul_left _ ?_
        rw [Nat.choose_two_right]
        exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul hk.le (by omega))
    have e2 : C0 * b k + C1 * a k + C2 * c k ≤ (C0 + C1 + C2) * 1152921504606846976 := by
      have h60 : (1152921504606846976 : ℕ) = 2 ^ 60 := by norm_num
      rw [h60, Nat.add_mul, Nat.add_mul]
      exact Nat.add_le_add (Nat.add_le_add (Nat.mul_le_mul_left _ (small _ s1 k))
        (Nat.mul_le_mul_left _ (small _ s2 k))) (Nat.mul_le_mul_left _ (small _ hl k))
    have := hleg
    rw [hH] at this
    omega
  set f : ℕ → ℤ := fun k => 2 ^ 255 + u k + C0 * b k - C1 * a k - C2 * c k with hf
  set g : ℕ → ℤ := fun k => 2 ^ 255 + u k - VB with hg
  have bounds : ∀ k < n + 2, (0 ≤ f k ∧ f k < 2 ^ 256) ∧ (0 ≤ g k ∧ g k < 2 ^ 256) := by
    intro k hk
    have := leg k hk
    have z : ((u k).natAbs : ℤ) + C0 * b k + C1 * a k + C2 * c k + (VB.natAbs : ℤ) < 2 ^ 255 := by
      exact_mod_cast this
    rw [Int.natCast_natAbs, Int.natCast_natAbs] at z
    have p1 : (0 : ℤ) ≤ C0 * b k := by positivity
    have p2 : (0 : ℤ) ≤ C1 * a k := by positivity
    have p3 : (0 : ℤ) ≤ C2 * c k := by positivity
    have q1 := le_abs_self (u k)
    have q2 := neg_abs_le (u k)
    have q3 := le_abs_self VB
    have q4 := neg_abs_le VB
    have e : (2 : ℤ) ^ 256 = 2 ^ 255 + 2 ^ 255 := by norm_num
    simp only [hf, hg]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega
  have hsum : ∑ k ∈ range (n + 2), u k * (2 ^ 256 : ℤ) ^ k =
      u0 * (ones (n + 2) : ℤ) + du * (idx (n + 2) : ℤ) + dd * (tri (n + 2) : ℤ) := by
    rw [ones_int, idx_eq, tri_eq, pack_range, pack_range, mul_sum, mul_sum, mul_sum, ← sum_add_distrib,
      ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    simp only [hu, id_eq]; ring
  have hHo : ((hbit * ones (n + 2) : ℕ) : ℤ) = ∑ k ∈ range (n + 2), (2 ^ 255 : ℤ) * (2 ^ 256) ^ k := by
    rw [Nat.cast_mul, hH, ones_int, mul_sum]
    norm_num
  have hb1 : ((Nat.shiftLeft (pack l) 256 : ℕ) : ℤ) = ∑ k ∈ range (n + 2), (b k : ℤ) * (2 ^ 256) ^ k := by
    have e : Nat.shiftLeft (pack l) 256 = pack (0 :: l) := by
      change pack l <<< 256 = pack (0 :: l)
      rw [Nat.shiftLeft_eq, pack, zero_add, mul_comm]
    rw [e, pack_int_getD (0 :: l) (n + 2) (by simp [hn])]
  have ha1 : ((Nat.shiftLeft (pack l) 512 : ℕ) : ℤ) = ∑ k ∈ range (n + 2), (a k : ℤ) * (2 ^ 256) ^ k := by
    have e : Nat.shiftLeft (pack l) 512 = pack (0 :: 0 :: l) := by
      change pack l <<< 512 = pack (0 :: 0 :: l)
      rw [Nat.shiftLeft_eq, pack, pack, zero_add, zero_add, mul_comm, ← mul_assoc, ← pow_add]
    rw [e, pack_int_getD (0 :: 0 :: l) (n + 2) (by simp [hn])]
  have hc1 : ((pack l : ℕ) : ℤ) = ∑ k ∈ range (n + 2), (c k : ℤ) * (2 ^ 256) ^ k :=
    pack_int_getD l (n + 2) (by omega)
  have eD := toNat_lanes (n + 2) f
    ((hbit * ones (n + 2) : ℕ) + (u0 * (ones (n + 2) : ℕ) + du * (idx (n + 2) : ℕ) +
      dd * (tri (n + 2) : ℕ)) + ((C0 * Nat.shiftLeft (pack l) 256 : ℕ) : ℤ)
      - ((C1 * Nat.shiftLeft (pack l) 512 : ℕ) : ℤ) - ((C2 * pack l : ℕ) : ℤ))
    (fun k hk => (bounds k hk).1) (by
      rw [hHo, ← hsum, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, hb1, ha1, hc1, mul_sum, mul_sum, mul_sum,
        ← sum_add_distrib, ← sum_add_distrib, ← sum_sub_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [hf]; ring)
  have eE := toNat_lanes (n + 2) g
    ((hbit * ones (n + 2) : ℕ) + (u0 * (ones (n + 2) : ℕ) + du * (idx (n + 2) : ℕ) +
      dd * (tri (n + 2) : ℕ)) - VB * (ones (n + 2) : ℕ))
    (fun k hk => (bounds k hk).2) (by
      rw [hHo, ← hsum, ones_int, mul_sum, ← sum_add_distrib, ← sum_sub_distrib]
      exact sum_congr rfl fun k _ => by simp only [hg]; ring)
  have htest' := Nat.eq_of_beq_eq_true htest
  rw [eD.1, eE.1] at htest'
  -- one of the two top bits is set in every lane
  have eH : hbit * ones (n + 2) = pack (List.replicate (n + 2) (2 ^ 255)) := by
    rw [hH, ones_eq]
    induction n + 2 with
    | zero => simp [pack]
    | succ N ih => rw [List.replicate_succ, List.replicate_succ, pack, pack, ← ih]; ring
  have hHfit : Fits (List.replicate (n + 2) (2 ^ 255)) := fun x hx => by
    rw [(List.mem_replicate.1 hx).2]; norm_num
  have places : ∀ k < n + 2, okAt C0 C1 C2 VB (u k) (a k) (b k) (c k) = true := by
    intro k hk
    have bit := congrArg (fun x => x.testBit (256 * k + 255)) htest'
    simp only [nand, nor'] at bit
    rw [Nat.testBit_and, Nat.testBit_or, eH, testBit_pack hHfit _ _ (by norm_num),
      testBit_pack eD.2 _ _ (by norm_num), testBit_pack eE.2 _ _ (by norm_num)] at bit
    have get : ∀ (m : ℕ → ℕ), ((List.range (n + 2)).map m).getD k 0 = m k := fun m => by
      rw [List.getD_eq_getElem _ _ (by simpa using hk)]; simp
    rw [get, get, List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_replicate,
      Nat.testBit_two_pow_self, Bool.and_true] at bit
    have top : ∀ x : ℕ, x.testBit 255 = true → 2 ^ 255 ≤ x := fun x hx =>
      Nat.ge_two_pow_of_testBit hx
    unfold okAt
    rw [Bool.or_eq_true, decide_eq_true_eq, decide_eq_true_eq]
    rcases Bool.or_eq_true_iff.1 bit with h | h
    · refine Or.inr ?_
      have z := (Int.le_toNat (bounds k hk).1.1).1 (top _ h)
      simp only [hf] at z
      push_cast at z ⊢
      omega
    · refine Or.inl ?_
      have z := (Int.le_toNat (bounds k hk).2.1).1 (top _ h)
      simp only [hg] at z
      push_cast at z
      omega
  refine scan_iff C0 C1 C2 VB dd l 0 0 u0 du places ?_ ?_
  · rw [mul_comm (l.length : ℤ) du, mul_comm ((l.length.choose 2 : ℕ) : ℤ) dd, mul_comm (l.length : ℤ) dd]
    exact h1
  · rw [mul_comm (l.length : ℤ) dd]; exact h2

/-! ## The loop -/

lemma nodeV_nodeOK (p : Par) (nd : Node) (m W VB J δ lo : ℕ) {l : List ℕ} (hl : Small l)
    (h : nodeV p nd m W VB J δ lo (mk l) = true) : nodeOK p nd m W VB J δ lo l = true := by
  unfold nodeV at h
  simp only [fZ_eq, fN_eq] at h
  unfold nodeOK
  dsimp only
  split_ifs with hq
  · rfl
  have hf : (decide (0 ≤ nd.F02 * (m : ℤ) * m + 0) = decide (0 ≤ nd.F02 * (m : ℤ) * m + 0)) := rfl
  rw [show (decide (0 ≤ (nd.F02 * m + nd.F01) * m + nd.F00 + J - W - VB) &&
      decide ((((nd.F11 * m + nd.F10).natAbs + m + 1) * ((nd.F11 * m + nd.F10).natAbs + m + 1) : ℕ) ≤
        4 * nd.A2 * ((nd.F02 * m + nd.F01) * m + nd.F00 + J - W - VB))) = false by
    rw [← Bool.not_eq_true, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq]; exact hq, cond_false,
    Bool.and_eq_true] at h
  obtain ⟨h1, h2⟩ := h
  rw [Bool.and_eq_true]
  exact ⟨h1, scanV_scan _ _ _ _ _ _ _ hl h2⟩

lemma loopV_loop (p : Par) (h1 : p.n1.Q ≤ 2 ^ 30) (h2 : p.n2.Q ≤ 2 ^ 30) :
    ∀ (fuel m X J δ lo1 : ℕ) (l1 : List ℕ) (lo2 : ℕ) (l2 : List ℕ), Small l1 → Small l2 →
      loopV p fuel m X J δ lo1 (mk l1) lo2 (mk l2) = true → loop p fuel m X J δ lo1 l1 lo2 l2 = true
  | 0, _, _, _, _, _, _, _, _, _, _, _ => rfl
  | fuel + 1, m, X, J, δ, lo1, l1, lo2, l2, s1, s2, h => by
    rw [loopV] at h
    simp only [fN_eq, Bool.and_eq_true] at h
    obtain ⟨a, b, c⟩ := h
    have q1 : (2 ^ 30 - p.n1.Q) + p.n1.Q = 2 ^ 30 := Nat.sub_add_cancel h1
    have q2 : (2 ^ 30 - p.n2.Q) + p.n2.Q = 2 ^ 30 := Nat.sub_add_cancel h2
    obtain ⟨e1, p1⟩ := pascV_eq (θ := p.θ) q1 s1
    obtain ⟨e2, p2⟩ := pascV_eq (θ := p.θ) q2 s2
    rw [e1, (trimV_eq _ _ p1 _).1, e2, (trimV_eq _ _ p2 _).1] at c
    rw [loop]
    simp only [nodeV_nodeOK _ _ _ _ _ _ _ _ s1 a, nodeV_nodeOK _ _ _ _ _ _ _ _ s2 b, if_true]
    exact loopV_loop p h1 h2 fuel _ _ _ _ _ _ _ _ (trimV_eq _ _ p1 (fun _ _ => true)).2
      (trimV_eq _ _ p2 (fun _ _ => true)).2 c

/-- **Soundness of the packed loop.** -/
theorem runV_run (p : Par) (M : ℕ) (h : runV p M = true) : run p M = true := by
  unfold runV at h
  unfold run
  rw [Bool.and_eq_true] at h ⊢
  obtain ⟨hs, hloop⟩ := h
  refine ⟨hs, ?_⟩
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
  obtain ⟨⟨⟨_, _⟩, q1⟩, q2⟩ := hs
  have s : Small [2 ^ 60] := fun x hx => le_of_eq (List.mem_singleton.1 hx)
  have e : (⟨1, 2 ^ 60⟩ : Pk) = mk [2 ^ 60] := by
    simp [mk, pack]
  rw [e] at hloop
  exact loopV_loop p q1 q2 M _ _ _ _ _ _ _ _ s s hloop

end FPL.Rows.Vec

#print axioms FPL.Rows.Vec.runV_run
