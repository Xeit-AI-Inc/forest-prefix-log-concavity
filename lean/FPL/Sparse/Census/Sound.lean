import Mathlib
import FPL.Sparse.Census.All

/-!
# 4.4, the census: what a successful search means

`df chk … = true` says that `chk` succeeds for **every** multiset of items within the size bound.

S is claimed, not established.
-/

open scoped Classical

namespace FPL.Sparse.Census

/-- Sum of the sizes. -/
def sizes (l : List Item) : ℕ := (l.map Item.s).sum
/-- Product of the first records, mod `2^112`. -/
def prodp (P : ℕ) (l : List Item) : ℕ := P * (l.map Item.p).prod % M
/-- Product of the second records, mod `2^112`. -/
def prodq (Q : ℕ) (l : List Item) : ℕ := Q * (l.map Item.q).prod % M

lemma M_pos : 0 < M := by unfold M; norm_num

/-- The list is sorted by size. -/
def Sorted (L : List Item) : Prop := L.Pairwise fun a b => a.s ≤ b.s

lemma sorted_sound : ∀ (L : List Item) (m : ℕ), sorted L m = true → (∀ x ∈ L, m ≤ x.s) ∧ Sorted L
  | [], _, _ => ⟨by simp, List.Pairwise.nil⟩
  | it :: rest, m, h => by
    change cond (Nat.ble m it.s) (sorted rest it.s) false = true at h
    cases hb : Nat.ble m it.s with
    | false => rw [hb] at h; simp at h
    | true =>
      rw [hb, Bool.cond_true] at h
      have h1 : m ≤ it.s := by simpa using hb
      obtain ⟨h2, h3⟩ := sorted_sound rest it.s h
      refine ⟨?_, List.pairwise_cons.2 ⟨h2, h3⟩⟩
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact h1
      · exact h1.trans (h2 x hx)

lemma le_sizes {x : Item} {l : List Item} (h : x ∈ l) : x.s ≤ sizes l :=
  List.le_sum_of_mem (List.mem_map_of_mem h)

/-- A successful loop gives, for every non-empty multiset `l` of items of the list, the branch of the item of
`l` that stands first in the list. -/
lemma loop_sound (rec : List Item → ℕ → ℕ → ℕ → ℕ → Bool) (b u P Q : ℕ) (l : List Item) (hl : l ≠ [])
    (hs : sizes l ≤ b) : ∀ L : List Item, Sorted L → loop rec b u P Q L = true → (∀ x ∈ l, x ∈ L) →
      ∃ it rest, it ∈ l ∧ (∀ x ∈ l, x ∈ it :: rest) ∧ Sorted (it :: rest) ∧
        rec (it :: rest) (b - it.s) (u + it.s) (P * it.p % M) (Q * it.q % M) = true
  | [], _, _, hsub => by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
    exact absurd (hsub x hx) (by simp)
  | it :: rest, hsort, h, hsub => by
    have hrest : Sorted rest := (List.pairwise_cons.1 hsort).2
    have hle : ∀ x ∈ it :: rest, it.s ≤ x.s := by
      intro x hx
      rcases List.mem_cons.1 hx with rfl | hx
      · exact le_rfl
      · exact (List.pairwise_cons.1 hsort).1 x hx
    have hfit : it.s ≤ b := by
      obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil l hl
      exact (hle x (hsub x hx)).trans ((le_sizes hx).trans hs)
    have hb : Nat.ble it.s b = true := by simpa using hfit
    rw [loop_cons] at h
    unfold stp at h
    simp only [force_eq, hb, Bool.cond_true] at h
    cases hr : rec (it :: rest) (Nat.sub b it.s) (Nat.add u it.s) (Nat.mod (Nat.mul P it.p) M)
        (Nat.mod (Nat.mul Q it.q) M) with
    | false => rw [hr] at h; simp at h
    | true =>
      rw [hr, Bool.cond_true] at h
      by_cases hmem : it ∈ l
      · exact ⟨it, rest, hmem, hsub, hsort, hr⟩
      · have hsub' : ∀ x ∈ l, x ∈ rest := fun x hx =>
          (List.mem_cons.1 (hsub x hx)).resolve_left fun e => hmem (e ▸ hx)
        exact loop_sound rec b u P Q l hl hs rest hrest h hsub'

/-- **A successful search has checked every multiset of items.** -/
theorem df_sound (chk : ℕ → ℕ → ℕ → Bool) (l : List Item) :
    ∀ (f : ℕ) (L : List Item) (b u P Q : ℕ), Sorted L → df chk f L b u P Q = true → (∀ x ∈ l, x ∈ L) →
      sizes l ≤ b → P < M → Q < M → chk (u + sizes l) (prodp P l) (prodq Q l) = true := by
  induction hn : l.length using Nat.strong_induction_on generalizing l with
  | _ n ih =>
    intro f L b u P Q hsort h hsub hs hP hQ
    cases f with
    | zero => exact absurd (show false = true from h) (by decide)
    | succ f =>
      change cond (chk u P Q) (loop (df chk f) b u P Q L) false = true at h
      cases hc : chk u P Q with
      | false => rw [hc] at h; simp at h
      | true =>
        rw [hc, Bool.cond_true] at h
        rcases eq_or_ne l [] with rfl | hl
        · simpa [sizes, prodp, prodq, Nat.mod_eq_of_lt hP, Nat.mod_eq_of_lt hQ] using hc
        · obtain ⟨it, rest, hit, hsub', hsort', hr⟩ := loop_sound _ b u P Q l hl hs L hsort h hsub
          have hperm := List.perm_cons_erase hit
          have hsum : sizes l = it.s + sizes (l.erase it) := by
            simpa [sizes] using (hperm.map Item.s).sum_eq
          have hp : (l.map Item.p).prod = it.p * ((l.erase it).map Item.p).prod := by
            simpa using (hperm.map Item.p).prod_eq
          have hq : (l.map Item.q).prod = it.q * ((l.erase it).map Item.q).prod := by
            simpa using (hperm.map Item.q).prod_eq
          have hlen : (l.erase it).length < n := by
            have h1 := List.length_erase_of_mem hit
            have h2 := List.length_pos_of_mem hit
            omega
          have := ih _ hlen (l.erase it) rfl f (it :: rest) (b - it.s) (u + it.s) (P * it.p % M)
            (Q * it.q % M) hsort' hr (fun x hx => hsub' x (List.mem_of_mem_erase hx)) (by omega)
            (Nat.mod_lt _ M_pos) (Nat.mod_lt _ M_pos)
          have e1 : prodp (P * it.p % M) (l.erase it) = prodp P l := by
            unfold prodp; rw [hp, Nat.mod_mul_mod, mul_assoc]
          have e2 : prodq (Q * it.q % M) (l.erase it) = prodq Q l := by
            unfold prodq; rw [hq, Nat.mod_mul_mod, mul_assoc]
          rw [e1, e2] at this
          rwa [hsum, ← add_assoc]

lemma memI_sound (s p q : ℕ) : ∀ L : List Item, memI s p q L = true → ⟨s, p, q⟩ ∈ L
  | [], h => absurd (show false = true from h) (by decide)
  | it :: rest, h => by
    change cond (Nat.beq it.p p) (cond (Nat.beq it.q q) (cond (Nat.beq it.s s) true (memI s p q rest))
      (memI s p q rest)) (memI s p q rest) = true at h
    have ih : memI s p q rest = true → (⟨s, p, q⟩ : Item) ∈ it :: rest := fun h =>
      List.mem_cons_of_mem _ (memI_sound s p q rest h)
    cases h1 : Nat.beq it.p p with
    | false => rw [h1] at h; exact ih h
    | true =>
      cases h2 : Nat.beq it.q q with
      | false => rw [h1, h2] at h; exact ih h
      | true =>
        cases h3 : Nat.beq it.s s with
        | false => rw [h1, h2, h3] at h; exact ih h
        | true =>
          have e : it = ⟨s, p, q⟩ := by
            obtain ⟨a, b, c⟩ := it
            have e1 := Nat.eq_of_beq_eq_true h1
            have e2 := Nat.eq_of_beq_eq_true h2
            have e3 := Nat.eq_of_beq_eq_true h3
            dsimp only at e1 e2 e3
            rw [e1, e2, e3]
          rw [e]
          exact List.mem_cons_self

lemma itemsSorted : Sorted items := (sorted_sound _ _ items_sorted).2

/-- Closure of the table, as a statement. -/
theorem closed_mem (l : List Item) (hl : ∀ x ∈ l, x ∈ items) (hs : sizes l ≤ 8) :
    (⟨sizes l + 1, join (prodp 1 l) (prodq 1 l), prodp 1 l⟩ : Item) ∈ items := by
  have h := df_sound (chkClosed items) l 10 items 8 0 1 1 itemsSorted items_closed hl hs (by unfold M; norm_num)
    (by unfold M; norm_num)
  unfold chkClosed at h
  rw [force_eq] at h
  have := memI_sound _ _ _ _ h
  simpa using this

/-- The census, as a statement: every multiset of items of total size at most 17 passes. -/
theorem census_lc5 (l : List Item) (hl : ∀ x ∈ l, x ∈ items) (hs : sizes l ≤ 17) :
    lc5 (join (prodp 1 l) (prodq 1 l)) = true := by
  have h := df_sound chkTree l 18 items 17 0 1 1 itemsSorted census hl hs (by unfold M; norm_num)
    (by unfold M; norm_num)
  unfold chkTree at h
  rwa [force_eq] at h

end FPL.Sparse.Census
