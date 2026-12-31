/-!
# 4.4: the census of trees with at most 18 vertices, as a kernel computation

No imports besides Lean's prelude.  Everything is `Nat` arithmetic, written with the recursors (`Nat.rec`,
`List.rec`) because the kernel then does no more work than is written here.

A rooted tree (or forest) is recorded by two numbers.  With `I(G; x) = ∑ i_j(G) x^j`:
* `p = I(t; 2^16) mod 2^112`: the counts `i_0, …, i_6` written in base `2^16`;
* `q = I(t - root; 2^16) mod 2^112`.
An *item* is `(s, p, q)`: a rooted tree with `s` vertices and its record.

A tree rooted at a centroid is a root joined to rooted trees of at most half its size.  So `df` runs over all
multisets of items with a bounded total size; for each it has the products `P = ∏ p` and `Q = ∏ q`, and the tree with
a new root has `I = P + x Q`.

S is claimed, not established.
-/

namespace FPL.Sparse.Census

/-- `2^112`. -/
def M : Nat := 5192296858534827628530496329220096

structure Item where
  s : Nat
  p : Nat
  q : Nat

/-- Evaluate `a` to a literal before going on (the kernel is call-by-name). -/
noncomputable def force (a : Nat) (k : Nat → Bool) : Bool :=
  Nat.rec (motive := fun _ => Bool) (k 0) (fun n _ => k (Nat.succ n)) a

/-- The record of the tree obtained by joining a new root to a forest with record `(P, Q)`. -/
def join (P Q : Nat) : Nat := Nat.mod (Nat.add P (Nat.shiftLeft Q 16)) M

/-- One step of the loop: take `it` as next item (with `it` and all later items still available),
then go on with `k`. The list is sorted by size, so an item that is too large ends the loop. -/
noncomputable def stp (rec : List Item → Nat → Nat → Nat → Nat → Bool) (budget used P Q : Nat)
    (it : Item) (rest : List Item) (k : Bool) : Bool :=
  cond (Nat.ble it.s budget)
    (cond (force (Nat.mod (Nat.mul P it.p) M) fun P' => force (Nat.mod (Nat.mul Q it.q) M) fun Q' =>
        force (Nat.sub budget it.s) fun b => force (Nat.add used it.s) fun u =>
          rec (List.cons it rest) b u P' Q') k false)
    true

/-- The loop over the possible next items. -/
noncomputable def loop (rec : List Item → Nat → Nat → Nat → Nat → Bool) (budget used P Q : Nat)
    (L : List Item) : Bool :=
  List.rec (motive := fun _ => Bool) true (fun it rest ih => stp rec budget used P Q it rest ih) L

/-- The loop for the next item among the first `n` items of `L` only. -/
noncomputable def loopN (rec : List Item → Nat → Nat → Nat → Nat → Bool) (budget used P Q n : Nat) :
    List Item → Bool :=
  Nat.rec (motive := fun _ => List Item → Bool) (fun _ => true)
    (fun _ ih L => List.rec (motive := fun _ => Bool) true
      (fun it rest _ => stp rec budget used P Q it rest (ih rest)) L) n

/-- `chk used P Q` for every multiset of items from `L` with total size at most `budget`; `used`, `P`, `Q`
belong to the items already taken. -/
noncomputable def df (chk : Nat → Nat → Nat → Bool) (fuel : Nat) : List Item → Nat → Nat → Nat → Nat → Bool :=
  Nat.rec (motive := fun _ => List Item → Nat → Nat → Nat → Nat → Bool) (fun _ _ _ _ _ => false)
    (fun _ ih L budget used P Q => cond (chk used P Q) (loop ih budget used P Q L) false) fuel

/-- `i_{k-1} i_{k+1} ≤ i_k^2 - 1` (subtraction of natural numbers: `i_{k-1} i_{k+1} < i_k^2`, or `i_k = 0`) for `k = 1, …, 5`, read from the base `2^16` digits of `N`. -/
noncomputable def lc5 (N : Nat) : Bool :=
  force (Nat.land N 65535) fun a0 =>
  force (Nat.land (Nat.shiftRight N 16) 65535) fun a1 =>
  force (Nat.land (Nat.shiftRight N 32) 65535) fun a2 =>
  force (Nat.land (Nat.shiftRight N 48) 65535) fun a3 =>
  force (Nat.land (Nat.shiftRight N 64) 65535) fun a4 =>
  force (Nat.land (Nat.shiftRight N 80) 65535) fun a5 =>
  force (Nat.land (Nat.shiftRight N 96) 65535) fun a6 =>
    cond (Nat.ble (Nat.mul a0 a2) (Nat.pred (Nat.mul a1 a1)))
    (cond (Nat.ble (Nat.mul a1 a3) (Nat.pred (Nat.mul a2 a2)))
    (cond (Nat.ble (Nat.mul a2 a4) (Nat.pred (Nat.mul a3 a3)))
    (cond (Nat.ble (Nat.mul a3 a5) (Nat.pred (Nat.mul a4 a4)))
    (Nat.ble (Nat.mul a4 a6) (Nat.pred (Nat.mul a5 a5))) false) false) false) false

/-- The tree check: the root joined to the chosen rooted trees. -/
noncomputable def chkTree (_ : Nat) (P Q : Nat) : Bool := force (join P Q) lc5

/-- Is there an item with these three numbers? -/
noncomputable def memI (s p q : Nat) (L : List Item) : Bool :=
  List.rec (motive := fun _ => Bool) false
    (fun it _ ih => cond (Nat.beq it.p p) (cond (Nat.beq it.q q) (cond (Nat.beq it.s s) true ih) ih) ih) L

/-- Closure of the table: the root joined to the chosen rooted trees (total at most 8) is again in it. -/
noncomputable def chkClosed (L : List Item) (used P Q : Nat) : Bool :=
  force (join P Q) fun N => memI (Nat.add used 1) N P L

/-- The sizes do not decrease along the list and are at least `m`. -/
noncomputable def sorted (L : List Item) : Nat → Bool :=
  List.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun it _ ih m => cond (Nat.ble m it.s) (ih it.s) false) L

end FPL.Sparse.Census

/-! ## Equations of the search, used to assemble the pieces -/

namespace FPL.Sparse.Census

theorem force_eq (a : Nat) (k : Nat → Bool) : force a k = k a := by
  cases a <;> rfl

theorem loop_cons (rec : List Item → Nat → Nat → Nat → Nat → Bool) (b u P Q : Nat) (it : Item) (rest : List Item) :
    loop rec b u P Q (it :: rest) = stp rec b u P Q it rest (loop rec b u P Q rest) := rfl

/-- The loop can be cut after `n` items. -/
theorem loop_cut (rec : List Item → Nat → Nat → Nat → Nat → Bool) (b u P Q : Nat) :
    ∀ (n : Nat) (L : List Item), loopN rec b u P Q n L = true → loop rec b u P Q (L.drop n) = true →
      loop rec b u P Q L = true
  | 0, L, _, h => h
  | _ + 1, [], _, _ => rfl
  | n + 1, it :: rest, h1, h2 => by
    have e : loopN rec b u P Q (n + 1) (it :: rest) =
        stp rec b u P Q it rest (loopN rec b u P Q n rest) := rfl
    rw [e] at h1
    rw [loop_cons]
    unfold stp at h1 ⊢
    cases hb : Nat.ble it.s b with
    | false => rfl
    | true =>
      rw [hb] at h1
      simp only [Bool.cond_true] at h1 ⊢
      cases hf : force (Nat.mod (Nat.mul P it.p) M) (fun P' => force (Nat.mod (Nat.mul Q it.q) M) fun Q' =>
          force (Nat.sub b it.s) fun b' => force (Nat.add u it.s) fun u' => rec (it :: rest) b' u' P' Q') with
      | false => rw [hf] at h1; simp at h1
      | true =>
        rw [hf] at h1
        simp only [Bool.cond_true] at h1 ⊢
        exact loop_cut rec b u P Q n rest h1 h2

/-- One item whose branch was searched on its own. -/
theorem loop_take (rec : List Item → Nat → Nat → Nat → Nat → Bool) (b u P Q b' u' P' Q' : Nat) (it : Item)
    (rest : List Item) (hb : Nat.sub b it.s = b') (hu : Nat.add u it.s = u')
    (hP : Nat.mod (Nat.mul P it.p) M = P') (hQ : Nat.mod (Nat.mul Q it.q) M = Q')
    (h1 : rec (it :: rest) b' u' P' Q' = true) (h2 : loop rec b u P Q rest = true) :
    loop rec b u P Q (it :: rest) = true := by
  rw [loop_cons]
  unfold stp
  simp only [force_eq, hb, hu, hP, hQ, h1, h2, Bool.cond_true]
  cases Nat.ble it.s b <;> rfl

theorem df_node (chk : Nat → Nat → Nat → Bool) (f : Nat) (L : List Item) (b u P Q : Nat)
    (h1 : chk u P Q = true) (h2 : loop (df chk f) b u P Q L = true) : df chk (f + 1) L b u P Q = true := by
  show cond (chk u P Q) (loop (df chk f) b u P Q L) false = true
  rw [h1, h2, Bool.cond_true]

end FPL.Sparse.Census
