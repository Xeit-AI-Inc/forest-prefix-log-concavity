import FPL.Rows.Core

/-!
# 7.2 (checker): the loop on packed numbers

The binomial weights are one natural number with a lane of 256 bits for each entry, so that a step of Pascal's rule and
the test of all `d` are a few operations on big numbers.  Nothing here is trusted: every bound that the packing needs
is tested while it runs.

S is claimed, not established.
-/

namespace FPL.Rows.Vec

/-- The weights: the number of lanes and the packed number `∑ aᵢ 2^(256 i)`. -/
structure Pk where
  n : Nat
  v : Nat

/-- `1` in each of the lanes `0, …, N-1`. -/
def ones (N : Nat) : Nat := Nat.div (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 N)) 1) (Nat.sub (Nat.shiftLeft 1 256) 1)
/-- `i` in lane `i`. -/
def idx (N : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.mul (Nat.sub N 1) (Nat.shiftLeft 1 (Nat.mul 256 N))) (Nat.sub (ones N) 1))
    (Nat.sub (Nat.shiftLeft 1 256) 1)
/-- `i (i-1)/2` in lane `i`. -/
def tri (N : Nat) : Nat :=
  Nat.div (Nat.sub (Nat.add (Nat.mul (Nat.div (Nat.mul (Nat.sub N 1) (Nat.sub N 2)) 2)
      (Nat.shiftLeft 1 (Nat.mul 256 N))) (Nat.sub (ones N) 1)) (idx N))
    (Nat.sub (Nat.shiftLeft 1 256) 1)

/-- Evaluate a number to a literal. -/
def fN (a : Nat) (k : Nat → Bool) : Bool :=
  match a with
  | 0 => k 0
  | n + 1 => k (n + 1)

/-- Evaluate an integer to a literal. -/
def fZ (a : Int) (k : Int → Bool) : Bool :=
  match a with
  | .ofNat n => fN n fun n => k (.ofNat n)
  | .negSucc n => fN n fun n => k (.negSucc n)

/-- One step of Pascal's rule; a new top entry `≤ θ` is dropped. -/
def pascV (Q T θ : Nat) (a : Pk) : Pk :=
  let N := Nat.add a.n 1
  let v := Nat.add (Nat.mul T a.v) (Nat.mul Q (Nat.shiftLeft a.v 256))
  let r := Nat.land (Nat.shiftRight v 30) (Nat.mul (ones N) (Nat.sub (Nat.shiftLeft 1 226) 1))
  cond (Nat.ble (Nat.shiftRight r (Nat.mul 256 a.n)) θ)
    ⟨a.n, Nat.land r (Nat.sub (Nat.shiftLeft 1 (Nat.mul 256 a.n)) 1)⟩
    ⟨N, r⟩

/-- Drops the first entry if it is at most `θ`. -/
def trimV (θ lo : Nat) (a : Pk) (k : Nat → Pk → Bool) : Bool :=
  fN a.n fun n => fN a.v fun v =>
    cond (Nat.beq n 0) (k lo ⟨n, v⟩)
      (cond (Nat.ble (Nat.land v (Nat.sub (Nat.shiftLeft 1 256) 1)) θ)
        (k (Nat.add lo 1) ⟨Nat.sub n 1, Nat.shiftRight v 256⟩)
        (k lo ⟨n, v⟩))

/-- `2^255`. -/
def hbit : Nat := Nat.shiftLeft 1 255

/-- All `d` at once: `u0, du, dd` give the quadratic, `a` the weights. -/
def scanV (C0 C1 C2 : Nat) (VB u0 du dd : Int) (a : Pk) : Bool :=
  fN (Nat.add a.n 2) fun N =>
  fN (ones N) fun o =>
  let U : Int := u0 * o + du * (idx N) + dd * (tri N)
  let H : Nat := Nat.mul hbit o
  let D : Int := H + U + (C0 * (Nat.shiftLeft a.v 256) : Nat) - (C1 * (Nat.shiftLeft a.v 512) : Nat)
    - (C2 * a.v : Nat)
  let E : Int := H + U - VB * o
  let un : Int := u0 + du * a.n + dd * (a.n * (a.n - 1) / 2 : Nat)
  let dun : Int := du + dd * a.n
  -- the packing is legal
  decide (u0.natAbs + du.natAbs * N + dd.natAbs * (N * N) + VB.natAbs + (C0 + C1 + C2) * 1152921504606846976
      < hbit) &&
  -- every lane passes one of the two tests
  Nat.beq (Nat.land (Nat.lor D.toNat E.toNat) H) H &&
  -- beyond the last lane the quadratic increases and is not negative
  decide (0 ≤ un + dun + (dun + dd)) && decide (0 ≤ dun + dd + dd)

/-- `nodeOK` on packed weights. -/
def nodeV (p : Par) (n : Node) (m W VB J δ lo : Nat) (a : Pk) : Bool :=
  fZ (n.F11 * m + n.F10) fun A1 =>
  fZ ((n.F02 * m + n.F01) * m + n.F00 + J - W) fun A0 =>
  fN (A1.natAbs + m + 1) fun x =>
  fZ (A0 - VB) fun V =>
  cond (decide (0 ≤ V) && decide ((x * x : Nat) ≤ 4 * n.A2 * V)) true
    (fZ (A0 - ((p.C0 + p.C1 + p.C2) * δ : Nat)) fun A0' =>
      (decide (2 * (n.A2 + 1) * lo + A1 + m + 1 ≤ 0) ||
        (decide (0 ≤ A0') && decide ((x * x : Nat) ≤ 4 * n.A2 * A0'))) &&
      fZ ((n.A2 * lo + A1) * lo + A0') fun u0 =>
      fZ (n.A2 * (2 * lo + 1) + A1) fun du =>
        scanV p.C0 p.C1 p.C2 VB u0 du (2 * n.A2) a)

/-- The loop over `m`; state as in `FPL.Rows.loop`. -/
def loopV (p : Par) : Nat → Nat → Nat → Nat → Nat → Nat → Pk → Nat → Pk → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | fuel + 1, m, X, J, δ, lo1, a1, lo2, a2 =>
    fN (nextX p.Kx (m - 2) X) fun X =>
    let good := decide (p.Kx ≤ X * X * (m - 2))
    fN (wOf p m X good) fun W =>
    fN (uOf p X good) fun VB =>
    nodeV p p.n1 m W VB J δ lo1 a1 && (nodeV p p.n2 m W VB J δ lo2 a2 &&
      trimV p.θ lo1 (pascV p.n1.Q (2 ^ 30 - p.n1.Q) p.θ a1) fun lo1' a1' =>
      trimV p.θ lo2 (pascV p.n2.Q (2 ^ 30 - p.n2.Q) p.θ a2) fun lo2' a2' =>
      fN ((J * (2 ^ 30 - p.n2.Q)) >>> 30) fun J' =>
      fN (δ + 1 + 2 * p.θ) fun δ' =>
      loopV p fuel (m + 1) X J' δ' lo1' a1' lo2' a2')

/-- All `m < M` for one cell. -/
def runV (p : Par) (M : Nat) : Bool :=
  decide (0 < p.n1.A2) && decide (0 < p.n2.A2) && decide (p.n1.Q ≤ 2 ^ 30) && decide (p.n2.Q ≤ 2 ^ 30) &&
    loopV p M 0 (2 ^ 28) p.J0 0 0 ⟨1, 2 ^ 60⟩ 0 ⟨1, 2 ^ 60⟩

end FPL.Rows.Vec
