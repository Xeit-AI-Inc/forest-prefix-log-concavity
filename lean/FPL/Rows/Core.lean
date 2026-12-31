/-!
# 7.2 (checker): the integer loop

No imports besides Lean's own prelude, integers only (`Nat`, `Int`).  Nothing here is trusted: the meaning of a result
`true` is proved in the soundness files.  Scales: `q = Q / 2^30`; binomial weights are integers times `2^-60`; values
of `𝔉` are integers times `2^-80`; the auxiliary number `X` is an integer times `2^-24`.

S is claimed, not established.
-/

namespace FPL.Rows

/-- One end `q = Q/2^30` of a cell. For `x = d+1 ≥ 0` the number `A2 x² + (F11 m + F10) x + F02 m² + F01 m + F00` is a
lower bound of `2^80` times the polynomial part of `𝔉` minus the target minus the interpolation loss. -/
structure Node where
  Q : Nat
  A2 : Int
  F11 : Int
  F10 : Int
  F02 : Int
  F01 : Int
  F00 : Int

/-- The integer data of one cell `[q₁,q₂]` for one row. -/
structure Par where
  θ : Nat
  C0 : Nat
  C1 : Nat
  C2 : Nat
  Kx : Nat
  J0 : Nat
  w5 : Nat
  w4 : Nat
  w3 : Nat
  wt : Nat
  u3 : Nat
  u2 : Nat
  u1 : Nat
  ut : Nat
  n1 : Node
  n2 : Node

/-- One step of Pascal's rule on a list of weights; `prev` is the weight before the head. A new last
entry that is at most `θ` is dropped. -/
def pasc (Q T θ : Nat) : Nat → List Nat → List Nat
  | prev, [] => let x := (Q * prev) >>> 30; if x ≤ θ then [] else [x]
  | prev, a :: l => ((T * a + Q * prev) >>> 30) :: pasc Q T θ a l

/-- Drops the first entry if it is at most `θ`. -/
def trim (θ : Nat) (lo : Nat) : List Nat → Nat × List Nat
  | [] => (lo, [])
  | a :: l => if a ≤ θ then (lo + 1, l) else (lo, a :: l)

/-- The test at one `d`: `u` is the polynomial part, `p, c, n` the weights at `d-1, d, d+1`. -/
@[inline] def okAt (C0 C1 C2 : Nat) (VB : Int) (u : Int) (p c n : Nat) : Bool :=
  decide (VB ≤ u) || decide ((C1 * p + C2 * n : Nat) ≤ u + (C0 * c : Nat))

/-- The tests at `d, d+1, …`; `u, du` are the value and the first difference of the quadratic, `dd` the second. -/
def scan (C0 C1 C2 : Nat) (VB dd : Int) : Nat → Nat → List Nat → Int → Int → Bool
  | p, c, [], u, du =>
    okAt C0 C1 C2 VB u p c 0 && okAt C0 C1 C2 VB (u + du) c 0 0 &&
      (decide (0 ≤ u + du + (du + dd)) && decide (0 ≤ du + dd + dd))
  | p, c, n :: l, u, du => okAt C0 C1 C2 VB u p c n && scan C0 C1 C2 VB dd c n l (u + du) (du + dd)

/-- All `d` at one end of the cell, for one `m`. `W`: interpolation loss, `VB`: bound of `v|K|`, `J`: lower
bound of `J t^m`, `δ`: error of the weights. -/
def nodeOK (p : Par) (n : Node) (m W VB J δ lo : Nat) (l : List Nat) : Bool :=
  let A1 := n.F11 * m + n.F10
  let A0 := (n.F02 * m + n.F01) * m + n.F00 + J - W
  let a := A1.natAbs + m + 1
  let V := A0 - VB
  if 0 ≤ V ∧ (a * a : Nat) ≤ 4 * n.A2 * V then true else
  let A0' := A0 - ((p.C0 + p.C1 + p.C2) * δ : Nat)
  (decide (2 * (n.A2 + 1) * lo + A1 + m + 1 ≤ 0) || (decide (0 ≤ A0') && decide ((a * a : Nat) ≤ 4 * n.A2 * A0'))) &&
    scan p.C0 p.C1 p.C2 VB (2 * n.A2) 0 0 l ((n.A2 * lo + A1) * lo + A0') (n.A2 * (2 * lo + 1) + A1)

/-- `X` with `X² n ≥ Kx`, from the previous one (two Newton steps; not trusted, tested where it is used). -/
def nextX (Kx n X : Nat) : Nat :=
  if n = 0 ∨ X = 0 then X else
  let X := (X + Kx / (n * X)) / 2 + 1
  (X + Kx / (n * X)) / 2 + 1

/-- Upper bound of the interpolation loss from the kernel. -/
def wOf (p : Par) (m X : Nat) (good : Bool) : Nat :=
  let mm := m * (m - 1)
  let w := p.wt * mm
  if good then min w ((((p.w5 * X + p.w4 * 2 ^ 24) * X + p.w3 * 2 ^ 48) * (X * X * X * mm)) >>> 120 + 1) else w

/-- Upper bound of `v |K_τ(m,·)|`. -/
def uOf (p : Par) (X : Nat) (good : Bool) : Nat :=
  if good then min p.ut ((((p.u3 * X + p.u2 * 2 ^ 24) * X + p.u1 * 2 ^ 48) * X) >>> 72 + 1) else p.ut

/-- The loop over `m, m+1, …` (`fuel` of them). -/
def loop (p : Par) : Nat → Nat → Nat → Nat → Nat → Nat → List Nat → Nat → List Nat → Bool
  | 0, _, _, _, _, _, _, _, _ => true
  | fuel + 1, m, X, J, δ, lo1, l1, lo2, l2 =>
    let X := nextX p.Kx (m - 2) X
    let good := decide (p.Kx ≤ X * X * (m - 2))
    let W := wOf p m X good
    let VB := uOf p X good
    if nodeOK p p.n1 m W VB J δ lo1 l1 then
      if nodeOK p p.n2 m W VB J δ lo2 l2 then
        let r1 := trim p.θ lo1 (pasc p.n1.Q (2 ^ 30 - p.n1.Q) p.θ 0 l1)
        let r2 := trim p.θ lo2 (pasc p.n2.Q (2 ^ 30 - p.n2.Q) p.θ 0 l2)
        loop p fuel (m + 1) X ((J * (2 ^ 30 - p.n2.Q)) >>> 30) (δ + 1 + 2 * p.θ) r1.1 r1.2 r2.1 r2.2
      else false
    else false

/-- All `m < M` for one cell. -/
def run (p : Par) (M : Nat) : Bool :=
  decide (0 < p.n1.A2) && decide (0 < p.n2.A2) && decide (p.n1.Q ≤ 2 ^ 30) && decide (p.n2.Q ≤ 2 ^ 30) &&
    loop p M 0 (2 ^ 28) p.J0 0 0 [2 ^ 60] 0 [2 ^ 60]

end FPL.Rows
