import FPL.Rows.Defs
import FPL.Rows.Core

/-!
# 7.2 (checker): from a row to integers

Exact arithmetic in `ℚ` followed by rounding in the safe direction.

S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-- The function of a row (section 7) with rational entries. -/
structure FQ where
  a : ℚ
  χ : ℚ
  g2 : ℚ
  b : ℚ
  τ : ℚ
  v : ℚ
  J : ℚ
  A : ℚ
  Λ : ℚ
  X0 : ℚ

def fl (x : ℚ) : ℤ := ⌊x * 2 ^ 80⌋
def cl (x : ℚ) : ℕ := ⌈x * 2 ^ 80⌉.toNat
def cl20 (x : ℚ) : ℕ := ⌈x * 2 ^ 20⌉.toNat

/-- The polynomial part at the end `q` of a cell: `a'` is `a - η`; `e2, e1, e0` is the loss, `T` the target. -/
def mkNode (f : FQ) (Q : ℕ) (a' e2 e1 e0 : ℚ) : Node :=
  let q : ℚ := Q / 2 ^ 30
  let κ := q * (1 - q)
  let g := f.g2 * κ + f.b
  let p20 := a'
  let p11 := -2 * a' * q - f.χ * κ
  let p02 := a' * q ^ 2 + f.χ * κ * q + g
  let p10 := f.Λ + f.χ * κ * f.X0
  let p01 := -f.Λ * q - f.χ * κ * q * f.X0 - 2 * g * f.X0 + f.A
  let p00 := g * f.X0 ^ 2 - f.A * f.X0
  { Q := Q
    A2 := fl p20
    F11 := fl p11
    F10 := fl (p10 - 2 * p20)
    F02 := fl (p02 - e2)
    F01 := fl (p01 - p11 - e1)
    F00 := fl (p00 + p20 - p10 - e0) }

def kap (Q : ℕ) : ℚ := (Q / 2 ^ 30 : ℚ) * (1 - Q / 2 ^ 30)
def hh (Q1 Q2 : ℕ) : ℚ := (Q2 - Q1 : ℚ) / 2 ^ 30
def klo (Q1 Q2 : ℕ) : ℚ := min (kap Q1) (kap Q2)
def khi (Q1 Q2 : ℕ) : ℚ := max (kap Q1) (kap Q2) + hh Q1 Q2 ^ 2 / 4
def KX (Q1 Q2 : ℕ) : ℕ := ⌈(2 ^ 48 / (20264 / 100000 * klo Q1 Q2) : ℚ)⌉.toNat

/-- The coefficients of the bound of `|K_τ|` in `x³, x², x`. -/
def u3 : ℚ := 1411 / 10000
def u2 (τ : ℚ) : ℚ := (τ - 1) * (31832 / 100000)
def u1 (τ : ℚ) : ℚ := (τ - 1) ^ 2 / τ * (2821 / 10000)
/-- The coefficients of the bound of the second difference of `K_τ` in `x⁵, x⁴, x³`. -/
def w5 : ℚ := 2116 / 10000
def w4 (τ : ℚ) : ℚ := (τ - 1) * (31832 / 100000)
def w3 (τ : ℚ) : ℚ := (τ - 1) ^ 2 / τ * (1411 / 10000)

/-- Bound of `|m - X₀|` for `0 ≤ m ≤ M`. -/
def nuMax (f : FQ) (M : ℕ) : ℚ := max |f.X0| |M - f.X0|

def mkPar (f : FQ) (T tol : ℚ) (Q1 Q2 M : ℕ) : Par :=
  let h := hh Q1 Q2
  let h8 := h ^ 2 / 8
  let N := nuMax f M
  let D1 := max |1 - 2 * (Q1 / 2 ^ 30 : ℚ)| |1 - 2 * (Q2 / 2 ^ 30 : ℚ)|
  let a' := f.a - h8 * f.χ * N
  let e2 := h8 * (2 * f.a)
  let e1 := h8 * (2 * f.χ * N * (D1 + h))
  let e0 := h8 * (f.χ * N) + T
  let tr := 2 + f.τ + f.τ⁻¹
  { θ := ⌊tol * 2 ^ 60 / ((4 * f.v + 1) * (M + 1))⌋.toNat
    C0 := ⌊2 * f.v * 2 ^ 20⌋.toNat
    C1 := cl20 (f.v * f.τ)
    C2 := cl20 (f.v * f.τ⁻¹)
    Kx := KX Q1 Q2
    J0 := ⌊f.J * 2 ^ 80⌋.toNat
    w5 := cl (h8 * f.v * w5)
    w4 := cl (h8 * f.v * w4 f.τ)
    w3 := cl (h8 * f.v * w3 f.τ)
    wt := cl (h8 * f.v * (4 * tr))
    u3 := cl (f.v * u3)
    u2 := cl (f.v * u2 f.τ)
    u1 := cl (f.v * u1 f.τ)
    ut := cl (f.v * tr)
    n1 := mkNode f Q1 a' e2 e1 e0
    n2 := mkNode f Q2 a' e2 e1 e0 }

/-- The test for all `m ≥ M` (condition (S1) of the criterion for one cell, with an own bound of the kernel). -/
def tailOK (f : FQ) (T : ℚ) (Q1 Q2 M : ℕ) : Bool :=
  let kl := klo Q1 Q2
  let kh := khi Q1 Q2
  let X := nextX (KX Q1 Q2) M (nextX (KX Q1 Q2) M (nextX (KX Q1 Q2) M (2 ^ 28 / (Nat.log2 M + 1))))
  let x : ℚ := X / 2 ^ 24
  let α2 := f.g2 * kl + f.b - f.χ ^ 2 * kh ^ 2 / (4 * f.a)
  let α1 := f.A + min (f.χ * kl * f.Λ) (f.χ * kh * f.Λ) / (2 * f.a)
  let n := (M : ℚ) - f.X0
  decide (KX Q1 Q2 ≤ X * X * M) && decide (0 < n) && decide (0 ≤ α2) && decide (0 ≤ 2 * α2 * n + α1) &&
    decide (T ≤ α2 * n ^ 2 + α1 * n - f.Λ ^ 2 / (4 * f.a) - f.v * (u3 * x ^ 3 + u2 f.τ * x ^ 2 + u1 f.τ * x))

/-- Bisection for a small `M` that passes `tailOK` (not trusted). -/
def findM (f : FQ) (T : ℚ) (Q1 Q2 : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, hi => hi
  | n + 1, lo, hi => let c := (lo + hi) / 2
    if tailOK f T Q1 Q2 c then findM f T Q1 Q2 n lo c else findM f T Q1 Q2 n c hi

/-- The conditions on the numbers of a form. -/
def signOK (f : FQ) : Bool :=
  decide (0 < f.a) && decide (0 ≤ f.χ) && decide (0 ≤ f.g2) && decide (1 ≤ f.τ) && decide (0 ≤ f.v) && decide (0 ≤ f.J)

/-- Upper bound of `exp(-z)` for `z ≥ 0`. -/
def expUp (z : ℚ) : ℚ :=
  let n := ⌊z⌋.toNat
  let y := z - n
  (3678794412 / 10000000000) ^ n / (∑ k ∈ Finset.range 14, y ^ k / k.factorial)

/-- Rounding down to a multiple of `2^-60`. -/
def dn60 (x : ℚ) : ℚ := ⌊x * 2 ^ 60⌋ / 2 ^ 60

def Q1of (i : ℕ) : ℕ := ⌊(i / (100 + i) : ℚ) * 2 ^ 30⌋.toNat
def Q2of (i : ℕ) : ℕ := ⌈((i + 1) / (101 + i) : ℚ) * 2 ^ 30⌉.toNat

end FPL.Rows
