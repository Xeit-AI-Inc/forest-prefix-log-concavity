import FPL.HardCore.Core.Defs

/-!
# 0. The definitions of the proof

The activity, the quantities of a hard-core measure and of a rooted forest that the proof uses beside those of
`FPL/HardCore/Core/Defs.lean`, the three ratios of a heaviest set, and the numbers `n₀(k)`, `𝓡_k` of 4.2.
The activity `λ` of the text is written `l`.  Everything is a finite sum; no measure theory is used.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL

/-! ## Finite laws (used for the forest and for sections 10 and 11) -/

/-- `P` is a probability vector on the finite type `Ω`. -/
structure IsLaw {Ω : Type} [Fintype Ω] (P : Ω → ℝ) : Prop where
  nonneg : ∀ ω, 0 ≤ P ω
  sum_one : ∑ ω, P ω = 1

/-! ## Section 1: forests and independent sets -/

section Graph
variable {V : Type} [Fintype V]

/-! ## Section 2: the hard-core measure -/

/-- `E|S|`. -/
def meanS (G : SimpleGraph V) (l : ℝ) : ℝ := ex (hc G l) szS

namespace Rooting
variable {G : SimpleGraph V} (R : Rooting G)

/-- The number `k_v` of children. -/
def kk (v : V) : ℕ := (R.ch v).card

/-- `w_v = ρ_v/λ`. -/
def w (l : ℝ) (v : V) : ℝ := R.rho l v / l

end Rooting

/-! ## Section 3: two more ratios (`θ` and what it is made of are in `FPL/HardCore/Core/Defs.lean`) -/

/-- `ω = Var m / X`. -/
def omega (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ :=
  var (hc G l) (fun T => (mA G A T : ℝ)) / XA G l A

/-- `R = Cov(m,e) / X`. -/
def RR (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ :=
  cov (hc G l) (fun T => (mA G A T : ℝ)) (eA G l A 0) / XA G l A

/-! ## Section 5: class L -/

/-- Degree. -/
def deg (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun u => G.Adj v u).card

/-- Number of vertices of the component of `v`. -/
def compSize (G : SimpleGraph V) (v : V) : ℕ := (univ.filter fun u => G.Reachable v u).card

/-- `N₃`: the number of components with at least three vertices. -/
def N3 (G : SimpleGraph V) : ℕ := Nat.card {c : G.ConnectedComponent // 3 ≤ Nat.card c.supp}

/-- Class L (Definition 5.1): `A` is independent, contains every isolated vertex, exactly one end of
every component with two vertices, and every leaf of every component with at least three vertices. -/
structure ClassL (G : SimpleGraph V) (A : Finset V) : Prop where
  ind : IsInd G A
  isolated : ∀ v, compSize G v = 1 → v ∈ A
  pair : ∀ u v, G.Adj u v → compSize G u = 2 → (u ∈ A ↔ v ∉ A)
  leaf : ∀ v, 3 ≤ compSize G v → deg G v = 1 → v ∈ A

end Graph

/-! ## The binomial weights and the kernel (section 3) -/

/-- `b_m(j)`, the binomial weight, `0` outside `0 ≤ j ≤ m`. -/
def bin (q : ℝ) (m : ℕ) (j : ℤ) : ℝ :=
  if 0 ≤ j ∧ j ≤ m then (m.choose j.toNat : ℝ) * q ^ j.toNat * (1 - q) ^ (m - j.toNat) else 0

/-- `K_τ(m,d) = 2 b_m(d) - τ b_m(d-1) - τ⁻¹ b_m(d+1)`. -/
def Kt (τ q : ℝ) (m : ℕ) (d : ℤ) : ℝ := 2 * bin q m d - τ * bin q m (d - 1) - τ⁻¹ * bin q m (d + 1)

/-! ## Section 4: `n₀(k)` -/

/-- The left side of (E4.1), `𝓡_k(n,s)`. -/
def Rk (k : ℕ) (n s : ℝ) : ℝ :=
  (n - 3 * k + 3 + s) * ((k - 2) * (n + 3) - (k + 2) * s + 2 * k ^ 2 / n) - k ^ 2 * s * (2 * k - 2 - s)

/-- `n₀(k)`: the least integer `n ≥ 3k` with `𝓡_k(n,s) > 0` for all `s ∈ [0, 2k-2]`. -/
def n0 (k : ℕ) : ℕ := sInf {n : ℕ | 3 * k ≤ n ∧ ∀ s : ℝ, 0 ≤ s → s ≤ 2 * k - 2 → 0 < Rk k n s}

/-! ## Section 5: constants, as functions of `q` -/

/-- `𝒦(x) = (1+x) log(1+x) / x`. -/
def KK (x : ℝ) : ℝ := (1 + x) * Real.log (1 + x) / x

/-- `g₀ = ℓ/q` with `ℓ = -log(1-q)`. -/
def g0 (q : ℝ) : ℝ := -Real.log (1 - q) / q

/-- `g₁ = 𝒦(q)`. -/
def g1 (q : ℝ) : ℝ := KK q

end FPL
end
