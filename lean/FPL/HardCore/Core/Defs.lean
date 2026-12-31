import FPL.Defs

/-!
# 3: the definitions

The hard-core measure, heaviest sets, rootings of a forest with the root recursion (3.1), excesses (3.5), and the
displacement `θ = Var e / V` of a set.  The activity `λ` of the text is written `l`.  Everything is a finite sum.

S is claimed, not established.
-/

open Finset
open scoped Classical

noncomputable section

namespace FPL

/-! ## Finite laws -/

section Law
variable {Ω : Type} [Fintype Ω]

/-- Mean. -/
def ex (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := ∑ ω, P ω * f ω

/-- Covariance. -/
def cov (P : Ω → ℝ) (f g : Ω → ℝ) : ℝ := ex P (fun ω => (f ω - ex P f) * (g ω - ex P g))

/-- Variance. -/
def var (P : Ω → ℝ) (f : Ω → ℝ) : ℝ := cov P f f

/-- Probability of an event. -/
def pr (P : Ω → ℝ) (A : Ω → Prop) : ℝ := ∑ ω, if A ω then P ω else 0

end Law

/-! ## The hard-core measure (D2) and heaviest sets (D5) -/

section Graph
variable {V : Type} [Fintype V]

/-- `q = λ/(1+λ)`. -/
def qq (l : ℝ) : ℝ := l / (1 + l)

/-- The partition function `Z(G)`. -/
def Z (G : SimpleGraph V) (l : ℝ) : ℝ := ∑ T : Finset V, if IsInd G T then l ^ T.card else 0

/-- The hard-core law: `P(S = T) = λ^|T| / Z(G)` for independent `T`. -/
def hc (G : SimpleGraph V) (l : ℝ) (T : Finset V) : ℝ := (if IsInd G T then l ^ T.card else 0) / Z G l

/-- `|S|` as a real random variable. -/
def szS : Finset V → ℝ := fun T => (T.card : ℝ)

/-- `p_v = P(v ∈ S)`. -/
def pv (G : SimpleGraph V) (l : ℝ) (v : V) : ℝ := pr (hc G l) (fun T => v ∈ T)

/-- `W(A) = ∑_{v ∈ A} p_v`. -/
def wt (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ := ∑ v ∈ A, pv G l v

/-- `A` is a heaviest independent set at activity `l`. -/
def Heaviest (G : SimpleGraph V) (l : ℝ) (A : Finset V) : Prop :=
  IsInd G A ∧ ∀ B, IsInd G B → wt G l B ≤ wt G l A

/-! ## Rootings and the root recursion (D7) -/

/-- A choice of roots, as a parent function with a rank that increases away from the roots. -/
structure Rooting (G : SimpleGraph V) where
  par : V → Option V
  rk : V → ℕ
  adj_iff : ∀ u v, G.Adj u v ↔ par u = some v ∨ par v = some u
  rk_lt : ∀ u v, par v = some u → rk u < rk v

namespace Rooting
variable {G : SimpleGraph V} (R : Rooting G)

/-- `Ch(v)`, the children of `v`. -/
def ch (v : V) : Finset V := univ.filter fun c => R.par c = some v

/-- `v` is a root. -/
def isRoot (v : V) : Prop := R.par v = none

lemma sup_sub_lt {v c : V} (h : c ∈ R.ch v) :
    univ.sup R.rk - R.rk c < univ.sup R.rk - R.rk v := by
  have h1 : R.rk v < R.rk c := R.rk_lt v c (by simpa [ch] using h)
  have h2 : R.rk c ≤ univ.sup R.rk := Finset.le_sup (f := R.rk) (mem_univ c)
  omega

/-- `ρ_v = λ ∏_{i child of v} (1 - r_i)` with `r_i = ρ_i/(1+ρ_i)`. -/
def rho (l : ℝ) (v : V) : ℝ :=
  l * ∏ c ∈ (R.ch v).attach, (1 - rho l c.1 / (1 + rho l c.1))
termination_by univ.sup R.rk - R.rk v
decreasing_by exact R.sup_sub_lt c.2

/-- `r_v = ρ_v/(1+ρ_v)`. -/
def r (l : ℝ) (v : V) : ℝ := R.rho l v / (1 + R.rho l v)

/-- `η_v = log(1+ρ_v)`. -/
def eta (l : ℝ) (v : V) : ℝ := Real.log (1 + R.rho l v)

/-- `π_v`: the probability that the parent is in `S`, and `0` at a root. -/
def pi (l : ℝ) (v : V) : ℝ := match R.par v with
  | none => 0
  | some u => pv G l u

/-- `D_v = c_v - ∑_{i child of v} r_i D_i`. -/
def dcoef (l : ℝ) (c : V → ℝ) (v : V) : ℝ :=
  c v - ∑ i ∈ (R.ch v).attach, R.r l i.1 * dcoef l c i.1
termination_by univ.sup R.rk - R.rk v
decreasing_by exact R.sup_sub_lt i.2

/-- `V_v`: the vertex `v` and its descendants. -/
def below (v : V) : Finset V := univ.filter fun u => Relation.ReflTransGen (fun a b => R.par a = some b) u v

/-- The excess `h_v = max(0, p_v - ∑_{i child of v} h_i)`. -/
def excess (p : V → ℝ) (v : V) : ℝ :=
  max 0 (p v - ∑ i ∈ (R.ch v).attach, excess p i.1)
termination_by univ.sup R.rk - R.rk v
decreasing_by exact R.sup_sub_lt i.2

end Rooting

/-! ## The reduction to coins (D3, D6) -/

/-- `N_A = |S ∩ A|`. -/
def nA (A : Finset V) : Finset V → ℝ := fun T => ((T ∩ A).card : ℝ)

/-- `m`: the number of vertices of `A` with no neighbour in `S`. -/
def mA (G : SimpleGraph V) (A : Finset V) : Finset V → ℕ :=
  fun T => (A.filter fun a => ∀ u ∈ T, ¬ G.Adj a u).card

/-- `d = k - |S \ A|`. -/
def dA (A : Finset V) (k : ℤ) : Finset V → ℤ := fun T => k - ((T \ A).card : ℤ)

/-- `e = d - q m`. -/
def eA (G : SimpleGraph V) (l : ℝ) (A : Finset V) (k : ℤ) : Finset V → ℝ :=
  fun T => (dA A k T : ℝ) - qq l * (mA G A T : ℝ)

/-- `X = E m`. -/
def XA (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ := ex (hc G l) (fun T => (mA G A T : ℝ))

/-- `𝖵 = κ X`, `κ = q(1-q)`. -/
def VA (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ := qq l * (1 - qq l) * XA G l A

/-- `θ = Var e / 𝖵` (it does not depend on `k`, taken as `0`). -/
def theta (G : SimpleGraph V) (l : ℝ) (A : Finset V) : ℝ := var (hc G l) (eA G l A 0) / VA G l A

end Graph

/-! ## The functions of the sum `Y` of the children's `η` -/

/-- `ρ = λ e^{-Y}`. -/
def rhoY (l Y : ℝ) : ℝ := l * Real.exp (-Y)
/-- `r = ρ/(1+ρ)`. -/
def rY (l Y : ℝ) : ℝ := rhoY l Y / (1 + rhoY l Y)
/-- `η = log(1+ρ)`. -/
def etaY (l Y : ℝ) : ℝ := Real.log (1 + rhoY l Y)
/-- `λ(1-r)/(1+λ(1-r))`, the upper end of the range of the parent's probability. -/
def xmax (l Y : ℝ) : ℝ := l * (1 - rY l Y) / (1 + l * (1 - rY l Y))
/-- `p = (1-x) r`. -/
def pY (l x Y : ℝ) : ℝ := (1 - x) * rY l Y

end FPL
end
