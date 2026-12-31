import Mathlib

/-!
# 5.L: kinds of edges, the two forms, and the price

* `Kind`: the label of the parent and of the child of an edge (`A`: in the set, `N`: not);
* `qf`, `ip`, `eL`: `ζᵀMζ`, `g·ζ`, and the vectors `e_A = (1,1)`, `e_N = (1,0)`;
* `quadPrice`: the price `g⁰Y + g·w + wᵀHw/Y + c` of a group of children (nothing for an empty group);
  `quadPrice_add_le`: it is subadditive in `(Y, w)` if `H` is positive semidefinite and `c ≥ 0`;
* `Disp.msg`, `Disp.price`: the same for one number in place of the vector (5.1, and 5.M in rank one).

S is claimed, not established.
-/

namespace FPL

/-- The kind of an edge from a parent to a child; the label of the parent comes first. -/
inductive Kind
  | AN
  | NA
  | NN
  deriving DecidableEq

/-- `ζᵀ M ζ`. -/
def qf {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) : ℝ := ∑ i, ∑ j, z i * M i j * z j

/-- `g · ζ`. -/
def ip {d : ℕ} (g z : Fin d → ℝ) : ℝ := ∑ i, g i * z i

/-- `𝖾_𝖠` (`L = true`) and `𝖾_𝖭` (`L = false`). For `d = 2` these are `(1,1)` and `(1,0)`. -/
def eL (d : ℕ) (L : Bool) : Fin d → ℝ := fun i => if i.val = 0 then 1 else if L then 1 else 0

/-- The price of a group of children with `∑ η = Y`, `∑ r ζ = w`, at one kind of edge: nothing for an empty group,
else `g⁰Y + g·w + wᵀHw/Y + c`, with `c` once. -/
noncomputable def quadPrice (g0 : ℝ) (g : Fin 2 → ℝ) (H : Matrix (Fin 2) (Fin 2) ℝ) (c Y : ℝ) (w : Fin 2 → ℝ) : ℝ :=
  if Y = 0 then 0 else g0 * Y + ip g w + qf H w / Y + c

variable {g0 c Y Y' : ℝ} {g : Fin 2 → ℝ} {H : Matrix (Fin 2) (Fin 2) ℝ} (w w' : Fin 2 → ℝ)

@[simp] lemma quadPrice_zero : quadPrice g0 g H c 0 w = 0 := ite_eq_left rfl

lemma quadPrice_of_ne (h : Y ≠ 0) : quadPrice g0 g H c Y w = g0 * Y + ip g w + qf H w / Y + c := ite_eq_right h

/-- Cauchy-Schwarz for a positive semidefinite form, two terms. -/
lemma qf_div_add_le (hH : ∀ z, 0 ≤ qf H z) (hY : 0 < Y) (hY' : 0 < Y') :
    qf H (w + w') / (Y + Y') ≤ qf H w / Y + qf H w' / Y' := by
  have e : qf H w / Y + qf H w' / Y' - qf H (w + w') / (Y + Y') = qf H (Y' • w - Y • w') / (Y * Y' * (Y + Y')) := by
    have := hY.ne'; have := hY'.ne'; have := (add_pos hY hY').ne'
    simp only [qf, Fin.sum_univ_two, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp
    ring
  have : 0 ≤ qf H (Y' • w - Y • w') / (Y * Y' * (Y + Y')) :=
    div_nonneg (hH _) (mul_pos (mul_pos hY hY') (add_pos hY hY')).le
  linarith

/-- The price is subadditive: the linear terms add, the squares by Cauchy-Schwarz, and `c ≥ 0` is counted once
on the left and twice on the right. -/
lemma quadPrice_add_le (hH : ∀ z, 0 ≤ qf H z) (hc : 0 ≤ c) (hY : 0 < Y) (hY' : 0 < Y') :
    quadPrice g0 g H c (Y + Y') (w + w') ≤ quadPrice g0 g H c Y w + quadPrice g0 g H c Y' w' := by
  rw [quadPrice_of_ne _ (add_pos hY hY').ne', quadPrice_of_ne _ hY.ne', quadPrice_of_ne _ hY'.ne']
  have i : ip g (w + w') = ip g w + ip g w' := by
    simp only [ip, Pi.add_apply, Fin.sum_univ_two]; ring
  have := qf_div_add_le w w' hH hY hY'
  rw [i]; linarith

end FPL

/-! ## One number in place of the vector -/

namespace FPL.Disp

/-- What a child with `η = s`, `r` and coefficient `z` costs at a parent with `p = x`. -/
noncomputable def msg (g0 g H : ℝ → ℝ) (x s r z : ℝ) : ℝ := g0 x * s + g x * (r * z) + H x * ((r * z) ^ 2 / s)

/-- What a group of children with `∑ η = Y`, `∑ r z = w` costs at least.  A single child is a group of one:
`price x s (r * z) = msg x s r z`. -/
noncomputable def price (g0 g H : ℝ → ℝ) (x Y w : ℝ) : ℝ := g0 x * Y + g x * w + H x * (w ^ 2 / Y)

/-- The price is subadditive (Cauchy-Schwarz); an empty group has `Y = 0` and `w = 0`. -/
lemma price_add (g0 g H : ℝ → ℝ) {x : ℝ} (hH : 0 ≤ H x) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u v : ℝ)
    (hu : s = 0 → u = 0) (hv : t = 0 → v = 0) :
    price g0 g H x (s + t) (u + v) ≤ price g0 g H x s u + price g0 g H x t v := by
  have key : (u + v) ^ 2 / (s + t) ≤ u ^ 2 / s + v ^ 2 / t := by
    rcases hs.eq_or_lt with h | h
    · rw [hu h.symm, ← h]; simp
    rcases ht.eq_or_lt with h' | h'
    · rw [hv h'.symm, ← h']; simp
    have e : u ^ 2 / s + v ^ 2 / t - (u + v) ^ 2 / (s + t) = (t * u - s * v) ^ 2 / (s * t * (s + t)) := by
      field_simp; ring
    have : 0 ≤ (t * u - s * v) ^ 2 / (s * t * (s + t)) := by positivity
    linarith
  have := mul_le_mul_of_nonneg_left key hH
  unfold price
  linarith

end FPL.Disp
