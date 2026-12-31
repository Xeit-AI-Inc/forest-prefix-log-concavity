import FPL.Size.RayCubic

/-! Integer polynomials in three variables. Lists are in ascending order.
    No truncation or interpolation: we multiply in the coefficient ring. -/
namespace FPL.Size.Ray
open ForestPrefix

variable {α : Type}

def ev (f : α → ℝ) (x : ℝ) : List α → ℝ
  | [] => 0
  | a :: p => f a + x * ev f x p

def plus (A : α → α → α) : List α → List α → List α
  | [], q => q
  | a :: p, [] => a :: p
  | a :: p, b :: q => A a b :: plus A p q

def shift (z : α) : List α → List α
  | [] => []
  | a :: p => z :: a :: p

def times (z : α) (A M : α → α → α) : List α → List α → List α
  | [], _ => []
  | a :: p, q => plus A (q.map (M a)) (shift z (times z A M p q))

theorem evplus {f : α → ℝ} {A : α → α → α}
    (h : ∀ a b, f (A a b) = f a + f b) (x : ℝ) (p q : List α) :
    ev f x (plus A p q) = ev f x p + ev f x q := by
  induction p generalizing q with
  | nil => simp [ev, plus]
  | cons a p ih => cases q <;> simp [ev, plus, h, ih]; ring

theorem evtimes {f : α → ℝ} {z : α} {A M : α → α → α} (hz : f z = 0)
    (ha : ∀ a b, f (A a b) = f a + f b) (hm : ∀ a b, f (M a b) = f a * f b)
    (x : ℝ) (p q : List α) : ev f x (times z A M p q) = ev f x p * ev f x q := by
  have scale (a : α) : ev f x (q.map (M a)) = f a * ev f x q := by
    induction q with
    | nil => simp [ev]
    | cons b q ih => simp only [List.map_cons, ev, hm, ih]; ring
  have step (r : List α) : ev f x (shift z r) = x * ev f x r := by
    cases r <;> simp [ev, shift, hz]
  induction p with
  | nil => simp [ev, times]
  | cons a p ih => rw [times, evplus ha, scale, step, ih, ev]; ring

structure Poly where
  data : List (List (List ℤ))

def lit (n : ℕ) : Poly := ⟨[[[n]]]⟩
def X : Poly := ⟨[[], [[1]]]⟩
def Y : Poly := ⟨[[[], [1]]]⟩
def Z : Poly := ⟨[[[0,1]]]⟩
def add1 := plus Int.add
def add2 := plus add1
def mul1 := times 0 Int.add Int.mul
def mul2 := times [] add1 mul1
instance : Add Poly := ⟨fun p q => ⟨plus add2 p.data q.data⟩⟩
instance : Mul Poly := ⟨fun p q => ⟨times [] add2 mul2 p.data q.data⟩⟩
instance : Sub Poly := ⟨fun p q => p + (⟨[[[-1]]]⟩ : Poly) * q⟩
def E (i l v : ℝ) (p : Poly) : ℝ := ev (ev (ev Int.cast v) l) i p.data

theorem eadd (i l v : ℝ) (p q : Poly) : E i l v (p+q) = E i l v p + E i l v q :=
  evplus (evplus (evplus (fun a b : ℤ => Int.cast_add a b) v) l) i _ _

theorem emul (i l v : ℝ) (p q : Poly) : E i l v (p*q) = E i l v p * E i l v q := by
  have ha : ∀ a b : ℤ, (↑(Int.add a b) : ℝ) = a + (b : ℝ) := fun a b => Int.cast_add a b
  have hm : ∀ a b : ℤ, (↑(Int.mul a b) : ℝ) = a * (b : ℝ) := fun a b => Int.cast_mul a b
  exact evtimes (z := []) rfl (evplus (evplus ha v) l)
    (evtimes (z := []) rfl (evplus ha v) (evtimes (Int.cast_zero (R := ℝ)) ha hm v) l) i p.data q.data

theorem esub (i l v : ℝ) (p q : Poly) : E i l v (p-q) = E i l v p - E i l v q := by
  change E i l v (p + (⟨[[[-1]]]⟩ : Poly) * q) = _
  rw [eadd, emul]; simp [E, ev, sub_eq_add_neg]

theorem elit (i l v : ℝ) (n : ℕ) : E i l v (lit n) = n := by simp [E, lit, ev]
theorem ex (i l v : ℝ) : E i l v X = i := by simp [E, X, ev]
theorem ey (i l v : ℝ) : E i l v Y = l := by simp [E, Y, ev]
theorem ez (i l v : ℝ) : E i l v Z = v := by simp [E, Z, ev]

def ok4 (a b c d : ℤ) : Bool :=
  decide (0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) ||
  decide (0 < a ∧ 0 < d ∧ 4*(c^2 - 3*b*d)^3 < (2*c^3 - 9*b*c*d + 27*a*d^2)^2)

def test : List ℤ → Bool
  | [a,b,c,d] => ok4 a b c d
  | _ => false

def check (p : Poly) : Bool := p.data.all (fun q => q.all test)

theorem term_ok {v : ℝ} (hv : 0 ≤ v) (p : List ℤ) (hp : test p = true) :
    0 ≤ ev Int.cast v p := by
  unfold test at hp
  split at hp
  next a b c d =>
    rw [show ev Int.cast v [a,b,c,d] = rayCubic a b c d v by simp [ev, rayCubic]; ring]
    simp only [ok4, Bool.or_eq_true, decide_eq_true_eq] at hp
    rcases hp with h|h
    · apply rayPlain_nonneg _ _ _ _ _ hv
      unfold rayPlain; exact_mod_cast h
    · apply le_of_lt
      apply cubicRayAndWeightedSum.{0}.1 _ _ _ _ _ hv
      unfold rayStrong; exact_mod_cast h
  next => contradiction

theorem extend {x : ℝ} (hx : 0 ≤ x) {f : α → ℝ} {g : α → Bool}
    (h : ∀ a, g a = true → 0 ≤ f a) (p : List α) (hp : p.all g = true) : 0 ≤ ev f x p := by
  induction p with
  | nil => exact le_rfl
  | cons a p ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hp
    exact add_nonneg (h a hp.1) (mul_nonneg hx (ih hp.2))

theorem checked {i l v : ℝ} (hi : 0 ≤ i) (hl : 0 ≤ l) (hv : 0 ≤ v)
    {p : Poly} (hp : check p = true) : 0 ≤ E i l v p :=
  extend hi (extend hl (term_ok hv)) p.data hp

end FPL.Size.Ray
