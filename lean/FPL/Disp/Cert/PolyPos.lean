import Mathlib

/-!
# 5 (certificates): positivity of a polynomial on a cube, decided in the kernel

Put `s = y/(1+y)` in each variable and clear denominators.  If all coefficients of the resulting polynomial in `y` are
nonnegative, the polynomial is nonnegative on the cube `[0,1]³`.

To get the coefficients the kernel does not build lists.  It evaluates the expression at one point of huge integers
(Kronecker substitution) and reads the coefficients off as digits; a second evaluation with all signs made positive
bounds the coefficients, which makes the digits unique.

`check_sound` is the only statement a user needs: from `check T e = true`, decided by `decide +kernel`, it gives
`0 ≤ eval v e` for all `v` in the cube.  No floating point and no compiled evaluation.  The certificates of 5.2, 5.6
and 5.8 use it.

S is claimed, not established.
-/

namespace FPL.Disp.Poly

open Polynomial

/-! ## Expressions -/

/-- Polynomial expressions in three variables with rational constants. `q n d` is `n / d`. -/
inductive Ex where
  | v0
  | v1
  | v2
  | q (n : ℤ) (d : ℕ)
  | add (a b : Ex)
  | sub (a b : Ex)
  | mul (a b : Ex)

namespace Ex

instance : Add Ex := ⟨Ex.add⟩
instance : Sub Ex := ⟨Ex.sub⟩
instance : Mul Ex := ⟨Ex.mul⟩

noncomputable def eval (v : ℕ → ℝ) : Ex → ℝ
  | v0 => v 0
  | v1 => v 1
  | v2 => v 2
  | q n d => (n : ℝ) / d
  | add a b => eval v a + eval v b
  | sub a b => eval v a - eval v b
  | mul a b => eval v a * eval v b

@[simp] lemma eval_add (v) (a b : Ex) : eval v (a + b) = eval v a + eval v b := rfl
@[simp] lemma eval_sub (v) (a b : Ex) : eval v (a - b) = eval v a - eval v b := rfl
@[simp] lemma eval_mul (v) (a b : Ex) : eval v (a * b) = eval v a * eval v b := rfl
@[simp] lemma eval_q (v) (n : ℤ) (d : ℕ) : eval v (q n d) = (n : ℝ) / d := rfl
@[simp] lemma eval_v0 (v) : eval v v0 = v 0 := rfl
@[simp] lemma eval_v1 (v) : eval v v1 = v 1 := rfl
@[simp] lemma eval_v2 (v) : eval v v2 = v 2 := rfl

/-- All denominators are positive. -/
def wf : Ex → Bool
  | q _ d => decide (0 < d)
  | add a b => wf a && wf b
  | sub a b => wf a && wf b
  | mul a b => wf a && wf b
  | _ => true

@[simp] lemma wf_add (a b : Ex) : wf (a + b) = (wf a && wf b) := rfl
@[simp] lemma wf_sub (a b : Ex) : wf (a - b) = (wf a && wf b) := rfl
@[simp] lemma wf_mul (a b : Ex) : wf (a * b) = (wf a && wf b) := rfl
@[simp] lemma wf_q (n : ℤ) (d : ℕ) : wf (q n d) = decide (0 < d) := rfl
@[simp] lemma wf_v0 : wf v0 = true := rfl
@[simp] lemma wf_v1 : wf v1 = true := rfl
@[simp] lemma wf_v2 : wf v2 = true := rfl

/-- A common denominator. -/
def den : Ex → ℕ
  | q _ d => d
  | add a b => Nat.lcm (den a) (den b)
  | sub a b => Nat.lcm (den a) (den b)
  | mul a b => den a * den b
  | _ => 1

/-- Degree bounds. -/
def d0 : Ex → ℕ
  | v0 => 1
  | add a b => max (d0 a) (d0 b)
  | sub a b => max (d0 a) (d0 b)
  | mul a b => d0 a + d0 b
  | _ => 0
def d1 : Ex → ℕ
  | v1 => 1
  | add a b => max (d1 a) (d1 b)
  | sub a b => max (d1 a) (d1 b)
  | mul a b => d1 a + d1 b
  | _ => 0
def d2 : Ex → ℕ
  | v2 => 1
  | add a b => max (d2 a) (d2 b)
  | sub a b => max (d2 a) (d2 b)
  | mul a b => d2 a + d2 b
  | _ => 0

/-- The factor that brings a summand `a` to the denominator and degrees of the sum. -/
def lift {R : Type*} [CommSemiring R] (y0 y1 y2 : R) (D e0 e1 e2 : ℕ) (a : Ex) : R :=
  ((D / den a : ℕ) : R) * (1 + y0) ^ (e0 - d0 a) * (1 + y1) ^ (e1 - d1 a) * (1 + y2) ^ (e2 - d2 a)

/-- The numerator after `s = y/(1+y)`. -/
def H {R : Type*} [CommRing R] (y0 y1 y2 : R) : Ex → R
  | v0 => y0
  | v1 => y1
  | v2 => y2
  | q n _ => (n : R)
  | add a b =>
    lift y0 y1 y2 (den (add a b)) (d0 (add a b)) (d1 (add a b)) (d2 (add a b)) a * H y0 y1 y2 a
      + lift y0 y1 y2 (den (add a b)) (d0 (add a b)) (d1 (add a b)) (d2 (add a b)) b * H y0 y1 y2 b
  | sub a b =>
    lift y0 y1 y2 (den (sub a b)) (d0 (sub a b)) (d1 (sub a b)) (d2 (sub a b)) a * H y0 y1 y2 a
      - lift y0 y1 y2 (den (sub a b)) (d0 (sub a b)) (d1 (sub a b)) (d2 (sub a b)) b * H y0 y1 y2 b
  | mul a b => H y0 y1 y2 a * H y0 y1 y2 b

/-- The same with all signs positive: a bound for the coefficients. -/
def M (y0 y1 y2 : ℕ) : Ex → ℕ
  | v0 => y0
  | v1 => y1
  | v2 => y2
  | q n _ => n.natAbs
  | add a b =>
    lift y0 y1 y2 (den (add a b)) (d0 (add a b)) (d1 (add a b)) (d2 (add a b)) a * M y0 y1 y2 a
      + lift y0 y1 y2 (den (add a b)) (d0 (add a b)) (d1 (add a b)) (d2 (add a b)) b * M y0 y1 y2 b
  | sub a b =>
    lift y0 y1 y2 (den (sub a b)) (d0 (sub a b)) (d1 (sub a b)) (d2 (sub a b)) a * M y0 y1 y2 a
      + lift y0 y1 y2 (den (sub a b)) (d0 (sub a b)) (d1 (sub a b)) (d2 (sub a b)) b * M y0 y1 y2 b
  | mul a b => M y0 y1 y2 a * M y0 y1 y2 b

lemma map_lift {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S) (y0 y1 y2 : R)
    (D e0 e1 e2 : ℕ) (a : Ex) :
    φ (lift y0 y1 y2 D e0 e1 e2 a) = lift (φ y0) (φ y1) (φ y2) D e0 e1 e2 a := by
  simp [lift]

lemma map_H {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (y0 y1 y2 : R) (e : Ex) :
    φ (H y0 y1 y2 e) = H (φ y0) (φ y1) (φ y2) e := by
  induction e with
  | v0 => rfl
  | v1 => rfl
  | v2 => rfl
  | q n d => simp [H]
  | add a b iha ihb => simp only [H, map_add, map_mul, map_lift, iha, ihb]
  | sub a b iha ihb => simp only [H, map_sub, map_mul, map_lift, iha, ihb]
  | mul a b iha ihb => simp only [H, map_mul, iha, ihb]

lemma den_pos (e : Ex) (h : e.wf = true) : 0 < den e := by
  induction e with
  | v0 => simp [den]
  | v1 => simp [den]
  | v2 => simp [den]
  | q n d => simpa [wf, den] using h
  | add a b iha ihb =>
    rw [wf, Bool.and_eq_true] at h; exact Nat.lcm_pos (iha h.1) (ihb h.2)
  | sub a b iha ihb =>
    rw [wf, Bool.and_eq_true] at h; exact Nat.lcm_pos (iha h.1) (ihb h.2)
  | mul a b iha ihb =>
    rw [wf, Bool.and_eq_true] at h; exact Nat.mul_pos (iha h.1) (ihb h.2)

/-- What `H` means. -/
lemma H_spec (e : Ex) (hw : e.wf = true) (y0 y1 y2 : ℝ) (h0 : 1 + y0 ≠ 0) (h1 : 1 + y1 ≠ 0)
    (h2 : 1 + y2 ≠ 0) (v : ℕ → ℝ) (v0e : v 0 = y0 / (1 + y0)) (v1e : v 1 = y1 / (1 + y1))
    (v2e : v 2 = y2 / (1 + y2)) :
    H y0 y1 y2 e = (den e : ℝ) * (1 + y0) ^ d0 e * (1 + y1) ^ d1 e * (1 + y2) ^ d2 e * eval v e := by
  induction e with
  | v0 => simp only [H, den, d0, d1, d2, eval, v0e, Nat.cast_one, pow_zero, pow_one]; field_simp
  | v1 => simp only [H, den, d0, d1, d2, eval, v1e, Nat.cast_one, pow_zero, pow_one]; field_simp
  | v2 => simp only [H, den, d0, d1, d2, eval, v2e, Nat.cast_one, pow_zero, pow_one]; field_simp
  | q n d =>
    have hd : 0 < d := by simpa [wf] using hw
    have hd' : (d : ℝ) ≠ 0 := by positivity
    simp only [H, den, d0, d1, d2, eval, pow_zero]
    field_simp
  | add a b iha ihb =>
    rw [wf, Bool.and_eq_true] at hw
    have key : ∀ c : Ex, c.wf = true → den c ∣ den (add a b) → d0 c ≤ d0 (add a b) →
        d1 c ≤ d1 (add a b) → d2 c ≤ d2 (add a b) →
        H y0 y1 y2 c = (den c : ℝ) * (1 + y0) ^ d0 c * (1 + y1) ^ d1 c * (1 + y2) ^ d2 c * eval v c →
        lift y0 y1 y2 (den (add a b)) (d0 (add a b)) (d1 (add a b)) (d2 (add a b)) c * H y0 y1 y2 c
          = (den (add a b) : ℝ) * (1 + y0) ^ d0 (add a b) * (1 + y1) ^ d1 (add a b)
            * (1 + y2) ^ d2 (add a b) * eval v c := by
      intro c _ hdv k0 k1 k2 ih
      have e1 : ((den (add a b) / den c : ℕ) : ℝ) * (den c : ℝ) = (den (add a b) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdv
      rw [ih, lift, ← e1, ← pow_sub_mul_pow (1 + y0) k0, ← pow_sub_mul_pow (1 + y1) k1,
        ← pow_sub_mul_pow (1 + y2) k2]
      ring
    have A := key a hw.1 (Nat.dvd_lcm_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (iha hw.1)
    have B := key b hw.2 (Nat.dvd_lcm_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (ihb hw.2)
    rw [H, A, B]
    simp only [eval]
    ring
  | sub a b iha ihb =>
    rw [wf, Bool.and_eq_true] at hw
    have key : ∀ c : Ex, den c ∣ den (sub a b) → d0 c ≤ d0 (sub a b) →
        d1 c ≤ d1 (sub a b) → d2 c ≤ d2 (sub a b) →
        H y0 y1 y2 c = (den c : ℝ) * (1 + y0) ^ d0 c * (1 + y1) ^ d1 c * (1 + y2) ^ d2 c * eval v c →
        lift y0 y1 y2 (den (sub a b)) (d0 (sub a b)) (d1 (sub a b)) (d2 (sub a b)) c * H y0 y1 y2 c
          = (den (sub a b) : ℝ) * (1 + y0) ^ d0 (sub a b) * (1 + y1) ^ d1 (sub a b)
            * (1 + y2) ^ d2 (sub a b) * eval v c := by
      intro c hdv k0 k1 k2 ih
      have e1 : ((den (sub a b) / den c : ℕ) : ℝ) * (den c : ℝ) = (den (sub a b) : ℝ) := by
        exact_mod_cast Nat.div_mul_cancel hdv
      rw [ih, lift, ← e1, ← pow_sub_mul_pow (1 + y0) k0, ← pow_sub_mul_pow (1 + y1) k1,
        ← pow_sub_mul_pow (1 + y2) k2]
      ring
    have A := key a (Nat.dvd_lcm_left _ _) (le_max_left _ _) (le_max_left _ _)
      (le_max_left _ _) (iha hw.1)
    have B := key b (Nat.dvd_lcm_right _ _) (le_max_right _ _) (le_max_right _ _)
      (le_max_right _ _) (ihb hw.2)
    rw [H, A, B]
    simp only [eval]
    ring
  | mul a b iha ihb =>
    rw [wf, Bool.and_eq_true] at hw
    rw [H, iha hw.1, ihb hw.2]
    simp only [den, d0, d1, d2, eval, Nat.cast_mul, pow_add]
    ring

/-- Replace variable `i` by `u/2` (`h = false`) or `(1+u)/2` (`h = true`). -/
def half (i : Fin 3) (h : Bool) : Ex → Ex
  | v0 => if i = 0 then q 1 2 * (q (cond h 1 0) 1 + v0) else v0
  | v1 => if i = 1 then q 1 2 * (q (cond h 1 0) 1 + v1) else v1
  | v2 => if i = 2 then q 1 2 * (q (cond h 1 0) 1 + v2) else v2
  | q n d => q n d
  | add a b => half i h a + half i h b
  | sub a b => half i h a - half i h b
  | mul a b => half i h a * half i h b

lemma half_wf (i h) (e : Ex) (he : e.wf = true) : (half i h e).wf = true := by
  induction e with
  | v0 => unfold half; split <;> rfl
  | v1 => unfold half; split <;> rfl
  | v2 => unfold half; split <;> rfl
  | q n d => exact he
  | add a b iha ihb =>
    rw [wf, Bool.and_eq_true] at he
    change ((half i h a).wf && (half i h b).wf) = true
    rw [iha he.1, ihb he.2]; rfl
  | sub a b iha ihb =>
    rw [wf, Bool.and_eq_true] at he
    change ((half i h a).wf && (half i h b).wf) = true
    rw [iha he.1, ihb he.2]; rfl
  | mul a b iha ihb =>
    rw [wf, Bool.and_eq_true] at he
    change ((half i h a).wf && (half i h b).wf) = true
    rw [iha he.1, ihb he.2]; rfl

lemma eval_half (i : Fin 3) (h : Bool) (e : Ex) (v w : ℕ → ℝ)
    (hw : ∀ j, j ≠ i.val → w j = v j) (hi : v i.val = (1 / 2) * ((cond h 1 0 : ℤ) + w i.val)) :
    eval w (half i h e) = eval v e := by
  induction e with
  | v0 =>
    unfold half; split
    next c => subst c; simpa [eval] using hi.symm
    next c => exact hw 0 (fun hh => c (Fin.ext hh.symm))
  | v1 =>
    unfold half; split
    next c => subst c; simpa [eval] using hi.symm
    next c => exact hw 1 (fun hh => c (Fin.ext hh.symm))
  | v2 =>
    unfold half; split
    next c => subst c; simpa [eval] using hi.symm
    next c => exact hw 2 (fun hh => c (Fin.ext hh.symm))
  | q n d => rfl
  | add a b iha ihb => change eval w (half i h a) + eval w (half i h b) = _; rw [iha, ihb]; rfl
  | sub a b iha ihb => change eval w (half i h a) - eval w (half i h b) = _; rw [iha, ihb]; rfl
  | mul a b iha ihb => change eval w (half i h a) * eval w (half i h b) = _; rw [iha, ihb]; rfl

end Ex

/-! ## Dominance of coefficients -/

/-- `D p m`: `m` bounds `p`, coefficient by coefficient. -/
structure Dom {R : Type*} [CommRing R] (D : R → R → Prop) : Prop where
  zero : D 0 0
  one : D 1 1
  add : ∀ {a b c d}, D a b → D c d → D (a + c) (b + d)
  neg : ∀ {a b}, D a b → D (-a) b
  mul : ∀ {a b c d}, D a b → D c d → D (a * c) (b * d)

namespace Dom
variable {R : Type*} [CommRing R] {D : R → R → Prop} (h : Dom D)
include h

lemma sum {ι : Type*} (s : Finset ι) (f g : ι → R) (H : ∀ i ∈ s, D (f i) (g i)) :
    D (∑ i ∈ s, f i) (∑ i ∈ s, g i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using h.zero
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact h.add (H i (Finset.mem_insert_self _ _))
      (ih fun j hj => H j (Finset.mem_insert_of_mem hj))

lemma nat (n : ℕ) : D (n : R) (n : R) := by
  induction n with
  | zero => simpa using h.zero
  | succ n ih => rw [Nat.cast_succ]; exact h.add ih h.one

lemma int (n : ℤ) : D (n : R) ((n.natAbs : ℕ) : R) := by
  obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg n
  · simpa using h.nat m
  · simpa using h.neg (h.nat m)

lemma pow {a b : R} (hab : D a b) (n : ℕ) : D (a ^ n) (b ^ n) := by
  induction n with
  | zero => simpa using h.one
  | succ n ih => rw [pow_succ, pow_succ]; exact h.mul ih hab

lemma lift {y0 y1 y2 z0 z1 z2 : R} (a0 : D y0 z0) (a1 : D y1 z1) (a2 : D y2 z2)
    (N e0 e1 e2 : ℕ) (a : Ex) :
    D (Ex.lift y0 y1 y2 N e0 e1 e2 a) (Ex.lift z0 z1 z2 N e0 e1 e2 a) :=
  h.mul (h.mul (h.mul (h.nat _) (h.pow (h.add h.one a0) _)) (h.pow (h.add h.one a1) _))
    (h.pow (h.add h.one a2) _)

/-- The majorant written in the ring `R`. -/
def Mr (z0 z1 z2 : R) : Ex → R
  | .v0 => z0
  | .v1 => z1
  | .v2 => z2
  | .q n _ => ((n.natAbs : ℕ) : R)
  | .add a b =>
    let e := Ex.add a b
    Ex.lift z0 z1 z2 e.den e.d0 e.d1 e.d2 a * Mr z0 z1 z2 a
      + Ex.lift z0 z1 z2 e.den e.d0 e.d1 e.d2 b * Mr z0 z1 z2 b
  | .sub a b =>
    let e := Ex.sub a b
    Ex.lift z0 z1 z2 e.den e.d0 e.d1 e.d2 a * Mr z0 z1 z2 a
      + Ex.lift z0 z1 z2 e.den e.d0 e.d1 e.d2 b * Mr z0 z1 z2 b
  | .mul a b => Mr z0 z1 z2 a * Mr z0 z1 z2 b

lemma H {y0 y1 y2 z0 z1 z2 : R} (a0 : D y0 z0) (a1 : D y1 z1) (a2 : D y2 z2) (e : Ex) :
    D (Ex.H y0 y1 y2 e) (Mr z0 z1 z2 e) := by
  induction e with
  | v0 => exact a0
  | v1 => exact a1
  | v2 => exact a2
  | q n d => exact h.int n
  | add a b iha ihb =>
    exact h.add (h.mul (h.lift a0 a1 a2 _ _ _ _ _) iha) (h.mul (h.lift a0 a1 a2 _ _ _ _ _) ihb)
  | sub a b iha ihb =>
    simp only [Ex.H, Mr]
    rw [sub_eq_add_neg]
    exact h.add (h.mul (h.lift a0 a1 a2 _ _ _ _ _) iha)
      (h.neg (h.mul (h.lift a0 a1 a2 _ _ _ _ _) ihb))
  | mul a b iha ihb => exact h.mul iha ihb

end Dom

lemma map_Mr {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S) (z0 z1 z2 : R) (e : Ex) :
    φ (Dom.Mr z0 z1 z2 e) = Dom.Mr (φ z0) (φ z1) (φ z2) e := by
  induction e with
  | v0 => rfl
  | v1 => rfl
  | v2 => rfl
  | q n d => simp [Dom.Mr]
  | add a b iha ihb => simp only [Dom.Mr, map_add, map_mul, Ex.map_lift, iha, ihb]
  | sub a b iha ihb => simp only [Dom.Mr, map_add, map_mul, Ex.map_lift, iha, ihb]
  | mul a b iha ihb => simp only [Dom.Mr, map_mul, iha, ihb]

lemma lift_cast (y0 y1 y2 : ℕ) (N e0 e1 e2 : ℕ) (a : Ex) :
    ((Ex.lift y0 y1 y2 N e0 e1 e2 a : ℕ) : ℤ)
      = Ex.lift (y0 : ℤ) (y1 : ℤ) (y2 : ℤ) N e0 e1 e2 a := by
  simp [Ex.lift]

lemma M_cast (y0 y1 y2 : ℕ) (e : Ex) :
    ((e.M y0 y1 y2 : ℕ) : ℤ) = Dom.Mr (y0 : ℤ) (y1 : ℤ) (y2 : ℤ) e := by
  induction e with
  | v0 => rfl
  | v1 => rfl
  | v2 => rfl
  | q n d => simp [Ex.M, Dom.Mr]
  | add a b iha ihb => simp only [Ex.M, Dom.Mr, Nat.cast_add, Nat.cast_mul, lift_cast, iha, ihb]
  | sub a b iha ihb => simp only [Ex.M, Dom.Mr, Nat.cast_add, Nat.cast_mul, lift_cast, iha, ihb]
  | mul a b iha ihb => simp only [Ex.M, Dom.Mr, Nat.cast_mul, iha, ihb]

lemma dom_int : Dom (fun a b : ℤ => |a| ≤ b) := by
  refine ⟨by simp, by simp, ?_, ?_, ?_⟩
  · intro a b c d h1 h2; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  · intro a b h; simpa using h
  · intro a b c d h1 h2
    rw [abs_mul]
    exact mul_le_mul h1 h2 (abs_nonneg _) ((abs_nonneg _).trans h1)

lemma dom_poly {R : Type*} [CommRing R] {D : R → R → Prop} (h : Dom D) :
    Dom (fun p m : R[X] => ∀ n, D (p.coeff n) (m.coeff n)) := by
  refine ⟨fun n => by simpa using h.zero, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [coeff_one]
    split
    · exact h.one
    · exact h.zero
  · intro a b c d h1 h2 n; simpa using h.add (h1 n) (h2 n)
  · intro a b h1 n; simpa using h.neg (h1 n)
  · intro a b c d h1 h2 n
    rw [coeff_mul, coeff_mul]
    exact h.sum _ _ _ fun x _ => h.mul (h1 _) (h2 _)

/-! ## Three variables as nested polynomials -/

abbrev R1 := ℤ[X]
abbrev R2 := R1[X]
abbrev R3 := R2[X]

/-- `v2`, the innermost variable. -/
noncomputable def Y2 : R3 := C (C X)
noncomputable def Y1 : R3 := C X
noncomputable def Y0 : R3 := X

noncomputable def ev1 (x : ℤ) : R1 →+* ℤ := eval₂RingHom (RingHom.id ℤ) x
noncomputable def ev2 (x y : ℤ) : R2 →+* ℤ := eval₂RingHom (ev1 x) y
noncomputable def ev3 (x y z : ℤ) : R3 →+* ℤ := eval₂RingHom (ev2 x y) z

def D1 : R1 → R1 → Prop := fun p m => ∀ n, |p.coeff n| ≤ m.coeff n
def D2 : R2 → R2 → Prop := fun p m => ∀ n, D1 (p.coeff n) (m.coeff n)
def D3 : R3 → R3 → Prop := fun p m => ∀ n, D2 (p.coeff n) (m.coeff n)

lemma dom1 : Dom D1 := dom_poly dom_int
lemma dom2 : Dom D2 := dom_poly dom1
lemma dom3 : Dom D3 := dom_poly dom2

lemma D3_X : D3 (X : R3) X := by
  intro n
  rw [coeff_X]
  split
  · exact dom2.one
  · exact dom2.zero

lemma D2_X : D2 (X : R2) X := by
  intro n
  rw [coeff_X]
  split
  · exact dom1.one
  · exact dom1.zero

lemma D1_X : D1 (X : R1) X := by
  intro n
  rw [coeff_X]
  split
  · simp
  · simp

lemma D3_C {p m : R2} (h : D2 p m) : D3 (C p) (C m) := by
  intro n
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact dom2.zero

lemma D2_C {p m : R1} (h : D1 p m) : D2 (C p) (C m) := by
  intro n
  rw [coeff_C, coeff_C]
  split
  · exact h
  · exact dom1.zero

/-! ## Reading coefficients off a value -/

/-- All `fuel` digits of `N` in base `b` are below `b/2` and satisfy `P`, and nothing is left. -/
def digits (b : ℕ) (P : ℕ → Bool) : ℕ → ℕ → Bool
  | 0, N => N == 0
  | f + 1, N => decide (2 * (N % b) < b) && P (N % b) && digits b P f (N / b)

lemma small_mod {c d b : ℤ} (hc : 2 * |c| < b) (hd0 : 0 ≤ d) (hd : 2 * d < b) (h : b ∣ c - d) :
    c = d := by
  have h1 : |c - d| < b := by
    have := abs_sub c d
    rw [abs_of_nonneg hd0] at this
    omega
  have := Int.eq_zero_of_abs_lt_dvd h h1
  omega

/-- A polynomial with small coefficients that vanishes at `b` is zero. -/
lemma eval_zero_coeff {A : Type*} [CommRing A] (φ : A →+* ℤ) (b : ℕ) (hb : 0 < b) (p : A[X])
    (hs : ∀ n, 2 * |φ (p.coeff n)| < b) (h0 : p.eval₂ φ b = 0) : ∀ n, φ (p.coeff n) = 0 := by
  induction hN : p.natDegree using Nat.strong_induction_on generalizing p with
  | _ N ih =>
    have split : p.eval₂ φ b = φ (p.coeff 0) + b * p.divX.eval₂ φ b := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]; ring
    have c0 : φ (p.coeff 0) = 0 := by
      refine small_mod (b := b) (hs 0) le_rfl (by simpa using hb) ?_
      have : φ (p.coeff 0) = b * -(p.divX.eval₂ φ b) := by linarith
      rw [sub_zero, this]; exact dvd_mul_right _ _
    have h1 : p.divX.eval₂ φ b = 0 := by
      have : (b : ℤ) * p.divX.eval₂ φ b = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hb.ne')
    intro n
    cases n with
    | zero => exact c0
    | succ n =>
      rcases Nat.eq_zero_or_pos N with h | h
      · rw [coeff_eq_zero_of_natDegree_lt (by omega), map_zero]
      · have d : p.divX.natDegree < N := by
          rw [natDegree_divX_eq_natDegree_tsub_one]; omega
        have := ih _ d p.divX (fun k => by rw [coeff_divX]; exact hs _) h1 rfl n
        rwa [coeff_divX] at this

/-- The digits of `p(b)` are the values of the coefficients. -/
lemma digits_coeff {A : Type*} [CommRing A] (φ : A →+* ℤ) (b : ℕ) (hb : 0 < b) (P : ℕ → Bool)
    (f : ℕ) (p : A[X]) (hs : ∀ n, 2 * |φ (p.coeff n)| < b) (N : ℕ) (hN : p.eval₂ φ b = N)
    (h : digits b P f N = true) :
    ∀ n, φ (p.coeff n) = 0 ∨ ∃ d : ℕ, φ (p.coeff n) = d ∧ P d = true := by
  induction f generalizing p N with
  | zero =>
    intro n
    have : N = 0 := by simpa [digits] using h
    subst this
    exact Or.inl (eval_zero_coeff φ b hb p hs (by simpa using hN) n)
  | succ f ih =>
    rw [digits, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := h
    have split : p.eval₂ φ b = φ (p.coeff 0) + b * p.divX.eval₂ φ b := by
      conv_lhs => rw [← X_mul_divX_add p]
      rw [eval₂_add, eval₂_mul, eval₂_X, eval₂_C]; ring
    have e : (N : ℤ) = ((N % b : ℕ) : ℤ) + b * ((N / b : ℕ) : ℤ) := by
      exact_mod_cast (Nat.mod_add_div N b).symm
    have c0 : φ (p.coeff 0) = ((N % b : ℕ) : ℤ) := by
      refine small_mod (b := b) (hs 0) (by positivity) (by exact_mod_cast h1) ?_
      have : φ (p.coeff 0) - ((N % b : ℕ) : ℤ)
          = b * (((N / b : ℕ) : ℤ) - p.divX.eval₂ φ b) := by
        rw [hN] at split
        linear_combination e - split
      rw [this]; exact dvd_mul_right _ _
    have h4 : p.divX.eval₂ φ b = ((N / b : ℕ) : ℤ) := by
      have : (b : ℤ) * (p.divX.eval₂ φ b - ((N / b : ℕ) : ℤ)) = 0 := by
        rw [hN] at split
        linear_combination e - split + (-1 : ℤ) * c0
      have := (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hb.ne')
      linarith
    intro n
    cases n with
    | zero => exact Or.inr ⟨_, c0, h2⟩
    | succ n =>
      have := ih p.divX (fun k => by rw [coeff_divX]; exact hs _) _ h4 h3 n
      rwa [coeff_divX] at this

/-! ## The test -/

/-- Force a numeral before it is used several times. -/
def force (n : ℕ) (k : ℕ → Bool) : Bool :=
  match n with
  | 0 => k 0
  | m + 1 => k (m + 1)

lemma force_eq (n : ℕ) (k : ℕ → Bool) : force n k = k n := by cases n <;> rfl

def leafTest (e : Ex) : Bool :=
  force (2 * e.M 1 1 1 + 1) fun b1 =>
  force (2 * e.M 1 1 b1 + 1) fun b2 =>
  force (2 * e.M 1 b2 b1 + 1) fun b3 =>
  let N : ℤ := e.H (b3 : ℤ) (b2 : ℤ) (b1 : ℤ)
  decide (0 ≤ N) &&
    digits b3 (digits b2 (digits b1 (fun _ => true) (e.d2 + 1)) (e.d1 + 1)) (e.d0 + 1) N.toNat

/-- A subdivision of the cube. -/
inductive Tree where
  | leaf
  | cut (i : Fin 3) (lo hi : Tree)

def check : Tree → Ex → Bool
  | .leaf, e => leafTest e
  | .cut i a b, e => check a (e.half i false) && check b (e.half i true)

/-! ## Soundness -/

def N1 (p : R1) : Prop := ∀ n, 0 ≤ p.coeff n
def N2 (p : R2) : Prop := ∀ n, N1 (p.coeff n)
def N3 (p : R3) : Prop := ∀ n, N2 (p.coeff n)

lemma eval₂_nonneg' {A : Type*} [CommRing A] {S : Type*} [CommRing S] [PartialOrder S]
    [IsOrderedRing S] (φ : A →+* S) (p : A[X]) (x : S) (hx : 0 ≤ x) (h : ∀ n, 0 ≤ φ (p.coeff n)) :
    0 ≤ p.eval₂ φ x := by
  rw [eval₂_eq_sum, sum_def]
  exact Finset.sum_nonneg fun n _ => mul_nonneg (h n) (pow_nonneg hx _)

lemma coeff_le_eval_one {A : Type*} [CommRing A] (φ : A →+* ℤ) (p : A[X])
    (h : ∀ n, 0 ≤ φ (p.coeff n)) (n : ℕ) : φ (p.coeff n) ≤ p.eval₂ φ 1 := by
  rw [eval₂_eq_sum, sum_def]
  by_cases hn : n ∈ p.support
  · have := Finset.single_le_sum (f := fun k => φ (p.coeff k) * 1 ^ k)
      (fun k _ => mul_nonneg (h k) (by positivity)) hn
    simpa using this
  · rw [notMem_support_iff.1 hn, map_zero]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (h k) (by positivity)

/-- The test gives nonnegative coefficients. -/
lemma leaf_coeffs (e : Ex) (ht : leafTest e = true) : N3 (e.H Y0 Y1 Y2) := by
  unfold leafTest at ht
  simp only [force_eq, Bool.and_eq_true, decide_eq_true_eq] at ht
  set b1 := 2 * e.M 1 1 1 + 1 with hb1
  set b2 := 2 * e.M 1 1 b1 + 1 with hb2
  set b3 := 2 * e.M 1 b2 b1 + 1 with hb3
  obtain ⟨hN0, hd⟩ := ht
  set p : R3 := e.H Y0 Y1 Y2 with hp
  set m : R3 := Dom.Mr (R := R3) Y0 Y1 Y2 e with hm
  have dom : D3 p m := dom3.H D3_X (D3_C D2_X) (D3_C (D2_C D1_X)) e
  -- evaluation of `p` and `m`
  have evY : ∀ x y z : ℤ, ev3 x y z Y0 = z ∧ ev3 x y z Y1 = y ∧ ev3 x y z Y2 = x := by
    intro x y z
    refine ⟨?_, ?_, ?_⟩ <;> simp [ev3, ev2, ev1, Y0, Y1, Y2]
  have evm : ∀ x y z : ℕ, ev3 x y z m = (e.M z y x : ℤ) := by
    intro x y z
    obtain ⟨a, b, c⟩ := evY x y z
    rw [hm]
    refine (map_Mr (ev3 x y z) Y0 Y1 Y2 e).trans ?_
    rw [a, b, c]
    exact (M_cast z y x e).symm
  have evp : ∀ x y z : ℤ, ev3 x y z p = e.H z y x := by
    intro x y z
    obtain ⟨a, b, c⟩ := evY x y z
    rw [hp]
    refine (Ex.map_H (ev3 x y z) Y0 Y1 Y2 e).trans ?_
    rw [a, b, c]
  -- nonnegativity and monotonicity of the majorant
  have m0 : ∀ i j k, 0 ≤ ((m.coeff i).coeff j).coeff k := fun i j k =>
    (abs_nonneg _).trans (dom i j k)
  have E1 : ∀ (x : ℤ), 0 ≤ x → ∀ q r : R1, D1 q r → |ev1 x q| ≤ ev1 x r := by
    intro x hx q r h
    have key : 0 ≤ ev1 x (r - q) ∧ 0 ≤ ev1 x (r + q) := by
      constructor
      · refine eval₂_nonneg' _ _ _ hx fun n => ?_
        have := (le_abs_self _).trans (h n)
        simpa using this
      · refine eval₂_nonneg' _ _ _ hx fun n => ?_
        have := (neg_le_abs _).trans (h n)
        simp only [RingHom.id_apply, coeff_add]; omega
    rw [map_sub, map_add] at key
    rw [abs_le]; omega
  have E2 : ∀ (x y : ℤ), 0 ≤ x → 0 ≤ y → ∀ q r : R2, D2 q r → |ev2 x y q| ≤ ev2 x y r := by
    intro x y hx hy q r h
    have key : 0 ≤ ev2 x y (r - q) ∧ 0 ≤ ev2 x y (r + q) := by
      constructor
      · refine eval₂_nonneg' _ _ _ hy fun n => ?_
        rw [coeff_sub, map_sub]
        have := (le_abs_self _).trans (E1 x hx _ _ (h n))
        omega
      · refine eval₂_nonneg' _ _ _ hy fun n => ?_
        rw [coeff_add, map_add]
        have := (neg_le_abs _).trans (E1 x hx _ _ (h n))
        omega
    rw [map_sub, map_add] at key
    rw [abs_le]; omega
  have self2 : ∀ i, D2 (m.coeff i) (m.coeff i) := fun i j k => by
    rw [abs_of_nonneg (m0 i j k)]
  have self1 : ∀ i j, D1 ((m.coeff i).coeff j) ((m.coeff i).coeff j) := fun i j => self2 i j
  have pos2 : ∀ (x y : ℤ), 0 ≤ x → 0 ≤ y → ∀ i, 0 ≤ ev2 x y (m.coeff i) := fun x y hx hy i =>
    (abs_nonneg _).trans (E2 x y hx hy _ _ (self2 i))
  have pos1 : ∀ (x : ℤ), 0 ≤ x → ∀ i j, 0 ≤ ev1 x ((m.coeff i).coeff j) := fun x hx i j =>
    (abs_nonneg _).trans (E1 x hx _ _ (self1 i j))
  -- the three bounds
  have B3 : ∀ i, 2 * |ev2 b1 b2 (p.coeff i)| < (b3 : ℤ) := by
    intro i
    have h1 := E2 b1 b2 (by positivity) (by positivity) _ _ (dom i)
    have h2 := coeff_le_eval_one (ev2 (b1 : ℤ) b2) m (pos2 _ _ (by positivity) (by positivity)) i
    have h3 : m.eval₂ (ev2 (b1 : ℤ) b2) 1 = (e.M 1 b2 b1 : ℤ) := by
      have := evm b1 b2 1
      simpa [ev3] using this
    have : (b3 : ℤ) = 2 * (e.M 1 b2 b1 : ℤ) + 1 := by exact_mod_cast hb3
    omega
  have B2 : ∀ i j, 2 * |ev1 b1 ((p.coeff i).coeff j)| < (b2 : ℤ) := by
    intro i j
    have h1 := E1 b1 (by positivity) _ _ (dom i j)
    have h2 := coeff_le_eval_one (ev1 (b1 : ℤ)) (m.coeff i) (pos1 _ (by positivity) i) j
    have h4 := coeff_le_eval_one (ev2 (b1 : ℤ) 1) m (pos2 _ _ (by positivity) zero_le_one) i
    have h3 : m.eval₂ (ev2 (b1 : ℤ) 1) 1 = (e.M 1 1 b1 : ℤ) := by
      have := evm b1 1 1
      simpa [ev3] using this
    have h5 : (m.coeff i).eval₂ (ev1 (b1 : ℤ)) 1 = ev2 (b1 : ℤ) 1 (m.coeff i) := rfl
    have : (b2 : ℤ) = 2 * (e.M 1 1 b1 : ℤ) + 1 := by exact_mod_cast hb2
    omega
  have B1 : ∀ i j k, 2 * |((p.coeff i).coeff j).coeff k| < (b1 : ℤ) := by
    intro i j k
    have h1 := dom i j k
    have h2 := coeff_le_eval_one (RingHom.id ℤ) ((m.coeff i).coeff j)
      (fun n => m0 i j n) k
    have h4 := coeff_le_eval_one (ev1 1) (m.coeff i) (pos1 _ zero_le_one i) j
    have h6 := coeff_le_eval_one (ev2 1 1) m (pos2 _ _ zero_le_one zero_le_one) i
    have h3 : m.eval₂ (ev2 1 1) 1 = (e.M 1 1 1 : ℤ) := by
      have := evm 1 1 1
      simpa [ev3] using this
    have h5 : ((m.coeff i).coeff j).eval₂ (RingHom.id ℤ) 1 = ev1 1 ((m.coeff i).coeff j) := rfl
    have h7 : (m.coeff i).eval₂ (ev1 1) 1 = ev2 1 1 (m.coeff i) := rfl
    have : (b1 : ℤ) = 2 * (e.M 1 1 1 : ℤ) + 1 := by exact_mod_cast hb1
    simp only [RingHom.id_apply] at h2
    omega
  -- read the digits
  have N3' : p.eval₂ (ev2 b1 b2) (b3 : ℤ) = ((e.H (b3 : ℤ) b2 b1).toNat : ℤ) := by
    rw [Int.toNat_of_nonneg hN0]; exact evp b1 b2 b3
  have s1 : 0 < b1 := by omega
  have s2 : 0 < b2 := by omega
  have s3 : 0 < b3 := by omega
  intro i j k
  rcases digits_coeff (ev2 b1 b2) b3 s3 _ _ p B3 _ N3' hd i with z | ⟨d, hd1, hd2⟩
  · have z' := eval_zero_coeff (ev1 b1) b2 s2 (p.coeff i) (B2 i)
      (show (p.coeff i).eval₂ (ev1 (b1 : ℤ)) (b2 : ℤ) = 0 from z) j
    have z'' := eval_zero_coeff (RingHom.id ℤ) b1 s1 ((p.coeff i).coeff j) (B1 i j)
      (show ((p.coeff i).coeff j).eval₂ (RingHom.id ℤ) (b1 : ℤ) = 0 from z') k
    simp only [RingHom.id_apply] at z''
    omega
  · rcases digits_coeff (ev1 b1) b2 s2 _ _ (p.coeff i) (B2 i) d hd1 hd2 j with z | ⟨d', hd3, hd4⟩
    · have z'' := eval_zero_coeff (RingHom.id ℤ) b1 s1 ((p.coeff i).coeff j) (B1 i j)
        (show ((p.coeff i).coeff j).eval₂ (RingHom.id ℤ) (b1 : ℤ) = 0 from z) k
      simp only [RingHom.id_apply] at z''
      omega
    · rcases digits_coeff (RingHom.id ℤ) b1 s1 _ _ ((p.coeff i).coeff j) (B1 i j) d' hd3 hd4 k
        with z | ⟨d'', hd5, -⟩
      · simp only [RingHom.id_apply] at z; omega
      · simp only [RingHom.id_apply] at hd5; omega

lemma leaf_nonneg (e : Ex) (hw : e.wf = true) (ht : leafTest e = true)
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i < 1) : 0 ≤ e.eval v := by
  have hc := leaf_coeffs e ht
  set y : ℕ → ℝ := fun i => v i / (1 - v i) with hy
  have y0 : ∀ i, 0 ≤ y i := fun i => div_nonneg (hv i).1 (by linarith [(hv i).2])
  have y1 : ∀ i, 1 + y i ≠ 0 := fun i => by have := y0 i; positivity
  have back : ∀ i, v i = y i / (1 + y i) := by
    intro i
    have : (1 - v i) ≠ 0 := by have := (hv i).2; intro h; linarith
    simp only [hy]; field_simp; ring
  let φ1 : R1 →+* ℝ := eval₂RingHom (Int.castRingHom ℝ) (y 2)
  let φ2 : R2 →+* ℝ := eval₂RingHom φ1 (y 1)
  let φ3 : R3 →+* ℝ := eval₂RingHom φ2 (y 0)
  have nonneg : 0 ≤ φ3 (e.H Y0 Y1 Y2) := by
    refine eval₂_nonneg' _ _ _ (y0 0) fun i => ?_
    refine eval₂_nonneg' _ _ _ (y0 1) fun j => ?_
    refine eval₂_nonneg' _ _ _ (y0 2) fun k => ?_
    simpa using hc i j k
  have a : φ3 Y0 = y 0 := by simp [φ3, Y0]
  have b : φ3 Y1 = y 1 := by simp [φ3, φ2, Y1]
  have c : φ3 Y2 = y 2 := by simp [φ3, φ2, φ1, Y2]
  replace nonneg : 0 ≤ Ex.H (φ3 Y0) (φ3 Y1) (φ3 Y2) e := (Ex.map_H φ3 Y0 Y1 Y2 e) ▸ nonneg
  rw [a, b, c, Ex.H_spec e hw _ _ _ (y1 0) (y1 1) (y1 2) v (back 0) (back 1) (back 2)]
    at nonneg
  have p : 0 < (e.den : ℝ) * (1 + y 0) ^ e.d0 * (1 + y 1) ^ e.d1 * (1 + y 2) ^ e.d2 := by
    have h1 : (0 : ℝ) < e.den := by exact_mod_cast Ex.den_pos e hw
    have h2 : ∀ i, 0 < 1 + y i := fun i => by have := y0 i; linarith
    have := h2 0; have := h2 1; have := h2 2
    positivity
  exact nonneg_of_mul_nonneg_right nonneg p

lemma eval_continuous (e : Ex) : Continuous fun v : ℕ → ℝ => e.eval v := by
  induction e with
  | v0 => exact continuous_apply 0
  | v1 => exact continuous_apply 1
  | v2 => exact continuous_apply 2
  | q n d => exact continuous_const
  | add a b iha ihb => exact iha.add ihb
  | sub a b iha ihb => exact iha.sub ihb
  | mul a b iha ihb => exact iha.mul ihb

/-- The closed cube. -/
lemma leaf_closed (e : Ex) (hw : e.wf = true) (ht : leafTest e = true)
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : 0 ≤ e.eval v := by
  have cont : Continuous fun r : ℝ => e.eval (fun i => r * v i) :=
    (eval_continuous e).comp (continuous_pi fun i => continuous_id.mul continuous_const)
  have lim : Filter.Tendsto (fun r : ℝ => e.eval (fun i => r * v i))
      (nhdsWithin 1 (Set.Iio 1)) (nhds (e.eval v)) := by
    have h := (cont.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Set.Iio 1))
    simpa using h
  refine ge_of_tendsto lim ?_
  have : Set.Ioo (0 : ℝ) 1 ∈ nhdsWithin (1 : ℝ) (Set.Iio 1) := Ioo_mem_nhdsLT zero_lt_one
  filter_upwards [this] with r hr
  refine leaf_nonneg e hw ht _ fun i => ⟨mul_nonneg hr.1.le (hv i).1, ?_⟩
  calc r * v i ≤ r * 1 := mul_le_mul_of_nonneg_left (hv i).2 hr.1.le
    _ < 1 := by simpa using hr.2

theorem check_sound (T : Tree) (e : Ex) (hw : e.wf = true) (h : check T e = true)
    (v : ℕ → ℝ) (hv : ∀ i, 0 ≤ v i ∧ v i ≤ 1) : 0 ≤ e.eval v := by
  induction T generalizing e v with
  | leaf => exact leaf_closed e hw h v hv
  | cut i a b iha ihb =>
    rw [check, Bool.and_eq_true] at h
    obtain ⟨v0i, v1i⟩ := hv i.val
    rcases le_total (v i.val) (1 / 2) with c | c
    · let w : ℕ → ℝ := Function.update v i.val (2 * v i.val)
      have hw' : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := by
        intro j
        by_cases hj : j = i.val
        · subst hj; simp only [w, Function.update_self]; constructor <;> linarith
        · simp only [w, Function.update_of_ne hj]; exact hv j
      have := iha _ (Ex.half_wf i false e hw) h.1 w hw'
      rwa [Ex.eval_half i false e v w (fun j hj => Function.update_of_ne hj _ _)
        (by simp [w])] at this
    · let w : ℕ → ℝ := Function.update v i.val (2 * v i.val - 1)
      have hw' : ∀ j, 0 ≤ w j ∧ w j ≤ 1 := by
        intro j
        by_cases hj : j = i.val
        · subst hj; simp only [w, Function.update_self]; constructor <;> linarith
        · simp only [w, Function.update_of_ne hj]; exact hv j
      have := ihb _ (Ex.half_wf i true e hw) h.2 w hw'
      rwa [Ex.eval_half i true e v w (fun j hj => Function.update_of_ne hj _ _)
        (by simp [w])] at this

end FPL.Disp.Poly

#print axioms FPL.Disp.Poly.check_sound
