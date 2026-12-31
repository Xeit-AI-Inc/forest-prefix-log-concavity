import FPL.Rows.Setup
import FPL.Rows.Sound1
import FPL.Rows.Sound2

/-!
# 7.2 (checker): soundness of one cell

The bounds of the integer computation of one cell.

S is claimed, not established.
-/

namespace FPL.Rows
open FPL

/-- The form with rational entries as a real form. -/
noncomputable def FQ.form (f : FQ) : Form := ⟨f.a, f.χ, f.g2, f.b, f.τ, f.v, f.J, f.A, f.Λ, f.X0⟩

/-! ## Rounding -/

lemma fl_le (x : ℚ) : ((fl x : ℤ) : ℝ) ≤ (x : ℝ) * 2 ^ 80 := by
  have := Int.floor_le (x * 2 ^ 80); have : ((fl x : ℚ) : ℝ) ≤ ((x * 2 ^ 80 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at this; exact this

lemma lt_fl (x : ℚ) : (x : ℝ) * 2 ^ 80 ≤ ((fl x : ℤ) : ℝ) + 1 := by
  have := (Int.lt_floor_add_one (x * 2 ^ 80)).le
  have : ((x * 2 ^ 80 : ℚ) : ℝ) ≤ ((fl x + 1 : ℚ) : ℝ) := by exact_mod_cast this
  push_cast at this; exact this

lemma ceil_toNat (x : ℚ) : (x : ℝ) ≤ ((⌈x⌉.toNat : ℕ) : ℝ) := by
  have h1 := Int.le_ceil x
  have h2 : (⌈x⌉ : ℤ) ≤ (⌈x⌉.toNat : ℤ) := Int.self_le_toNat _
  have h3 : (x : ℚ) ≤ ((⌈x⌉.toNat : ℕ) : ℚ) := h1.trans (by exact_mod_cast h2)
  exact_mod_cast h3

lemma floor_toNat {x : ℚ} (hx : 0 ≤ x) : ((⌊x⌋.toNat : ℕ) : ℝ) ≤ (x : ℝ) := by
  have h1 := Int.floor_le x
  have h2 : ((⌊x⌋.toNat : ℕ) : ℤ) = ⌊x⌋ := Int.toNat_of_nonneg (Int.floor_nonneg.mpr hx)
  have h3 : ((⌊x⌋.toNat : ℕ) : ℚ) ≤ x := by
    have : (((⌊x⌋.toNat : ℕ) : ℤ) : ℚ) = ((⌊x⌋ : ℤ) : ℚ) := by rw [h2]
    push_cast at this ⊢; rw [this]; exact h1
  exact_mod_cast h3

lemma cl_ge (x : ℚ) : (x : ℝ) * 2 ^ 80 ≤ ((cl x : ℕ) : ℝ) := by
  have := ceil_toNat (x * 2 ^ 80); push_cast at this; exact this

lemma cl20_ge (x : ℚ) : (x : ℝ) * 2 ^ 20 ≤ ((cl20 x : ℕ) : ℝ) := by
  have := ceil_toNat (x * 2 ^ 20); push_cast at this; exact this

lemma shift_ge (a k : ℕ) : (a : ℝ) / 2 ^ k ≤ ((a >>> k + 1 : ℕ) : ℝ) := by
  rw [Nat.shiftRight_eq_div_pow, div_le_iff₀ (by positivity)]
  have := (Nat.lt_div_mul_add (a := a) (b := 2 ^ k) (by positivity)).le
  have h : a ≤ (a / 2 ^ k + 1) * 2 ^ k := by linarith
  exact_mod_cast h

/-! ## The loop -/

lemma loop_sound (p : Par) (q1 q2 Jr : ℝ) (Good : ℕ → Prop) (h1 : p.n1.Q ≤ 2 ^ 30) (h2 : p.n2.Q ≤ 2 ^ 30)
    (hq1 : q1 = p.n1.Q / 2 ^ 30) (hq2 : q2 = p.n2.Q / 2 ^ 30)
    (H : ∀ (m X J δ lo1 : ℕ) (l1 : List ℕ) (lo2 : ℕ) (l2 : List ℕ), Apx q1 m δ lo1 l1 → Apx q2 m δ lo2 l2 →
      (J : ℝ) ≤ 2 ^ 80 * Jr * (1 - q2) ^ m →
      nodeOK p p.n1 m (wOf p m X (decide (p.Kx ≤ X * X * (m - 2)))) (uOf p X (decide (p.Kx ≤ X * X * (m - 2)))) J δ lo1 l1 = true →
      nodeOK p p.n2 m (wOf p m X (decide (p.Kx ≤ X * X * (m - 2)))) (uOf p X (decide (p.Kx ≤ X * X * (m - 2)))) J δ lo2 l2 = true →
      Good m) :
    ∀ (fuel m X J δ lo1 : ℕ) (l1 : List ℕ) (lo2 : ℕ) (l2 : List ℕ), Apx q1 m δ lo1 l1 → Apx q2 m δ lo2 l2 →
      (J : ℝ) ≤ 2 ^ 80 * Jr * (1 - q2) ^ m → loop p fuel m X J δ lo1 l1 lo2 l2 = true →
      ∀ m', m ≤ m' → m' < m + fuel → Good m' := by
  intro fuel
  induction fuel with
  | zero => intro m X J δ lo1 l1 lo2 l2 _ _ _ _ m' h h'; omega
  | succ fuel ih =>
    intro m X J δ lo1 l1 lo2 l2 a1 a2 hJ h m' hm hm'
    simp only [loop] at h
    split_ifs at h with c1 c2
    rcases eq_or_lt_of_le hm with e | e
    · subst e; exact H m _ J δ lo1 l1 lo2 l2 a1 a2 hJ c1 c2
    · refine ih (m + 1) _ _ _ _ _ _ _ (apx_step h1 hq1 a1) (apx_step h2 hq2 a2) ?_ h m' e (by omega)
      have hT : (((2 ^ 30 - p.n2.Q : ℕ)) : ℝ) = 2 ^ 30 * (1 - q2) := by
        rw [Nat.cast_sub h2, hq2]; push_cast; ring
      have hT0 : 0 ≤ 1 - q2 := by
        have : (0 : ℝ) ≤ ((2 ^ 30 - p.n2.Q : ℕ) : ℝ) := Nat.cast_nonneg _
        rw [hT] at this; linarith
      have f1 : (J * (2 ^ 30 - p.n2.Q)) >>> 30 * 2 ^ 30 ≤ J * (2 ^ 30 - p.n2.Q) := by
        rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_mul_le_self _ _
      have f2 : (((J * (2 ^ 30 - p.n2.Q)) >>> 30 : ℕ) : ℝ) * 2 ^ 30 ≤ J * (2 ^ 30 * (1 - q2)) := by
        rw [← hT]; exact_mod_cast f1
      have f3 : (((J * (2 ^ 30 - p.n2.Q)) >>> 30 : ℕ) : ℝ) ≤ J * (1 - q2) := by linarith
      refine f3.trans ((mul_le_mul_of_nonneg_right hJ hT0).trans (le_of_eq ?_)); ring

/-! ## The numbers of a cell -/

lemma kap_cast (Q : ℕ) : ((kap Q : ℚ) : ℝ) = (Q / 2 ^ 30 : ℝ) * (1 - Q / 2 ^ 30) := by unfold kap; push_cast; ring
lemma hh_cast (Q1 Q2 : ℕ) : ((hh Q1 Q2 : ℚ) : ℝ) = (Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30 := by unfold hh; push_cast; ring

lemma klo_le {Q1 Q2 : ℕ} {q : ℝ} (h1 : (Q1 / 2 ^ 30 : ℝ) ≤ q) (h2 : q ≤ Q2 / 2 ^ 30) :
    ((klo Q1 Q2 : ℚ) : ℝ) ≤ q * (1 - q) := by
  unfold klo; rw [Rat.cast_min, kap_cast, kap_cast]; exact kappa_lo h1 h2

lemma le_khi {Q1 Q2 : ℕ} {q : ℝ} (h1 : (Q1 / 2 ^ 30 : ℝ) ≤ q) (h2 : q ≤ Q2 / 2 ^ 30) :
    q * (1 - q) ≤ ((khi Q1 Q2 : ℚ) : ℝ) := by
  unfold khi; push_cast; rw [kap_cast, kap_cast, hh_cast]; exact kappa_hi h1 h2

lemma klo_pos {Q1 Q2 : ℕ} (h1 : 0 < Q1) (h12 : Q1 ≤ Q2) (h2 : Q2 < 2 ^ 30) : 0 < ((klo Q1 Q2 : ℚ) : ℝ) := by
  have p : ∀ Q : ℕ, 0 < Q → Q < 2 ^ 30 → 0 < ((kap Q : ℚ) : ℝ) := by
    intro Q a b
    have a' : (0 : ℝ) < Q := by exact_mod_cast a
    have b' : (Q : ℝ) < 2 ^ 30 := by exact_mod_cast b
    rw [kap_cast]
    refine mul_pos (by positivity) ?_
    rw [sub_pos, div_lt_one (by positivity)]; exact b'
  unfold klo; rw [Rat.cast_min]; exact lt_min (p _ h1 (by omega)) (p _ (by omega) h2)

/-- The test `Kx ≤ X² n` gives the condition of the kernel bounds. -/
lemma good_x {Q1 Q2 X n : ℕ} (hk : 0 < ((klo Q1 Q2 : ℚ) : ℝ)) (h : KX Q1 Q2 ≤ X * X * n) :
    0 < (X / 2 ^ 24 : ℝ) ∧ 1 ≤ (X / 2 ^ 24 : ℝ) ^ 2 * (0.20264 * ((klo Q1 Q2 : ℚ) : ℝ) * n) := by
  have h1 := ceil_toNat (2 ^ 48 / (20264 / 100000 * klo Q1 Q2))
  have h2 : ((KX Q1 Q2 : ℕ) : ℝ) ≤ X * X * n := by exact_mod_cast h
  have h3 : (2 : ℝ) ^ 48 / (0.20264 * ((klo Q1 Q2 : ℚ) : ℝ)) ≤ X * X * n := by
    refine le_trans (le_trans (le_of_eq ?_) h1) h2; push_cast; norm_num
  have hc : 0 < 0.20264 * ((klo Q1 Q2 : ℚ) : ℝ) := by positivity
  rw [div_le_iff₀ hc] at h3
  constructor
  · have : X ≠ 0 := by rintro rfl; norm_num at h3
    have : (0 : ℝ) < X := by exact_mod_cast Nat.pos_of_ne_zero this
    positivity
  · have e : (X / 2 ^ 24 : ℝ) ^ 2 * (0.20264 * ((klo Q1 Q2 : ℚ) : ℝ) * n) = X * X * n * (0.20264 * ((klo Q1 Q2 : ℚ) : ℝ)) / 2 ^ 48 := by
      ring
    rw [e, le_div_iff₀ (by positivity)]; linarith

lemma nuMax_ge (f : FQ) {m M : ℕ} (h : m ≤ M) : |(m : ℝ) - f.X0| ≤ ((nuMax f M : ℚ) : ℝ) := by
  have hm : (m : ℝ) ≤ M := by exact_mod_cast h
  have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  unfold nuMax; push_cast
  rw [abs_le]
  have a1 := le_max_left |(f.X0 : ℝ)| |(M : ℝ) - f.X0|
  have a2 := le_max_right |(f.X0 : ℝ)| |(M : ℝ) - f.X0|
  have := le_abs_self (f.X0 : ℝ); have := le_abs_self ((M : ℝ) - f.X0)
  constructor <;> linarith

section Cell
variable (f : FQ) (T tol : ℚ) (Q1 Q2 M : ℕ)

lemma uOf_sound (hτ : 1 ≤ (f.τ : ℝ)) (hv : 0 ≤ (f.v : ℝ)) (hk : 0 < ((klo Q1 Q2 : ℚ) : ℝ)) (m X : ℕ) (d : ℤ) {q : ℝ}
    (h0 : 0 ≤ q) (h1 : q ≤ 1) (hq : ((klo Q1 Q2 : ℚ) : ℝ) ≤ q * (1 - q)) :
    2 ^ 80 * f.v * |Kt f.τ q m d| ≤
      (uOf (mkPar f T tol Q1 Q2 M) X (decide (KX Q1 Q2 ≤ X * X * (m - 2))) : ℕ) := by
  have triv : 2 ^ 80 * f.v * |Kt f.τ q m d| ≤ ((cl (f.v * (2 + f.τ + f.τ⁻¹)) : ℕ) : ℝ) := by
    refine le_trans ?_ (cl_ge _)
    have := mul_le_mul_of_nonneg_left (Kt_abs' hτ h0 h1 m d) (show 0 ≤ 2 ^ 80 * (f.v : ℝ) by positivity)
    push_cast; linarith
  unfold uOf
  split_ifs with hg
  · rw [decide_eq_true_eq] at hg
    obtain ⟨hx, hx1⟩ := good_x hk hg
    set x : ℝ := X / 2 ^ 24 with hxd
    have hx2 : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * m) := by
      refine hx1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
      have : ((m - 2 : ℕ) : ℝ) ≤ m := by exact_mod_cast Nat.sub_le m 2
      gcongr
    have hK := mul_le_mul_of_nonneg_left (Kt_abs hτ h0 h1 m d hx hx2) (show 0 ≤ 2 ^ 80 * (f.v : ℝ) by positivity)
    rw [Nat.cast_min]
    refine le_min triv (le_trans ?_ (shift_ge _ _))
    refine hK.trans ?_
    have c3 := cl_ge (f.v * u3)
    have c2 := cl_ge (f.v * u2 f.τ)
    have c1 := cl_ge (f.v * u1 f.τ)
    have hX : (X : ℝ) = x * 2 ^ 24 := by rw [hxd]; field_simp
    simp only [mkPar]
    push_cast; rw [hX]
    have c3' := mul_le_mul_of_nonneg_right c3 (pow_nonneg hx.le 3)
    have c2' := mul_le_mul_of_nonneg_right c2 (pow_nonneg hx.le 2)
    have c1' := mul_le_mul_of_nonneg_right c1 hx.le
    simp only [u3, u2, u1] at c3' c2' c1' ⊢
    push_cast at c3' c2' c1'
    rw [le_div_iff₀ (by positivity)]
    unfold tt
    nlinarith
  · exact triv

lemma wOf_sound (hτ : 1 ≤ (f.τ : ℝ)) (hv : 0 ≤ (f.v : ℝ)) (hk : 0 < ((klo Q1 Q2 : ℚ) : ℝ)) (m X : ℕ)
    (h1 : 0 < Q1) (h2 : Q2 < 2 ^ 30) :
    ∃ w : ℝ, 0 ≤ w ∧ (∀ q : ℝ, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → ∀ d : ℤ,
        (f.v : ℝ) * ((m : ℝ) * (m - 1) * K2 f.τ q (m - 2) d) ≤ w) ∧
      ((hh Q1 Q2 : ℚ) : ℝ) ^ 2 / 8 * w * 2 ^ 80 ≤
        (wOf (mkPar f T tol Q1 Q2 M) m X (decide (KX Q1 Q2 ≤ X * X * (m - 2))) : ℕ) := by
  have hmm : ((m * (m - 1) : ℕ) : ℝ) = (m : ℝ) * (m - 1) := by
    cases m with
    | zero => simp
    | succ m => push_cast [Nat.add_sub_cancel]; ring
  have hmm0 : (0 : ℝ) ≤ (m : ℝ) * (m - 1) := by rw [← hmm]; positivity
  have hq01 : ∀ q : ℝ, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → 0 ≤ q ∧ q ≤ 1 := by
    intro q a b
    have : (Q2 : ℝ) < 2 ^ 30 := by exact_mod_cast h2
    have : (Q2 / 2 ^ 30 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; exact this
    have : (0 : ℝ) ≤ Q1 / 2 ^ 30 := by positivity
    constructor <;> linarith
  have ht : 0 ≤ (2 + f.τ + (f.τ : ℝ)⁻¹) := by positivity
  set h8 : ℝ := ((hh Q1 Q2 : ℚ) : ℝ) ^ 2 / 8 with hh8
  have hh80 : 0 ≤ h8 := by positivity
  have A : ∃ w : ℝ, 0 ≤ w ∧ (∀ q : ℝ, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → ∀ d : ℤ,
        (f.v : ℝ) * ((m : ℝ) * (m - 1) * K2 f.τ q (m - 2) d) ≤ w) ∧
      h8 * w * 2 ^ 80 ≤ (((cl (hh Q1 Q2 ^ 2 / 8 * f.v * (4 * (2 + f.τ + f.τ⁻¹)))) * (m * (m - 1)) : ℕ) : ℝ) := by
    refine ⟨f.v * ((m : ℝ) * (m - 1) * (4 * (2 + f.τ + (f.τ : ℝ)⁻¹))), by positivity, fun q a b d => ?_, ?_⟩
    · obtain ⟨q0, q1⟩ := hq01 q a b
      have := (le_abs_self _).trans (K2_abs' hτ q0 q1 (m - 2) d)
      gcongr
    · have c := cl_ge (hh Q1 Q2 ^ 2 / 8 * f.v * (4 * (2 + f.τ + f.τ⁻¹)))
      rw [Nat.cast_mul, hmm]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right c hmm0)
      rw [hh8]; push_cast; ring
  unfold wOf
  simp only
  split_ifs with hg
  · rw [decide_eq_true_eq] at hg
    rcases min_choice ((mkPar f T tol Q1 Q2 M).wt * (m * (m - 1))) ((((((mkPar f T tol Q1 Q2 M).w5 * X +
      (mkPar f T tol Q1 Q2 M).w4 * 2 ^ 24) * X + (mkPar f T tol Q1 Q2 M).w3 * 2 ^ 48) * (X * X * X * (m * (m - 1)))) >>> 120 + 1))
      with e | e
    · rw [e]; exact A
    rw [e]
    obtain ⟨hx, hx1⟩ := good_x hk hg
    set x : ℝ := X / 2 ^ 24 with hxd
    have hτ1 : 0 ≤ (f.τ : ℝ) - 1 := by linarith
    have htt := tt_nonneg hτ
    refine ⟨f.v * ((m : ℝ) * (m - 1) * (0.2116 * x ^ 5 + (f.τ - 1) * 0.31832 * x ^ 4 + tt f.τ * 0.1411 * x ^ 3)),
      by positivity, fun q a b d => ?_, ?_⟩
    · obtain ⟨q0, q1⟩ := hq01 q a b
      have hx2 : 1 ≤ x ^ 2 * (0.20264 * (q * (1 - q)) * ((m - 2 : ℕ) : ℝ)) := by
        refine hx1.trans (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
        have := klo_le a b
        gcongr
      have := (le_abs_self _).trans (K2_abs hτ q0 q1 (m - 2) d hx hx2)
      gcongr
    · refine le_trans ?_ (shift_ge _ _)
      have c5 := cl_ge (hh Q1 Q2 ^ 2 / 8 * f.v * w5)
      have c4 := cl_ge (hh Q1 Q2 ^ 2 / 8 * f.v * w4 f.τ)
      have c3 := cl_ge (hh Q1 Q2 ^ 2 / 8 * f.v * w3 f.τ)
      have hX : (X : ℝ) = x * 2 ^ 24 := by rw [hxd]; field_simp
      simp only [mkPar]
      rw [Nat.cast_mul, Nat.cast_mul (X * X * X), hmm]
      push_cast; rw [hX]
      have p5 : 0 ≤ x ^ 5 * ((m : ℝ) * (m - 1)) := by positivity
      have p4 : 0 ≤ x ^ 4 * ((m : ℝ) * (m - 1)) := by positivity
      have p3 : 0 ≤ x ^ 3 * ((m : ℝ) * (m - 1)) := by positivity
      have c5' := mul_le_mul_of_nonneg_right c5 p5
      have c4' := mul_le_mul_of_nonneg_right c4 p4
      have c3' := mul_le_mul_of_nonneg_right c3 p3
      generalize ((cl (hh Q1 Q2 ^ 2 / 8 * f.v * w5) : ℕ) : ℝ) = z5 at c5' ⊢
      generalize ((cl (hh Q1 Q2 ^ 2 / 8 * f.v * w4 f.τ) : ℕ) : ℝ) = z4 at c4' ⊢
      generalize ((cl (hh Q1 Q2 ^ 2 / 8 * f.v * w3 f.τ) : ℕ) : ℝ) = z3 at c3' ⊢
      simp only [w5, w4, w3] at c5' c4' c3'
      push_cast at c5' c4' c3'
      have e1 : ((z5 * (x * 2 ^ 24) + z4 * 2 ^ 24) * (x * 2 ^ 24) + z3 * 2 ^ 48) *
          (x * 2 ^ 24 * (x * 2 ^ 24) * (x * 2 ^ 24) * ((m : ℝ) * (m - 1))) / 2 ^ 120 =
          z5 * (x ^ 5 * ((m : ℝ) * (m - 1))) + z4 * (x ^ 4 * ((m : ℝ) * (m - 1))) + z3 * (x ^ 3 * ((m : ℝ) * (m - 1))) := by
        field_simp
      refine le_trans ?_ (le_of_eq (e1.symm.trans (by norm_num)))
      refine le_trans (le_of_eq ?_) (add_le_add (add_le_add c5' c4') c3')
      rw [hh8]; unfold tt; ring
  · exact A

/-- One end of the cell for one `m`. -/
lemma end_sound (hτ : 1 ≤ (f.τ : ℝ)) (hv : 0 ≤ (f.v : ℝ)) (p : Par) (Q : ℕ) (a' e2 e1 e0 : ℚ) (m W VB J δ lo : ℕ) (l : List ℕ)
    (hC0 : p.C0 = ⌊2 * f.v * 2 ^ 20⌋.toNat) (hC1 : p.C1 = cl20 (f.v * f.τ)) (hC2 : p.C2 = cl20 (f.v * f.τ⁻¹))
    (hA : 0 < (mkNode f Q a' e2 e1 e0).A2) {q : ℝ} (hq : q = Q / 2 ^ 30) (h0 : 0 ≤ q) (h1 : q ≤ 1) (hap : Apx q m δ lo l)
    (hVB : ∀ d, 2 ^ 80 * f.v * |Kt f.τ q m d| ≤ VB)
    (h : nodeOK p (mkNode f Q a' e2 e1 e0) m W VB J δ lo l = true) (d : ℤ) :
    ((e2 : ℝ) * m ^ 2 + e1 * m + e0) + W / 2 ^ 80 - J / 2 ^ 80 ≤ PK f.form a' q m d := by
  have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  set n := mkNode f Q a' e2 e1 e0 with hn
  set κ : ℝ := q * (1 - q) with hκ
  set g : ℝ := f.g2 * κ + f.b with hg
  -- the true coefficients
  let c20 : ℝ := a'
  let c11 : ℝ := -2 * a' * q - f.χ * κ
  let c02 : ℝ := a' * q ^ 2 + f.χ * κ * q + g
  let c10 : ℝ := f.Λ + f.χ * κ * f.X0
  let c01 : ℝ := -f.Λ * q - f.χ * κ * q * f.X0 - 2 * g * f.X0 + f.A
  let c00 : ℝ := g * f.X0 ^ 2 - f.A * f.X0
  have b20 : (n.A2 : ℝ) ≤ c20 * 2 ^ 80 ∧ c20 * 2 ^ 80 ≤ n.A2 + 1 := ⟨fl_le _, lt_fl _⟩
  have b11 : (n.F11 : ℝ) ≤ c11 * 2 ^ 80 ∧ c11 * 2 ^ 80 ≤ n.F11 + 1 := by
    have e : c11 = ((-2 * a' * (Q / 2 ^ 30 : ℚ) - f.χ * ((Q / 2 ^ 30 : ℚ) * (1 - (Q / 2 ^ 30 : ℚ))) : ℚ) : ℝ) := by
      simp only [c11, hκ, hq]; push_cast; ring
    rw [e]; exact ⟨fl_le _, lt_fl _⟩
  have b10 : (n.F10 : ℝ) ≤ (c10 - 2 * c20) * 2 ^ 80 ∧ (c10 - 2 * c20) * 2 ^ 80 ≤ n.F10 + 1 := by
    have e : c10 - 2 * c20 = ((f.Λ + f.χ * ((Q / 2 ^ 30 : ℚ) * (1 - (Q / 2 ^ 30 : ℚ))) * f.X0 - 2 * a' : ℚ) : ℝ) := by
      simp only [c10, c20, hκ, hq]; push_cast; ring
    rw [e]; exact ⟨fl_le _, lt_fl _⟩
  have b02 : (n.F02 : ℝ) ≤ (c02 - e2) * 2 ^ 80 := by
    refine (fl_le _).trans (le_of_eq ?_)
    simp only [c02, hg, hκ, hq]; push_cast; ring
  have b01 : (n.F01 : ℝ) ≤ (c01 - c11 - e1) * 2 ^ 80 := by
    refine (fl_le _).trans (le_of_eq ?_)
    simp only [c01, c11, hg, hκ, hq]; push_cast; ring
  have b00 : (n.F00 : ℝ) ≤ (c00 + c20 - c10 - e0) * 2 ^ 80 := by
    refine (fl_le _).trans (le_of_eq ?_)
    simp only [c00, c20, c10, hg, hκ, hq]; push_cast; ring
  have hτ0 : (0 : ℝ) < f.τ := by linarith
  have key := node_sound p n m W VB J δ lo l hA (c20 * 2 ^ 80) ((c11 * m + (c10 - 2 * c20)) * 2 ^ 80)
    (((c02 - e2) * m ^ 2 + (c01 - c11 - e1) * m + (c00 + c20 - c10 - e0)) * 2 ^ 80 + J - W)
    (fun d => 2 ^ 80 * f.v * Kt f.τ q m d) b20.1 b20.2 ?_ ?_ ?_ ?_ ?_ h d
  · have e : c20 * 2 ^ 80 * ((d : ℝ) + 1) ^ 2 + (c11 * m + (c10 - 2 * c20)) * 2 ^ 80 * ((d : ℝ) + 1) +
        (((c02 - e2) * m ^ 2 + (c01 - c11 - e1) * m + (c00 + c20 - c10 - e0)) * 2 ^ 80 + J - W) + 2 ^ 80 * f.v * Kt f.τ q m d
        = 2 ^ 80 * (PK f.form a' q m d - ((e2 : ℝ) * m ^ 2 + e1 * m + e0) + J / 2 ^ 80 - W / 2 ^ 80) := by
      simp only [PK, FQ.form, c20, c11, c02, c10, c01, c00, hg, hκ]; field_simp; ring
    rw [e] at key
    have := (mul_nonneg_iff_of_pos_left (show (0 : ℝ) < 2 ^ 80 by positivity)).mp key
    linarith
  · push_cast; have := mul_le_mul_of_nonneg_right b11.1 hm; linarith [b10.1]
  · push_cast; have := mul_le_mul_of_nonneg_right b11.2 hm; linarith [b10.2]
  · push_cast
    have a1 := mul_le_mul_of_nonneg_right b02 (sq_nonneg (m : ℝ))
    have a2 := mul_le_mul_of_nonneg_right b01 hm
    linarith
  · intro d
    have := hVB d
    have a1 : -(2 ^ 80 * f.v * |Kt f.τ q m d|) ≤ 2 ^ 80 * f.v * Kt f.τ q m d := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le (Kt f.τ q m d)) (show 0 ≤ 2 ^ 80 * (f.v : ℝ) by positivity); linarith
    linarith
  · intro d
    have k0 : (p.C0 : ℝ) ≤ 2 * f.v * 2 ^ 20 := by
      rw [hC0]; refine (floor_toNat ?_).trans (le_of_eq (by push_cast; ring))
      have : 0 ≤ f.v := by exact_mod_cast hv
      positivity
    have k1 : f.v * f.τ * 2 ^ 20 ≤ (p.C1 : ℝ) := by rw [hC1]; refine le_trans (le_of_eq ?_) (cl20_ge _); push_cast; ring
    have k2 : f.v * (f.τ : ℝ)⁻¹ * 2 ^ 20 ≤ (p.C2 : ℝ) := by rw [hC2]; refine le_trans (le_of_eq ?_) (cl20_ge _); push_cast; ring
    have hb : ∀ j, 0 ≤ 2 ^ 60 * bin q m j := fun j => mul_nonneg (by positivity) (bin_nonneg h0 h1 m j)
    have a0 := (abs_le.mp (hap d)).2
    have a1 := (abs_le.mp (hap (d - 1))).1
    have a2 := (abs_le.mp (hap (d + 1))).1
    have s0 := mul_le_mul_of_nonneg_right k0 (hb d)
    have s1 := mul_le_mul_of_nonneg_right k1 (hb (d - 1))
    have s2 := mul_le_mul_of_nonneg_right k2 (hb (d + 1))
    have t0 := mul_le_mul_of_nonneg_left a0 (Nat.cast_nonneg (α := ℝ) p.C0)
    have t1 := mul_le_mul_of_nonneg_left a1 (Nat.cast_nonneg (α := ℝ) p.C1)
    have t2 := mul_le_mul_of_nonneg_left a2 (Nat.cast_nonneg (α := ℝ) p.C2)
    simp only [Kt]
    linarith

end Cell

end FPL.Rows
