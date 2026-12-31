import FPL.Rows.Criterion
import FPL.Rows.Sound4
import FPL.Rows.VecSound

/-!
# 7.2 (checker): the kernel checker with certificates

`cellsK_sound`: the loop over `m` runs on packed numbers (`FPL.Rows.Vec.runV`), and the subdivision of the
`q`-interval and the cut `M` of every cell are read from a certificate instead of being searched for.  A certificate is
not trusted: every value it gives is tested.

`cellK_sound` is the criterion for one cell, `FPL.Rows.valid_on_cell`, applied to what the checker computes: the
test `tailOK` gives its condition (S1), and the loop over `m < M` gives its condition (S2) at the two ends of the cell.
What the proof adds to the criterion is the rounding, always against the row.

S is claimed, not established.
-/

set_option maxRecDepth 20000

namespace FPL.Rows.Dual
open FPL

/-- A subdivision of a cell into halves, with the cut `M` for every part. -/
inductive Cert
  | leaf (M : ℕ)
  | split (l r : Cert)

/-- One cell `[Q₁,Q₂]/2^30` with the cut `M`. -/
def cellK (f : FQ) (T tol : ℚ) (M Q1 Q2 : ℕ) : Bool :=
  signOK f && decide (0 < Q1) && decide (Q1 ≤ Q2) && decide (Q2 < 2 ^ 30) && tailOK f T Q1 Q2 M &&
    Rows.Vec.runV (mkPar f T tol Q1 Q2 M) M

/-- A cell cut as the certificate says. -/
def cellsK (f : FQ) (T tol : ℚ) : Cert → ℕ → ℕ → Bool
  | .leaf M, Q1, Q2 => cellK f T tol M Q1 Q2
  | .split a b, Q1, Q2 => cellsK f T tol a Q1 ((Q1 + Q2) / 2) && cellsK f T tol b ((Q1 + Q2) / 2) Q2

lemma cellK_sound (f : FQ) (T tol : ℚ) (M Q1 Q2 : ℕ) (h : cellK f T tol M Q1 Q2 = true) {q : ℝ}
    (hq1 : (Q1 / 2 ^ 30 : ℝ) ≤ q) (hq2 : q ≤ Q2 / 2 ^ 30) (m : ℕ) (d : ℤ) : (T : ℝ) ≤ f.form.F q m d := by
  unfold cellK at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, signOK] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨ha, hχ⟩, hg⟩, hτ⟩, hv⟩, hJ⟩, hQ0⟩, hQ12⟩, hQ2⟩, htail⟩, hrun⟩ := h
  have ha' : (0 : ℝ) < f.a := by exact_mod_cast ha
  have hχ' : (0 : ℝ) ≤ f.χ := by exact_mod_cast hχ
  have hg' : (0 : ℝ) ≤ f.g2 := by exact_mod_cast hg
  have hτ' : (1 : ℝ) ≤ f.τ := by exact_mod_cast hτ
  have hv' : (0 : ℝ) ≤ f.v := by exact_mod_cast hv
  have hJ' : (0 : ℝ) ≤ f.J := by exact_mod_cast hJ
  have hk := klo_pos hQ0 hQ12 hQ2
  have q10 : (0 : ℝ) < Q1 / 2 ^ 30 := by have : (0 : ℝ) < Q1 := by exact_mod_cast hQ0
                                         positivity
  have q21 : (Q2 / 2 ^ 30 : ℝ) < 1 := by
    have : (Q2 : ℝ) < 2 ^ 30 := by exact_mod_cast hQ2
    rw [div_lt_one (by positivity)]; exact this
  have q12 : (Q1 / 2 ^ 30 : ℝ) ≤ Q2 / 2 ^ 30 := by
    have : (Q1 : ℝ) ≤ Q2 := by exact_mod_cast hQ12
    gcongr
  -- (S1): the test of the tail
  unfold tailOK at htail
  simp only at htail
  generalize nextX (KX Q1 Q2) M (nextX (KX Q1 Q2) M (nextX (KX Q1 Q2) M (2 ^ 28 / (Nat.log2 M + 1)))) = X at htail
  simp only [Bool.and_eq_true, decide_eq_true_eq] at htail
  obtain ⟨⟨⟨⟨t1, t2⟩, t3⟩, t4⟩, t5⟩ := htail
  obtain ⟨hx, hx1⟩ := good_x hk t1
  have t2' : (0 : ℝ) < M - f.X0 := by exact_mod_cast t2
  -- (S2): the two ends of the cell, one node of the loop for each `m < M`
  set D : ℝ := max |1 - 2 * (Q1 / 2 ^ 30 : ℝ)| |1 - 2 * (Q2 / 2 ^ 30 : ℝ)| with hD
  set N : ℝ := ((nuMax f M : ℚ) : ℝ) with hNdef
  have S2 : ∀ m < M, ∃ w : ℝ, 0 ≤ w ∧
      (∀ q : ℝ, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → ∀ d : ℤ,
        (f.form.v : ℝ) * ((m : ℝ) * (m - 1) * K2 f.form.τ q (m - 2) d) ≤ w) ∧
      ∀ q : ℝ, q = Q1 / 2 ^ 30 ∨ q = Q2 / 2 ^ 30 → ∀ d : ℤ,
        (T : ℝ) - f.form.J * (1 - Q2 / 2 ^ 30) ^ m + ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30) ^ 2 / 8 *
            (2 * f.form.a * m ^ 2 + 2 * f.form.χ * N * (D + ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30)) * m + f.form.χ * N + w)
          ≤ PK f.form (f.form.a - ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30) ^ 2 / 8 * f.form.χ * N) q m d := by
    intro m hm
    have hrun := Rows.Vec.runV_run _ _ hrun
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hrun
    obtain ⟨⟨⟨⟨hA1, hA2⟩, hP1⟩, hP2⟩, hloop⟩ := hrun
    refine loop_sound (mkPar f T tol Q1 Q2 M) (Q1 / 2 ^ 30) (Q2 / 2 ^ 30) f.J
      (fun m => m < M → ∃ w : ℝ, 0 ≤ w ∧
        (∀ q : ℝ, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → ∀ d : ℤ,
          (f.form.v : ℝ) * ((m : ℝ) * (m - 1) * K2 f.form.τ q (m - 2) d) ≤ w) ∧
        ∀ q : ℝ, q = Q1 / 2 ^ 30 ∨ q = Q2 / 2 ^ 30 → ∀ d : ℤ,
          (T : ℝ) - f.form.J * (1 - Q2 / 2 ^ 30) ^ m + ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30) ^ 2 / 8 *
              (2 * f.form.a * m ^ 2 + 2 * f.form.χ * N * (D + ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30)) * m + f.form.χ * N + w)
            ≤ PK f.form (f.form.a - ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30) ^ 2 / 8 * f.form.χ * N) q m d)
      hP1 hP2 rfl rfl ?_ M 0 _ _ 0 0 _ 0 _ (apx_init _) (apx_init _) ?_ hloop m (Nat.zero_le _) (by omega) hm
    · clear hloop hm m
      intro m X J δ lo1 l1 lo2 l2 ap1 ap2 hJm n1 n2 hmM
      obtain ⟨w, hw0, hwK, hwW⟩ := wOf_sound f T tol Q1 Q2 M hτ' hv' hk m X hQ0 hQ2
      refine ⟨w, hw0, hwK, ?_⟩
      have e1 := fun d => end_sound f hτ' hv' (mkPar f T tol Q1 Q2 M) Q1 _ _ _ _ m _ _ J δ lo1 l1 rfl rfl rfl hA1 rfl q10.le (by linarith) ap1
        (fun d => uOf_sound f T tol Q1 Q2 M hτ' hv' hk m X d q10.le (by linarith) (klo_le le_rfl q12)) n1 d
      have e2 := fun d => end_sound f hτ' hv' (mkPar f T tol Q1 Q2 M) Q2 _ _ _ _ m _ _ J δ lo2 l2 rfl rfl rfl hA2 rfl (by linarith) q21.le ap2
        (fun d => uOf_sound f T tol Q1 Q2 M hτ' hv' hk m X d (by linarith) q21.le (klo_le q12 le_rfl)) n2 d
      change _ * w * 2 ^ 80 ≤ ((wOf (mkPar f T tol Q1 Q2 M) m X (decide ((mkPar f T tol Q1 Q2 M).Kx ≤ X * X * (m - 2))) : ℕ) : ℝ) at hwW
      generalize ((wOf (mkPar f T tol Q1 Q2 M) m X (decide ((mkPar f T tol Q1 Q2 M).Kx ≤ X * X * (m - 2))) : ℕ) : ℝ) = W at hwW e1 e2
      rw [hh_cast] at hwW
      have hW' : ((Q2 / 2 ^ 30 : ℝ) - Q1 / 2 ^ 30) ^ 2 / 8 * w ≤ W / 2 ^ 80 := by rw [le_div_iff₀ (by positivity)]; exact hwW
      -- the rounded vacancy number is at most `J t^m`
      have vac : (J : ℝ) / 2 ^ 80 ≤ f.form.J * (1 - Q2 / 2 ^ 30) ^ m := by
        change _ ≤ (f.J : ℝ) * _
        rw [div_le_iff₀ (by positivity)]; linarith
      rintro q (rfl | rfl) d
      · have h := e1 d
        push_cast at h
        rw [hh_cast, ← hD, ← hNdef] at h
        refine le_trans ?_ h
        simp only [FQ.form] at vac ⊢; linarith
      · have h := e2 d
        push_cast at h
        rw [hh_cast, ← hD, ← hNdef] at h
        refine le_trans ?_ h
        simp only [FQ.form] at vac ⊢; linarith
    · simp only [mkPar, pow_zero, mul_one]
      refine (floor_toNat (by positivity)).trans (le_of_eq ?_); push_cast; ring
  choose! w hw0 hwK hwS using S2
  refine valid_on_cell f.form ha' hχ' hg' hτ' hv' hJ' q10 q12 q21 hk (fun q a b => klo_le a b) (fun q a b => le_khi a b)
    (M := M) hx hx1 rfl rfl t2' ?_ ?_ ?_ (D := D) (le_max_left _ _) (le_max_right _ _) (N := fun _ => N) (w := w)
    (fun m hm => nuMax_ge f hm.le) hw0 hwK hwS q hq1 hq2 m d
  · simp only [FQ.form]; exact_mod_cast t3
  · simp only [FQ.form]; exact_mod_cast t4
  · have : (T : ℝ) ≤ _ := Rat.cast_le (K := ℝ).mpr t5
    refine this.trans (le_of_eq ?_)
    simp only [FQ.form, u3, u2, u1]; push_cast; ring

lemma cellsK_sound (f : FQ) (T tol : ℚ) : ∀ (c : Cert) (Q1 Q2 : ℕ), cellsK f T tol c Q1 Q2 = true →
    ∀ {q : ℝ}, (Q1 / 2 ^ 30 : ℝ) ≤ q → q ≤ Q2 / 2 ^ 30 → ∀ (m : ℕ) (d : ℤ), (T : ℝ) ≤ f.form.F q m d := by
  intro c
  induction c with
  | leaf M => intro Q1 Q2 h q h1 h2 m d; exact cellK_sound f T tol M Q1 Q2 h h1 h2 m d
  | split a b iha ihb =>
    intro Q1 Q2 h q h1 h2 m d
    simp only [cellsK, Bool.and_eq_true] at h
    rcases le_total q (((Q1 + Q2) / 2 : ℕ) / 2 ^ 30 : ℝ) with hc | hc
    · exact iha _ _ h.1 h1 hc m d
    · exact ihb _ _ h.2 hc h2 m d

/-! ## One theorem for every cell -/

/-- The part of `[Q₁,Q₂]` reached by a path of halves (`false`: lower half). -/
def sub (path : List Bool) (p : ℕ × ℕ) : ℕ × ℕ :=
  path.foldl (fun p b => if b then ((p.1 + p.2) / 2, p.2) else (p.1, (p.1 + p.2) / 2)) p

/-! ## Lists of rows -/

end FPL.Rows.Dual
