import FPL.Vac.Dense.Quad

/-!
# 5.5(c): vacancy at every activity, one formula

`θ(q) = (1-q)(√(1+q²+2q³) - 1 + q)/q` satisfies (H) for every `0 < q < 1`.  It is the exact minimum over `s ≥ 1` of
the slope in `hyp_of_slope` after `log s ≤ (s - 1/s)/2`; the quadratic of `hyp_linear` is then a perfect square.

S is claimed, not established.
-/

namespace FPL.Vac
open Real Finset FPL

noncomputable def rr (q : ℝ) : ℝ := √(1 + q ^ 2 + 2 * q ^ 3)
/-- The closed number `θ(q)`. -/
noncomputable def th (q : ℝ) : ℝ := (1 - q) * (rr q - 1 + q) / q

/-- **(H) for every activity.** -/
theorem hyp_closed {l : ℝ} (hl : 0 < l) : Hyp l (th (qq l)) ∧ 0 ≤ th (qq l) ∧ th (qq l) ≤ 1 - qq l ^ 2 := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  set q := qq l with hqq
  have t0 : 0 < 1 - q := by linarith
  have r2 : rr q ^ 2 = 1 + q ^ 2 + 2 * q ^ 3 := sq_sqrt (by positivity)
  have r1 : 1 ≤ rr q := by unfold rr; rw [one_le_sqrt]; nlinarith [pow_pos q0 2, pow_pos q0 3]
  have rU : rr q ≤ 1 + q ^ 2 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [r2]; nlinarith [sq_nonneg (q * (1 - q))]
  have rV : rr q ≤ 1 + q ^ 2 / 2 + q ^ 3 := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    rw [r2]; nlinarith [sq_nonneg (q ^ 2 / 2 + q ^ 3)]
  set c := (1 - q + q ^ 2 - (1 - q) * rr q) / q ^ 2 with hc
  have hcq : c * q ^ 2 = 1 - q + q ^ 2 - (1 - q) * rr q := by rw [hc]; field_simp
  have e : th q = 1 - c * q := by rw [hc]; unfold th; field_simp; ring
  have q2 : 0 < q ^ 2 := by positivity
  have a1 : q ≤ c := by
    rw [hc, le_div_iff₀ q2]; nlinarith [mul_le_mul_of_nonneg_left rU t0.le]
  have a2 : 1 - q ≤ 2 * c := by
    rw [hc, ← mul_div_assoc, le_div_iff₀ q2]; nlinarith [mul_le_mul_of_nonneg_left rV t0.le, pow_pos q0 4]
  have a3 : (1 - c * (2 - q)) ^ 2 = 2 * (1 - q) * (2 * c - 1 + q) * (c - q) := by
    have key : q ^ 2 * c ^ 2 - 2 * c * (1 - q + q ^ 2) + 1 - 2 * q * (1 - q) ^ 2 = 0 := by
      have h : q ^ 2 * (q ^ 2 * c ^ 2 - 2 * c * (1 - q + q ^ 2) + 1 - 2 * q * (1 - q) ^ 2) = 0 := by
        have : q ^ 2 * (q ^ 2 * c ^ 2 - 2 * c * (1 - q + q ^ 2) + 1 - 2 * q * (1 - q) ^ 2) =
          (c * q ^ 2) ^ 2 - 2 * (c * q ^ 2) * (1 - q + q ^ 2) + q ^ 2 - 2 * q ^ 3 * (1 - q) ^ 2 := by ring
        rw [this, hcq]
        linear_combination (1 - q) ^ 2 * r2
      exact (mul_eq_zero.1 h).resolve_left q2.ne'
    linear_combination key
  refine ⟨by rw [e]; exact hyp_linear hl a1 a2 (Or.inr a3.le), ?_, ?_⟩
  · unfold th; exact div_nonneg (mul_nonneg t0.le (by linarith)) q0.le
  · rw [e]; nlinarith

variable {V : Type} [Fintype V] {G : SimpleGraph V}

/-- **[5.5](c) Vacancy at every activity**, with the closed `θ′ = ϑ(q) = (1-q)(√(1+q²+2q³) - 1 + q)/q`:
`E t^m ≤ exp(-ϑ(q)(1+q)log(1+q)·X - c·N₃)`, `c ≥ 0`.
**Vacancy at every activity**, with the constant per component of 5.4. -/
theorem vacancy_closed (hG : G.IsAcyclic) {l : ℝ} (hl : 0 < l) {A : Finset V} (hA : ClassL G A) :
    ex (hc G l) (fun T => (1 - qq l) ^ mA G A T) ≤
        exp (-(aex (th (qq l)) (qq l) * XA G l A) - cex (th (qq l)) (qq l) * N3 G) ∧ 0 ≤ cex (th (qq l)) (qq l) := by
  obtain ⟨h, h0, h1⟩ := hyp_closed hl
  exact vacancy_exp hG hl hA h0 (h1.trans (by nlinarith [sq_nonneg (qq l)])) h

/-! ## 5.5(b): what the coin step asks of the exponent `a(q)` of 5.5(c)

One lower bound serves both uses: `ϑ(q) ≥ 2(1-q)/(2-q) = 2/(2+λ)` for every activity, the
value of the easy choice `γ = 1/(2-q)` in (E5.10).  With `log(1+q) ≥ 2q/(2+q)` it gives
`a(q) ≥ 4q(1-q²)/(4-q²)`, and from this one function both budgets of 6.3 follow:
`a ≥ (3/5)ℓ + (3/10)κ` for `q ≤ 1/5` (`aex_low`) and `a ≥ ℓ/4 + (3/10)κ` for `1/5 ≤ q ≤ 271/371` (`aex_dense`). -/

/-- (H) itself for `θ' = 2/(2+λ)`, at every activity, with no discriminant: all coefficients of the quadratic are `≥ 0`. -/
theorem hyp_simple {l : ℝ} (hl : 0 < l) : Hyp l (1 - 1 / (2 - qq l) * qq l) := by
  have q0 : 0 < qq l := by unfold qq; positivity
  have q1 : qq l < 1 := by unfold qq; rw [div_lt_one (by linarith)]; linarith
  have p : 0 < 2 - qq l := by linarith
  refine hyp_linear hl ?_ ?_ (Or.inl ?_)
  · rw [le_div_iff₀ p]; nlinarith [sq_nonneg (1 - qq l)]
  · rw [mul_one_div, le_div_iff₀ p]; nlinarith
  · rw [one_div_mul_cancel p.ne']

/-- `2(1-q)/(2-q) ≤ ϑ(q)`: `(2-q)²(1+q²+2q³) - (2-q+q²)² = 2q³(1-q)(3-q)`. -/
lemma th_ge_simple {q : ℝ} (q0 : 0 < q) (q1 : q < 1) : 2 * (1 - q) / (2 - q) ≤ th q := by
  have p : 0 < 2 - q := by linarith
  have t0 : 0 < 1 - q := by linarith
  have key : (2 - q + q ^ 2) / (2 - q) ≤ rr q := by
    refine le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_iff₀ (by positivity)]
    have h : 0 ≤ 2 * q ^ 3 * (1 - q) * (3 - q) :=
      mul_nonneg (mul_nonneg (by positivity) t0.le) (by linarith)
    linear_combination h
  have e : 2 * (1 - q) / (2 - q) = (1 - q) * ((2 - q + q ^ 2) / (2 - q) - 1 + q) / q := by
    field_simp; ring
  rw [e]; unfold th
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) t0.le) q0.le

/-- The one lower bound: `a(q) ≥ 4q(1-q²)/(4-q²)`. -/
lemma aex_ge_simple {q : ℝ} (q0 : 0 < q) (q1 : q < 1) : 4 * q * (1 - q ^ 2) / (4 - q ^ 2) ≤ aex (th q) q := by
  have lo : 2 * q / (q + 2) ≤ log (1 + q) := Real.le_log_one_add_of_nonneg q0.le
  have t0 : 0 < 1 - q := by linarith
  have p : 0 < 2 - q := by linarith
  have d : 0 < 4 - q ^ 2 := by nlinarith
  have e : 4 * q * (1 - q ^ 2) / (4 - q ^ 2) = 2 * (1 - q) / (2 - q) * ((1 + q) * (2 * q / (q + 2))) := by
    rw [show (4 : ℝ) - q ^ 2 = (2 - q) * (q + 2) by ring]
    field_simp; ring
  rw [e]
  exact mul_le_mul (th_ge_simple q0 q1) (mul_le_mul_of_nonneg_left lo (by linarith)) (by positivity)
    ((by positivity : (0 : ℝ) ≤ 2 * (1 - q) / (2 - q)).trans (th_ge_simple q0 q1))

/-- **Low use**: `(3/5)ℓ + (3/10)κ ≤ a(q)` for `q ≤ 1/5`, from `ℓ ≤ q(2-q)/(2(1-q))`. -/
lemma aex_low {q : ℝ} (q0 : 0 < q) (h : q ≤ 1 / 5) :
    3 / 5 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ aex (th q) q := by
  have t0 : 0 < 1 - q := by linarith
  have up : -log (1 - q) ≤ q * (2 - q) / (2 * (1 - q)) := by
    have := log_le_half (z := (1 - q)⁻¹) ((one_le_inv₀ t0).2 (by linarith))
    rw [log_inv, inv_inv] at this
    refine this.trans (le_of_eq ?_)
    field_simp; ring
  refine le_trans ?_ (aex_ge_simple q0 (by linarith))
  have d : 0 < 4 - q ^ 2 := by nlinarith
  have m : 3 / 5 * (q * (2 - q) / (2 * (1 - q))) + 3 / 10 * (q * (1 - q)) ≤ 4 * q * (1 - q ^ 2) / (4 - q ^ 2) := by
    rw [← sub_nonneg]
    have e : 4 * q * (1 - q ^ 2) / (4 - q ^ 2) - (3 / 5 * (q * (2 - q) / (2 * (1 - q))) + 3 / 10 * (q * (1 - q)))
        = q * (4 - 4 * q - 43 * q ^ 2 + 31 * q ^ 3 + 3 * q ^ 4) / (10 * (1 - q) * (4 - q ^ 2)) := by
      field_simp; ring
    rw [e]
    refine div_nonneg (mul_nonneg q0.le ?_) (by positivity)
    nlinarith [mul_nonneg q0.le (sub_nonneg.2 h), pow_nonneg q0.le 3, pow_nonneg q0.le 4]
  linarith

/-- `F(q) = 4q(1-q²)/(4-q²) + log(1-q)/4 - (3/10)q(1-q)`, written with `4q(1-q²)/(4-q²) = 4q - 12q/(4-q²)`. -/
noncomputable def Fq (q : ℝ) : ℝ := 4 * q - 12 * q / (4 - q ^ 2) + log (1 - q) / 4 - 3 / 10 * (q * (1 - q))

lemma Fq_concave {a b : ℝ} (ha : 1 / 5 ≤ a) (hb : b < 1) : ConcaveOn ℝ (Set.Icc a b) Fq := by
  have d1 : ∀ q : ℝ, 0 ≤ q → q < 1 → HasDerivAt Fq
      (4 - 12 * (4 + q ^ 2) / (4 - q ^ 2) ^ 2 - 1 / (4 * (1 - q)) - 3 / 10 * (1 - 2 * q)) q := by
    intro q h0 h1
    have m : (1 : ℝ) - q ≠ 0 := by linarith
    have n : (4 : ℝ) - q ^ 2 ≠ 0 := by nlinarith
    have w : HasDerivAt (fun q : ℝ => 1 - q) (-1) q := (hasDerivAt_id q).const_sub 1
    have z : HasDerivAt (fun q : ℝ => 4 - q ^ 2) (-(2 * q)) q := by
      simpa using ((hasDerivAt_id q).pow 2).const_sub 4
    have i4 : HasDerivAt (fun q : ℝ => 4 * q) 4 q := by simpa using (hasDerivAt_id q).const_mul 4
    have i12 : HasDerivAt (fun q : ℝ => 12 * q) 12 q := by simpa using (hasDerivAt_id q).const_mul 12
    have k : HasDerivAt (fun q : ℝ => q * (1 - q)) (1 * (1 - q) + q * -1) q := (hasDerivAt_id q).mul w
    refine (((i4.sub (i12.div z n)).add ((w.log m).div_const 4)).sub (k.const_mul (3 / 10))).congr_deriv ?_
    field_simp; ring
  have d2 : ∀ q : ℝ, 0 ≤ q → q < 1 → HasDerivAt
      (fun q : ℝ => 4 - 12 * (4 + q ^ 2) / (4 - q ^ 2) ^ 2 - 1 / (4 * (1 - q)) - 3 / 10 * (1 - 2 * q))
      (3 / 5 - 24 * q * (12 + q ^ 2) / (4 - q ^ 2) ^ 3 - 1 / (4 * (1 - q) ^ 2)) q := by
    intro q h0 h1
    have m : (1 : ℝ) - q ≠ 0 := by linarith
    have n : (4 : ℝ) - q ^ 2 ≠ 0 := by nlinarith
    have w : HasDerivAt (fun q : ℝ => 4 * (1 - q)) (4 * -1) q := ((hasDerivAt_id q).const_sub 1).const_mul 4
    have z : HasDerivAt (fun q : ℝ => 4 - q ^ 2) (-(2 * q)) q := by
      simpa using ((hasDerivAt_id q).pow 2).const_sub 4
    have z2 : HasDerivAt (fun q : ℝ => (4 - q ^ 2) ^ 2) (2 * (4 - q ^ 2) * -(2 * q)) q := by
      have h := z.mul z
      refine (h.congr_deriv (by ring)).congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => ?_)
      simp only [Pi.mul_apply]; ring
    have u : HasDerivAt (fun q : ℝ => 12 * (4 + q ^ 2)) (12 * (2 * q)) q := by
      simpa using (((hasDerivAt_id q).pow 2).const_add 4).const_mul 12
    have y : HasDerivAt (fun q : ℝ => 3 / 10 * (1 - 2 * q)) (3 / 10 * -2) q := by
      simpa using (((hasDerivAt_id q).const_mul 2).const_sub 1).const_mul (3 / 10 : ℝ)
    have m4 : 4 * (1 - q) ≠ 0 := mul_ne_zero (by norm_num) m
    refine ((((u.div z2 (pow_ne_zero 2 n)).const_sub 4).sub ((hasDerivAt_const q (1 : ℝ)).div w m4)).sub y).congr_deriv ?_
    field_simp; ring
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc a b)
    (f' := fun q => 4 - 12 * (4 + q ^ 2) / (4 - q ^ 2) ^ 2 - 1 / (4 * (1 - q)) - 3 / 10 * (1 - 2 * q))
    (f'' := fun q => 3 / 5 - 24 * q * (12 + q ^ 2) / (4 - q ^ 2) ^ 3 - 1 / (4 * (1 - q) ^ 2))
    (fun q hq => (d1 q (by linarith [hq.1]) (hq.2.trans_lt hb)).continuousAt.continuousWithinAt)
    (fun q hq => ?_) (fun q hq => ?_) (fun q hq => ?_)
  · have h := interior_subset hq
    exact (d1 q (by linarith [h.1]) (h.2.trans_lt hb)).hasDerivWithinAt
  · have h := interior_subset hq
    exact (d2 q (by linarith [h.1]) (h.2.trans_lt hb)).hasDerivWithinAt
  · have h := interior_subset hq
    have q0 : 1 / 5 ≤ q := ha.trans h.1
    have q1 : q < 1 := h.2.trans_lt hb
    have t0 : 0 < 1 - q := by linarith
    have n : 0 < 4 - q ^ 2 := by nlinarith
    have a1 : 9 / 2 * q ≤ 24 * q * (12 + q ^ 2) / (4 - q ^ 2) ^ 3 := by
      rw [le_div_iff₀ (by positivity)]
      have c : (4 - q ^ 2) ^ 3 ≤ 4 ^ 3 := pow_le_pow_left₀ n.le (by nlinarith) 3
      nlinarith [mul_le_mul_of_nonneg_left c (by linarith : 0 ≤ 9 / 2 * q), pow_nonneg (by linarith : 0 ≤ q) 3]
    have a2 : 0 ≤ 1 / (4 * (1 - q) ^ 2) := by positivity
    linarith

lemma Fq_nonneg {q : ℝ} (h1 : 1 / 5 ≤ q) (h2 : q ≤ 271 / 371) : 0 ≤ Fq q := by
  have L : 0 ≤ Fq (1 / 5) := by
    have b : log ((1 + 1 / 9) / (1 - 1 / 9)) ≤ (224 : ℝ) / 1000 :=
      log_upper (by norm_num) (by norm_num) 3 (by norm_num [Finset.sum_range_succ])
    rw [show ((1 : ℝ) + 1 / 9) / (1 - 1 / 9) = (1 - 1 / 5)⁻¹ by norm_num, log_inv] at b
    unfold Fq; linarith
  have Rr : 0 ≤ Fq (271 / 371) := by
    have b : log ((1 + 271 / 471) / (1 - 271 / 471)) ≤ (13112 : ℝ) / 10000 :=
      log_upper (by norm_num) (by norm_num) 9 (by norm_num [Finset.sum_range_succ])
    rw [show ((1 : ℝ) + 271 / 471) / (1 - 271 / 471) = (1 - 271 / 371)⁻¹ by norm_num, log_inv] at b
    unfold Fq; linarith
  exact le_trans (le_min L Rr) ((Fq_concave (a := 1 / 5) (b := 271 / 371) le_rfl (by norm_num)).min_le_of_mem_Icc
    (x := 1 / 5) (y := 271 / 371) ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ ⟨h1, h2⟩)

/-- **Dense use**: `ℓ/4 + (3/10)κ ≤ a(q)` for `1/5 ≤ q ≤ 271/371`. -/
lemma aex_dense {q : ℝ} (h1 : 1 / 5 ≤ q) (h2 : q ≤ 271 / 371) :
    1 / 4 * -log (1 - q) + 3 / 10 * (q * (1 - q)) ≤ aex (th q) q := by
  refine le_trans ?_ (aex_ge_simple (by linarith) (by linarith))
  have h := Fq_nonneg h1 h2
  have d : (4 : ℝ) - q ^ 2 ≠ 0 := by nlinarith
  have e : 4 * q * (1 - q ^ 2) / (4 - q ^ 2) = 4 * q - 12 * q / (4 - q ^ 2) := by field_simp; ring
  rw [e]; unfold Fq at h; linarith

/-- **Case 5 with `V ≥ 40`** (8.C(i)): the coin step 6.4 (dense) with the vacancy bound 5.5(c) and 5.5(b).  It needs
the size bound `λ ≤ 271/100` and `θ + ω/5 ≤ 7/8`, and no table. -/
theorem large_dense {k : ℕ} {l : ℝ} {A : Finset V} (S : Sit G k l A) (h4 : 1 / 4 ≤ l)
    (h5 : l ≤ 271 / 100) (hV : 40 ≤ VA G l A) (hj : theta G l A + 1 / 5 * omega G l A ≤ 7 / 8) :
    cnt G (k - 1) * cnt G (k + 1) < cnt G k ^ 2 := by
  obtain ⟨a, b⟩ := q_range h4 h5
  obtain ⟨vac, c0⟩ := vacancy_closed S.ac S.l0 S.cls
  refine S.crit (Coin.pK_pos_dense_one S.pair (B := 7 / 8) (a := aex (th (qq l)) (qq l)) hV ?_ le_rfl
    (vac.trans (exp_le_exp.2 ?_)) (aex_dense a b))
  · have hVe : qq l * (1 - qq l) * pX (hc G l) (mA G A) = VA G l A := rfl
    rw [S.pe2_eq, S.varm_eq, hVe]
    have e : qq l * (1 - qq l) / 5 * (omega G l A * XA G l A) = 1 / 5 * omega G l A * VA G l A := by
      rw [← hVe]; change _ = 1 / 5 * omega G l A * (qq l * (1 - qq l) * XA G l A); ring
    rw [e, ← add_mul]
    exact mul_le_mul_of_nonneg_right hj S.V_pos.le
  · have := mul_nonneg c0 (show (0 : ℝ) ≤ (N3 G : ℝ) from Nat.cast_nonneg _)
    change _ ≤ -(aex (th (qq l)) (qq l) * XA G l A)
    linarith

end FPL.Vac
/-! ## 5.5(c) -/

#print axioms FPL.Vac.hyp_closed
#print axioms FPL.Vac.vacancy_closed
#print axioms FPL.Vac.hyp_simple
#print axioms FPL.Vac.th_ge_simple
#print axioms FPL.Vac.aex_low
#print axioms FPL.Vac.aex_dense
#print axioms FPL.Vac.large_dense
