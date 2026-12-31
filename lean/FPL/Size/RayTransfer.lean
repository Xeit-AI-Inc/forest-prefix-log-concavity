import FPL.Size.RayPrice
namespace FPL.Size.Ray
open Real

/- The only sign split is on Q. In J1 it multiplies the subtracted log,
   in J2 the added one. Both rational branches were checked. -/
set_option maxHeartbeats 1250000

theorem transfer (j : Bool) {a b t c v d : ℝ}
    (ha : 0 < a) (hb : 0 < b) (ht : 0 < t) (hc : 0 < c) (hv : 0 ≤ v) (hd : 0 < d)
    (hl : 163/100 ≤ a/b) (hh : t/c ≤ 1)
    (hg : ∀ u, 0 ≤ cleared Nat.cast j u a b t c v d) :
    0 ≤ score j (a/b) (t/c) (v/d) := by
  let r := a*t*d
  let s := a*v*c
  let z := b*c*d+r+s
  have hr : 0 < r := by unfold r; positivity
  have hs : 0 ≤ s := by unfold s; positivity
  have hz : 0 < z := by unfold z; positivity
  have hm : 0 < mass a b z := by unfold mass; positivity
  have htc := div_pos ht hc
  have hw : 0 < b*c+a*t := by positivity
  have hw0 := div_pos (mul_pos hb hc) hw
  have hw1 : b*c/(b*c+a*t) ≤ 1 := (div_le_one hw).2 (le_add_of_nonneg_right (mul_pos ha ht).le)
  have logw : -log (b*c/(b*c+a*t)) = log (1+a/b*(t/c)) := by
    rw [← log_inv, inv_div]
    congr 1; field_simp
  obtain ⟨d0, n0⟩ := bracket70 hc htc hh
  obtain ⟨d1, n1⟩ := bracket71 hc htc hh
  obtain ⟨j0, k0⟩ := bracket40 hw hw0 hw1
  obtain ⟨j1, k1⟩ := bracket41 hw hw0 hw1
  rw [logw] at k0 k1
  have ex : a/b*(t/c)/(1+a/b*(t/c)+a/b*(v/d)) = r/z := by
    rw [div_eq_div_iff (by positivity) hz.ne']; unfold z r s; field_simp
  have ey : a/b*(v/d)/(1+a/b*(t/c)+a/b*(v/d)) = s/z := by
    rw [div_eq_div_iff (by positivity) hz.ne']; unfold z r s; field_simp
  have bd : 0 < b*c*d := by positivity
  have px := Ppos hl (div_nonneg hr.le hz.le) ((div_le_one hz).2 (by unfold z; linarith))
  have py := Ppos hl (div_nonneg hs hz.le) ((div_le_one hz).2 (by unfold z; linarith))
  have f0 := hg false
  have f1 := hg true
  unfold score
  rw [ex,ey]
  cases j
  · simp only [Bool.false_eq_true, ite_false]
    have ax := scaledA a b r z ha hb hz
    have by' := scaledB a b s z ha hb hz
    have add := extra a b t d z ha hb hz
    simp only [cleared, Bool.false_and, Bool.false_or, Bool.false_eq_true, ite_true, ite_false,
      Nat.cast_ofNat] at f0 f1
    rw [ax, by', add] at f0 f1
    rcases le_total 0 (Q (a/b) (s/z)) with hq | hq
    · refine pay hm d0 j1 (mul_le_mul_of_nonneg_left n0 px) (mul_le_mul_of_nonneg_left k1 hq) ?_
      linarith only [f1]
    · refine pay hm d0 j0 (mul_le_mul_of_nonneg_left n0 px) (mul_le_mul_of_nonpos_left k0 hq) ?_
      linarith only [f0]
  · simp only [ite_true]
    have ay := scaledA a b s z ha hb hz
    have bx := scaledB a b r z ha hb hz
    have add := extra' a b r z hz
    simp only [cleared, Bool.true_and, Bool.true_or, Bool.false_eq_true, ite_true, ite_false,
      Nat.cast_ofNat] at f0 f1
    rw [ay, bx, add] at f0 f1
    rcases le_total 0 (Q (a/b) (r/z)) with hq | hq
    · exact pay hm d0 j1 (mul_le_mul_of_nonneg_left n0 hq) (mul_le_mul_of_nonneg_left k1 py) f0
    · exact pay hm d1 j1 (mul_le_mul_of_nonpos_left n1 hq) (mul_le_mul_of_nonneg_left k1 py) f1

end FPL.Size.Ray
