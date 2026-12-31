import FPL.Disp.Cert.Joint.S1
import FPL.Disp.Cert.Joint.S2
import FPL.Disp.Cert.Joint.S3
import FPL.Disp.Cert.Joint.S4
import FPL.Disp.Cert.Joint.A1
import FPL.Disp.Cert.Joint.A2
import FPL.Disp.Cert.Joint.A3
import FPL.Disp.Cert.Joint.Theta1
import FPL.Disp.Cert.Joint.Theta2

/-!
# 5.6(a): displacement and width for `1/4 ≤ λ ≤ 271/100`

`FPL.Disp.theta_omega`: for every forest with at least one vertex, every `λ` in `[1/4, 271/100]` and every heaviest
independent set `A`,

* `θ ≤ 7/10` on `[1/4, 33/100]`, `13/20` on `[33/100, 7/20]`, `123/200` on `[7/20, 1/2]`, `111/200` on
  `[1/2, 271/100]`;
* `ω ≤ 7/8` for `λ ≤ 1/2` and `ω ≤ 8/5` for `λ ≥ 1/2`;
* hence `θ + ω/5 ≤ 7/8`.

The pieces are closed intervals and overlap at their ends.  The data of the nine pieces are in `FPL/Disp/Cert/Joint/`.

S is claimed, not established.
-/

namespace FPL.Disp
variable {V : Type} [Fintype V]

/-- **[5.6](a) Displacement and width for `1/4 ≤ λ ≤ 271/100`.** For every forest with a vertex and every heaviest
`A`: the four bounds of `θ` on their pieces, the two bounds of `ω`, and `θ + ω/5 ≤ 7/8`. -/
theorem theta_omega (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ}
    (h0 : 1 / 4 ≤ l) (h1 : l ≤ 271 / 100) (A : Finset V) (hA : Heaviest G l A) :
    ((l ≤ 33 / 100 → theta G l A ≤ 7 / 10) ∧ (33 / 100 ≤ l → l ≤ 7 / 20 → theta G l A ≤ 13 / 20) ∧
      (7 / 20 ≤ l → l ≤ 1 / 2 → theta G l A ≤ 123 / 200) ∧ (1 / 2 ≤ l → theta G l A ≤ 111 / 200)) ∧
    ((l ≤ 1 / 2 → omega G l A ≤ 7 / 8) ∧ (1 / 2 ≤ l → omega G l A ≤ 8 / 5)) ∧
    theta G l A + 1 / 5 * omega G l A ≤ 7 / 8 := by
  -- the nine pieces of data, one bound each
  have t1 : l ≤ 1 / 2 → theta G l A ≤ 7 / 10 := fun h => by
    exact_mod_cast Joint.PS1.theta_bound (by linarith) (by linarith) G hG hn A hA
  have t4 : 1 / 2 ≤ l → theta G l A ≤ 111 / 200 := fun h => by
    rcases le_total l 1 with c | c
    · exact_mod_cast Joint.PS2.theta_bound (by linarith) (by linarith) G hG hn A hA
    rcases le_total l (9 / 5) with d | d
    · exact_mod_cast Joint.PS3.theta_bound (by linarith) (by linarith) G hG hn A hA
    · exact_mod_cast Joint.PS4.theta_bound (by linarith) (by linarith) G hG hn A hA
  have o1 : l ≤ 1 / 2 → omega G l A ≤ 7 / 8 := fun h => by
    exact_mod_cast Joint.PA1.omega_bound (by linarith) (by linarith) G hG hn A hA
  have o2 : 1 / 2 ≤ l → omega G l A ≤ 8 / 5 := fun h => by
    rcases le_total l (6 / 5) with c | c
    · exact_mod_cast Joint.PA2.omega_bound (by linarith) (by linarith) G hG hn A hA
    · exact_mod_cast Joint.PA3.omega_bound (by linarith) (by linarith) G hG hn A hA
  refine ⟨⟨fun h => t1 (by linarith), fun a b => Joint.Theta1.theta_bound a b G hG hn A hA,
    fun a b => Joint.Theta2.theta_bound a b G hG hn A hA, t4⟩, ⟨o1, o2⟩, ?_⟩
  rcases le_total l (1 / 2) with c | c
  · have := t1 c; have := o1 c; linarith
  · have := t4 c; have := o2 c; linarith

/-- **[5.6](a), the form the coin step uses:** `θ + ω/5 ≤ 7/8` for `1/4 ≤ λ ≤ 271/100`. -/
theorem joint_fifth (G : SimpleGraph V) (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) {l : ℝ}
    (h0 : 1 / 4 ≤ l) (h1 : l ≤ 271 / 100) (A : Finset V) (hA : Heaviest G l A) :
    theta G l A + 1 / 5 * omega G l A ≤ 7 / 8 :=
  (theta_omega G hG hn h0 h1 A hA).2.2

end FPL.Disp

#print axioms FPL.Disp.theta_omega
#print axioms FPL.Disp.joint_fifth
