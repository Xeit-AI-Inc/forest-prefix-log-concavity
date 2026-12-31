import FPL.Disp.Potential
import FPL.Disp.Cert.Low

/-!
# 5.2: displacement at activity at most 1/4

`θ ≤ 1/(1+2λ) + λ/2` for every forest and every activity `0 < λ ≤ 1/4`.  This is 5.1 without labels
(`FPL.Disp.var_le_of_potential`) with one potential on the whole
range: `g⁰ = H = λ/2`; `g(y) = -λ (9/10 + 2τ² - 3λτ)` (`slope`), `τ = y/q`; `ϑ(y) = K/2 - λ (1 - 2τ²)` (`mult`);
`K = 2·K2 = (1+B)/(1+λ)` with `B = 1/(1+2λ) + λ/2`.  The condition at the roots is a square; the condition (E) at a
vertex, for both multipliers, is the one polynomial inequality `FPL.Disp.Low.reduced` (`FPL/Disp/Cert/Low.lean`).

S is claimed, not established.
-/

open Finset
open scoped Classical

namespace FPL.Disp

open Real FPL.Disp.Low FPL.HardCore.Core

/-- The linear coefficient of the potential. -/
noncomputable def slope (l y : ℝ) : ℝ := l * (-(9 / 10) - 2 * (y / qq l) ^ 2 + 3 * l * (y / qq l))

/-- The multiplier of the excess. -/
noncomputable def mult (l y : ℝ) : ℝ := K2 l - l + 2 * l * (y / qq l) ^ 2

variable {l x Y w : ℝ}

lemma two_thirds_le_K2 (hl : 0 < l) (hl1 : l ≤ 1 / 4) : 2 / 3 ≤ K2 l := by
  unfold K2
  have a : 2 / 3 ≤ 1 / (1 + 2 * l) := by rw [le_div_iff₀ (by linarith)]; linarith
  have b : 0 ≤ l / (4 * (1 + l)) := by positivity
  linarith

lemma mult_nonneg (hl : 0 < l) (hl1 : l ≤ 1 / 4) (y : ℝ) : 0 ≤ mult l y := by
  have := two_thirds_le_K2 hl hl1
  have : 0 ≤ 2 * l * (y / qq l) ^ 2 := by positivity
  unfold mult
  linarith

/-! ## `r ≤ η ≤ ρ` -/

lemma rhoY_pos (hl : 0 < l) (Y : ℝ) : 0 < rhoY l Y := mul_pos hl (exp_pos _)

lemma etaY_pos (hl : 0 < l) (Y : ℝ) : 0 < etaY l Y := log_pos (by linarith [rhoY_pos hl Y])

lemma etaY_le_rhoY (hl : 0 < l) (Y : ℝ) : etaY l Y ≤ rhoY l Y := by
  have := log_le_sub_one_of_pos (show 0 < 1 + rhoY l Y by linarith [rhoY_pos hl Y])
  unfold etaY; linarith

lemma rY_le_etaY (hl : 0 < l) (Y : ℝ) : rY l Y ≤ etaY l Y := by
  have h := rhoY_pos hl Y
  have h1 := one_sub_inv_le_log_of_pos (show 0 < 1 + rhoY l Y by linarith)
  have e : 1 - (1 + rhoY l Y)⁻¹ = rY l Y := by
    have : (1 : ℝ) + rhoY l Y ≠ 0 := by positivity
    unfold rY; field_simp; ring
  rwa [e] at h1

lemma xmax_le_qq (hl : 0 < l) (Y : ℝ) : xmax l Y ≤ qq l := by
  have h0 := rhoY_pos hl Y
  have h1 : 0 < rY l Y := div_pos h0 (by linarith)
  have h2 : rY l Y < 1 := (div_lt_one (by linarith)).2 (by linarith)
  have h3 : 0 < l * (1 - rY l Y) := mul_pos hl (by linarith)
  unfold xmax qq
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-! ## The two conditions of 5.1 without labels -/

/-- The condition at a root: at `x = 0` what a child costs is a square. -/
lemma root_ok (hl : 0 < l) (Y z : ℝ) :
    0 ≤ msg (fun _ => l / 2) (slope l) (fun _ => l / 2) 0 (etaY l Y) (rY l Y) z := by
  have h1 := etaY_pos hl Y
  have e : msg (fun _ => l / 2) (slope l) (fun _ => l / 2) 0 (etaY l Y) (rY l Y) z
      = l / (2 * etaY l Y) * ((rY l Y * z - 9 / 10 * etaY l Y) ^ 2 + 19 / 100 * etaY l Y ^ 2) := by
    unfold msg slope
    rw [zero_div]
    field_simp
    ring
  rw [e]
  exact mul_nonneg (div_nonneg hl.le (by positivity)) (by positivity)

/-- The condition (E) at a vertex, for both multipliers. -/
lemma edge_ok (hl : 0 < l) (hl1 : l ≤ 1 / 4) {m : ℝ} (hY : 0 ≤ Y) (hw : Y = 0 → w = 0) (hx : 0 ≤ x)
    (hx' : x ≤ qq l) (hm : m = mult l (pY l x Y) ∨ m = 2 * K2 l - mult l x) :
    msg (fun _ => l / 2) (slope l) (fun _ => l / 2) x (etaY l Y) (rY l Y) (1 - w) ≤
      m * pY l x Y - pY l x Y * (1 - rY l Y) * (1 - w) ^ 2
        + price (fun _ => l / 2) (slope l) (fun _ => l / 2) (pY l x Y) Y w := by
  have q0 : 0 < qq l := qq_pos hl
  -- the letters of `reduced`: `t = x/q`, `E = e^{-Y}`, `N = η/λ`
  set t : ℝ := x / qq l with ht
  have t0 : 0 ≤ t := div_nonneg hx q0.le
  have t1 : t ≤ 1 := (div_le_one q0).2 hx'
  have hxt : x = t * (l / (1 + l)) := by
    rw [ht]; unfold qq; field_simp
  have hr : rY l Y = l * Low.RR l (exp (-Y)) := by
    unfold rY rhoY Low.RR; ring
  have hp : pY l x Y = l * PP l (exp (-Y)) t := by
    unfold pY
    rw [hr, hxt]
    unfold PP Sig Low.RR
    field_simp
  have hs : pY l x Y / qq l = Sig l (exp (-Y)) t := by
    rw [hp]; unfold PP qq; field_simp
  set N : ℝ := etaY l Y / l with hN
  have N1 : Low.RR l (exp (-Y)) ≤ N := by
    rw [hN, le_div_iff₀ hl, mul_comm, ← hr]; exact rY_le_etaY hl Y
  have N2 : N ≤ exp (-Y) := by
    rw [hN, div_le_iff₀ hl, mul_comm]; exact etaY_le_rhoY hl Y
  have heta : etaY l Y = l * N := by rw [hN]; field_simp
  have N0 : 0 < N := div_pos (etaY_pos hl Y) hl
  obtain ⟨side, hside⟩ : ∃ side : Bool, m = cond side (m1 l t) (m0 l (exp (-Y)) t) := by
    rcases hm with rfl | rfl
    · refine ⟨false, ?_⟩
      show K2 l - l + 2 * l * (pY l x Y / qq l) ^ 2 = m0 l (exp (-Y)) t
      rw [hs]; rfl
    · refine ⟨true, ?_⟩
      show 2 * K2 l - (K2 l - l + 2 * l * (x / qq l) ^ 2) = m1 l t
      rw [← ht]; unfold m1; ring
  -- `λ` times `reduced` is the difference of the two sides
  have h := mul_nonneg hl.le (reduced (w := w) hl hl1 t0 t1 hY N1 N2 hw side)
  rw [← hside] at h
  unfold msg price slope
  rw [← ht, hs]
  have e1 : (rY l Y * (1 - w)) ^ 2 / etaY l Y = l * (Low.RR l (exp (-Y)) ^ 2 * (1 - w) ^ 2 / N) := by
    rw [hr, heta]; field_simp
  rw [e1, hp, hr, heta]
  have key : l * (PP l (exp (-Y)) t * m - PP l (exp (-Y)) t * (1 - l * Low.RR l (exp (-Y))) * (1 - w) ^ 2
        + (Y / 2 + (-(9 / 10) - 2 * Sig l (exp (-Y)) t ^ 2 + 3 * l * Sig l (exp (-Y)) t) * w
          + w ^ 2 / (2 * Y))
        - l * (N / 2 + (-(9 / 10) - 2 * t ^ 2 + 3 * l * t) * Low.RR l (exp (-Y)) * (1 - w)
          + Low.RR l (exp (-Y)) ^ 2 * (1 - w) ^ 2 / (2 * N)))
      = (m * (l * PP l (exp (-Y)) t)
          - l * PP l (exp (-Y)) t * (1 - l * Low.RR l (exp (-Y))) * (1 - w) ^ 2
          + (l / 2 * Y + l * (-(9 / 10) - 2 * Sig l (exp (-Y)) t ^ 2 + 3 * l * Sig l (exp (-Y)) t) * w
            + l / 2 * (w ^ 2 / Y)))
        - (l / 2 * (l * N)
          + l * (-(9 / 10) - 2 * t ^ 2 + 3 * l * t) * (l * Low.RR l (exp (-Y)) * (1 - w))
          + l / 2 * (l * (Low.RR l (exp (-Y)) ^ 2 * (1 - w) ^ 2 / N))) := by
    ring
  linarith [key]

/-! ## The bound -/

/-- **[5.2] Displacement at low activity.** For every forest with at least one vertex, every `0 < l ≤ 1/4` and
every heaviest set: `θ ≤ 1/(1+2l) + l/2`. -/
theorem theta_le_low {V : Type} [Fintype V] (G : SimpleGraph V) (hG : G.IsAcyclic)
    (hn : 0 < Fintype.card V) {l : ℝ} (hl : 0 < l) (hl' : l ≤ 1 / 4) (A : Finset V)
    (hA : Heaviest G l A) : theta G l A ≤ 1 / (1 + 2 * l) + l / 2 := by
  have h := var_le_of_potential (fun _ => l / 2) (slope l) (fun _ => l / 2) (mult l) (K := 2 * K2 l) hl
    (fun _ _ _ => by positivity) (fun y _ _ => mult_nonneg hl hl' y) (fun Y z _ => root_ok hl Y z)
    (fun Y x w m hY hw hx hx' hm => edge_ok hl hl' hY hw hx (hx'.trans (xmax_le_qq hl Y)) hm)
    G hG A hA
  have hK : 2 * K2 l = (1 + (1 / (1 + 2 * l) + l / 2)) / (1 + l) := by
    have a : (0 : ℝ) < 1 + 2 * l := by linarith
    have b : (0 : ℝ) < 1 + l := by linarith
    unfold K2; field_simp
    ring
  exact theta_le_of_var_le G hl hn hA (hK ▸ h)

end FPL.Disp

#print axioms FPL.Disp.theta_le_low
