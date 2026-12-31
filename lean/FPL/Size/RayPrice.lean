import FPL.Size.RayForm
import FPL.Size.RayLog

/-! Return from integer forms to the two log expressions. -/
namespace FPL.Size.Ray
open ForestPrefix Real

noncomputable def P (l x : ℝ) := ((314+136*l)+(1203-41*l)*x-(1585+42*l)*x^2)/(1000*(1+l))
noncomputable def Q (l y : ℝ) := ((243-24*l)-(1799+262*l)*y+(1020+1214*l)*y^2-(6203+1573*l)*y^3)/(1000*(1+l))

noncomputable def score (j : Bool) (l h u : ℝ) :=
  let x := l*h/(1+l*h+l*u)
  let y := l*u/(1+l*h+l*u)
  if j then Q l x * (-log h) - P l y * log (1+l*h) + x
  else P l x * (-log h) - Q l y * log (1+l*h) + ((1+(84/(100*l)-31/100))*x-2/3)

lemma Ppos {l x : ℝ} (hl : 163/100 ≤ l) (hx : 0 ≤ x) (hx' : x ≤ 1) : 0 ≤ P l x := by
  unfold P
  apply div_nonneg _ (by linarith)
  have a := mul_nonneg (show 0 ≤ 314+136*l by linarith) (sub_nonneg.mpr hx')
  have b := mul_nonneg (show 0 ≤ 53*l-68 by linarith) hx
  have c := mul_nonneg (show 0 ≤ 1585+42*l by linarith) (mul_nonneg hx (sub_nonneg.mpr hx'))
  linarith only [a,b,c]

noncomputable def mass (a b z : ℝ) := 1000*(a+b)*z^3

lemma scaledA (a b x z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    priceA Nat.cast a b x z = mass a b z * P (a/b) (x/z) := by
  simp only [priceA, mass, P, Nat.cast_ofNat]
  field_simp
  ring

lemma scaledB (a b y z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    priceB Nat.cast a b y z = mass a b z * Q (a/b) (y/z) := by
  simp only [priceB, mass, Q, Nat.cast_ofNat]
  field_simp
  ring

lemma extra (a b t d z : ℝ) (ha : 0 < a) (hb : 0 < b) (hz : 0 < z) :
    (a+b)*(30*(69*a+84*b)*t*d-2000*z)*z*z =
      3 * mass a b z * ((1+(84/(100*(a/b))-31/100))*(a*t*d/z)-2/3) := by
  unfold mass; field_simp; ring

lemma extra' (a b y z : ℝ) (hz : 0 < z) :
    1000*(a+b)*y*z*z = mass a b z * (y/z) := by
  unfold mass; field_simp

set_option maxHeartbeats 1000000

lemma bracket40 {t c : ℝ} (hc : 0 < c) (h0 : 0 < t/c) (h1 : t/c ≤ 1) :
    0 < hD40 Nat.cast t c ∧ hN40 Nat.cast t c / hD40 Nat.cast t c ≤ -log (t/c) := by
  have H := concreteLogBounds47 _ h0
  have hn : hN40 Nat.cast t c = N40 (t/c) * c^4 := by
    simp only [hN40, N40, row4, Nat.cast_ofNat, Nat.cast_zero]
    field_simp; ring
  have hd : hD40 Nat.cast t c = D40 (t/c) * c^4 := by
    simp only [hD40, D40, row4, Nat.cast_ofNat]
    field_simp
  rw [hn, hd, mul_div_mul_right _ _ (by positivity : c^4 ≠ 0)]
  exact ⟨mul_pos H.1.1 (by positivity), (H.2 h1).1.1⟩

lemma bracket41 {t c : ℝ} (hc : 0 < c) (h0 : 0 < t/c) (h1 : t/c ≤ 1) :
    0 < hD41 Nat.cast t c ∧ -log (t/c) ≤ hN41 Nat.cast t c / hD41 Nat.cast t c := by
  have H := concreteLogBounds47 _ h0
  have hn : hN41 Nat.cast t c = N41 (t/c) * c^4 := by
    simp only [hN41, N41, row4, Nat.cast_ofNat]
    field_simp; ring
  have hd : hD41 Nat.cast t c = D41 (t/c) * c^4 := by
    simp only [hD41, D41, row4, Nat.cast_ofNat, Nat.cast_zero]
    field_simp
  rw [hn, hd, mul_div_mul_right _ _ (by positivity : c^4 ≠ 0)]
  exact ⟨mul_pos H.1.2.1 (by positivity), (H.2 h1).1.2.1⟩

lemma bracket70 {t c : ℝ} (hc : 0 < c) (h0 : 0 < t/c) (h1 : t/c ≤ 1) :
    0 < hD70 Nat.cast t c ∧ hN70 Nat.cast t c / hD70 Nat.cast t c ≤ -log (t/c) := by
  have H := concreteLogBounds47 _ h0
  have hn : hN70 Nat.cast t c = N70 (t/c) * c^7 := by
    simp only [hN70, N70, row7, row4, Nat.cast_ofNat]
    field_simp; ring
  have hd : hD70 Nat.cast t c = D70 (t/c) * c^7 := by
    simp only [hD70, D70, row7, row4, Nat.cast_ofNat]
    field_simp
  rw [hn, hd, mul_div_mul_right _ _ (by positivity : c^7 ≠ 0)]
  exact ⟨mul_pos H.1.2.2.1 (by positivity), (H.2 h1).1.2.2.1⟩

lemma bracket71 {t c : ℝ} (hc : 0 < c) (h0 : 0 < t/c) (h1 : t/c ≤ 1) :
    0 < hD71 Nat.cast t c ∧ -log (t/c) ≤ hN71 Nat.cast t c / hD71 Nat.cast t c := by
  have H := concreteLogBounds47 _ h0
  have hn : hN71 Nat.cast t c = N71 (t/c) * c^7 := by
    simp only [hN71, N71, row7, row4, Nat.cast_ofNat]
    field_simp; ring
  have hd : hD71 Nat.cast t c = D71 (t/c) * c^7 := by
    simp only [hD71, D71, row7, row4, Nat.cast_ofNat, Nat.cast_zero]
    field_simp
  rw [hn, hd, mul_div_mul_right _ _ (by positivity : c^7 ≠ 0)]
  exact ⟨mul_pos H.1.2.2.2 (by positivity), (H.2 h1).1.2.2.2⟩

lemma pay {m p q w n d h j B C : ℝ} (hm : 0 < m) (hd : 0 < d) (hj : 0 < j)
    (hp : p * (n/d) ≤ p*B) (hq : q*C ≤ q*(h/j))
    (ht : 0 ≤ m*p*n*j - m*q*h*d + m*w*d*j) :
    0 ≤ p*B-q*C+w := by
  have eq : (m*d*j)*(p*(n/d)-q*(h/j)+w) = m*p*n*j-m*q*h*d+m*w*d*j := by
    field_simp
  rw [← eq] at ht
  have := nonneg_of_mul_nonneg_right ht (by positivity : 0 < m*d*j)
  linarith only [this, hp, hq]

end FPL.Size.Ray
