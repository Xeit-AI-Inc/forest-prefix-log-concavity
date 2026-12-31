import FPL.Size.RayPoly

/-! The positively cleared J1 (vertical=false) and J2 (vertical=true).
    Both endpoint choices for the factor with price Q are checked. -/
namespace FPL.Size.Ray
section
variable {R : Type} [Add R] [Mul R] [Sub R] (k : ℕ → R)

def hN40 (t c : R) : R :=
  ((((k 25 * c + k 160 * t) * c + k 0 * t * t) * c - k 160 * t * t * t) * c - k 25 * t * t * t * t)

def hD40 (t c : R) : R :=
  ((((k 6 * c + k 96 * t) * c + k 216 * t * t) * c + k 96 * t * t * t) * c + k 6 * t * t * t * t)

def hN41 (t c : R) : R :=
  ((((k 3 * c + k 128 * t) * c + k 108 * t * t) * c - k 192 * t * t * t) * c - k 47 * t * t * t * t)

def hD41 (t c : R) : R :=
  ((((k 0 * c + k 48 * t) * c + k 216 * t * t) * c + k 144 * t * t * t) * c + k 12 * t * t * t * t)

def hN70 (t c : R) : R :=
  (((((((k 363 * c + k 9947 * t) * c + k 48363 * t * t) * c + k 42875 * t * t * t) * c - k 42875 * t * t * t * t) * c - k 48363 * t * t * t * t * t) * c - k 9947 * t * t * t * t * t * t) * c - k 363 * t * t * t * t * t * t * t)

def hD70 (t c : R) : R :=
  (((((((k 70 * c + k 3430 * t) * c + k 30870 * t * t) * c + k 85750 * t * t * t) * c + k 85750 * t * t * t * t) * c + k 30870 * t * t * t * t * t) * c + k 3430 * t * t * t * t * t * t) * c + k 70 * t * t * t * t * t * t * t)

def hN71 (t c : R) : R :=
  (((((((k 10 * c + k 1911 * t) * c + k 18228 * t * t) * c + k 30625 * t * t * t) * c - k 12250 * t * t * t * t) * c - k 30135 * t * t * t * t * t) * c - k 8036 * t * t * t * t * t * t) * c - k 353 * t * t * t * t * t * t * t)

def hD71 (t c : R) : R :=
  (((((((k 0 * c + k 490 * t) * c + k 8820 * t * t) * c + k 36750 * t * t * t) * c + k 49000 * t * t * t * t) * c + k 22050 * t * t * t * t * t) * c + k 2940 * t * t * t * t * t * t) * c + k 70 * t * t * t * t * t * t * t)

def priceA (a b x z : R) : R :=
  ((k 314*b+k 136*a)*z*z+(k 1203*b-k 41*a)*x*z-(k 1585*b+k 42*a)*x*x)*z

def priceB (a b y z : R) : R :=
  (k 243*b-k 24*a)*z*z*z-(k 1799*b+k 262*a)*y*z*z+
  (k 1020*b+k 1214*a)*y*y*z-(k 6203*b+k 1573*a)*y*y*y

def cleared (vertical upper : Bool) (a b t c v d : R) : R :=
  let r := a*t*d
  let s := a*v*c
  let z := b*c*d+r+s
  let x := if vertical then s else r
  let y := if vertical then r else s
  let A := priceA k a b x z
  let B := priceB k a b y z
  let N := if vertical && upper then hN71 k t c else hN70 k t c
  let D := if vertical && upper then hD71 k t c else hD70 k t c
  let H := if vertical || upper then hN41 k (b*c) (b*c+a*t) else hN40 k (b*c) (b*c+a*t)
  let J := if vertical || upper then hD41 k (b*c) (b*c+a*t) else hD40 k (b*c) (b*c+a*t)
  if vertical then B*N*J-A*H*D+k 1000*(a+b)*y*z*z*D*J
  else k 3*(A*N*J-B*H*D)+(a+b)*(k 30*(k 69*a+k 84*b)*t*d-k 2000*z)*z*z*D*J
end

def rect (j u : Bool) (h H l L : ℕ) : Poly :=
  cleared lit j u (lit l+lit L*Y) (lit 100+lit 100*Y)
    (lit h+lit H*X) (lit 1000+lit 1000*X) Z (lit 1+Z)

set_option maxHeartbeats 1500000 in
theorem ereal (j u : Bool) (a b t c v d : Poly) (i l w : ℝ) :
    E i l w (cleared lit j u a b t c v d) =
      cleared Nat.cast j u (E i l w a) (E i l w b) (E i l w t) (E i l w c) (E i l w v) (E i l w d) := by
  cases j <;> cases u <;> simp only [cleared, Bool.true_and, Bool.false_and, Bool.true_or,
    Bool.false_or, Bool.false_eq_true, ite_true, ite_false, priceA, priceB,
    hN40, hD40, hN41, hD41, hN70, hD70, hN71, hD71, eadd, emul, esub, elit]

theorem rectOK {j u : Bool} {h H l L : ℕ} (hp : check (rect j u h H l L) = true)
    {i w v : ℝ} (hi : 0 ≤ i) (hw : 0 ≤ w) (hv : 0 ≤ v) :
    0 ≤ cleared Nat.cast j u ((l:ℝ)+L*w) (100+100*w) (h+H*i) (1000+1000*i) v (1+v) := by
  have he := checked hi hw hv hp
  rw [rect, ereal] at he
  simpa only [eadd, emul, elit, ex, ey, ez, Nat.cast_one, Nat.cast_ofNat] using he

end FPL.Size.Ray
