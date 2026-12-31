import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 013

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1b_97 : Iv := ⟨(11/16), (3/4), (16321/20000), (90041/100000), (85913/100000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_c1b_97 : okI P7 I_c1b_97 = true := by decide +kernel
theorem w0_c1b_97 : (iP1 P7 I_c1b_97 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_97 : check .leaf (iP1 P7 I_c1b_97 T_c1b) = true := by decide +kernel
theorem w1_c1b_97 : (iP2 P7 I_c1b_97 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_97 : check .leaf (iP2 P7 I_c1b_97 T_c1b) = true := by decide +kernel
theorem w2_c1b_97 : (iP3 P7 I_c1b_97 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_97 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P7 I_c1b_97 T_c1b) = true := by decide +kernel
theorem w3_c1b_97 : (iP4 P7 I_c1b_97 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_97 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P7 I_c1b_97 T_c1b) = true := by decide +kernel
theorem bx_c1b_97 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_97.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_97.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_97 w0_c1b_97 w1_c1b_97 w2_c1b_97 w3_c1b_97 k0_c1b_97 k1_c1b_97 k2_c1b_97 k3_c1b_97 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_98 : Iv := ⟨(11/16), (23/32), (10621/12500), (1817/2000), (43977/50000), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_c1b_98 : okI P8 I_c1b_98 = true := by decide +kernel
theorem w0_c1b_98 : (iP1 P8 I_c1b_98 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_98 : check .leaf (iP1 P8 I_c1b_98 T_c1b) = true := by decide +kernel
theorem w1_c1b_98 : (iP2 P8 I_c1b_98 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_98 : check .leaf (iP2 P8 I_c1b_98 T_c1b) = true := by decide +kernel
theorem w2_c1b_98 : (iP3 P8 I_c1b_98 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_98 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P8 I_c1b_98 T_c1b) = true := by decide +kernel
theorem w3_c1b_98 : (iP4 P8 I_c1b_98 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_98 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P8 I_c1b_98 T_c1b) = true := by decide +kernel
theorem bx_c1b_98 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_98.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_98.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_98 w0_c1b_98 w1_c1b_98 w2_c1b_98 w3_c1b_98 k0_c1b_98 k1_c1b_98 k2_c1b_98 k3_c1b_98 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_99 : Iv := ⟨(23/32), (3/4), (5471/6250), (23353/25000), (90519/100000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_c1b_99 : okI P8 I_c1b_99 = true := by decide +kernel
theorem w0_c1b_99 : (iP1 P8 I_c1b_99 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_99 : check .leaf (iP1 P8 I_c1b_99 T_c1b) = true := by decide +kernel
theorem w1_c1b_99 : (iP2 P8 I_c1b_99 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_99 : check .leaf (iP2 P8 I_c1b_99 T_c1b) = true := by decide +kernel
theorem w2_c1b_99 : (iP3 P8 I_c1b_99 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_99 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P8 I_c1b_99 T_c1b) = true := by decide +kernel
theorem w3_c1b_99 : (iP4 P8 I_c1b_99 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_99 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P8 I_c1b_99 T_c1b) = true := by decide +kernel
theorem bx_c1b_99 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_99.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_99.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_99 w0_c1b_99 w1_c1b_99 w2_c1b_99 w3_c1b_99 k0_c1b_99 k1_c1b_99 k2_c1b_99 k3_c1b_99 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_100 : Iv := ⟨(5/8), (21/32), (16549/20000), (88611/100000), (85723/100000), (47001/100000), (21061/50000), (4453/10000), (41/64)⟩
theorem ok_c1b_100 : okI P11 I_c1b_100 = true := by decide +kernel
theorem w0_c1b_100 : (iP1 P11 I_c1b_100 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_100 : check .leaf (iP1 P11 I_c1b_100 T_c1b) = true := by decide +kernel
theorem w1_c1b_100 : (iP2 P11 I_c1b_100 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_100 : check .leaf (iP2 P11 I_c1b_100 T_c1b) = true := by decide +kernel
theorem w2_c1b_100 : (iP3 P11 I_c1b_100 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_100 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P11 I_c1b_100 T_c1b) = true := by decide +kernel
theorem w3_c1b_100 : (iP4 P11 I_c1b_100 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_100 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P11 I_c1b_100 T_c1b) = true := by decide +kernel
theorem bx_c1b_100 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_100.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_100.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_100 w0_c1b_100 w1_c1b_100 w2_c1b_100 w3_c1b_100 k0_c1b_100 k1_c1b_100 k2_c1b_100 k3_c1b_100 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_101 : Iv := ⟨(21/32), (11/16), (85521/100000), (22843/25000), (8849/10000), (21061/50000), (3747/10000), (4971/12500), (43/64)⟩
theorem ok_c1b_101 : okI P11 I_c1b_101 = true := by decide +kernel
theorem w0_c1b_101 : (iP1 P11 I_c1b_101 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_101 : check .leaf (iP1 P11 I_c1b_101 T_c1b) = true := by decide +kernel
theorem w1_c1b_101 : (iP2 P11 I_c1b_101 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_101 : check .leaf (iP2 P11 I_c1b_101 T_c1b) = true := by decide +kernel
theorem w2_c1b_101 : (iP3 P11 I_c1b_101 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_101 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P11 I_c1b_101 T_c1b) = true := by decide +kernel
theorem w3_c1b_101 : (iP4 P11 I_c1b_101 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_101 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P11 I_c1b_101 T_c1b) = true := by decide +kernel
theorem bx_c1b_101 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_101.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_101.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_101 w0_c1b_101 w1_c1b_101 w2_c1b_101 w3_c1b_101 k0_c1b_101 k1_c1b_101 k2_c1b_101 k3_c1b_101 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_102 : Iv := ⟨(5/8), (11/16), (85773/100000), (47213/50000), (18039/20000), (47001/100000), (3747/10000), (42121/100000), (21/32)⟩
theorem ok_c1b_102 : okI P12 I_c1b_102 = true := by decide +kernel
theorem w0_c1b_102 : (iP1 P12 I_c1b_102 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_102 : check .leaf (iP1 P12 I_c1b_102 T_c1b) = true := by decide +kernel
theorem w1_c1b_102 : (iP2 P12 I_c1b_102 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_102 : check .leaf (iP2 P12 I_c1b_102 T_c1b) = true := by decide +kernel
theorem w2_c1b_102 : (iP3 P12 I_c1b_102 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_102 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c1b_102 T_c1b) = true := by decide +kernel
theorem w3_c1b_102 : (iP4 P12 I_c1b_102 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_102 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c1b_102 T_c1b) = true := by decide +kernel
theorem bx_c1b_102 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_102.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_102.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_102 w0_c1b_102 w1_c1b_102 w2_c1b_102 w3_c1b_102 k0_c1b_102 k1_c1b_102 k2_c1b_102 k3_c1b_102 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_103 : Iv := ⟨(11/16), (23/32), (88221/100000), (47029/50000), (91183/100000), (3747/10000), (1321/4000), (35221/100000), (45/64)⟩
theorem ok_c1b_103 : okI P11 I_c1b_103 = true := by decide +kernel
theorem w0_c1b_103 : (iP1 P11 I_c1b_103 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_103 : check .leaf (iP1 P11 I_c1b_103 T_c1b) = true := by decide +kernel
theorem w1_c1b_103 : (iP2 P11 I_c1b_103 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_103 : check .leaf (iP2 P11 I_c1b_103 T_c1b) = true := by decide +kernel
theorem w2_c1b_103 : (iP3 P11 I_c1b_103 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_103 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P11 I_c1b_103 T_c1b) = true := by decide +kernel
theorem w3_c1b_103 : (iP4 P11 I_c1b_103 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_103 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_c1b_103 T_c1b) = true := by decide +kernel
theorem bx_c1b_103 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_103.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_103.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_103 w0_c1b_103 w1_c1b_103 w2_c1b_103 w3_c1b_103 k0_c1b_103 k1_c1b_103 k2_c1b_103 k3_c1b_103 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_104 : Iv := ⟨(23/32), (3/4), (1817/2000), (48337/50000), (46903/50000), (1321/4000), (28769/100000), (30873/100000), (47/64)⟩
theorem ok_c1b_104 : okI P11 I_c1b_104 = true := by decide +kernel
theorem w0_c1b_104 : (iP1 P11 I_c1b_104 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_104 : check .leaf (iP1 P11 I_c1b_104 T_c1b) = true := by decide +kernel
theorem w1_c1b_104 : (iP2 P11 I_c1b_104 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_104 : check .leaf (iP2 P11 I_c1b_104 T_c1b) = true := by decide +kernel
theorem w2_c1b_104 : (iP3 P11 I_c1b_104 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_104 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P11 I_c1b_104 T_c1b) = true := by decide +kernel
theorem w3_c1b_104 : (iP4 P11 I_c1b_104 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_104 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P11 I_c1b_104 T_c1b) = true := by decide +kernel
theorem bx_c1b_104 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_104.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_104.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_104 w0_c1b_104 w1_c1b_104 w2_c1b_104 w3_c1b_104 k0_c1b_104 k1_c1b_104 k2_c1b_104 k3_c1b_104 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_105 : Iv := ⟨(11/16), (3/4), (22843/25000), (12479/12500), (95693/100000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_c1b_105 : okI P12 I_c1b_105 = true := by decide +kernel
theorem w0_c1b_105 : (iP1 P12 I_c1b_105 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_105 : check .leaf (iP1 P12 I_c1b_105 T_c1b) = true := by decide +kernel
theorem w1_c1b_105 : (iP2 P12 I_c1b_105 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_105 : check .leaf (iP2 P12 I_c1b_105 T_c1b) = true := by decide +kernel
theorem w2_c1b_105 : (iP3 P12 I_c1b_105 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_105 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P12 I_c1b_105 T_c1b) = true := by decide +kernel
theorem w3_c1b_105 : (iP4 P12 I_c1b_105 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_105 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P12 I_c1b_105 T_c1b) = true := by decide +kernel
theorem bx_c1b_105 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_105.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_105.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_105 w0_c1b_105 w1_c1b_105 w2_c1b_105 w3_c1b_105 k0_c1b_105 k1_c1b_105 k2_c1b_105 k3_c1b_105 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_106 : Iv := ⟨(5/8), (3/4), (88711/100000), (21173/20000), (97657/100000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c1b_106 : okI P4 I_c1b_106 = true := by decide +kernel
theorem w0_c1b_106 : (iP1 P4 I_c1b_106 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_106 : check .leaf (iP1 P4 I_c1b_106 T_c1b) = true := by decide +kernel
theorem w1_c1b_106 : (iP2 P4 I_c1b_106 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_106 : check .leaf (iP2 P4 I_c1b_106 T_c1b) = true := by decide +kernel
theorem w2_c1b_106 : (iP3 P4 I_c1b_106 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_106 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P4 I_c1b_106 T_c1b) = true := by decide +kernel
theorem w3_c1b_106 : (iP4 P4 I_c1b_106 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_106 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P4 I_c1b_106 T_c1b) = true := by decide +kernel
theorem bx_c1b_106 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_106.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_106.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_106 w0_c1b_106 w1_c1b_106 w2_c1b_106 w3_c1b_106 k0_c1b_106 k1_c1b_106 k2_c1b_106 k3_c1b_106 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_107 : Iv := ⟨(3/4), (7/8), (15837/20000), (95767/100000), (87821/100000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c1b_107 : okI P5 I_c1b_107 = true := by decide +kernel
theorem w0_c1b_107 : (iP1 P5 I_c1b_107 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_107 : check .leaf (iP1 P5 I_c1b_107 T_c1b) = true := by decide +kernel
theorem w1_c1b_107 : (iP2 P5 I_c1b_107 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_107 : check .leaf (iP2 P5 I_c1b_107 T_c1b) = true := by decide +kernel
theorem w2_c1b_107 : (iP3 P5 I_c1b_107 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_107 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_107 T_c1b) = true := by decide +kernel
theorem w3_c1b_107 : (iP4 P5 I_c1b_107 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_107 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_107 T_c1b) = true := by decide +kernel
theorem bx_c1b_107 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_107.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_107.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_107 w0_c1b_107 w1_c1b_107 w2_c1b_107 w3_c1b_107 k0_c1b_107 k1_c1b_107 k2_c1b_107 k3_c1b_107 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_108 : Iv := ⟨(3/4), (13/16), (10819/12500), (94869/100000), (45399/50000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_c1b_108 : okI P7 I_c1b_108 = true := by decide +kernel
theorem w0_c1b_108 : (iP1 P7 I_c1b_108 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_108 : check .leaf (iP1 P7 I_c1b_108 T_c1b) = true := by decide +kernel
theorem w1_c1b_108 : (iP2 P7 I_c1b_108 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_108 : check .leaf (iP2 P7 I_c1b_108 T_c1b) = true := by decide +kernel
theorem w2_c1b_108 : (iP3 P7 I_c1b_108 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_108 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P7 I_c1b_108 T_c1b) = true := by decide +kernel
theorem w3_c1b_108 : (iP4 P7 I_c1b_108 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_108 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P7 I_c1b_108 T_c1b) = true := by decide +kernel
theorem bx_c1b_108 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_108.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_108.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_108 w0_c1b_108 w1_c1b_108 w2_c1b_108 w3_c1b_108 k0_c1b_108 k1_c1b_108 k2_c1b_108 k3_c1b_108 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_109 : Iv := ⟨(3/4), (13/16), (90041/100000), (98347/100000), (47141/50000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_c1b_109 : okI P8 I_c1b_109 = true := by decide +kernel
theorem w0_c1b_109 : (iP1 P8 I_c1b_109 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_109 : check .leaf (iP1 P8 I_c1b_109 T_c1b) = true := by decide +kernel
theorem w1_c1b_109 : (iP2 P8 I_c1b_109 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_109 : check .leaf (iP2 P8 I_c1b_109 T_c1b) = true := by decide +kernel
theorem w2_c1b_109 : (iP3 P8 I_c1b_109 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_109 : check (.cut 2 .leaf (.cut 2 (.cut 0 .leaf .leaf) .leaf)) (iP3 P8 I_c1b_109 T_c1b) = true := by decide +kernel
theorem w3_c1b_109 : (iP4 P8 I_c1b_109 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_109 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P8 I_c1b_109 T_c1b) = true := by decide +kernel
theorem bx_c1b_109 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_109.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_109.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_109 w0_c1b_109 w1_c1b_109 w2_c1b_109 w3_c1b_109 k0_c1b_109 k1_c1b_109 k2_c1b_109 k3_c1b_109 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_110 : Iv := ⟨(13/16), (7/8), (18253/20000), (2061/2000), (97333/100000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_c1b_110 : okI P6 I_c1b_110 = true := by decide +kernel
theorem w0_c1b_110 : (iP1 P6 I_c1b_110 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_110 : check .leaf (iP1 P6 I_c1b_110 T_c1b) = true := by decide +kernel
theorem w1_c1b_110 : (iP2 P6 I_c1b_110 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_110 : check .leaf (iP2 P6 I_c1b_110 T_c1b) = true := by decide +kernel
theorem w2_c1b_110 : (iP3 P6 I_c1b_110 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_110 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P6 I_c1b_110 T_c1b) = true := by decide +kernel
theorem w3_c1b_110 : (iP4 P6 I_c1b_110 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_110 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c1b_110 T_c1b) = true := by decide +kernel
theorem bx_c1b_110 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_110.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_110.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_110 w0_c1b_110 w1_c1b_110 w2_c1b_110 w3_c1b_110 k0_c1b_110 k1_c1b_110 k2_c1b_110 k3_c1b_110 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_111 : Iv := ⟨(3/4), (13/16), (23353/25000), (104961/100000), (19871/20000), (28769/100000), (4153/20000), (4937/20000), (25/32)⟩
theorem ok_c1b_111 : okI P3 I_c1b_111 = true := by decide +kernel
theorem w0_c1b_111 : (iP1 P3 I_c1b_111 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_111 : check .leaf (iP1 P3 I_c1b_111 T_c1b) = true := by decide +kernel
theorem w1_c1b_111 : (iP2 P3 I_c1b_111 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_111 : check .leaf (iP2 P3 I_c1b_111 T_c1b) = true := by decide +kernel
theorem w2_c1b_111 : (iP3 P3 I_c1b_111 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_111 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (iP3 P3 I_c1b_111 T_c1b) = true := by decide +kernel
theorem w3_c1b_111 : (iP4 P3 I_c1b_111 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_111 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c1b_111 T_c1b) = true := by decide +kernel
theorem bx_c1b_111 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_111.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_111.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_111 w0_c1b_111 w1_c1b_111 w2_c1b_111 w3_c1b_111 k0_c1b_111 k1_c1b_111 k2_c1b_111 k3_c1b_111 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_112 : Iv := ⟨(13/16), (7/8), (98347/100000), (1373/1250), (5213/5000), (4153/20000), (6677/50000), (16989/100000), (27/32)⟩
theorem ok_c1b_112 : okI P3 I_c1b_112 = true := by decide +kernel
theorem w0_c1b_112 : (iP1 P3 I_c1b_112 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_112 : check .leaf (iP1 P3 I_c1b_112 T_c1b) = true := by decide +kernel
theorem w1_c1b_112 : (iP2 P3 I_c1b_112 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_112 : check .leaf (iP2 P3 I_c1b_112 T_c1b) = true := by decide +kernel
theorem w2_c1b_112 : (iP3 P3 I_c1b_112 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_112 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c1b_112 T_c1b) = true := by decide +kernel
theorem w3_c1b_112 : (iP4 P3 I_c1b_112 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_112 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c1b_112 T_c1b) = true := by decide +kernel
theorem bx_c1b_112 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_112.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_112.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_112 w0_c1b_112 w1_c1b_112 w2_c1b_112 w3_c1b_112 k0_c1b_112 k1_c1b_112 k2_c1b_112 k3_c1b_112 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_113 : Iv := ⟨(3/4), (7/8), (12479/12500), (116197/100000), (108351/100000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c1b_113 : okI P4 I_c1b_113 = true := by decide +kernel
theorem w0_c1b_113 : (iP1 P4 I_c1b_113 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_113 : check .leaf (iP1 P4 I_c1b_113 T_c1b) = true := by decide +kernel
theorem w1_c1b_113 : (iP2 P4 I_c1b_113 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_113 : check .leaf (iP2 P4 I_c1b_113 T_c1b) = true := by decide +kernel
theorem w2_c1b_113 : (iP3 P4 I_c1b_113 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_113 : check (.cut 2 .leaf .leaf) (iP3 P4 I_c1b_113 T_c1b) = true := by decide +kernel
theorem w3_c1b_113 : (iP4 P4 I_c1b_113 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_113 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c1b_113 T_c1b) = true := by decide +kernel
theorem bx_c1b_113 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_113.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_113.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_113 w0_c1b_113 w1_c1b_113 w2_c1b_113 w3_c1b_113 k0_c1b_113 k1_c1b_113 k2_c1b_113 k3_c1b_113 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_114 : Iv := ⟨(7/8), (15/16), (8791/10000), (50037/50000), (47089/50000), (6677/50000), (1291/20000), (9843/100000), (29/32)⟩
theorem ok_c1b_114 : okI P5 I_c1b_114 = true := by decide +kernel
theorem w0_c1b_114 : (iP1 P5 I_c1b_114 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_114 : check .leaf (iP1 P5 I_c1b_114 T_c1b) = true := by decide +kernel
theorem w1_c1b_114 : (iP2 P5 I_c1b_114 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_114 : check .leaf (iP2 P5 I_c1b_114 T_c1b) = true := by decide +kernel
theorem w2_c1b_114 : (iP3 P5 I_c1b_114 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_114 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P5 I_c1b_114 T_c1b) = true := by decide +kernel
theorem w3_c1b_114 : (iP4 P5 I_c1b_114 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_114 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P5 I_c1b_114 T_c1b) = true := by decide +kernel
theorem bx_c1b_114 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_114.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_114.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_114 w0_c1b_114 w1_c1b_114 w2_c1b_114 w3_c1b_114 k0_c1b_114 k1_c1b_114 k2_c1b_114 k3_c1b_114 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_115 : Iv := ⟨(15/16), (1), (92003/100000), (104203/100000), (9829/10000), (1291/20000), (0), (0), (1)⟩
theorem ok_c1b_115 : okI P5 I_c1b_115 = true := by decide +kernel
theorem w0_c1b_115 : (iP1 P5 I_c1b_115 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_115 : check .leaf (iP1 P5 I_c1b_115 T_c1b) = true := by decide +kernel
theorem w1_c1b_115 : (iP2 P5 I_c1b_115 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_115 : check .leaf (iP2 P5 I_c1b_115 T_c1b) = true := by decide +kernel
theorem w2_c1b_115 : (iP3 P5 I_c1b_115 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_115 : check (.cut 2 .leaf .leaf) (iP3 P5 I_c1b_115 T_c1b) = true := by decide +kernel
theorem w3_c1b_115 : (iP4 P5 I_c1b_115 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_115 : check (.cut 2 .leaf .leaf) (iP4 P5 I_c1b_115 T_c1b) = true := by decide +kernel
theorem bx_c1b_115 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_115.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_115.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_115 w0_c1b_115 w1_c1b_115 w2_c1b_115 w3_c1b_115 k0_c1b_115 k1_c1b_115 k2_c1b_115 k3_c1b_115 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_116 : Iv := ⟨(7/8), (15/16), (95767/100000), (53771/50000), (101829/100000), (6677/50000), (1291/20000), (9843/100000), (29/32)⟩
theorem ok_c1b_116 : okI P6 I_c1b_116 = true := by decide +kernel
theorem w0_c1b_116 : (iP1 P6 I_c1b_116 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_116 : check .leaf (iP1 P6 I_c1b_116 T_c1b) = true := by decide +kernel
theorem w1_c1b_116 : (iP2 P6 I_c1b_116 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_116 : check .leaf (iP2 P6 I_c1b_116 T_c1b) = true := by decide +kernel
theorem w2_c1b_116 : (iP3 P6 I_c1b_116 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_116 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c1b_116 T_c1b) = true := by decide +kernel
theorem w3_c1b_116 : (iP4 P6 I_c1b_116 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_116 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c1b_116 T_c1b) = true := by decide +kernel
theorem bx_c1b_116 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_116.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_116.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_116 w0_c1b_116 w1_c1b_116 w2_c1b_116 w3_c1b_116 k0_c1b_116 k1_c1b_116 k2_c1b_116 k3_c1b_116 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_117 : Iv := ⟨(15/16), (1), (50037/50000), (111841/100000), (26533/25000), (1291/20000), (0), (0), (1)⟩
theorem ok_c1b_117 : okI P6 I_c1b_117 = true := by decide +kernel
theorem w0_c1b_117 : (iP1 P6 I_c1b_117 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_117 : check .leaf (iP1 P6 I_c1b_117 T_c1b) = true := by decide +kernel
theorem w1_c1b_117 : (iP2 P6 I_c1b_117 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_117 : check .leaf (iP2 P6 I_c1b_117 T_c1b) = true := by decide +kernel
theorem w2_c1b_117 : (iP3 P6 I_c1b_117 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_117 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P6 I_c1b_117 T_c1b) = true := by decide +kernel
theorem w3_c1b_117 : (iP4 P6 I_c1b_117 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_117 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P6 I_c1b_117 T_c1b) = true := by decide +kernel
theorem bx_c1b_117 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_117.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_117.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_117 w0_c1b_117 w1_c1b_117 w2_c1b_117 w3_c1b_117 k0_c1b_117 k1_c1b_117 k2_c1b_117 k3_c1b_117 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_118 : Iv := ⟨(7/8), (15/16), (2061/2000), (114491/100000), (13617/12500), (6677/50000), (1291/20000), (9843/100000), (29/32)⟩
theorem ok_c1b_118 : okI P3 I_c1b_118 = true := by decide +kernel
theorem w0_c1b_118 : (iP1 P3 I_c1b_118 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_118 : check .leaf (iP1 P3 I_c1b_118 T_c1b) = true := by decide +kernel
theorem w1_c1b_118 : (iP2 P3 I_c1b_118 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_118 : check .leaf (iP2 P3 I_c1b_118 T_c1b) = true := by decide +kernel
theorem w2_c1b_118 : (iP3 P3 I_c1b_118 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_118 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c1b_118 T_c1b) = true := by decide +kernel
theorem w3_c1b_118 : (iP4 P3 I_c1b_118 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_118 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P3 I_c1b_118 T_c1b) = true := by decide +kernel
theorem bx_c1b_118 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_118.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_118.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_118 w0_c1b_118 w1_c1b_118 w2_c1b_118 w3_c1b_118 k0_c1b_118 k1_c1b_118 k2_c1b_118 k3_c1b_118 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_119 : Iv := ⟨(15/16), (1), (53771/50000), (14867/12500), (113403/100000), (1291/20000), (0), (0), (1)⟩
theorem ok_c1b_119 : okI P3 I_c1b_119 = true := by decide +kernel
theorem w0_c1b_119 : (iP1 P3 I_c1b_119 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_119 : check .leaf (iP1 P3 I_c1b_119 T_c1b) = true := by decide +kernel
theorem w1_c1b_119 : (iP2 P3 I_c1b_119 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_119 : check .leaf (iP2 P3 I_c1b_119 T_c1b) = true := by decide +kernel
theorem w2_c1b_119 : (iP3 P3 I_c1b_119 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_119 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P3 I_c1b_119 T_c1b) = true := by decide +kernel
theorem w3_c1b_119 : (iP4 P3 I_c1b_119 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_119 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c1b_119 T_c1b) = true := by decide +kernel
theorem bx_c1b_119 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_119.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_119.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_119 w0_c1b_119 w1_c1b_119 w2_c1b_119 w3_c1b_119 k0_c1b_119 k1_c1b_119 k2_c1b_119 k3_c1b_119 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_120 : Iv := ⟨(7/8), (1), (1373/1250), (125561/100000), (11801/10000), (6677/50000), (0), (0), (1)⟩
theorem ok_c1b_120 : okI P4 I_c1b_120 = true := by decide +kernel
theorem w0_c1b_120 : (iP1 P4 I_c1b_120 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_120 : check .leaf (iP1 P4 I_c1b_120 T_c1b) = true := by decide +kernel
theorem w1_c1b_120 : (iP2 P4 I_c1b_120 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_120 : check .leaf (iP2 P4 I_c1b_120 T_c1b) = true := by decide +kernel
theorem w2_c1b_120 : (iP3 P4 I_c1b_120 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_120 : check (.cut 2 .leaf .leaf) (iP3 P4 I_c1b_120 T_c1b) = true := by decide +kernel
theorem w3_c1b_120 : (iP4 P4 I_c1b_120 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_120 : check (.cut 2 .leaf .leaf) (iP4 P4 I_c1b_120 T_c1b) = true := by decide +kernel
theorem bx_c1b_120 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_120.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_120.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_120 w0_c1b_120 w1_c1b_120 w2_c1b_120 w3_c1b_120 k0_c1b_120 k1_c1b_120 k2_c1b_120 k3_c1b_120 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1z_0 : Iv := ⟨(1), (1), (47967/50000), (104203/100000), (25039/25000), (0), (0), (0), (1)⟩
theorem ok_c1z_0 : okZ P5 I_c1z_0 = true := by decide +kernel
theorem w0_c1z_0 : (zP P5 I_c1z_0 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_0 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (zP P5 I_c1z_0 T_c1z) = true := by decide +kernel
theorem bx_c1z_0 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_0 rfl w0_c1z_0 k0_c1z_0 M lo hi x0 x1 hr
def I_c1z_1 : Iv := ⟨(1), (1), (104203/100000), (21619/20000), (10617/10000), (0), (0), (0), (1)⟩
theorem ok_c1z_1 : okZ P7 I_c1z_1 = true := by decide +kernel
theorem w0_c1z_1 : (zP P7 I_c1z_1 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_1 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (zP P7 I_c1z_1 T_c1z) = true := by decide +kernel
theorem bx_c1z_1 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_1 rfl w0_c1z_1 k0_c1z_1 M lo hi x0 x1 hr
def I_c1z_2 : Iv := ⟨(1), (1), (21619/20000), (111841/100000), (109987/100000), (0), (0), (0), (1)⟩
theorem ok_c1z_2 : okZ P8 I_c1z_2 = true := by decide +kernel
theorem w0_c1z_2 : (zP P8 I_c1z_2 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_2 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (zP P8 I_c1z_2 T_c1z) = true := by decide +kernel
theorem bx_c1z_2 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_2 rfl w0_c1z_2 k0_c1z_2 M lo hi x0 x1 hr
def I_c1z_3 : Iv := ⟨(1), (1), (111841/100000), (115451/100000), (3552/3125), (0), (0), (0), (1)⟩
theorem ok_c1z_3 : okZ P11 I_c1z_3 = true := by decide +kernel
theorem w0_c1z_3 : (zP P11 I_c1z_3 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_3 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) (zP P11 I_c1z_3 T_c1z) = true := by decide +kernel
theorem bx_c1z_3 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P11.lo:ℝ) ≤ l) (hi : l ≤ (P11.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_3 rfl w0_c1z_3 k0_c1z_3 M lo hi x0 x1 hr
def I_c1z_4 : Iv := ⟨(1), (1), (115451/100000), (14867/12500), (11721/10000), (0), (0), (0), (1)⟩
theorem ok_c1z_4 : okZ P12 I_c1z_4 = true := by decide +kernel
theorem w0_c1z_4 : (zP P12 I_c1z_4 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_4 : check (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (zP P12 I_c1z_4 T_c1z) = true := by decide +kernel
theorem bx_c1z_4 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P12.lo:ℝ) ≤ l) (hi : l ≤ (P12.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_4 rfl w0_c1z_4 k0_c1z_4 M lo hi x0 x1 hr
def I_c1z_5 : Iv := ⟨(1), (1), (14867/12500), (125561/100000), (24461/20000), (0), (0), (0), (1)⟩
theorem ok_c1z_5 : okZ P4 I_c1z_5 = true := by decide +kernel
theorem w0_c1z_5 : (zP P4 I_c1z_5 T_c1z).wf = true := by decide +kernel
theorem k0_c1z_5 : check (.cut 2 .leaf .leaf) (zP P4 I_c1z_5 T_c1z) = true := by decide +kernel
theorem bx_c1z_5 {l x : ℝ} (M : MsgOk T_c1z.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l 0) (hr : T_c1z.root = true → x = 0) : Holds Pg T_c1z l 0 x 0 0 :=
  zero_sound ok_c1z_5 rfl w0_c1z_5 k0_c1z_5 M lo hi x0 x1 hr
def I_c20_0 : Iv := ⟨(0), (1/1024), (0), (61/25000), (123/100000), (0), (173287/25000), (346573/50000), (1)⟩
theorem ok_c20_0 : okT P0 I_c20_0 = true := by decide +kernel
theorem w0_c20_0 : (tP1 P0 I_c20_0 T_c20).wf = true := by decide +kernel
theorem k0_c20_0 : check .leaf (tP1 P0 I_c20_0 T_c20) = true := by decide +kernel
theorem w1_c20_0 : (tP2 P0 I_c20_0 T_c20).wf = true := by decide +kernel
theorem k1_c20_0 : check .leaf (tP2 P0 I_c20_0 T_c20) = true := by decide +kernel
theorem w2_c20_0 : (tP3 P0 I_c20_0 T_c20).wf = true := by decide +kernel
theorem k2_c20_0 : check .leaf (tP3 P0 I_c20_0 T_c20) = true := by decide +kernel
theorem w3_c20_0 : (tP4 P0 I_c20_0 T_c20).wf = true := by decide +kernel
theorem k3_c20_0 : check .leaf (tP4 P0 I_c20_0 T_c20) = true := by decide +kernel
theorem bx_c20_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c20_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  tail_sound ok_c20_0 w0_c20_0 w1_c20_0 w2_c20_0 w3_c20_0 k0_c20_0 k1_c20_0 k2_c20_0 k3_c20_0 M lo hi Y0 he1 x0 x1 hr
def I_c20_1 : Iv := ⟨(1/1024), (1/512), (39/25000), (61/12500), (81/25000), (173287/25000), (623833/100000), (3263/500), (3/2048)⟩
theorem ok_c20_1 : okI P0 I_c20_1 = true := by decide +kernel
theorem w0_c20_1 : (iP1 P0 I_c20_1 T_c20).wf = true := by decide +kernel
theorem k0_c20_1 : check .leaf (iP1 P0 I_c20_1 T_c20) = true := by decide +kernel
theorem w1_c20_1 : (iP2 P0 I_c20_1 T_c20).wf = true := by decide +kernel
theorem k1_c20_1 : check .leaf (iP2 P0 I_c20_1 T_c20) = true := by decide +kernel
theorem w2_c20_1 : (iP3 P0 I_c20_1 T_c20).wf = true := by decide +kernel
theorem k2_c20_1 : check .leaf (iP3 P0 I_c20_1 T_c20) = true := by decide +kernel
theorem w3_c20_1 : (iP4 P0 I_c20_1 T_c20).wf = true := by decide +kernel
theorem k3_c20_1 : check .leaf (iP4 P0 I_c20_1 T_c20) = true := by decide +kernel
theorem bx_c20_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_1 w0_c20_1 w1_c20_1 w2_c20_1 w3_c20_1 k0_c20_1 k1_c20_1 k2_c20_1 k3_c20_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_2 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_c20_2 : okI P0 I_c20_2 = true := by decide +kernel
theorem w0_c20_2 : (iP1 P0 I_c20_2 T_c20).wf = true := by decide +kernel
theorem k0_c20_2 : check .leaf (iP1 P0 I_c20_2 T_c20) = true := by decide +kernel
theorem w1_c20_2 : (iP2 P0 I_c20_2 T_c20).wf = true := by decide +kernel
theorem k1_c20_2 : check .leaf (iP2 P0 I_c20_2 T_c20) = true := by decide +kernel
theorem w2_c20_2 : (iP3 P0 I_c20_2 T_c20).wf = true := by decide +kernel
theorem k2_c20_2 : check .leaf (iP3 P0 I_c20_2 T_c20) = true := by decide +kernel
theorem w3_c20_2 : (iP4 P0 I_c20_2 T_c20).wf = true := by decide +kernel
theorem k3_c20_2 : check .leaf (iP4 P0 I_c20_2 T_c20) = true := by decide +kernel
theorem bx_c20_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_2 w0_c20_2 w1_c20_2 w2_c20_2 w3_c20_2 k0_c20_2 k1_c20_2 k2_c20_2 k3_c20_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_3 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_c20_3 : okI P0 I_c20_3 = true := by decide +kernel
theorem w0_c20_3 : (iP1 P0 I_c20_3 T_c20).wf = true := by decide +kernel
theorem k0_c20_3 : check .leaf (iP1 P0 I_c20_3 T_c20) = true := by decide +kernel
theorem w1_c20_3 : (iP2 P0 I_c20_3 T_c20).wf = true := by decide +kernel
theorem k1_c20_3 : check .leaf (iP2 P0 I_c20_3 T_c20) = true := by decide +kernel
theorem w2_c20_3 : (iP3 P0 I_c20_3 T_c20).wf = true := by decide +kernel
theorem k2_c20_3 : check .leaf (iP3 P0 I_c20_3 T_c20) = true := by decide +kernel
theorem w3_c20_3 : (iP4 P0 I_c20_3 T_c20).wf = true := by decide +kernel
theorem k3_c20_3 : check .leaf (iP4 P0 I_c20_3 T_c20) = true := by decide +kernel
theorem bx_c20_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_3 w0_c20_3 w1_c20_3 w2_c20_3 w3_c20_3 k0_c20_3 k1_c20_3 k2_c20_3 k3_c20_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_4 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c20_4 : okI P0 I_c20_4 = true := by decide +kernel
theorem w0_c20_4 : (iP1 P0 I_c20_4 T_c20).wf = true := by decide +kernel
theorem k0_c20_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c20_4 T_c20) = true := by decide +kernel
theorem w1_c20_4 : (iP2 P0 I_c20_4 T_c20).wf = true := by decide +kernel
theorem k1_c20_4 : check .leaf (iP2 P0 I_c20_4 T_c20) = true := by decide +kernel
theorem w2_c20_4 : (iP3 P0 I_c20_4 T_c20).wf = true := by decide +kernel
theorem k2_c20_4 : check .leaf (iP3 P0 I_c20_4 T_c20) = true := by decide +kernel
theorem w3_c20_4 : (iP4 P0 I_c20_4 T_c20).wf = true := by decide +kernel
theorem k3_c20_4 : check .leaf (iP4 P0 I_c20_4 T_c20) = true := by decide +kernel
theorem bx_c20_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_4 w0_c20_4 w1_c20_4 w2_c20_4 w3_c20_4 k0_c20_4 k1_c20_4 k2_c20_4 k3_c20_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c20_5 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c20_5 : okI P0 I_c20_5 = true := by decide +kernel
theorem w0_c20_5 : (iP1 P0 I_c20_5 T_c20).wf = true := by decide +kernel
theorem k0_c20_5 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c20_5 T_c20) = true := by decide +kernel
theorem w1_c20_5 : (iP2 P0 I_c20_5 T_c20).wf = true := by decide +kernel
theorem k1_c20_5 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c20_5 T_c20) = true := by decide +kernel
theorem w2_c20_5 : (iP3 P0 I_c20_5 T_c20).wf = true := by decide +kernel
theorem k2_c20_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c20_5 T_c20) = true := by decide +kernel
theorem w3_c20_5 : (iP4 P0 I_c20_5 T_c20).wf = true := by decide +kernel
theorem k3_c20_5 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c20_5 T_c20) = true := by decide +kernel
theorem bx_c20_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c20.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c20_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c20_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c20.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c20 l Y x w1 w2 :=
  int_sound ok_c20_5 w0_c20_5 w1_c20_5 w2_c20_5 w3_c20_5 k0_c20_5 k1_c20_5 k2_c20_5 k3_c20_5 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
