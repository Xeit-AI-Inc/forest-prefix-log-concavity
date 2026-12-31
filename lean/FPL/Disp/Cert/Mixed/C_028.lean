import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 028

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c24_0 : Iv := ⟨(0), (1/512), (0), (61/12500), (123/50000), (0), (623833/100000), (77979/12500), (1)⟩
theorem ok_c24_0 : okT P0 I_c24_0 = true := by decide +kernel
theorem w0_c24_0 : (tP1 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k0_c24_0 : check .leaf (tP1 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w1_c24_0 : (tP2 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k1_c24_0 : check .leaf (tP2 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w2_c24_0 : (tP3 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k2_c24_0 : check .leaf (tP3 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem w3_c24_0 : (tP4 P0 I_c24_0 T_c24).wf = true := by decide +kernel
theorem k3_c24_0 : check .leaf (tP4 P0 I_c24_0 T_c24) = true := by decide +kernel
theorem bx_c24_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c24_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  tail_sound ok_c24_0 w0_c24_0 w1_c24_0 w2_c24_0 w3_c24_0 k0_c24_0 k1_c24_0 k2_c24_0 k3_c24_0 M lo hi Y0 he1 x0 x1 hr
def I_c24_1 : Iv := ⟨(1/512), (1/256), (313/100000), (39/4000), (323/50000), (623833/100000), (277259/50000), (116657/20000), (3/1024)⟩
theorem ok_c24_1 : okI P0 I_c24_1 = true := by decide +kernel
theorem w0_c24_1 : (iP1 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k0_c24_1 : check .leaf (iP1 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w1_c24_1 : (iP2 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k1_c24_1 : check .leaf (iP2 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w2_c24_1 : (iP3 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k2_c24_1 : check .leaf (iP3 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem w3_c24_1 : (iP4 P0 I_c24_1 T_c24).wf = true := by decide +kernel
theorem k3_c24_1 : check .leaf (iP4 P0 I_c24_1 T_c24) = true := by decide +kernel
theorem bx_c24_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_1 w0_c24_1 w1_c24_1 w2_c24_1 w3_c24_1 k0_c24_1 k1_c24_1 k2_c24_1 k3_c24_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_2 : Iv := ⟨(1/256), (1/128), (313/50000), (1941/100000), (1287/100000), (277259/50000), (121301/25000), (513971/100000), (3/512)⟩
theorem ok_c24_2 : okI P0 I_c24_2 = true := by decide +kernel
theorem w0_c24_2 : (iP1 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k0_c24_2 : check .leaf (iP1 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w1_c24_2 : (iP2 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k1_c24_2 : check .leaf (iP2 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w2_c24_2 : (iP3 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k2_c24_2 : check .leaf (iP3 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem w3_c24_2 : (iP4 P0 I_c24_2 T_c24).wf = true := by decide +kernel
theorem k3_c24_2 : check .leaf (iP4 P0 I_c24_2 T_c24) = true := by decide +kernel
theorem bx_c24_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_2 w0_c24_2 w1_c24_2 w2_c24_2 w3_c24_2 k0_c24_2 k1_c24_2 k2_c24_2 k3_c24_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_3 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c24_3 : okI P0 I_c24_3 = true := by decide +kernel
theorem w0_c24_3 : (iP1 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k0_c24_3 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w1_c24_3 : (iP2 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k1_c24_3 : check .leaf (iP2 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w2_c24_3 : (iP3 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k2_c24_3 : check .leaf (iP3 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem w3_c24_3 : (iP4 P0 I_c24_3 T_c24).wf = true := by decide +kernel
theorem k3_c24_3 : check .leaf (iP4 P0 I_c24_3 T_c24) = true := by decide +kernel
theorem bx_c24_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_3 w0_c24_3 w1_c24_3 w2_c24_3 w3_c24_3 k0_c24_3 k1_c24_3 k2_c24_3 k3_c24_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_4 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c24_4 : okI P0 I_c24_4 = true := by decide +kernel
theorem w0_c24_4 : (iP1 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k0_c24_4 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w1_c24_4 : (iP2 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k1_c24_4 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w2_c24_4 : (iP3 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k2_c24_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem w3_c24_4 : (iP4 P0 I_c24_4 T_c24).wf = true := by decide +kernel
theorem k3_c24_4 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c24_4 T_c24) = true := by decide +kernel
theorem bx_c24_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_4 w0_c24_4 w1_c24_4 w2_c24_4 w3_c24_4 k0_c24_4 k1_c24_4 k2_c24_4 k3_c24_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c24_5 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c24_5 : okI P0 I_c24_5 = true := by decide +kernel
theorem w0_c24_5 : (iP1 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k0_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w1_c24_5 : (iP2 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k1_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w2_c24_5 : (iP3 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k2_c24_5 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem w3_c24_5 : (iP4 P0 I_c24_5 T_c24).wf = true := by decide +kernel
theorem k3_c24_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c24_5 T_c24) = true := by decide +kernel
theorem bx_c24_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c24.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c24_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c24_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c24.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c24 l Y x w1 w2 :=
  int_sound ok_c24_5 w0_c24_5 w1_c24_5 w2_c24_5 w3_c24_5 k0_c24_5 k1_c24_5 k2_c24_5 k3_c24_5 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
