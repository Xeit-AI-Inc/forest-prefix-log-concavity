import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 000

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_c1a_0 : okT P0 I_c1a_0 = true := by decide +kernel
theorem w0_c1a_0 : (tP1 P0 I_c1a_0 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_0 : check .leaf (tP1 P0 I_c1a_0 T_c1a) = true := by decide +kernel
theorem w1_c1a_0 : (tP2 P0 I_c1a_0 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_0 : check .leaf (tP2 P0 I_c1a_0 T_c1a) = true := by decide +kernel
theorem w2_c1a_0 : (tP3 P0 I_c1a_0 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_0 : check .leaf (tP3 P0 I_c1a_0 T_c1a) = true := by decide +kernel
theorem w3_c1a_0 : (tP4 P0 I_c1a_0 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_0 : check .leaf (tP4 P0 I_c1a_0 T_c1a) = true := by decide +kernel
theorem bx_c1a_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c1a_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  tail_sound ok_c1a_0 w0_c1a_0 w1_c1a_0 w2_c1a_0 w3_c1a_0 k0_c1a_0 k1_c1a_0 k2_c1a_0 k3_c1a_0 M lo hi Y0 he1 x0 x1 hr
def I_c1a_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c1a_1 : okI P0 I_c1a_1 = true := by decide +kernel
theorem w0_c1a_1 : (iP1 P0 I_c1a_1 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_1 : check .leaf (iP1 P0 I_c1a_1 T_c1a) = true := by decide +kernel
theorem w1_c1a_1 : (iP2 P0 I_c1a_1 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_1 : check .leaf (iP2 P0 I_c1a_1 T_c1a) = true := by decide +kernel
theorem w2_c1a_1 : (iP3 P0 I_c1a_1 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_1 : check .leaf (iP3 P0 I_c1a_1 T_c1a) = true := by decide +kernel
theorem w3_c1a_1 : (iP4 P0 I_c1a_1 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_1 : check .leaf (iP4 P0 I_c1a_1 T_c1a) = true := by decide +kernel
theorem bx_c1a_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_1 w0_c1a_1 w1_c1a_1 w2_c1a_1 w3_c1a_1 k0_c1a_1 k1_c1a_1 k2_c1a_1 k3_c1a_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c1a_2 : okI P0 I_c1a_2 = true := by decide +kernel
theorem w0_c1a_2 : (iP1 P0 I_c1a_2 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_2 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c1a_2 T_c1a) = true := by decide +kernel
theorem w1_c1a_2 : (iP2 P0 I_c1a_2 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_2 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c1a_2 T_c1a) = true := by decide +kernel
theorem w2_c1a_2 : (iP3 P0 I_c1a_2 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_2 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1a_2 T_c1a) = true := by decide +kernel
theorem w3_c1a_2 : (iP4 P0 I_c1a_2 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_2 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c1a_2 T_c1a) = true := by decide +kernel
theorem bx_c1a_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_2 w0_c1a_2 w1_c1a_2 w2_c1a_2 w3_c1a_2 k0_c1a_2 k1_c1a_2 k2_c1a_2 k3_c1a_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_3 : Iv := ⟨(1/32), (3/64), (1227/25000), (11123/100000), (1613/20000), (173287/50000), (76507/25000), (324259/100000), (5/128)⟩
theorem ok_c1a_3 : okI P0 I_c1a_3 = true := by decide +kernel
theorem w0_c1a_3 : (iP1 P0 I_c1a_3 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c1a_3 T_c1a) = true := by decide +kernel
theorem w1_c1a_3 : (iP2 P0 I_c1a_3 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_3 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c1a_3 T_c1a) = true := by decide +kernel
theorem w2_c1a_3 : (iP3 P0 I_c1a_3 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_3 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1a_3 T_c1a) = true := by decide +kernel
theorem w3_c1a_3 : (iP4 P0 I_c1a_3 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_3 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c1a_3 T_c1a) = true := by decide +kernel
theorem bx_c1a_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_3 w0_c1a_3 w1_c1a_3 w2_c1a_3 w3_c1a_3 k0_c1a_3 k1_c1a_3 k2_c1a_3 k3_c1a_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_4 : Iv := ⟨(3/64), (1/16), (291/4000), (3643/25000), (10991/100000), (76507/25000), (13863/5000), (290611/100000), (7/128)⟩
theorem ok_c1a_4 : okI P0 I_c1a_4 = true := by decide +kernel
theorem w0_c1a_4 : (iP1 P0 I_c1a_4 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c1a_4 T_c1a) = true := by decide +kernel
theorem w1_c1a_4 : (iP2 P0 I_c1a_4 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c1a_4 T_c1a) = true := by decide +kernel
theorem w2_c1a_4 : (iP3 P0 I_c1a_4 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_4 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1a_4 T_c1a) = true := by decide +kernel
theorem w3_c1a_4 : (iP4 P0 I_c1a_4 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_c1a_4 T_c1a) = true := by decide +kernel
theorem bx_c1a_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_4 w0_c1a_4 w1_c1a_4 w2_c1a_4 w3_c1a_4 k0_c1a_4 k1_c1a_4 k2_c1a_4 k3_c1a_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_5 : Iv := ⟨(1/16), (9/128), (9587/100000), (4063/25000), (12977/100000), (13863/5000), (265481/100000), (67799/25000), (17/256)⟩
theorem ok_c1a_5 : okI P0 I_c1a_5 = true := by decide +kernel
theorem w0_c1a_5 : (iP1 P0 I_c1a_5 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c1a_5 T_c1a) = true := by decide +kernel
theorem w1_c1a_5 : (iP2 P0 I_c1a_5 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c1a_5 T_c1a) = true := by decide +kernel
theorem w2_c1a_5 : (iP3 P0 I_c1a_5 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c1a_5 T_c1a) = true := by decide +kernel
theorem w3_c1a_5 : (iP4 P0 I_c1a_5 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_c1a_5 T_c1a) = true := by decide +kernel
theorem bx_c1a_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_5 w0_c1a_5 w1_c1a_5 w2_c1a_5 w3_c1a_5 k0_c1a_5 k1_c1a_5 k2_c1a_5 k3_c1a_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_6 : Iv := ⟨(9/128), (5/64), (10723/100000), (7461/50000), (6423/50000), (265481/100000), (50989/20000), (260073/100000), (19/256)⟩
theorem ok_c1a_6 : okI P1 I_c1a_6 = true := by decide +kernel
theorem w0_c1a_6 : (iP1 P1 I_c1a_6 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_6 : check (.cut 2 .leaf .leaf) (iP1 P1 I_c1a_6 T_c1a) = true := by decide +kernel
theorem w1_c1a_6 : (iP2 P1 I_c1a_6 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_6 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_6 T_c1a) = true := by decide +kernel
theorem w2_c1a_6 : (iP3 P1 I_c1a_6 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_6 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_6 T_c1a) = true := by decide +kernel
theorem w3_c1a_6 : (iP4 P1 I_c1a_6 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_6 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c1a_6 T_c1a) = true := by decide +kernel
theorem bx_c1a_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_6 w0_c1a_6 w1_c1a_6 w2_c1a_6 w3_c1a_6 k0_c1a_6 k1_c1a_6 k2_c1a_6 k3_c1a_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_7 : Iv := ⟨(9/128), (19/256), (6763/50000), (8541/50000), (15321/100000), (265481/100000), (10403/4000), (13137/5000), (37/512)⟩
theorem ok_c1a_7 : okI P2 I_c1a_7 = true := by decide +kernel
theorem w0_c1a_7 : (iP1 P2 I_c1a_7 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1a_7 T_c1a) = true := by decide +kernel
theorem w1_c1a_7 : (iP2 P2 I_c1a_7 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1a_7 T_c1a) = true := by decide +kernel
theorem w2_c1a_7 : (iP3 P2 I_c1a_7 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_c1a_7 T_c1a) = true := by decide +kernel
theorem w3_c1a_7 : (iP4 P2 I_c1a_7 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_7 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P2 I_c1a_7 T_c1a) = true := by decide +kernel
theorem bx_c1a_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_7 w0_c1a_7 w1_c1a_7 w2_c1a_7 w3_c1a_7 k0_c1a_7 k1_c1a_7 k2_c1a_7 k3_c1a_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_8 : Iv := ⟨(19/256), (5/64), (14227/100000), (3581/20000), (4021/25000), (10403/4000), (50989/20000), (64369/25000), (39/512)⟩
theorem ok_c1a_8 : okI P2 I_c1a_8 = true := by decide +kernel
theorem w0_c1a_8 : (iP1 P2 I_c1a_8 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1a_8 T_c1a) = true := by decide +kernel
theorem w1_c1a_8 : (iP2 P2 I_c1a_8 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1a_8 T_c1a) = true := by decide +kernel
theorem w2_c1a_8 : (iP3 P2 I_c1a_8 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_c1a_8 T_c1a) = true := by decide +kernel
theorem w3_c1a_8 : (iP4 P2 I_c1a_8 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_c1a_8 T_c1a) = true := by decide +kernel
theorem bx_c1a_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_8 w0_c1a_8 w1_c1a_8 w2_c1a_8 w3_c1a_8 k0_c1a_8 k1_c1a_8 k2_c1a_8 k3_c1a_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_9 : Iv := ⟨(5/64), (11/128), (11847/100000), (16299/100000), (14099/100000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_c1a_9 : okI P1 I_c1a_9 = true := by decide +kernel
theorem w0_c1a_9 : (iP1 P1 I_c1a_9 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1a_9 T_c1a) = true := by decide +kernel
theorem w1_c1a_9 : (iP2 P1 I_c1a_9 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_9 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_9 T_c1a) = true := by decide +kernel
theorem w2_c1a_9 : (iP3 P1 I_c1a_9 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_9 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_9 T_c1a) = true := by decide +kernel
theorem w3_c1a_9 : (iP4 P1 I_c1a_9 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_9 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c1a_9 T_c1a) = true := by decide +kernel
theorem bx_c1a_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_9 w0_c1a_9 w1_c1a_9 w2_c1a_9 w3_c1a_9 k0_c1a_9 k1_c1a_9 k2_c1a_9 k3_c1a_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_10 : Iv := ⟨(5/64), (21/256), (7461/50000), (17179/100000), (16059/100000), (50989/20000), (125033/50000), (10099/4000), (41/512)⟩
theorem ok_c1a_10 : okI P3 I_c1a_10 = true := by decide +kernel
theorem w0_c1a_10 : (iP1 P3 I_c1a_10 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_10 T_c1a) = true := by decide +kernel
theorem w1_c1a_10 : (iP2 P3 I_c1a_10 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_10 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_10 T_c1a) = true := by decide +kernel
theorem w2_c1a_10 : (iP3 P3 I_c1a_10 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_10 : check (.cut 2 .leaf .leaf) (iP3 P3 I_c1a_10 T_c1a) = true := by decide +kernel
theorem w3_c1a_10 : (iP4 P3 I_c1a_10 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_10 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c1a_10 T_c1a) = true := by decide +kernel
theorem bx_c1a_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_10 w0_c1a_10 w1_c1a_10 w2_c1a_10 w3_c1a_10 k0_c1a_10 k1_c1a_10 k2_c1a_10 k3_c1a_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_11 : Iv := ⟨(5/64), (41/512), (657/4000), (9157/50000), (543/3125), (50989/20000), (63119/25000), (126851/50000), (81/1024)⟩
theorem ok_c1a_11 : okI P4 I_c1a_11 = true := by decide +kernel
theorem w0_c1a_11 : (iP1 P4 I_c1a_11 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P4 I_c1a_11 T_c1a) = true := by decide +kernel
theorem w1_c1a_11 : (iP2 P4 I_c1a_11 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_c1a_11 T_c1a) = true := by decide +kernel
theorem w2_c1a_11 : (iP3 P4 I_c1a_11 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_c1a_11 T_c1a) = true := by decide +kernel
theorem w3_c1a_11 : (iP4 P4 I_c1a_11 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_c1a_11 T_c1a) = true := by decide +kernel
theorem bx_c1a_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_11 w0_c1a_11 w1_c1a_11 w2_c1a_11 w3_c1a_11 k0_c1a_11 k1_c1a_11 k2_c1a_11 k3_c1a_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_12 : Iv := ⟨(41/512), (21/256), (16803/100000), (9361/50000), (2221/12500), (63119/25000), (125033/50000), (125631/50000), (83/1024)⟩
theorem ok_c1a_12 : okI P4 I_c1a_12 = true := by decide +kernel
theorem w0_c1a_12 : (iP1 P4 I_c1a_12 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P4 I_c1a_12 T_c1a) = true := by decide +kernel
theorem w1_c1a_12 : (iP2 P4 I_c1a_12 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_c1a_12 T_c1a) = true := by decide +kernel
theorem w2_c1a_12 : (iP3 P4 I_c1a_12 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_c1a_12 T_c1a) = true := by decide +kernel
theorem w3_c1a_12 : (iP4 P4 I_c1a_12 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_c1a_12 T_c1a) = true := by decide +kernel
theorem bx_c1a_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_12 w0_c1a_12 w1_c1a_12 w2_c1a_12 w3_c1a_12 k0_c1a_12 k1_c1a_12 k2_c1a_12 k3_c1a_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_13 : Iv := ⟨(21/256), (11/128), (15613/100000), (2241/12500), (16779/100000), (125033/50000), (122707/50000), (7741/3125), (43/512)⟩
theorem ok_c1a_13 : okI P3 I_c1a_13 = true := by decide +kernel
theorem w0_c1a_13 : (iP1 P3 I_c1a_13 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1a_13 T_c1a) = true := by decide +kernel
theorem w1_c1a_13 : (iP2 P3 I_c1a_13 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_13 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1a_13 T_c1a) = true := by decide +kernel
theorem w2_c1a_13 : (iP3 P3 I_c1a_13 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_13 : check (.cut 2 .leaf .leaf) (iP3 P3 I_c1a_13 T_c1a) = true := by decide +kernel
theorem w3_c1a_13 : (iP4 P3 I_c1a_13 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_13 : check (.cut 2 .leaf .leaf) (iP4 P3 I_c1a_13 T_c1a) = true := by decide +kernel
theorem bx_c1a_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_13 w0_c1a_13 w1_c1a_13 w2_c1a_13 w3_c1a_13 k0_c1a_13 k1_c1a_13 k2_c1a_13 k3_c1a_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_14 : Iv := ⟨(21/256), (11/128), (17179/100000), (4883/25000), (4591/25000), (125033/50000), (122707/50000), (7741/3125), (43/512)⟩
theorem ok_c1a_14 : okI P4 I_c1a_14 = true := by decide +kernel
theorem w0_c1a_14 : (iP1 P4 I_c1a_14 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P4 I_c1a_14 T_c1a) = true := by decide +kernel
theorem w1_c1a_14 : (iP2 P4 I_c1a_14 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_c1a_14 T_c1a) = true := by decide +kernel
theorem w2_c1a_14 : (iP3 P4 I_c1a_14 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_c1a_14 T_c1a) = true := by decide +kernel
theorem w3_c1a_14 : (iP4 P4 I_c1a_14 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf)) .leaf) (iP4 P4 I_c1a_14 T_c1a) = true := by decide +kernel
theorem bx_c1a_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_14 w0_c1a_14 w1_c1a_14 w2_c1a_14 w3_c1a_14 k0_c1a_14 k1_c1a_14 k2_c1a_14 k3_c1a_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_15 : Iv := ⟨(11/128), (3/32), (6479/50000), (17657/100000), (1917/12500), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_c1a_15 : okI P1 I_c1a_15 = true := by decide +kernel
theorem w0_c1a_15 : (iP1 P1 I_c1a_15 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1a_15 T_c1a) = true := by decide +kernel
theorem w1_c1a_15 : (iP2 P1 I_c1a_15 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_15 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_15 T_c1a) = true := by decide +kernel
theorem w2_c1a_15 : (iP3 P1 I_c1a_15 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_15 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_15 T_c1a) = true := by decide +kernel
theorem w3_c1a_15 : (iP4 P1 I_c1a_15 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_15 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c1a_15 T_c1a) = true := by decide +kernel
theorem bx_c1a_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_15 w0_c1a_15 w1_c1a_15 w2_c1a_15 w3_c1a_15 k0_c1a_15 k1_c1a_15 k2_c1a_15 k3_c1a_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_16 : Iv := ⟨(11/128), (23/256), (16299/100000), (4067/20000), (18339/100000), (122707/50000), (240969/100000), (121583/50000), (45/512)⟩
theorem ok_c1a_16 : okI P2 I_c1a_16 = true := by decide +kernel
theorem w0_c1a_16 : (iP1 P2 I_c1a_16 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1a_16 T_c1a) = true := by decide +kernel
theorem w1_c1a_16 : (iP2 P2 I_c1a_16 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1a_16 T_c1a) = true := by decide +kernel
theorem w2_c1a_16 : (iP3 P2 I_c1a_16 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_c1a_16 T_c1a) = true := by decide +kernel
theorem w3_c1a_16 : (iP4 P2 I_c1a_16 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_c1a_16 T_c1a) = true := by decide +kernel
theorem bx_c1a_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_16 w0_c1a_16 w1_c1a_16 w2_c1a_16 w3_c1a_16 k0_c1a_16 k1_c1a_16 k2_c1a_16 k3_c1a_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_17 : Iv := ⟨(23/256), (3/32), (849/5000), (5283/25000), (19079/100000), (240969/100000), (236713/100000), (238817/100000), (47/512)⟩
theorem ok_c1a_17 : okI P2 I_c1a_17 = true := by decide +kernel
theorem w0_c1a_17 : (iP1 P2 I_c1a_17 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1a_17 T_c1a) = true := by decide +kernel
theorem w1_c1a_17 : (iP2 P2 I_c1a_17 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1a_17 T_c1a) = true := by decide +kernel
theorem w2_c1a_17 : (iP3 P2 I_c1a_17 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_c1a_17 T_c1a) = true := by decide +kernel
theorem w3_c1a_17 : (iP4 P2 I_c1a_17 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_c1a_17 T_c1a) = true := by decide +kernel
theorem bx_c1a_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_17 w0_c1a_17 w1_c1a_17 w2_c1a_17 w3_c1a_17 k0_c1a_17 k1_c1a_17 k2_c1a_17 k3_c1a_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_18 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_c1a_18 : okI P1 I_c1a_18 = true := by decide +kernel
theorem w0_c1a_18 : (iP1 P1 I_c1a_18 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_18 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1a_18 T_c1a) = true := by decide +kernel
theorem w1_c1a_18 : (iP2 P1 I_c1a_18 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_18 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1a_18 T_c1a) = true := by decide +kernel
theorem w2_c1a_18 : (iP3 P1 I_c1a_18 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_18 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1a_18 T_c1a) = true := by decide +kernel
theorem w3_c1a_18 : (iP4 P1 I_c1a_18 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_18 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c1a_18 T_c1a) = true := by decide +kernel
theorem bx_c1a_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_18 w0_c1a_18 w1_c1a_18 w2_c1a_18 w3_c1a_18 k0_c1a_18 k1_c1a_18 k2_c1a_18 k3_c1a_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_19 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_c1a_19 : okI P2 I_c1a_19 = true := by decide +kernel
theorem w0_c1a_19 : (iP1 P2 I_c1a_19 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1a_19 T_c1a) = true := by decide +kernel
theorem w1_c1a_19 : (iP2 P2 I_c1a_19 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1a_19 T_c1a) = true := by decide +kernel
theorem w2_c1a_19 : (iP3 P2 I_c1a_19 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_c1a_19 T_c1a) = true := by decide +kernel
theorem w3_c1a_19 : (iP4 P2 I_c1a_19 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_c1a_19 T_c1a) = true := by decide +kernel
theorem bx_c1a_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_19 w0_c1a_19 w1_c1a_19 w2_c1a_19 w3_c1a_19 k0_c1a_19 k1_c1a_19 k2_c1a_19 k3_c1a_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_20 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_c1a_20 : okI P2 I_c1a_20 = true := by decide +kernel
theorem w0_c1a_20 : (iP1 P2 I_c1a_20 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1a_20 T_c1a) = true := by decide +kernel
theorem w1_c1a_20 : (iP2 P2 I_c1a_20 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1a_20 T_c1a) = true := by decide +kernel
theorem w2_c1a_20 : (iP3 P2 I_c1a_20 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P2 I_c1a_20 T_c1a) = true := by decide +kernel
theorem w3_c1a_20 : (iP4 P2 I_c1a_20 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_20 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P2 I_c1a_20 T_c1a) = true := by decide +kernel
theorem bx_c1a_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_20 w0_c1a_20 w1_c1a_20 w2_c1a_20 w3_c1a_20 k0_c1a_20 k1_c1a_20 k2_c1a_20 k3_c1a_20 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
