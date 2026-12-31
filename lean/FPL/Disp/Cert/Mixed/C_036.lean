import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 036

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b34_3 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_b34_3 : okI P0 I_b34_3 = true := by decide +kernel
theorem w0_b34_3 : (iP1 P0 I_b34_3 T_b34).wf = true := by decide +kernel
theorem k0_b34_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b34_3 T_b34) = true := by decide +kernel
theorem w1_b34_3 : (iP2 P0 I_b34_3 T_b34).wf = true := by decide +kernel
theorem k1_b34_3 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b34_3 T_b34) = true := by decide +kernel
theorem w2_b34_3 : (iP3 P0 I_b34_3 T_b34).wf = true := by decide +kernel
theorem k2_b34_3 : check (.cut 2 .leaf .leaf) (iP3 P0 I_b34_3 T_b34) = true := by decide +kernel
theorem w3_b34_3 : (iP4 P0 I_b34_3 T_b34).wf = true := by decide +kernel
theorem k3_b34_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P0 I_b34_3 T_b34) = true := by decide +kernel
theorem bx_b34_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_3 w0_b34_3 w1_b34_3 w2_b34_3 w3_b34_3 k0_b34_3 k1_b34_3 k2_b34_3 k3_b34_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_4 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_b34_4 : okI P0 I_b34_4 = true := by decide +kernel
theorem w0_b34_4 : (iP1 P0 I_b34_4 T_b34).wf = true := by decide +kernel
theorem k0_b34_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b34_4 T_b34) = true := by decide +kernel
theorem w1_b34_4 : (iP2 P0 I_b34_4 T_b34).wf = true := by decide +kernel
theorem k1_b34_4 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b34_4 T_b34) = true := by decide +kernel
theorem w2_b34_4 : (iP3 P0 I_b34_4 T_b34).wf = true := by decide +kernel
theorem k2_b34_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_b34_4 T_b34) = true := by decide +kernel
theorem w3_b34_4 : (iP4 P0 I_b34_4 T_b34).wf = true := by decide +kernel
theorem k3_b34_4 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b34_4 T_b34) = true := by decide +kernel
theorem bx_b34_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_4 w0_b34_4 w1_b34_4 w2_b34_4 w3_b34_4 k0_b34_4 k1_b34_4 k2_b34_4 k3_b34_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_5 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_b34_5 : okI P0 I_b34_5 = true := by decide +kernel
theorem w0_b34_5 : (iP1 P0 I_b34_5 T_b34).wf = true := by decide +kernel
theorem k0_b34_5 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b34_5 T_b34) = true := by decide +kernel
theorem w1_b34_5 : (iP2 P0 I_b34_5 T_b34).wf = true := by decide +kernel
theorem k1_b34_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_b34_5 T_b34) = true := by decide +kernel
theorem w2_b34_5 : (iP3 P0 I_b34_5 T_b34).wf = true := by decide +kernel
theorem k2_b34_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_b34_5 T_b34) = true := by decide +kernel
theorem w3_b34_5 : (iP4 P0 I_b34_5 T_b34).wf = true := by decide +kernel
theorem k3_b34_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_b34_5 T_b34) = true := by decide +kernel
theorem bx_b34_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_5 w0_b34_5 w1_b34_5 w2_b34_5 w3_b34_5 k0_b34_5 k1_b34_5 k2_b34_5 k3_b34_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_6 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_b34_6 : okI P0 I_b34_6 = true := by decide +kernel
theorem w0_b34_6 : (iP1 P0 I_b34_6 T_b34).wf = true := by decide +kernel
theorem k0_b34_6 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_b34_6 T_b34) = true := by decide +kernel
theorem w1_b34_6 : (iP2 P0 I_b34_6 T_b34).wf = true := by decide +kernel
theorem k1_b34_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P0 I_b34_6 T_b34) = true := by decide +kernel
theorem w2_b34_6 : (iP3 P0 I_b34_6 T_b34).wf = true := by decide +kernel
theorem k2_b34_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P0 I_b34_6 T_b34) = true := by decide +kernel
theorem w3_b34_6 : (iP4 P0 I_b34_6 T_b34).wf = true := by decide +kernel
theorem k3_b34_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P0 I_b34_6 T_b34) = true := by decide +kernel
theorem bx_b34_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_6 w0_b34_6 w1_b34_6 w2_b34_6 w3_b34_6 k0_b34_6 k1_b34_6 k2_b34_6 k3_b34_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_7 : Iv := ⟨(3/32), (13/128), (14057/100000), (18997/100000), (16559/100000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_b34_7 : okI P1 I_b34_7 = true := by decide +kernel
theorem w0_b34_7 : (iP1 P1 I_b34_7 T_b34).wf = true := by decide +kernel
theorem k0_b34_7 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_7 T_b34) = true := by decide +kernel
theorem w1_b34_7 : (iP2 P1 I_b34_7 T_b34).wf = true := by decide +kernel
theorem k1_b34_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b34_7 T_b34) = true := by decide +kernel
theorem w2_b34_7 : (iP3 P1 I_b34_7 T_b34).wf = true := by decide +kernel
theorem k2_b34_7 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b34_7 T_b34) = true := by decide +kernel
theorem w3_b34_7 : (iP4 P1 I_b34_7 T_b34).wf = true := by decide +kernel
theorem k3_b34_7 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b34_7 T_b34) = true := by decide +kernel
theorem bx_b34_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_7 w0_b34_7 w1_b34_7 w2_b34_7 w3_b34_7 k0_b34_7 k1_b34_7 k2_b34_7 k3_b34_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_8 : Iv := ⟨(13/128), (7/64), (1893/12500), (20319/100000), (8883/50000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b34_8 : okI P1 I_b34_8 = true := by decide +kernel
theorem w0_b34_8 : (iP1 P1 I_b34_8 T_b34).wf = true := by decide +kernel
theorem k0_b34_8 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_8 T_b34) = true := by decide +kernel
theorem w1_b34_8 : (iP2 P1 I_b34_8 T_b34).wf = true := by decide +kernel
theorem k1_b34_8 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b34_8 T_b34) = true := by decide +kernel
theorem w2_b34_8 : (iP3 P1 I_b34_8 T_b34).wf = true := by decide +kernel
theorem k2_b34_8 : check (.cut 2 .leaf .leaf) (iP3 P1 I_b34_8 T_b34) = true := by decide +kernel
theorem w3_b34_8 : (iP4 P1 I_b34_8 T_b34).wf = true := by decide +kernel
theorem k3_b34_8 : check (.cut 2 .leaf .leaf) (iP4 P1 I_b34_8 T_b34) = true := by decide +kernel
theorem bx_b34_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_8 w0_b34_8 w1_b34_8 w2_b34_8 w3_b34_8 k0_b34_8 k1_b34_8 k2_b34_8 k3_b34_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_9 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_b34_9 : okI P2 I_b34_9 = true := by decide +kernel
theorem w0_b34_9 : (iP1 P2 I_b34_9 T_b34).wf = true := by decide +kernel
theorem k0_b34_9 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b34_9 T_b34) = true := by decide +kernel
theorem w1_b34_9 : (iP2 P2 I_b34_9 T_b34).wf = true := by decide +kernel
theorem k1_b34_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b34_9 T_b34) = true := by decide +kernel
theorem w2_b34_9 : (iP3 P2 I_b34_9 T_b34).wf = true := by decide +kernel
theorem k2_b34_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P2 I_b34_9 T_b34) = true := by decide +kernel
theorem w3_b34_9 : (iP4 P2 I_b34_9 T_b34).wf = true := by decide +kernel
theorem k3_b34_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P2 I_b34_9 T_b34) = true := by decide +kernel
theorem bx_b34_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_9 w0_b34_9 w1_b34_9 w2_b34_9 w3_b34_9 k0_b34_9 k1_b34_9 k2_b34_9 k3_b34_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_10 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_b34_10 : okI P2 I_b34_10 = true := by decide +kernel
theorem w0_b34_10 : (iP1 P2 I_b34_10 T_b34).wf = true := by decide +kernel
theorem k0_b34_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_b34_10 T_b34) = true := by decide +kernel
theorem w1_b34_10 : (iP2 P2 I_b34_10 T_b34).wf = true := by decide +kernel
theorem k1_b34_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P2 I_b34_10 T_b34) = true := by decide +kernel
theorem w2_b34_10 : (iP3 P2 I_b34_10 T_b34).wf = true := by decide +kernel
theorem k2_b34_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P2 I_b34_10 T_b34) = true := by decide +kernel
theorem w3_b34_10 : (iP4 P2 I_b34_10 T_b34).wf = true := by decide +kernel
theorem k3_b34_10 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P2 I_b34_10 T_b34) = true := by decide +kernel
theorem bx_b34_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_10 w0_b34_10 w1_b34_10 w2_b34_10 w3_b34_10 k0_b34_10 k1_b34_10 k2_b34_10 k3_b34_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_11 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_b34_11 : okI P1 I_b34_11 = true := by decide +kernel
theorem w0_b34_11 : (iP1 P1 I_b34_11 T_b34).wf = true := by decide +kernel
theorem k0_b34_11 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_11 T_b34) = true := by decide +kernel
theorem w1_b34_11 : (iP2 P1 I_b34_11 T_b34).wf = true := by decide +kernel
theorem k1_b34_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P1 I_b34_11 T_b34) = true := by decide +kernel
theorem w2_b34_11 : (iP3 P1 I_b34_11 T_b34).wf = true := by decide +kernel
theorem k2_b34_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b34_11 T_b34) = true := by decide +kernel
theorem w3_b34_11 : (iP4 P1 I_b34_11 T_b34).wf = true := by decide +kernel
theorem k3_b34_11 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P1 I_b34_11 T_b34) = true := by decide +kernel
theorem bx_b34_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_11 w0_b34_11 w1_b34_11 w2_b34_11 w3_b34_11 k0_b34_11 k1_b34_11 k2_b34_11 k3_b34_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_12 : Iv := ⟨(7/64), (15/128), (20319/100000), (11863/50000), (11019/50000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_b34_12 : okI P3 I_b34_12 = true := by decide +kernel
theorem w0_b34_12 : (iP1 P3 I_b34_12 T_b34).wf = true := by decide +kernel
theorem k0_b34_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_12 T_b34) = true := by decide +kernel
theorem w1_b34_12 : (iP2 P3 I_b34_12 T_b34).wf = true := by decide +kernel
theorem k1_b34_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_12 T_b34) = true := by decide +kernel
theorem w2_b34_12 : (iP3 P3 I_b34_12 T_b34).wf = true := by decide +kernel
theorem k2_b34_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_12 T_b34) = true := by decide +kernel
theorem w3_b34_12 : (iP4 P3 I_b34_12 T_b34).wf = true := by decide +kernel
theorem k3_b34_12 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_12 T_b34) = true := by decide +kernel
theorem bx_b34_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_12 w0_b34_12 w1_b34_12 w2_b34_12 w3_b34_12 k0_b34_12 k1_b34_12 k2_b34_12 k3_b34_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_13 : Iv := ⟨(7/64), (29/256), (22307/100000), (25023/100000), (5919/25000), (110649/50000), (217789/100000), (219527/100000), (57/512)⟩
theorem ok_b34_13 : okI P4 I_b34_13 = true := by decide +kernel
theorem w0_b34_13 : (iP1 P4 I_b34_13 T_b34).wf = true := by decide +kernel
theorem k0_b34_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_13 T_b34) = true := by decide +kernel
theorem w1_b34_13 : (iP2 P4 I_b34_13 T_b34).wf = true := by decide +kernel
theorem k1_b34_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b34_13 T_b34) = true := by decide +kernel
theorem w2_b34_13 : (iP3 P4 I_b34_13 T_b34).wf = true := by decide +kernel
theorem k2_b34_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_13 T_b34) = true := by decide +kernel
theorem w3_b34_13 : (iP4 P4 I_b34_13 T_b34).wf = true := by decide +kernel
theorem k3_b34_13 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b34_13 T_b34) = true := by decide +kernel
theorem bx_b34_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_13 w0_b34_13 w1_b34_13 w2_b34_13 w3_b34_13 k0_b34_13 k1_b34_13 k2_b34_13 k3_b34_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_14 : Iv := ⟨(29/256), (15/128), (23019/100000), (3223/12500), (6103/25000), (217789/100000), (214399/100000), (108039/50000), (59/512)⟩
theorem ok_b34_14 : okI P4 I_b34_14 = true := by decide +kernel
theorem w0_b34_14 : (iP1 P4 I_b34_14 T_b34).wf = true := by decide +kernel
theorem k0_b34_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_14 T_b34) = true := by decide +kernel
theorem w1_b34_14 : (iP2 P4 I_b34_14 T_b34).wf = true := by decide +kernel
theorem k1_b34_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b34_14 T_b34) = true := by decide +kernel
theorem w2_b34_14 : (iP3 P4 I_b34_14 T_b34).wf = true := by decide +kernel
theorem k2_b34_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_14 T_b34) = true := by decide +kernel
theorem w3_b34_14 : (iP4 P4 I_b34_14 T_b34).wf = true := by decide +kernel
theorem k3_b34_14 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b34_14 T_b34) = true := by decide +kernel
theorem bx_b34_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_14 w0_b34_14 w1_b34_14 w2_b34_14 w3_b34_14 k0_b34_14 k1_b34_14 k2_b34_14 k3_b34_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_15 : Iv := ⟨(15/128), (1/8), (2703/12500), (6281/25000), (23391/100000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_b34_15 : okI P3 I_b34_15 = true := by decide +kernel
theorem w0_b34_15 : (iP1 P3 I_b34_15 T_b34).wf = true := by decide +kernel
theorem k0_b34_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_15 T_b34) = true := by decide +kernel
theorem w1_b34_15 : (iP2 P3 I_b34_15 T_b34).wf = true := by decide +kernel
theorem k1_b34_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_15 T_b34) = true := by decide +kernel
theorem w2_b34_15 : (iP3 P3 I_b34_15 T_b34).wf = true := by decide +kernel
theorem k2_b34_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_15 T_b34) = true := by decide +kernel
theorem w3_b34_15 : (iP4 P3 I_b34_15 T_b34).wf = true := by decide +kernel
theorem k3_b34_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_15 T_b34) = true := by decide +kernel
theorem bx_b34_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_15 w0_b34_15 w1_b34_15 w2_b34_15 w3_b34_15 k0_b34_15 k1_b34_15 k2_b34_15 k3_b34_15 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_16 : Iv := ⟨(15/128), (31/256), (11863/50000), (26539/100000), (25143/100000), (214399/100000), (2639/1250), (26593/12500), (61/512)⟩
theorem ok_b34_16 : okI P4 I_b34_16 = true := by decide +kernel
theorem w0_b34_16 : (iP1 P4 I_b34_16 T_b34).wf = true := by decide +kernel
theorem k0_b34_16 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_16 T_b34) = true := by decide +kernel
theorem w1_b34_16 : (iP2 P4 I_b34_16 T_b34).wf = true := by decide +kernel
theorem k1_b34_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b34_16 T_b34) = true := by decide +kernel
theorem w2_b34_16 : (iP3 P4 I_b34_16 T_b34).wf = true := by decide +kernel
theorem k2_b34_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_16 T_b34) = true := by decide +kernel
theorem w3_b34_16 : (iP4 P4 I_b34_16 T_b34).wf = true := by decide +kernel
theorem k3_b34_16 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b34_16 T_b34) = true := by decide +kernel
theorem bx_b34_16 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_16.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_16.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_16 w0_b34_16 w1_b34_16 w2_b34_16 w3_b34_16 k0_b34_16 k1_b34_16 k2_b34_16 k3_b34_16 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_17 : Iv := ⟨(31/256), (1/8), (24427/100000), (3411/12500), (25869/100000), (2639/1250), (41589/20000), (104759/50000), (63/512)⟩
theorem ok_b34_17 : okI P4 I_b34_17 = true := by decide +kernel
theorem w0_b34_17 : (iP1 P4 I_b34_17 T_b34).wf = true := by decide +kernel
theorem k0_b34_17 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_17 T_b34) = true := by decide +kernel
theorem w1_b34_17 : (iP2 P4 I_b34_17 T_b34).wf = true := by decide +kernel
theorem k1_b34_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b34_17 T_b34) = true := by decide +kernel
theorem w2_b34_17 : (iP3 P4 I_b34_17 T_b34).wf = true := by decide +kernel
theorem k2_b34_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_17 T_b34) = true := by decide +kernel
theorem w3_b34_17 : (iP4 P4 I_b34_17 T_b34).wf = true := by decide +kernel
theorem k3_b34_17 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b34_17 T_b34) = true := by decide +kernel
theorem bx_b34_17 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_17.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_17.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_17 w0_b34_17 w1_b34_17 w2_b34_17 w3_b34_17 k0_b34_17 k1_b34_17 k2_b34_17 k3_b34_17 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_18 : Iv := ⟨(1/8), (9/64), (573/3125), (25439/100000), (686/3125), (41589/20000), (196167/100000), (201881/100000), (17/128)⟩
theorem ok_b34_18 : okI P1 I_b34_18 = true := by decide +kernel
theorem w0_b34_18 : (iP1 P1 I_b34_18 T_b34).wf = true := by decide +kernel
theorem k0_b34_18 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_18 T_b34) = true := by decide +kernel
theorem w1_b34_18 : (iP2 P1 I_b34_18 T_b34).wf = true := by decide +kernel
theorem k1_b34_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b34_18 T_b34) = true := by decide +kernel
theorem w2_b34_18 : (iP3 P1 I_b34_18 T_b34).wf = true := by decide +kernel
theorem k2_b34_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b34_18 T_b34) = true := by decide +kernel
theorem w3_b34_18 : (iP4 P1 I_b34_18 T_b34).wf = true := by decide +kernel
theorem k3_b34_18 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b34_18 T_b34) = true := by decide +kernel
theorem bx_b34_18 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_18.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_18.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_18 w0_b34_18 w1_b34_18 w2_b34_18 w3_b34_18 k0_b34_18 k1_b34_18 k2_b34_18 k3_b34_18 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_19 : Iv := ⟨(9/64), (5/32), (2551/12500), (872/3125), (6057/25000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b34_19 : okI P1 I_b34_19 = true := by decide +kernel
theorem w0_b34_19 : (iP1 P1 I_b34_19 T_b34).wf = true := by decide +kernel
theorem k0_b34_19 : check (.cut 2 .leaf .leaf) (iP1 P1 I_b34_19 T_b34) = true := by decide +kernel
theorem w1_b34_19 : (iP2 P1 I_b34_19 T_b34).wf = true := by decide +kernel
theorem k1_b34_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP2 P1 I_b34_19 T_b34) = true := by decide +kernel
theorem w2_b34_19 : (iP3 P1 I_b34_19 T_b34).wf = true := by decide +kernel
theorem k2_b34_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P1 I_b34_19 T_b34) = true := by decide +kernel
theorem w3_b34_19 : (iP4 P1 I_b34_19 T_b34).wf = true := by decide +kernel
theorem k3_b34_19 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 1 .leaf .leaf) .leaf)) .leaf) (iP4 P1 I_b34_19 T_b34) = true := by decide +kernel
theorem bx_b34_19 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_19.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_19.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_19 w0_b34_19 w1_b34_19 w2_b34_19 w3_b34_19 k0_b34_19 k1_b34_19 k2_b34_19 k3_b34_19 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_20 : Iv := ⟨(1/8), (17/128), (716/3125), (26503/100000), (989/4000), (41589/20000), (100941/50000), (102433/50000), (33/256)⟩
theorem ok_b34_20 : okI P3 I_b34_20 = true := by decide +kernel
theorem w0_b34_20 : (iP1 P3 I_b34_20 T_b34).wf = true := by decide +kernel
theorem k0_b34_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_20 T_b34) = true := by decide +kernel
theorem w1_b34_20 : (iP2 P3 I_b34_20 T_b34).wf = true := by decide +kernel
theorem k1_b34_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_20 T_b34) = true := by decide +kernel
theorem w2_b34_20 : (iP3 P3 I_b34_20 T_b34).wf = true := by decide +kernel
theorem k2_b34_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_20 T_b34) = true := by decide +kernel
theorem w3_b34_20 : (iP4 P3 I_b34_20 T_b34).wf = true := by decide +kernel
theorem k3_b34_20 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_20 T_b34) = true := by decide +kernel
theorem bx_b34_20 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_20.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_20.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_20 w0_b34_20 w1_b34_20 w2_b34_20 w3_b34_20 k0_b34_20 k1_b34_20 k2_b34_20 k3_b34_20 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
