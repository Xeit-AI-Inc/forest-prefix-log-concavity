import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 037

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_b34_21 : Iv := ⟨(1/8), (33/256), (6281/25000), (28031/100000), (2659/10000), (41589/20000), (51217/25000), (206393/100000), (65/512)⟩
theorem ok_b34_21 : okI P4 I_b34_21 = true := by decide +kernel
theorem w0_b34_21 : (iP1 P4 I_b34_21 T_b34).wf = true := by decide +kernel
theorem k0_b34_21 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_21 T_b34) = true := by decide +kernel
theorem w1_b34_21 : (iP2 P4 I_b34_21 T_b34).wf = true := by decide +kernel
theorem k1_b34_21 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P4 I_b34_21 T_b34) = true := by decide +kernel
theorem w2_b34_21 : (iP3 P4 I_b34_21 T_b34).wf = true := by decide +kernel
theorem k2_b34_21 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_21 T_b34) = true := by decide +kernel
theorem w3_b34_21 : (iP4 P4 I_b34_21 T_b34).wf = true := by decide +kernel
theorem k3_b34_21 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b34_21 T_b34) = true := by decide +kernel
theorem bx_b34_21 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_21.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_21.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_21 w0_b34_21 w1_b34_21 w2_b34_21 w3_b34_21 k0_b34_21 k1_b34_21 k2_b34_21 k3_b34_21 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_22 : Iv := ⟨(33/256), (17/128), (3227/12500), (28769/100000), (5461/20000), (51217/25000), (100941/50000), (203363/100000), (67/512)⟩
theorem ok_b34_22 : okI P4 I_b34_22 = true := by decide +kernel
theorem w0_b34_22 : (iP1 P4 I_b34_22 T_b34).wf = true := by decide +kernel
theorem k0_b34_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_22 T_b34) = true := by decide +kernel
theorem w1_b34_22 : (iP2 P4 I_b34_22 T_b34).wf = true := by decide +kernel
theorem k1_b34_22 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_22 T_b34) = true := by decide +kernel
theorem w2_b34_22 : (iP3 P4 I_b34_22 T_b34).wf = true := by decide +kernel
theorem k2_b34_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_22 T_b34) = true := by decide +kernel
theorem w3_b34_22 : (iP4 P4 I_b34_22 T_b34).wf = true := by decide +kernel
theorem k3_b34_22 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b34_22 T_b34) = true := by decide +kernel
theorem bx_b34_22 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_22.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_22.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_22 w0_b34_22 w1_b34_22 w2_b34_22 w3_b34_22 k0_b34_22 k1_b34_22 k2_b34_22 k3_b34_22 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_23 : Iv := ⟨(17/128), (9/64), (3023/12500), (27863/100000), (13021/50000), (100941/50000), (196167/100000), (99491/50000), (35/256)⟩
theorem ok_b34_23 : okI P3 I_b34_23 = true := by decide +kernel
theorem w0_b34_23 : (iP1 P3 I_b34_23 T_b34).wf = true := by decide +kernel
theorem k0_b34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_23 T_b34) = true := by decide +kernel
theorem w1_b34_23 : (iP2 P3 I_b34_23 T_b34).wf = true := by decide +kernel
theorem k1_b34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_23 T_b34) = true := by decide +kernel
theorem w2_b34_23 : (iP3 P3 I_b34_23 T_b34).wf = true := by decide +kernel
theorem k2_b34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_23 T_b34) = true := by decide +kernel
theorem w3_b34_23 : (iP4 P3 I_b34_23 T_b34).wf = true := by decide +kernel
theorem k3_b34_23 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_23 T_b34) = true := by decide +kernel
theorem bx_b34_23 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_23.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_23.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_23 w0_b34_23 w1_b34_23 w2_b34_23 w3_b34_23 k0_b34_23 k1_b34_23 k2_b34_23 k3_b34_23 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_24 : Iv := ⟨(17/128), (35/256), (26503/100000), (14751/50000), (5603/20000), (100941/50000), (24873/12500), (200421/100000), (69/512)⟩
theorem ok_b34_24 : okI P4 I_b34_24 = true := by decide +kernel
theorem w0_b34_24 : (iP1 P4 I_b34_24 T_b34).wf = true := by decide +kernel
theorem k0_b34_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_24 T_b34) = true := by decide +kernel
theorem w1_b34_24 : (iP2 P4 I_b34_24 T_b34).wf = true := by decide +kernel
theorem k1_b34_24 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_24 T_b34) = true := by decide +kernel
theorem w2_b34_24 : (iP3 P4 I_b34_24 T_b34).wf = true := by decide +kernel
theorem k2_b34_24 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_24 T_b34) = true := by decide +kernel
theorem w3_b34_24 : (iP4 P4 I_b34_24 T_b34).wf = true := by decide +kernel
theorem k3_b34_24 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b34_24 T_b34) = true := by decide +kernel
theorem bx_b34_24 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_24.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_24.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_24 w0_b34_24 w1_b34_24 w2_b34_24 w3_b34_24 k0_b34_24 k1_b34_24 k2_b34_24 k3_b34_24 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_25 : Iv := ⟨(35/256), (9/64), (5437/20000), (30229/100000), (359/1250), (24873/12500), (196167/100000), (49391/25000), (71/512)⟩
theorem ok_b34_25 : okI P4 I_b34_25 = true := by decide +kernel
theorem w0_b34_25 : (iP1 P4 I_b34_25 T_b34).wf = true := by decide +kernel
theorem k0_b34_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_25 T_b34) = true := by decide +kernel
theorem w1_b34_25 : (iP2 P4 I_b34_25 T_b34).wf = true := by decide +kernel
theorem k1_b34_25 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_25 T_b34) = true := by decide +kernel
theorem w2_b34_25 : (iP3 P4 I_b34_25 T_b34).wf = true := by decide +kernel
theorem k2_b34_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_25 T_b34) = true := by decide +kernel
theorem w3_b34_25 : (iP4 P4 I_b34_25 T_b34).wf = true := by decide +kernel
theorem k3_b34_25 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b34_25 T_b34) = true := by decide +kernel
theorem bx_b34_25 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_25.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_25.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_25 w0_b34_25 w1_b34_25 w2_b34_25 w3_b34_25 k0_b34_25 k1_b34_25 k2_b34_25 k3_b34_25 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_26 : Iv := ⟨(9/64), (5/32), (25439/100000), (30529/100000), (14009/50000), (196167/100000), (18563/10000), (95379/50000), (19/128)⟩
theorem ok_b34_26 : okI P3 I_b34_26 = true := by decide +kernel
theorem w0_b34_26 : (iP1 P3 I_b34_26 T_b34).wf = true := by decide +kernel
theorem k0_b34_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_26 T_b34) = true := by decide +kernel
theorem w1_b34_26 : (iP2 P3 I_b34_26 T_b34).wf = true := by decide +kernel
theorem k1_b34_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_26 T_b34) = true := by decide +kernel
theorem w2_b34_26 : (iP3 P3 I_b34_26 T_b34).wf = true := by decide +kernel
theorem k2_b34_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P3 I_b34_26 T_b34) = true := by decide +kernel
theorem w3_b34_26 : (iP4 P3 I_b34_26 T_b34).wf = true := by decide +kernel
theorem k3_b34_26 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P3 I_b34_26 T_b34) = true := by decide +kernel
theorem bx_b34_26 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_26.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_26.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_26 w0_b34_26 w1_b34_26 w2_b34_26 w3_b34_26 k0_b34_26 k1_b34_26 k2_b34_26 k3_b34_26 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_27 : Iv := ⟨(9/64), (37/256), (27863/100000), (30951/100000), (29421/100000), (196167/100000), (193427/100000), (97393/50000), (73/512)⟩
theorem ok_b34_27 : okI P4 I_b34_27 = true := by decide +kernel
theorem w0_b34_27 : (iP1 P4 I_b34_27 T_b34).wf = true := by decide +kernel
theorem k0_b34_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_27 T_b34) = true := by decide +kernel
theorem w1_b34_27 : (iP2 P4 I_b34_27 T_b34).wf = true := by decide +kernel
theorem k1_b34_27 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_27 T_b34) = true := by decide +kernel
theorem w2_b34_27 : (iP3 P4 I_b34_27 T_b34).wf = true := by decide +kernel
theorem k2_b34_27 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_27 T_b34) = true := by decide +kernel
theorem w3_b34_27 : (iP4 P4 I_b34_27 T_b34).wf = true := by decide +kernel
theorem k3_b34_27 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP4 P4 I_b34_27 T_b34) = true := by decide +kernel
theorem bx_b34_27 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_27.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_27.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_27 w0_b34_27 w1_b34_27 w2_b34_27 w3_b34_27 k0_b34_27 k1_b34_27 k2_b34_27 k3_b34_27 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_28 : Iv := ⟨(37/256), (19/128), (3567/12500), (7917/25000), (7529/25000), (193427/100000), (4769/2500), (192083/100000), (75/512)⟩
theorem ok_b34_28 : okI P4 I_b34_28 = true := by decide +kernel
theorem w0_b34_28 : (iP1 P4 I_b34_28 T_b34).wf = true := by decide +kernel
theorem k0_b34_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P4 I_b34_28 T_b34) = true := by decide +kernel
theorem w1_b34_28 : (iP2 P4 I_b34_28 T_b34).wf = true := by decide +kernel
theorem k1_b34_28 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P4 I_b34_28 T_b34) = true := by decide +kernel
theorem w2_b34_28 : (iP3 P4 I_b34_28 T_b34).wf = true := by decide +kernel
theorem k2_b34_28 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP3 P4 I_b34_28 T_b34) = true := by decide +kernel
theorem w3_b34_28 : (iP4 P4 I_b34_28 T_b34).wf = true := by decide +kernel
theorem k3_b34_28 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P4 I_b34_28 T_b34) = true := by decide +kernel
theorem bx_b34_28 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P4.lo:ℝ) ≤ l) (hi : l ≤ (P4.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_28.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_28.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_28 w0_b34_28 w1_b34_28 w2_b34_28 w3_b34_28 k0_b34_28 k1_b34_28 k2_b34_28 k3_b34_28 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_29 : Iv := ⟨(19/128), (5/32), (5841/20000), (3977/12500), (30521/100000), (4769/2500), (18563/10000), (188161/100000), (39/256)⟩
theorem ok_b34_29 : okI P13 I_b34_29 = true := by decide +kernel
theorem w0_b34_29 : (iP1 P13 I_b34_29 T_b34).wf = true := by decide +kernel
theorem k0_b34_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_29 T_b34) = true := by decide +kernel
theorem w1_b34_29 : (iP2 P13 I_b34_29 T_b34).wf = true := by decide +kernel
theorem k1_b34_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_29 T_b34) = true := by decide +kernel
theorem w2_b34_29 : (iP3 P13 I_b34_29 T_b34).wf = true := by decide +kernel
theorem k2_b34_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_29 T_b34) = true := by decide +kernel
theorem w3_b34_29 : (iP4 P13 I_b34_29 T_b34).wf = true := by decide +kernel
theorem k3_b34_29 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_29 T_b34) = true := by decide +kernel
theorem bx_b34_29 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_29.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_29.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_29 w0_b34_29 w1_b34_29 w2_b34_29 w3_b34_29 k0_b34_29 k1_b34_29 k2_b34_29 k3_b34_29 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_30 : Iv := ⟨(19/128), (39/256), (7611/25000), (1619/5000), (15709/50000), (4769/2500), (94081/50000), (189451/100000), (77/512)⟩
theorem ok_b34_30 : okI P14 I_b34_30 = true := by decide +kernel
theorem w0_b34_30 : (iP1 P14 I_b34_30 T_b34).wf = true := by decide +kernel
theorem k0_b34_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_30 T_b34) = true := by decide +kernel
theorem w1_b34_30 : (iP2 P14 I_b34_30 T_b34).wf = true := by decide +kernel
theorem k1_b34_30 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_30 T_b34) = true := by decide +kernel
theorem w2_b34_30 : (iP3 P14 I_b34_30 T_b34).wf = true := by decide +kernel
theorem k2_b34_30 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_b34_30 T_b34) = true := by decide +kernel
theorem w3_b34_30 : (iP4 P14 I_b34_30 T_b34).wf = true := by decide +kernel
theorem k3_b34_30 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf)) .leaf) (iP4 P14 I_b34_30 T_b34) = true := by decide +kernel
theorem bx_b34_30 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_30.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_30.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_30 w0_b34_30 w1_b34_30 w2_b34_30 w3_b34_30 k0_b34_30 k1_b34_30 k2_b34_30 k3_b34_30 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_31 : Iv := ⟨(39/256), (5/32), (31133/100000), (33087/100000), (8029/25000), (94081/50000), (18563/10000), (186887/100000), (79/512)⟩
theorem ok_b34_31 : okI P14 I_b34_31 = true := by decide +kernel
theorem w0_b34_31 : (iP1 P14 I_b34_31 T_b34).wf = true := by decide +kernel
theorem k0_b34_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_31 T_b34) = true := by decide +kernel
theorem w1_b34_31 : (iP2 P14 I_b34_31 T_b34).wf = true := by decide +kernel
theorem k1_b34_31 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_31 T_b34) = true := by decide +kernel
theorem w2_b34_31 : (iP3 P14 I_b34_31 T_b34).wf = true := by decide +kernel
theorem k2_b34_31 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P14 I_b34_31 T_b34) = true := by decide +kernel
theorem w3_b34_31 : (iP4 P14 I_b34_31 T_b34).wf = true := by decide +kernel
theorem k3_b34_31 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P14 I_b34_31 T_b34) = true := by decide +kernel
theorem bx_b34_31 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_31.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_31.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_31 w0_b34_31 w1_b34_31 w2_b34_31 w3_b34_31 k0_b34_31 k1_b34_31 k2_b34_31 k3_b34_31 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_32 : Iv := ⟨(5/32), (3/16), (22439/100000), (1633/5000), (27681/100000), (18563/10000), (83699/50000), (88049/50000), (11/64)⟩
theorem ok_b34_32 : okI P1 I_b34_32 = true := by decide +kernel
theorem w0_b34_32 : (iP1 P1 I_b34_32 T_b34).wf = true := by decide +kernel
theorem k0_b34_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_b34_32 T_b34) = true := by decide +kernel
theorem w1_b34_32 : (iP2 P1 I_b34_32 T_b34).wf = true := by decide +kernel
theorem k1_b34_32 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P1 I_b34_32 T_b34) = true := by decide +kernel
theorem w2_b34_32 : (iP3 P1 I_b34_32 T_b34).wf = true := by decide +kernel
theorem k2_b34_32 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P1 I_b34_32 T_b34) = true := by decide +kernel
theorem w3_b34_32 : (iP4 P1 I_b34_32 T_b34).wf = true := by decide +kernel
theorem k3_b34_32 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P1 I_b34_32 T_b34) = true := by decide +kernel
theorem bx_b34_32 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_32.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_32.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_32 w0_b34_32 w1_b34_32 w2_b34_32 w3_b34_32 k0_b34_32 k1_b34_32 k2_b34_32 k3_b34_32 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_33 : Iv := ⟨(5/32), (11/64), (872/3125), (16563/50000), (30551/100000), (18563/10000), (176099/100000), (723/400), (21/128)⟩
theorem ok_b34_33 : okI P3 I_b34_33 = true := by decide +kernel
theorem w0_b34_33 : (iP1 P3 I_b34_33 T_b34).wf = true := by decide +kernel
theorem k0_b34_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_b34_33 T_b34) = true := by decide +kernel
theorem w1_b34_33 : (iP2 P3 I_b34_33 T_b34).wf = true := by decide +kernel
theorem k1_b34_33 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P3 I_b34_33 T_b34) = true := by decide +kernel
theorem w2_b34_33 : (iP3 P3 I_b34_33 T_b34).wf = true := by decide +kernel
theorem k2_b34_33 : check (.cut 2 .leaf .leaf) (iP3 P3 I_b34_33 T_b34) = true := by decide +kernel
theorem w3_b34_33 : (iP4 P3 I_b34_33 T_b34).wf = true := by decide +kernel
theorem k3_b34_33 : check (.cut 2 .leaf .leaf) (iP4 P3 I_b34_33 T_b34) = true := by decide +kernel
theorem bx_b34_33 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_33.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_33.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_33 w0_b34_33 w1_b34_33 w2_b34_33 w3_b34_33 k0_b34_33 k1_b34_33 k2_b34_33 k3_b34_33 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_34 : Iv := ⟨(5/32), (21/128), (30529/100000), (3317/10000), (1593/5000), (18563/10000), (180751/100000), (4579/2500), (41/256)⟩
theorem ok_b34_34 : okI P13 I_b34_34 = true := by decide +kernel
theorem w0_b34_34 : (iP1 P13 I_b34_34 T_b34).wf = true := by decide +kernel
theorem k0_b34_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_34 T_b34) = true := by decide +kernel
theorem w1_b34_34 : (iP2 P13 I_b34_34 T_b34).wf = true := by decide +kernel
theorem k1_b34_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_34 T_b34) = true := by decide +kernel
theorem w2_b34_34 : (iP3 P13 I_b34_34 T_b34).wf = true := by decide +kernel
theorem k2_b34_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_34 T_b34) = true := by decide +kernel
theorem w3_b34_34 : (iP4 P13 I_b34_34 T_b34).wf = true := by decide +kernel
theorem k3_b34_34 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_34 T_b34) = true := by decide +kernel
theorem bx_b34_34 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_34.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_34.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_34 w0_b34_34 w1_b34_34 w2_b34_34 w3_b34_34 k0_b34_34 k1_b34_34 k2_b34_34 k3_b34_34 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_35 : Iv := ⟨(5/32), (41/256), (3977/12500), (33789/100000), (32809/100000), (18563/10000), (183161/100000), (184387/100000), (81/512)⟩
theorem ok_b34_35 : okI P14 I_b34_35 = true := by decide +kernel
theorem w0_b34_35 : (iP1 P14 I_b34_35 T_b34).wf = true := by decide +kernel
theorem k0_b34_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_35 T_b34) = true := by decide +kernel
theorem w1_b34_35 : (iP2 P14 I_b34_35 T_b34).wf = true := by decide +kernel
theorem k1_b34_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_35 T_b34) = true := by decide +kernel
theorem w2_b34_35 : (iP3 P14 I_b34_35 T_b34).wf = true := by decide +kernel
theorem k2_b34_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P14 I_b34_35 T_b34) = true := by decide +kernel
theorem w3_b34_35 : (iP4 P14 I_b34_35 T_b34).wf = true := by decide +kernel
theorem k3_b34_35 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P14 I_b34_35 T_b34) = true := by decide +kernel
theorem bx_b34_35 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_35.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_35.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_35 w0_b34_35 w1_b34_35 w2_b34_35 w3_b34_35 k0_b34_35 k1_b34_35 k2_b34_35 k3_b34_35 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_36 : Iv := ⟨(41/256), (21/128), (6499/20000), (17243/50000), (33497/100000), (183161/100000), (180751/100000), (45487/25000), (83/512)⟩
theorem ok_b34_36 : okI P14 I_b34_36 = true := by decide +kernel
theorem w0_b34_36 : (iP1 P14 I_b34_36 T_b34).wf = true := by decide +kernel
theorem k0_b34_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_36 T_b34) = true := by decide +kernel
theorem w1_b34_36 : (iP2 P14 I_b34_36 T_b34).wf = true := by decide +kernel
theorem k1_b34_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_36 T_b34) = true := by decide +kernel
theorem w2_b34_36 : (iP3 P14 I_b34_36 T_b34).wf = true := by decide +kernel
theorem k2_b34_36 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P14 I_b34_36 T_b34) = true := by decide +kernel
theorem w3_b34_36 : (iP4 P14 I_b34_36 T_b34).wf = true := by decide +kernel
theorem k3_b34_36 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P14 I_b34_36 T_b34) = true := by decide +kernel
theorem bx_b34_36 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_36.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_36.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_36 w0_b34_36 w1_b34_36 w2_b34_36 w3_b34_36 k0_b34_36 k1_b34_36 k2_b34_36 k3_b34_36 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_37 : Iv := ⟨(21/128), (11/64), (7959/25000), (6901/20000), (33181/100000), (180751/100000), (176099/100000), (178397/100000), (43/256)⟩
theorem ok_b34_37 : okI P13 I_b34_37 = true := by decide +kernel
theorem w0_b34_37 : (iP1 P13 I_b34_37 T_b34).wf = true := by decide +kernel
theorem k0_b34_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P13 I_b34_37 T_b34) = true := by decide +kernel
theorem w1_b34_37 : (iP2 P13 I_b34_37 T_b34).wf = true := by decide +kernel
theorem k1_b34_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P13 I_b34_37 T_b34) = true := by decide +kernel
theorem w2_b34_37 : (iP3 P13 I_b34_37 T_b34).wf = true := by decide +kernel
theorem k2_b34_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_b34_37 T_b34) = true := by decide +kernel
theorem w3_b34_37 : (iP4 P13 I_b34_37 T_b34).wf = true := by decide +kernel
theorem k3_b34_37 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_b34_37 T_b34) = true := by decide +kernel
theorem bx_b34_37 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_37.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_37.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_37 w0_b34_37 w1_b34_37 w2_b34_37 w3_b34_37 k0_b34_37 k1_b34_37 k2_b34_37 k3_b34_37 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_b34_38 : Iv := ⟨(21/128), (43/256), (3317/10000), (17589/50000), (1709/5000), (180751/100000), (89199/50000), (179567/100000), (85/512)⟩
theorem ok_b34_38 : okI P14 I_b34_38 = true := by decide +kernel
theorem w0_b34_38 : (iP1 P14 I_b34_38 T_b34).wf = true := by decide +kernel
theorem k0_b34_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_b34_38 T_b34) = true := by decide +kernel
theorem w1_b34_38 : (iP2 P14 I_b34_38 T_b34).wf = true := by decide +kernel
theorem k1_b34_38 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P14 I_b34_38 T_b34) = true := by decide +kernel
theorem w2_b34_38 : (iP3 P14 I_b34_38 T_b34).wf = true := by decide +kernel
theorem k2_b34_38 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P14 I_b34_38 T_b34) = true := by decide +kernel
theorem w3_b34_38 : (iP4 P14 I_b34_38 T_b34).wf = true := by decide +kernel
theorem k3_b34_38 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P14 I_b34_38 T_b34) = true := by decide +kernel
theorem bx_b34_38 {l Y x w1 w2 : ℝ} (M : MsgOk T_b34.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_b34_38.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_b34_38.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_b34.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_b34 l Y x w1 w2 :=
  int_sound ok_b34_38 w0_b34_38 w1_b34_38 w2_b34_38 w3_b34_38 k0_b34_38 k1_b34_38 k2_b34_38 k3_b34_38 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
