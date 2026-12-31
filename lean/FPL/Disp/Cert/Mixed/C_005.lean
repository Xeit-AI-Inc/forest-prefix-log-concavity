import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 005

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_95 : Iv := ⟨(5/16), (41/128), (13979/25000), (58999/100000), (57471/100000), (29079/25000), (113847/100000), (3596/3125), (81/256)⟩
theorem ok_c1a_95 : okI P14 I_c1a_95 = true := by decide +kernel
theorem w0_c1a_95 : (iP1 P14 I_c1a_95 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_95 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_95 T_c1a) = true := by decide +kernel
theorem w1_c1a_95 : (iP2 P14 I_c1a_95 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_95 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_95 T_c1a) = true := by decide +kernel
theorem w2_c1a_95 : (iP3 P14 I_c1a_95 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_95 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_95 T_c1a) = true := by decide +kernel
theorem w3_c1a_95 : (iP4 P14 I_c1a_95 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_95 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_95 T_c1a) = true := by decide +kernel
theorem bx_c1a_95 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_95.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_95.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_95 w0_c1a_95 w1_c1a_95 w2_c1a_95 w3_c1a_95 k0_c1a_95 k1_c1a_95 k2_c1a_95 k3_c1a_95 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_96 : Iv := ⟨(41/128), (21/64), (56981/100000), (751/1250), (3659/6250), (113847/100000), (111437/100000), (112633/100000), (83/256)⟩
theorem ok_c1a_96 : okI P14 I_c1a_96 = true := by decide +kernel
theorem w0_c1a_96 : (iP1 P14 I_c1a_96 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_96 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_96 T_c1a) = true := by decide +kernel
theorem w1_c1a_96 : (iP2 P14 I_c1a_96 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_96 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_96 T_c1a) = true := by decide +kernel
theorem w2_c1a_96 : (iP3 P14 I_c1a_96 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_96 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P14 I_c1a_96 T_c1a) = true := by decide +kernel
theorem w3_c1a_96 : (iP4 P14 I_c1a_96 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_96 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P14 I_c1a_96 T_c1a) = true := by decide +kernel
theorem bx_c1a_96 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_96.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_96.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_96 w0_c1a_96 w1_c1a_96 w2_c1a_96 w3_c1a_96 k0_c1a_96 k1_c1a_96 k2_c1a_96 k3_c1a_96 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_97 : Iv := ⟨(21/64), (11/32), (55947/100000), (6011/10000), (14513/25000), (111437/100000), (21357/20000), (54541/50000), (43/128)⟩
theorem ok_c1a_97 : okI P13 I_c1a_97 = true := by decide +kernel
theorem w0_c1a_97 : (iP1 P13 I_c1a_97 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_97 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_97 T_c1a) = true := by decide +kernel
theorem w1_c1a_97 : (iP2 P13 I_c1a_97 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_97 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_97 T_c1a) = true := by decide +kernel
theorem w2_c1a_97 : (iP3 P13 I_c1a_97 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_97 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP3 P13 I_c1a_97 T_c1a) = true := by decide +kernel
theorem w3_c1a_97 : (iP4 P13 I_c1a_97 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_97 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_97 T_c1a) = true := by decide +kernel
theorem bx_c1a_97 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_97.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_97.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_97 w0_c1a_97 w1_c1a_97 w2_c1a_97 w3_c1a_97 k0_c1a_97 k1_c1a_97 k2_c1a_97 k3_c1a_97 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_98 : Iv := ⟨(21/64), (43/128), (11607/20000), (1223/2000), (29803/50000), (111437/100000), (27271/25000), (27563/25000), (85/256)⟩
theorem ok_c1a_98 : okI P14 I_c1a_98 = true := by decide +kernel
theorem w0_c1a_98 : (iP1 P14 I_c1a_98 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_98 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P14 I_c1a_98 T_c1a) = true := by decide +kernel
theorem w1_c1a_98 : (iP2 P14 I_c1a_98 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_98 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_98 T_c1a) = true := by decide +kernel
theorem w2_c1a_98 : (iP3 P14 I_c1a_98 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_98 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP3 P14 I_c1a_98 T_c1a) = true := by decide +kernel
theorem w3_c1a_98 : (iP4 P14 I_c1a_98 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_98 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP4 P14 I_c1a_98 T_c1a) = true := by decide +kernel
theorem bx_c1a_98 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_98.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_98.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_98 w0_c1a_98 w1_c1a_98 w2_c1a_98 w3_c1a_98 k0_c1a_98 k1_c1a_98 k2_c1a_98 k3_c1a_98 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_99 : Iv := ⟨(43/128), (11/32), (29539/50000), (1944/3125), (60657/100000), (27271/25000), (21357/20000), (53963/50000), (87/256)⟩
theorem ok_c1a_99 : okI P14 I_c1a_99 = true := by decide +kernel
theorem w0_c1a_99 : (iP1 P14 I_c1a_99 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_99 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_99 T_c1a) = true := by decide +kernel
theorem w1_c1a_99 : (iP2 P14 I_c1a_99 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_99 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_99 T_c1a) = true := by decide +kernel
theorem w2_c1a_99 : (iP3 P14 I_c1a_99 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_99 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP3 P14 I_c1a_99 T_c1a) = true := by decide +kernel
theorem w3_c1a_99 : (iP4 P14 I_c1a_99 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_99 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP4 P14 I_c1a_99 T_c1a) = true := by decide +kernel
theorem bx_c1a_99 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_99.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_99.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_99 w0_c1a_99 w1_c1a_99 w2_c1a_99 w3_c1a_99 k0_c1a_99 k1_c1a_99 k2_c1a_99 k3_c1a_99 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_100 : Iv := ⟨(11/32), (23/64), (57967/100000), (62143/100000), (30039/50000), (21357/20000), (5117/5000), (13067/12500), (45/128)⟩
theorem ok_c1a_100 : okI P13 I_c1a_100 = true := by decide +kernel
theorem w0_c1a_100 : (iP1 P13 I_c1a_100 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_100 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_100 T_c1a) = true := by decide +kernel
theorem w1_c1a_100 : (iP2 P13 I_c1a_100 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_100 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_100 T_c1a) = true := by decide +kernel
theorem w2_c1a_100 : (iP3 P13 I_c1a_100 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_100 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_100 T_c1a) = true := by decide +kernel
theorem w3_c1a_100 : (iP4 P13 I_c1a_100 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_100 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_100 T_c1a) = true := by decide +kernel
theorem bx_c1a_100 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_100.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_100.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_100 w0_c1a_100 w1_c1a_100 w2_c1a_100 w3_c1a_100 k0_c1a_100 k1_c1a_100 k2_c1a_100 k3_c1a_100 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_101 : Iv := ⟨(23/64), (3/8), (59947/100000), (12827/20000), (12413/20000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_101 : okI P13 I_c1a_101 = true := by decide +kernel
theorem w0_c1a_101 : (iP1 P13 I_c1a_101 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_101 : check (.cut 2 .leaf .leaf) (iP1 P13 I_c1a_101 T_c1a) = true := by decide +kernel
theorem w1_c1a_101 : (iP2 P13 I_c1a_101 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_101 : check (.cut 2 .leaf .leaf) (iP2 P13 I_c1a_101 T_c1a) = true := by decide +kernel
theorem w2_c1a_101 : (iP3 P13 I_c1a_101 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_101 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P13 I_c1a_101 T_c1a) = true := by decide +kernel
theorem w3_c1a_101 : (iP4 P13 I_c1a_101 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_101 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P13 I_c1a_101 T_c1a) = true := by decide +kernel
theorem bx_c1a_101 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P13.lo:ℝ) ≤ l) (hi : l ≤ (P13.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_101.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_101.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_101 w0_c1a_101 w1_c1a_101 w2_c1a_101 w3_c1a_101 k0_c1a_101 k1_c1a_101 k2_c1a_101 k3_c1a_101 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_102 : Iv := ⟨(11/32), (45/128), (6011/10000), (12651/20000), (1928/3125), (21357/20000), (104537/100000), (105653/100000), (89/256)⟩
theorem ok_c1a_102 : okI P14 I_c1a_102 = true := by decide +kernel
theorem w0_c1a_102 : (iP1 P14 I_c1a_102 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_102 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_102 T_c1a) = true := by decide +kernel
theorem w1_c1a_102 : (iP2 P14 I_c1a_102 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_102 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_102 T_c1a) = true := by decide +kernel
theorem w2_c1a_102 : (iP3 P14 I_c1a_102 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_102 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP3 P14 I_c1a_102 T_c1a) = true := by decide +kernel
theorem w3_c1a_102 : (iP4 P14 I_c1a_102 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_102 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP4 P14 I_c1a_102 T_c1a) = true := by decide +kernel
theorem bx_c1a_102 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_102.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_102.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_102 w0_c1a_102 w1_c1a_102 w2_c1a_102 w3_c1a_102 k0_c1a_102 k1_c1a_102 k2_c1a_102 k3_c1a_102 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_103 : Iv := ⟨(45/128), (23/64), (15283/25000), (16073/25000), (31363/50000), (104537/100000), (5117/5000), (103431/100000), (91/256)⟩
theorem ok_c1a_103 : okI P14 I_c1a_103 = true := by decide +kernel
theorem w0_c1a_103 : (iP1 P14 I_c1a_103 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_103 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_103 T_c1a) = true := by decide +kernel
theorem w1_c1a_103 : (iP2 P14 I_c1a_103 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_103 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_103 T_c1a) = true := by decide +kernel
theorem w2_c1a_103 : (iP3 P14 I_c1a_103 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_103 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP3 P14 I_c1a_103 T_c1a) = true := by decide +kernel
theorem w3_c1a_103 : (iP4 P14 I_c1a_103 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_103 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) (.cut 2 .leaf .leaf)) (iP4 P14 I_c1a_103 T_c1a) = true := by decide +kernel
theorem bx_c1a_103 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_103.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_103.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_103 w0_c1a_103 w1_c1a_103 w2_c1a_103 w3_c1a_103 k0_c1a_103 k1_c1a_103 k2_c1a_103 k3_c1a_103 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_104 : Iv := ⟨(23/64), (3/8), (62143/100000), (66333/100000), (64261/100000), (5117/5000), (24521/25000), (25047/25000), (47/128)⟩
theorem ok_c1a_104 : okI P14 I_c1a_104 = true := by decide +kernel
theorem w0_c1a_104 : (iP1 P14 I_c1a_104 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_104 : check (.cut 2 .leaf .leaf) (iP1 P14 I_c1a_104 T_c1a) = true := by decide +kernel
theorem w1_c1a_104 : (iP2 P14 I_c1a_104 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_104 : check (.cut 2 .leaf .leaf) (iP2 P14 I_c1a_104 T_c1a) = true := by decide +kernel
theorem w2_c1a_104 : (iP3 P14 I_c1a_104 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_104 : check (.cut 2 (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (.cut 2 .leaf .leaf)) (iP3 P14 I_c1a_104 T_c1a) = true := by decide +kernel
theorem w3_c1a_104 : (iP4 P14 I_c1a_104 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_104 : check (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf) (iP4 P14 I_c1a_104 T_c1a) = true := by decide +kernel
theorem bx_c1a_104 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P14.lo:ℝ) ≤ l) (hi : l ≤ (P14.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_104.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_104.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_104 w0_c1a_104 w1_c1a_104 w2_c1a_104 w3_c1a_104 k0_c1a_104 k1_c1a_104 k2_c1a_104 k3_c1a_104 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_105 : Iv := ⟨(3/8), (25/64), (23617/50000), (12863/25000), (49367/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_105 : okI P9 I_c1a_105 = true := by decide +kernel
theorem w0_c1a_105 : (iP1 P9 I_c1a_105 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_105 : check .leaf (iP1 P9 I_c1a_105 T_c1a) = true := by decide +kernel
theorem w1_c1a_105 : (iP2 P9 I_c1a_105 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_105 : check .leaf (iP2 P9 I_c1a_105 T_c1a) = true := by decide +kernel
theorem w2_c1a_105 : (iP3 P9 I_c1a_105 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_105 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_105 T_c1a) = true := by decide +kernel
theorem w3_c1a_105 : (iP4 P9 I_c1a_105 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_105 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_105 T_c1a) = true := by decide +kernel
theorem bx_c1a_105 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_105.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_105.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_105 w0_c1a_105 w1_c1a_105 w2_c1a_105 w3_c1a_105 k0_c1a_105 k1_c1a_105 k2_c1a_105 k3_c1a_105 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_106 : Iv := ⟨(25/64), (13/32), (4879/10000), (6631/12500), (50943/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_106 : okI P9 I_c1a_106 = true := by decide +kernel
theorem w0_c1a_106 : (iP1 P9 I_c1a_106 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_106 : check .leaf (iP1 P9 I_c1a_106 T_c1a) = true := by decide +kernel
theorem w1_c1a_106 : (iP2 P9 I_c1a_106 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_106 : check .leaf (iP2 P9 I_c1a_106 T_c1a) = true := by decide +kernel
theorem w2_c1a_106 : (iP3 P9 I_c1a_106 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_106 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_106 T_c1a) = true := by decide +kernel
theorem w3_c1a_106 : (iP4 P9 I_c1a_106 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_106 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_106 T_c1a) = true := by decide +kernel
theorem bx_c1a_106 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_106.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_106.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_106 w0_c1a_106 w1_c1a_106 w2_c1a_106 w3_c1a_106 k0_c1a_106 k1_c1a_106 k2_c1a_106 k3_c1a_106 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_107 : Iv := ⟨(3/8), (13/32), (4983/10000), (27851/50000), (5281/10000), (24521/25000), (90079/100000), (47/50), (25/64)⟩
theorem ok_c1a_107 : okI P10 I_c1a_107 = true := by decide +kernel
theorem w0_c1a_107 : (iP1 P10 I_c1a_107 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_107 : check .leaf (iP1 P10 I_c1a_107 T_c1a) = true := by decide +kernel
theorem w1_c1a_107 : (iP2 P10 I_c1a_107 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_107 : check .leaf (iP2 P10 I_c1a_107 T_c1a) = true := by decide +kernel
theorem w2_c1a_107 : (iP3 P10 I_c1a_107 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_107 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P10 I_c1a_107 T_c1a) = true := by decide +kernel
theorem w3_c1a_107 : (iP4 P10 I_c1a_107 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_107 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_107 T_c1a) = true := by decide +kernel
theorem bx_c1a_107 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_107.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_107.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_107 w0_c1a_107 w1_c1a_107 w2_c1a_107 w3_c1a_107 k0_c1a_107 k1_c1a_107 k2_c1a_107 k3_c1a_107 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_108 : Iv := ⟨(13/32), (27/64), (50323/100000), (54619/100000), (3281/6250), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_108 : okI P9 I_c1a_108 = true := by decide +kernel
theorem w0_c1a_108 : (iP1 P9 I_c1a_108 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_108 : check .leaf (iP1 P9 I_c1a_108 T_c1a) = true := by decide +kernel
theorem w1_c1a_108 : (iP2 P9 I_c1a_108 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_108 : check .leaf (iP2 P9 I_c1a_108 T_c1a) = true := by decide +kernel
theorem w2_c1a_108 : (iP3 P9 I_c1a_108 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_108 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_108 T_c1a) = true := by decide +kernel
theorem w3_c1a_108 : (iP4 P9 I_c1a_108 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_108 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_108 T_c1a) = true := by decide +kernel
theorem bx_c1a_108 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_108.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_108.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_108 w0_c1a_108 w1_c1a_108 w2_c1a_108 w3_c1a_108 k0_c1a_108 k1_c1a_108 k2_c1a_108 k3_c1a_108 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_109 : Iv := ⟨(27/64), (7/16), (6479/12500), (28083/50000), (6753/12500), (17261/20000), (82669/100000), (84469/100000), (55/128)⟩
theorem ok_c1a_109 : okI P9 I_c1a_109 = true := by decide +kernel
theorem w0_c1a_109 : (iP1 P9 I_c1a_109 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_109 : check .leaf (iP1 P9 I_c1a_109 T_c1a) = true := by decide +kernel
theorem w1_c1a_109 : (iP2 P9 I_c1a_109 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_109 : check .leaf (iP2 P9 I_c1a_109 T_c1a) = true := by decide +kernel
theorem w2_c1a_109 : (iP3 P9 I_c1a_109 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_109 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP3 P9 I_c1a_109 T_c1a) = true := by decide +kernel
theorem w3_c1a_109 : (iP4 P9 I_c1a_109 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_109 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 (.cut 2 .leaf .leaf) .leaf)) (iP4 P9 I_c1a_109 T_c1a) = true := by decide +kernel
theorem bx_c1a_109 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P9.lo:ℝ) ≤ l) (hi : l ≤ (P9.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_109.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_109.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_109 w0_c1a_109 w1_c1a_109 w2_c1a_109 w3_c1a_109 k0_c1a_109 k1_c1a_109 k2_c1a_109 k3_c1a_109 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_110 : Iv := ⟨(13/32), (7/16), (6631/12500), (29467/50000), (14009/25000), (90079/100000), (82669/100000), (2697/3125), (27/64)⟩
theorem ok_c1a_110 : okI P10 I_c1a_110 = true := by decide +kernel
theorem w0_c1a_110 : (iP1 P10 I_c1a_110 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_110 : check .leaf (iP1 P10 I_c1a_110 T_c1a) = true := by decide +kernel
theorem w1_c1a_110 : (iP2 P10 I_c1a_110 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_110 : check .leaf (iP2 P10 I_c1a_110 T_c1a) = true := by decide +kernel
theorem w2_c1a_110 : (iP3 P10 I_c1a_110 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_110 : check (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 (.cut 2 .leaf .leaf) .leaf) .leaf)) .leaf) (iP3 P10 I_c1a_110 T_c1a) = true := by decide +kernel
theorem w3_c1a_110 : (iP4 P10 I_c1a_110 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_110 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P10 I_c1a_110 T_c1a) = true := by decide +kernel
theorem bx_c1a_110 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P10.lo:ℝ) ≤ l) (hi : l ≤ (P10.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_110.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_110.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_110 w0_c1a_110 w1_c1a_110 w2_c1a_110 w3_c1a_110 k0_c1a_110 k1_c1a_110 k2_c1a_110 k3_c1a_110 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_111 : Iv := ⟨(3/8), (25/64), (52361/100000), (56573/100000), (54491/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_111 : okI P7 I_c1a_111 = true := by decide +kernel
theorem w0_c1a_111 : (iP1 P7 I_c1a_111 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_111 : check .leaf (iP1 P7 I_c1a_111 T_c1a) = true := by decide +kernel
theorem w1_c1a_111 : (iP2 P7 I_c1a_111 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_111 : check .leaf (iP2 P7 I_c1a_111 T_c1a) = true := by decide +kernel
theorem w2_c1a_111 : (iP3 P7 I_c1a_111 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_111 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_111 T_c1a) = true := by decide +kernel
theorem w3_c1a_111 : (iP4 P7 I_c1a_111 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_111 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_111 T_c1a) = true := by decide +kernel
theorem bx_c1a_111 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_111.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_111.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_111 w0_c1a_111 w1_c1a_111 w2_c1a_111 w3_c1a_111 k0_c1a_111 k1_c1a_111 k2_c1a_111 k3_c1a_111 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_112 : Iv := ⟨(25/64), (13/32), (10809/20000), (29143/50000), (5619/10000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_112 : okI P7 I_c1a_112 = true := by decide +kernel
theorem w0_c1a_112 : (iP1 P7 I_c1a_112 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_112 : check .leaf (iP1 P7 I_c1a_112 T_c1a) = true := by decide +kernel
theorem w1_c1a_112 : (iP2 P7 I_c1a_112 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_112 : check .leaf (iP2 P7 I_c1a_112 T_c1a) = true := by decide +kernel
theorem w2_c1a_112 : (iP3 P7 I_c1a_112 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_112 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_112 T_c1a) = true := by decide +kernel
theorem w3_c1a_112 : (iP4 P7 I_c1a_112 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_112 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_112 T_c1a) = true := by decide +kernel
theorem bx_c1a_112 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_112.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_112.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_112 w0_c1a_112 w1_c1a_112 w2_c1a_112 w3_c1a_112 k0_c1a_112 k1_c1a_112 k2_c1a_112 k3_c1a_112 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_113 : Iv := ⟨(3/8), (25/64), (5483/10000), (29519/50000), (56957/100000), (24521/25000), (94001/100000), (4801/5000), (49/128)⟩
theorem ok_c1a_113 : okI P8 I_c1a_113 = true := by decide +kernel
theorem w0_c1a_113 : (iP1 P8 I_c1a_113 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_113 : check .leaf (iP1 P8 I_c1a_113 T_c1a) = true := by decide +kernel
theorem w1_c1a_113 : (iP2 P8 I_c1a_113 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_113 : check .leaf (iP2 P8 I_c1a_113 T_c1a) = true := by decide +kernel
theorem w2_c1a_113 : (iP3 P8 I_c1a_113 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_113 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P8 I_c1a_113 T_c1a) = true := by decide +kernel
theorem w3_c1a_113 : (iP4 P8 I_c1a_113 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_113 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_113 T_c1a) = true := by decide +kernel
theorem bx_c1a_113 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_113.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_113.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_113 w0_c1a_113 w1_c1a_113 w2_c1a_113 w3_c1a_113 k0_c1a_113 k1_c1a_113 k2_c1a_113 k3_c1a_113 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_114 : Iv := ⟨(25/64), (13/32), (56573/100000), (30403/50000), (58713/100000), (94001/100000), (90079/100000), (4601/5000), (51/128)⟩
theorem ok_c1a_114 : okI P8 I_c1a_114 = true := by decide +kernel
theorem w0_c1a_114 : (iP1 P8 I_c1a_114 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_114 : check .leaf (iP1 P8 I_c1a_114 T_c1a) = true := by decide +kernel
theorem w1_c1a_114 : (iP2 P8 I_c1a_114 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_114 : check .leaf (iP2 P8 I_c1a_114 T_c1a) = true := by decide +kernel
theorem w2_c1a_114 : (iP3 P8 I_c1a_114 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_114 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP3 P8 I_c1a_114 T_c1a) = true := by decide +kernel
theorem w3_c1a_114 : (iP4 P8 I_c1a_114 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_114 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P8 I_c1a_114 T_c1a) = true := by decide +kernel
theorem bx_c1a_114 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P8.lo:ℝ) ≤ l) (hi : l ≤ (P8.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_114.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_114.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_114 w0_c1a_114 w1_c1a_114 w2_c1a_114 w3_c1a_114 k0_c1a_114 k1_c1a_114 k2_c1a_114 k3_c1a_114 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_115 : Iv := ⟨(13/32), (27/64), (27851/50000), (59971/100000), (2893/5000), (90079/100000), (17261/20000), (88173/100000), (53/128)⟩
theorem ok_c1a_115 : okI P7 I_c1a_115 = true := by decide +kernel
theorem w0_c1a_115 : (iP1 P7 I_c1a_115 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_115 : check .leaf (iP1 P7 I_c1a_115 T_c1a) = true := by decide +kernel
theorem w1_c1a_115 : (iP2 P7 I_c1a_115 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_115 : check .leaf (iP2 P7 I_c1a_115 T_c1a) = true := by decide +kernel
theorem w2_c1a_115 : (iP3 P7 I_c1a_115 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_115 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P7 I_c1a_115 T_c1a) = true := by decide +kernel
theorem w3_c1a_115 : (iP4 P7 I_c1a_115 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_115 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP4 P7 I_c1a_115 T_c1a) = true := by decide +kernel
theorem bx_c1a_115 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P7.lo:ℝ) ≤ l) (hi : l ≤ (P7.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_115.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_115.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_115 w0_c1a_115 w1_c1a_115 w2_c1a_115 w3_c1a_115 k0_c1a_115 k1_c1a_115 k2_c1a_115 k3_c1a_115 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
