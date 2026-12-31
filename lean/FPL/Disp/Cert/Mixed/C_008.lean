import FPL.Disp.Mixed.Data

/-!
# 5.6(b) (computation) on [1.61, 2.51], part 008

Kernel checks of cells of the certificate of `FPL/Disp/Mixed/Window.lean`: on each cell four polynomials are positive.

S is claimed, not established.
-/

namespace FPL.Disp.Mixed.Window
open FPL FPL.Disp.Poly
set_option maxRecDepth 100000
def I_c1a_179 : Iv := ⟨(11/16), (3/4), (1863/2500), (10819/12500), (40359/50000), (3747/10000), (28769/100000), (33023/100000), (23/32)⟩
theorem ok_c1a_179 : okI P5 I_c1a_179 = true := by decide +kernel
theorem w0_c1a_179 : (iP1 P5 I_c1a_179 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_179 : check .leaf (iP1 P5 I_c1a_179 T_c1a) = true := by decide +kernel
theorem w1_c1a_179 : (iP2 P5 I_c1a_179 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_179 : check .leaf (iP2 P5 I_c1a_179 T_c1a) = true := by decide +kernel
theorem w2_c1a_179 : (iP3 P5 I_c1a_179 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_179 : check .leaf (iP3 P5 I_c1a_179 T_c1a) = true := by decide +kernel
theorem w3_c1a_179 : (iP4 P5 I_c1a_179 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_179 : check .leaf (iP4 P5 I_c1a_179 T_c1a) = true := by decide +kernel
theorem bx_c1a_179 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P5.lo:ℝ) ≤ l) (hi : l ≤ (P5.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_179.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_179.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_179 w0_c1a_179 w1_c1a_179 w2_c1a_179 w3_c1a_179 k0_c1a_179 k1_c1a_179 k2_c1a_179 k3_c1a_179 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_180 : Iv := ⟨(5/8), (3/4), (76401/100000), (23353/25000), (85269/100000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c1a_180 : okI P6 I_c1a_180 = true := by decide +kernel
theorem w0_c1a_180 : (iP1 P6 I_c1a_180 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_180 : check .leaf (iP1 P6 I_c1a_180 T_c1a) = true := by decide +kernel
theorem w1_c1a_180 : (iP2 P6 I_c1a_180 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_180 : check .leaf (iP2 P6 I_c1a_180 T_c1a) = true := by decide +kernel
theorem w2_c1a_180 : (iP3 P6 I_c1a_180 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_180 : check (.cut 2 .leaf .leaf) (iP3 P6 I_c1a_180 T_c1a) = true := by decide +kernel
theorem w3_c1a_180 : (iP4 P6 I_c1a_180 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_180 : check .leaf (iP4 P6 I_c1a_180 T_c1a) = true := by decide +kernel
theorem bx_c1a_180 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P6.lo:ℝ) ≤ l) (hi : l ≤ (P6.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_180.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_180.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_180 w0_c1a_180 w1_c1a_180 w2_c1a_180 w3_c1a_180 k0_c1a_180 k1_c1a_180 k2_c1a_180 k3_c1a_180 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_181 : Iv := ⟨(5/8), (3/4), (16549/20000), (21173/20000), (94973/100000), (47001/100000), (28769/100000), (37469/100000), (11/16)⟩
theorem ok_c1a_181 : okI P2 I_c1a_181 = true := by decide +kernel
theorem w0_c1a_181 : (iP1 P2 I_c1a_181 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_181 : check .leaf (iP1 P2 I_c1a_181 T_c1a) = true := by decide +kernel
theorem w1_c1a_181 : (iP2 P2 I_c1a_181 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_181 : check .leaf (iP2 P2 I_c1a_181 T_c1a) = true := by decide +kernel
theorem w2_c1a_181 : (iP3 P2 I_c1a_181 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_181 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P2 I_c1a_181 T_c1a) = true := by decide +kernel
theorem w3_c1a_181 : (iP4 P2 I_c1a_181 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_181 : check (.cut 2 .leaf .leaf) (iP4 P2 I_c1a_181 T_c1a) = true := by decide +kernel
theorem bx_c1a_181 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_181.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_181.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_181 w0_c1a_181 w1_c1a_181 w2_c1a_181 w3_c1a_181 k0_c1a_181 k1_c1a_181 k2_c1a_181 k3_c1a_181 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_182 : Iv := ⟨(3/4), (7/8), (15837/20000), (116197/100000), (19879/20000), (28769/100000), (6677/50000), (20763/100000), (13/16)⟩
theorem ok_c1a_182 : okI P0 I_c1a_182 = true := by decide +kernel
theorem w0_c1a_182 : (iP1 P0 I_c1a_182 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_182 : check .leaf (iP1 P0 I_c1a_182 T_c1a) = true := by decide +kernel
theorem w1_c1a_182 : (iP2 P0 I_c1a_182 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_182 : check .leaf (iP2 P0 I_c1a_182 T_c1a) = true := by decide +kernel
theorem w2_c1a_182 : (iP3 P0 I_c1a_182 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_182 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1a_182 T_c1a) = true := by decide +kernel
theorem w3_c1a_182 : (iP4 P0 I_c1a_182 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_182 : check (.cut 0 .leaf .leaf) (iP4 P0 I_c1a_182 T_c1a) = true := by decide +kernel
theorem bx_c1a_182 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_182.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_182.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_182 w0_c1a_182 w1_c1a_182 w2_c1a_182 w3_c1a_182 k0_c1a_182 k1_c1a_182 k2_c1a_182 k3_c1a_182 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1a_183 : Iv := ⟨(7/8), (1), (8791/10000), (125561/100000), (108499/100000), (6677/50000), (0), (0), (1)⟩
theorem ok_c1a_183 : okI P0 I_c1a_183 = true := by decide +kernel
theorem w0_c1a_183 : (iP1 P0 I_c1a_183 T_c1a).wf = true := by decide +kernel
theorem k0_c1a_183 : check .leaf (iP1 P0 I_c1a_183 T_c1a) = true := by decide +kernel
theorem w1_c1a_183 : (iP2 P0 I_c1a_183 T_c1a).wf = true := by decide +kernel
theorem k1_c1a_183 : check .leaf (iP2 P0 I_c1a_183 T_c1a) = true := by decide +kernel
theorem w2_c1a_183 : (iP3 P0 I_c1a_183 T_c1a).wf = true := by decide +kernel
theorem k2_c1a_183 : check .leaf (iP3 P0 I_c1a_183 T_c1a) = true := by decide +kernel
theorem w3_c1a_183 : (iP4 P0 I_c1a_183 T_c1a).wf = true := by decide +kernel
theorem k3_c1a_183 : check .leaf (iP4 P0 I_c1a_183 T_c1a) = true := by decide +kernel
theorem bx_c1a_183 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1a.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1a_183.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1a_183.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1a.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1a l Y x w1 w2 :=
  int_sound ok_c1a_183 w0_c1a_183 w1_c1a_183 w2_c1a_183 w3_c1a_183 k0_c1a_183 k1_c1a_183 k2_c1a_183 k3_c1a_183 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_0 : Iv := ⟨(0), (1/128), (0), (1941/100000), (61/6250), (0), (121301/25000), (242601/50000), (1)⟩
theorem ok_c1b_0 : okT P0 I_c1b_0 = true := by decide +kernel
theorem w0_c1b_0 : (tP1 P0 I_c1b_0 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_0 : check .leaf (tP1 P0 I_c1b_0 T_c1b) = true := by decide +kernel
theorem w1_c1b_0 : (tP2 P0 I_c1b_0 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_0 : check .leaf (tP2 P0 I_c1b_0 T_c1b) = true := by decide +kernel
theorem w2_c1b_0 : (tP3 P0 I_c1b_0 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_0 : check .leaf (tP3 P0 I_c1b_0 T_c1b) = true := by decide +kernel
theorem w3_c1b_0 : (tP4 P0 I_c1b_0 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_0 : check .leaf (tP4 P0 I_c1b_0 T_c1b) = true := by decide +kernel
theorem bx_c1b_0 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he1 : Real.exp (-Y) ≤ (I_c1b_0.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  tail_sound ok_c1b_0 w0_c1b_0 w1_c1b_0 w2_c1b_0 w3_c1b_0 k0_c1b_0 k1_c1b_0 k2_c1b_0 k3_c1b_0 M lo hi Y0 he1 x0 x1 hr
def I_c1b_1 : Iv := ⟨(1/128), (1/64), (1249/100000), (1923/50000), (1279/50000), (121301/25000), (415889/100000), (27791/6250), (3/256)⟩
theorem ok_c1b_1 : okI P0 I_c1b_1 = true := by decide +kernel
theorem w0_c1b_1 : (iP1 P0 I_c1b_1 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_1 : check .leaf (iP1 P0 I_c1b_1 T_c1b) = true := by decide +kernel
theorem w1_c1b_1 : (iP2 P0 I_c1b_1 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_1 : check .leaf (iP2 P0 I_c1b_1 T_c1b) = true := by decide +kernel
theorem w2_c1b_1 : (iP3 P0 I_c1b_1 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_1 : check .leaf (iP3 P0 I_c1b_1 T_c1b) = true := by decide +kernel
theorem w3_c1b_1 : (iP4 P0 I_c1b_1 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_1 : check .leaf (iP4 P0 I_c1b_1 T_c1b) = true := by decide +kernel
theorem bx_c1b_1 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_1.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_1.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_1 w0_c1b_1 w1_c1b_1 w2_c1b_1 w3_c1b_1 k0_c1b_1 k1_c1b_1 k2_c1b_1 k3_c1b_1 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_2 : Iv := ⟨(1/64), (1/32), (621/25000), (7551/100000), (5051/100000), (415889/100000), (173287/50000), (375341/100000), (3/128)⟩
theorem ok_c1b_2 : okI P0 I_c1b_2 = true := by decide +kernel
theorem w0_c1b_2 : (iP1 P0 I_c1b_2 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_2 : check (.cut 2 .leaf .leaf) (iP1 P0 I_c1b_2 T_c1b) = true := by decide +kernel
theorem w1_c1b_2 : (iP2 P0 I_c1b_2 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_2 : check (.cut 2 .leaf .leaf) (iP2 P0 I_c1b_2 T_c1b) = true := by decide +kernel
theorem w2_c1b_2 : (iP3 P0 I_c1b_2 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_2 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1b_2 T_c1b) = true := by decide +kernel
theorem w3_c1b_2 : (iP4 P0 I_c1b_2 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_2 : check (.cut 2 .leaf .leaf) (iP4 P0 I_c1b_2 T_c1b) = true := by decide +kernel
theorem bx_c1b_2 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_2.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_2.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_2 w0_c1b_2 w1_c1b_2 w2_c1b_2 w3_c1b_2 k0_c1b_2 k1_c1b_2 k2_c1b_2 k3_c1b_2 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_3 : Iv := ⟨(1/32), (1/16), (1227/25000), (3643/25000), (4929/50000), (173287/50000), (13863/5000), (153013/50000), (3/64)⟩
theorem ok_c1b_3 : okI P0 I_c1b_3 = true := by decide +kernel
theorem w0_c1b_3 : (iP1 P0 I_c1b_3 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P0 I_c1b_3 T_c1b) = true := by decide +kernel
theorem w1_c1b_3 : (iP2 P0 I_c1b_3 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_3 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c1b_3 T_c1b) = true := by decide +kernel
theorem w2_c1b_3 : (iP3 P0 I_c1b_3 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_3 : check (.cut 2 .leaf .leaf) (iP3 P0 I_c1b_3 T_c1b) = true := by decide +kernel
theorem w3_c1b_3 : (iP4 P0 I_c1b_3 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_3 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_c1b_3 T_c1b) = true := by decide +kernel
theorem bx_c1b_3 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_3.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_3.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_3 w0_c1b_3 w1_c1b_3 w2_c1b_3 w3_c1b_3 k0_c1b_3 k1_c1b_3 k2_c1b_3 k3_c1b_3 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_4 : Iv := ⟨(1/16), (5/64), (9587/100000), (3581/20000), (6917/50000), (13863/5000), (50989/20000), (6637/2500), (9/128)⟩
theorem ok_c1b_4 : okI P0 I_c1b_4 = true := by decide +kernel
theorem w0_c1b_4 : (iP1 P0 I_c1b_4 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_4 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P0 I_c1b_4 T_c1b) = true := by decide +kernel
theorem w1_c1b_4 : (iP2 P0 I_c1b_4 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P0 I_c1b_4 T_c1b) = true := by decide +kernel
theorem w2_c1b_4 : (iP3 P0 I_c1b_4 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_4 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP3 P0 I_c1b_4 T_c1b) = true := by decide +kernel
theorem w3_c1b_4 : (iP4 P0 I_c1b_4 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_4 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP4 P0 I_c1b_4 T_c1b) = true := by decide +kernel
theorem bx_c1b_4 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_4.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_4.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_4 w0_c1b_4 w1_c1b_4 w2_c1b_4 w3_c1b_4 k0_c1b_4 k1_c1b_4 k2_c1b_4 k3_c1b_4 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_5 : Iv := ⟨(5/64), (11/128), (11847/100000), (4883/25000), (3941/25000), (50989/20000), (122707/50000), (50013/20000), (21/256)⟩
theorem ok_c1b_5 : okI P0 I_c1b_5 = true := by decide +kernel
theorem w0_c1b_5 : (iP1 P0 I_c1b_5 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P0 I_c1b_5 T_c1b) = true := by decide +kernel
theorem w1_c1b_5 : (iP2 P0 I_c1b_5 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_c1b_5 T_c1b) = true := by decide +kernel
theorem w2_c1b_5 : (iP3 P0 I_c1b_5 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P0 I_c1b_5 T_c1b) = true := by decide +kernel
theorem w3_c1b_5 : (iP4 P0 I_c1b_5 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_5 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P0 I_c1b_5 T_c1b) = true := by decide +kernel
theorem bx_c1b_5 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_5.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_5.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_5 w0_c1b_5 w1_c1b_5 w2_c1b_5 w3_c1b_5 k0_c1b_5 k1_c1b_5 k2_c1b_5 k3_c1b_5 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_6 : Iv := ⟨(11/128), (3/32), (6479/50000), (5283/25000), (1713/10000), (122707/50000), (236713/100000), (30121/12500), (23/256)⟩
theorem ok_c1b_6 : okI P0 I_c1b_6 = true := by decide +kernel
theorem w0_c1b_6 : (iP1 P0 I_c1b_6 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P0 I_c1b_6 T_c1b) = true := by decide +kernel
theorem w1_c1b_6 : (iP2 P0 I_c1b_6 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P0 I_c1b_6 T_c1b) = true := by decide +kernel
theorem w2_c1b_6 : (iP3 P0 I_c1b_6 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P0 I_c1b_6 T_c1b) = true := by decide +kernel
theorem w3_c1b_6 : (iP4 P0 I_c1b_6 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_6 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P0 I_c1b_6 T_c1b) = true := by decide +kernel
theorem bx_c1b_6 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P0.lo:ℝ) ≤ l) (hi : l ≤ (P0.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_6.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_6.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_6 w0_c1b_6 w1_c1b_6 w2_c1b_6 w3_c1b_6 k0_c1b_6 k1_c1b_6 k2_c1b_6 k3_c1b_6 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_7 : Iv := ⟨(3/32), (7/64), (14057/100000), (20319/100000), (8619/50000), (236713/100000), (110649/50000), (228707/100000), (13/128)⟩
theorem ok_c1b_7 : okI P1 I_c1b_7 = true := by decide +kernel
theorem w0_c1b_7 : (iP1 P1 I_c1b_7 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_7 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1b_7 T_c1b) = true := by decide +kernel
theorem w1_c1b_7 : (iP2 P1 I_c1b_7 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_7 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_7 T_c1b) = true := by decide +kernel
theorem w2_c1b_7 : (iP3 P1 I_c1b_7 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_7 : check (.cut 2 .leaf .leaf) (iP3 P1 I_c1b_7 T_c1b) = true := by decide +kernel
theorem w3_c1b_7 : (iP4 P1 I_c1b_7 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_7 : check (.cut 2 .leaf .leaf) (iP4 P1 I_c1b_7 T_c1b) = true := by decide +kernel
theorem bx_c1b_7 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_7.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_7.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_7 w0_c1b_7 w1_c1b_7 w2_c1b_7 w3_c1b_7 k0_c1b_7 k1_c1b_7 k2_c1b_7 k3_c1b_7 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_8 : Iv := ⟨(3/32), (13/128), (17657/100000), (22707/100000), (4043/20000), (236713/100000), (228709/100000), (232629/100000), (25/256)⟩
theorem ok_c1b_8 : okI P2 I_c1b_8 = true := by decide +kernel
theorem w0_c1b_8 : (iP1 P2 I_c1b_8 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1b_8 T_c1b) = true := by decide +kernel
theorem w1_c1b_8 : (iP2 P2 I_c1b_8 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1b_8 T_c1b) = true := by decide +kernel
theorem w2_c1b_8 : (iP3 P2 I_c1b_8 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP3 P2 I_c1b_8 T_c1b) = true := by decide +kernel
theorem w3_c1b_8 : (iP4 P2 I_c1b_8 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_8 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf .leaf)) (iP4 P2 I_c1b_8 T_c1b) = true := by decide +kernel
theorem bx_c1b_8 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_8.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_8.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_8 w0_c1b_8 w1_c1b_8 w2_c1b_8 w3_c1b_8 k0_c1b_8 k1_c1b_8 k2_c1b_8 k3_c1b_8 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_9 : Iv := ⟨(13/128), (7/64), (18997/100000), (24257/100000), (21663/100000), (228709/100000), (110649/50000), (224933/100000), (27/256)⟩
theorem ok_c1b_9 : okI P2 I_c1b_9 = true := by decide +kernel
theorem w0_c1b_9 : (iP1 P2 I_c1b_9 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1b_9 T_c1b) = true := by decide +kernel
theorem w1_c1b_9 : (iP2 P2 I_c1b_9 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1b_9 T_c1b) = true := by decide +kernel
theorem w2_c1b_9 : (iP3 P2 I_c1b_9 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c1b_9 T_c1b) = true := by decide +kernel
theorem w3_c1b_9 : (iP4 P2 I_c1b_9 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_9 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c1b_9 T_c1b) = true := by decide +kernel
theorem bx_c1b_9 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_9.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_9.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_9 w0_c1b_9 w1_c1b_9 w2_c1b_9 w3_c1b_9 k0_c1b_9 k1_c1b_9 k2_c1b_9 k3_c1b_9 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_10 : Iv := ⟨(7/64), (1/8), (16219/100000), (716/3125), (19623/100000), (110649/50000), (41589/20000), (214397/100000), (15/128)⟩
theorem ok_c1b_10 : okI P1 I_c1b_10 = true := by decide +kernel
theorem w0_c1b_10 : (iP1 P1 I_c1b_10 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_10 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1b_10 T_c1b) = true := by decide +kernel
theorem w1_c1b_10 : (iP2 P1 I_c1b_10 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_10 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_10 T_c1b) = true := by decide +kernel
theorem w2_c1b_10 : (iP3 P1 I_c1b_10 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_10 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c1b_10 T_c1b) = true := by decide +kernel
theorem w3_c1b_10 : (iP4 P1 I_c1b_10 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_10 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP4 P1 I_c1b_10 T_c1b) = true := by decide +kernel
theorem bx_c1b_10 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_10.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_10.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_10 w0_c1b_10 w1_c1b_10 w2_c1b_10 w3_c1b_10 k0_c1b_10 k1_c1b_10 k2_c1b_10 k3_c1b_10 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_11 : Iv := ⟨(7/64), (15/128), (20319/100000), (3223/12500), (2309/10000), (110649/50000), (214399/100000), (217787/100000), (29/256)⟩
theorem ok_c1b_11 : okI P2 I_c1b_11 = true := by decide +kernel
theorem w0_c1b_11 : (iP1 P2 I_c1b_11 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1b_11 T_c1b) = true := by decide +kernel
theorem w1_c1b_11 : (iP2 P2 I_c1b_11 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_11 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1b_11 T_c1b) = true := by decide +kernel
theorem w2_c1b_11 : (iP3 P2 I_c1b_11 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_11 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P2 I_c1b_11 T_c1b) = true := by decide +kernel
theorem w3_c1b_11 : (iP4 P2 I_c1b_11 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_11 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P2 I_c1b_11 T_c1b) = true := by decide +kernel
theorem bx_c1b_11 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_11.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_11.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_11 w0_c1b_11 w1_c1b_11 w2_c1b_11 w3_c1b_11 k0_c1b_11 k1_c1b_11 k2_c1b_11 k3_c1b_11 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_12 : Iv := ⟨(15/128), (1/8), (2703/12500), (3411/12500), (24497/100000), (214399/100000), (41589/20000), (105559/50000), (31/256)⟩
theorem ok_c1b_12 : okI P2 I_c1b_12 = true := by decide +kernel
theorem w0_c1b_12 : (iP1 P2 I_c1b_12 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP1 P2 I_c1b_12 T_c1b) = true := by decide +kernel
theorem w1_c1b_12 : (iP2 P2 I_c1b_12 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_12 : check (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf) (iP2 P2 I_c1b_12 T_c1b) = true := by decide +kernel
theorem w2_c1b_12 : (iP3 P2 I_c1b_12 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_12 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP3 P2 I_c1b_12 T_c1b) = true := by decide +kernel
theorem w3_c1b_12 : (iP4 P2 I_c1b_12 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_12 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf .leaf) .leaf))) (iP4 P2 I_c1b_12 T_c1b) = true := by decide +kernel
theorem bx_c1b_12 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_12.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_12.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_12 w0_c1b_12 w1_c1b_12 w2_c1b_12 w3_c1b_12 k0_c1b_12 k1_c1b_12 k2_c1b_12 k3_c1b_12 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_13 : Iv := ⟨(1/8), (5/32), (573/3125), (872/3125), (5809/25000), (41589/20000), (18563/10000), (39233/20000), (9/64)⟩
theorem ok_c1b_13 : okI P1 I_c1b_13 = true := by decide +kernel
theorem w0_c1b_13 : (iP1 P1 I_c1b_13 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_13 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P1 I_c1b_13 T_c1b) = true := by decide +kernel
theorem w1_c1b_13 : (iP2 P1 I_c1b_13 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_13 : check (.cut 2 .leaf .leaf) (iP2 P1 I_c1b_13 T_c1b) = true := by decide +kernel
theorem w2_c1b_13 : (iP3 P1 I_c1b_13 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_13 : check (.cut 2 .leaf (.cut 2 .leaf .leaf)) (iP3 P1 I_c1b_13 T_c1b) = true := by decide +kernel
theorem w3_c1b_13 : (iP4 P1 I_c1b_13 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_13 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P1 I_c1b_13 T_c1b) = true := by decide +kernel
theorem bx_c1b_13 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P1.lo:ℝ) ≤ l) (hi : l ≤ (P1.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_13.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_13.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_13 w0_c1b_13 w1_c1b_13 w2_c1b_13 w3_c1b_13 k0_c1b_13 k1_c1b_13 k2_c1b_13 k3_c1b_13 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_14 : Iv := ⟨(1/8), (17/128), (716/3125), (28769/100000), (5177/20000), (41589/20000), (100941/50000), (102433/50000), (33/256)⟩
theorem ok_c1b_14 : okI P2 I_c1b_14 = true := by decide +kernel
theorem w0_c1b_14 : (iP1 P2 I_c1b_14 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P2 I_c1b_14 T_c1b) = true := by decide +kernel
theorem w1_c1b_14 : (iP2 P2 I_c1b_14 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_14 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP2 P2 I_c1b_14 T_c1b) = true := by decide +kernel
theorem w2_c1b_14 : (iP3 P2 I_c1b_14 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_14 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf))) (iP3 P2 I_c1b_14 T_c1b) = true := by decide +kernel
theorem w3_c1b_14 : (iP4 P2 I_c1b_14 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_14 : check (.cut 2 (.cut 2 .leaf .leaf) (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 (.cut 2 .leaf (.cut 2 .leaf .leaf)) .leaf)) .leaf))) (iP4 P2 I_c1b_14 T_c1b) = true := by decide +kernel
theorem bx_c1b_14 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P2.lo:ℝ) ≤ l) (hi : l ≤ (P2.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_14.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_14.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_14 w0_c1b_14 w1_c1b_14 w2_c1b_14 w3_c1b_14 k0_c1b_14 k1_c1b_14 k2_c1b_14 k3_c1b_14 M lo hi Y0 he0 he1 x0 x1 hr hw
def I_c1b_15 : Iv := ⟨(17/128), (9/64), (3023/12500), (27863/100000), (13021/50000), (100941/50000), (196167/100000), (99491/50000), (35/256)⟩
theorem ok_c1b_15 : okI P3 I_c1b_15 = true := by decide +kernel
theorem w0_c1b_15 : (iP1 P3 I_c1b_15 T_c1b).wf = true := by decide +kernel
theorem k0_c1b_15 : check (.cut 2 (.cut 2 .leaf .leaf) .leaf) (iP1 P3 I_c1b_15 T_c1b) = true := by decide +kernel
theorem w1_c1b_15 : (iP2 P3 I_c1b_15 T_c1b).wf = true := by decide +kernel
theorem k1_c1b_15 : check (.cut 2 .leaf .leaf) (iP2 P3 I_c1b_15 T_c1b) = true := by decide +kernel
theorem w2_c1b_15 : (iP3 P3 I_c1b_15 T_c1b).wf = true := by decide +kernel
theorem k2_c1b_15 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP3 P3 I_c1b_15 T_c1b) = true := by decide +kernel
theorem w3_c1b_15 : (iP4 P3 I_c1b_15 T_c1b).wf = true := by decide +kernel
theorem k3_c1b_15 : check (.cut 2 .leaf (.cut 2 .leaf (.cut 2 .leaf .leaf))) (iP4 P3 I_c1b_15 T_c1b) = true := by decide +kernel
theorem bx_c1b_15 {l Y x w1 w2 : ℝ} (M : MsgOk T_c1b.msg l) (lo : (P3.lo:ℝ) ≤ l) (hi : l ≤ (P3.hi:ℝ))
    (Y0 : 0 ≤ Y) (he0 : (I_c1b_15.e0:ℝ) ≤ Real.exp (-Y)) (he1 : Real.exp (-Y) ≤ (I_c1b_15.e1:ℝ))
    (x0 : 0 ≤ x) (x1 : x ≤ xmax l Y) (hr : T_c1b.root = true → x = 0) (hw : Y = 0 → w1 = 0 ∧ w2 = 0) :
    Holds Pg T_c1b l Y x w1 w2 :=
  int_sound ok_c1b_15 w0_c1b_15 w1_c1b_15 w2_c1b_15 w3_c1b_15 k0_c1b_15 k1_c1b_15 k2_c1b_15 k3_c1b_15 M lo hi Y0 he0 he1 x0 x1 hr hw
end FPL.Disp.Mixed.Window
