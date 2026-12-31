import FPL.Disp.Joint.Pieces

/-!
# 5.6(a) (data): width, piece A1

`λ` in `[1/4, 1/2]`, `ω ≤ 7/8`.

S is claimed, not established.
-/

namespace FPL.Disp.Joint.PA1
open FPL
set_option maxRecDepth 100000
def P : Par := ⟨2, 2, 8, 7, true, 0, 256⟩
def H0 : Tbl := [[24334, -8703], [-11382, 5675]]
def H1 : Tbl := [[16852, -328], [-1910, -316]]
def al0 : Tbl := [[4117, -162], [-2277, 508]]
def al1 : Tbl := [[4148, -577], [-519, 491]]
def g0 : Tbl := [[-22314, -9372], [-24002, 1197], [10312, 4253]]
def g1 : Tbl := [[-6315, 4273], [29, 23], [-2752, -128]]
def th0 : Tbl := [[87773, 92], [11529, -3415], [-10280, 83]]
def th1 : Tbl := [[5502, 864], [1728, -978], [1767, -970]]
def tl_w1a : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := (.cut 1 .leaf .leaf) }
def iv_w1a_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1a_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_w1a : List Iv := [iv_w1a_0, iv_w1a_1, iv_w1a_2, iv_w1a_3, iv_w1a_4, iv_w1a_5, iv_w1a_6, iv_w1a_7, iv_w1a_8, iv_w1a_9, iv_w1a_10, iv_w1a_11, iv_w1a_12, iv_w1a_13]
def ty_w1a : Typ := tyA ⟨al1, g1, H1⟩ ⟨al0, g0, H0⟩ th0 true true false
theorem tail_w1a : checkTl P ty_w1a tl_w1a = true := by decide +kernel
theorem chain_w1a : chain P.N tl_w1a.e1 ivs_w1a = true := by decide +kernel
theorem ok_iv_w1a_0 : checkIv P ty_w1a iv_w1a_0 = true := by decide +kernel
theorem ok_iv_w1a_1 : checkIv P ty_w1a iv_w1a_1 = true := by decide +kernel
theorem ok_iv_w1a_2 : checkIv P ty_w1a iv_w1a_2 = true := by decide +kernel
theorem ok_iv_w1a_3 : checkIv P ty_w1a iv_w1a_3 = true := by decide +kernel
theorem ok_iv_w1a_4 : checkIv P ty_w1a iv_w1a_4 = true := by decide +kernel
theorem ok_iv_w1a_5 : checkIv P ty_w1a iv_w1a_5 = true := by decide +kernel
theorem ok_iv_w1a_6 : checkIv P ty_w1a iv_w1a_6 = true := by decide +kernel
theorem ok_iv_w1a_7 : checkIv P ty_w1a iv_w1a_7 = true := by decide +kernel
theorem ok_iv_w1a_8 : checkIv P ty_w1a iv_w1a_8 = true := by decide +kernel
theorem ok_iv_w1a_9 : checkIv P ty_w1a iv_w1a_9 = true := by decide +kernel
theorem ok_iv_w1a_10 : checkIv P ty_w1a iv_w1a_10 = true := by decide +kernel
theorem ok_iv_w1a_11 : checkIv P ty_w1a iv_w1a_11 = true := by decide +kernel
theorem ok_iv_w1a_12 : checkIv P ty_w1a iv_w1a_12 = true := by decide +kernel
theorem ok_iv_w1a_13 : checkIv P ty_w1a iv_w1a_13 = true := by decide +kernel
theorem all_w1a : checkAll P ty_w1a tl_w1a ivs_w1a = true := by
  unfold checkAll ivs_w1a
  rw [tail_w1a, show chain P.N tl_w1a.e1 [iv_w1a_0, iv_w1a_1, iv_w1a_2, iv_w1a_3, iv_w1a_4, iv_w1a_5, iv_w1a_6, iv_w1a_7, iv_w1a_8, iv_w1a_9, iv_w1a_10, iv_w1a_11, iv_w1a_12, iv_w1a_13] = true from chain_w1a]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w1a_0, ok_iv_w1a_1, ok_iv_w1a_2, ok_iv_w1a_3, ok_iv_w1a_4, ok_iv_w1a_5, ok_iv_w1a_6, ok_iv_w1a_7, ok_iv_w1a_8, ok_iv_w1a_9, ok_iv_w1a_10, ok_iv_w1a_11, ok_iv_w1a_12, ok_iv_w1a_13]
def tl_w1b : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w1b_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_w1b : List Iv := [iv_w1b_0, iv_w1b_1, iv_w1b_2, iv_w1b_3, iv_w1b_4, iv_w1b_5, iv_w1b_6, iv_w1b_7, iv_w1b_8, iv_w1b_9, iv_w1b_10, iv_w1b_11, iv_w1b_12, iv_w1b_13]
def ty_w1b : Typ := tyA ⟨al1, g1, H1⟩ ⟨al0, g0, H0⟩ th1 true false false
theorem tail_w1b : checkTl P ty_w1b tl_w1b = true := by decide +kernel
theorem chain_w1b : chain P.N tl_w1b.e1 ivs_w1b = true := by decide +kernel
theorem ok_iv_w1b_0 : checkIv P ty_w1b iv_w1b_0 = true := by decide +kernel
theorem ok_iv_w1b_1 : checkIv P ty_w1b iv_w1b_1 = true := by decide +kernel
theorem ok_iv_w1b_2 : checkIv P ty_w1b iv_w1b_2 = true := by decide +kernel
theorem ok_iv_w1b_3 : checkIv P ty_w1b iv_w1b_3 = true := by decide +kernel
theorem ok_iv_w1b_4 : checkIv P ty_w1b iv_w1b_4 = true := by decide +kernel
theorem ok_iv_w1b_5 : checkIv P ty_w1b iv_w1b_5 = true := by decide +kernel
theorem ok_iv_w1b_6 : checkIv P ty_w1b iv_w1b_6 = true := by decide +kernel
theorem ok_iv_w1b_7 : checkIv P ty_w1b iv_w1b_7 = true := by decide +kernel
theorem ok_iv_w1b_8 : checkIv P ty_w1b iv_w1b_8 = true := by decide +kernel
theorem ok_iv_w1b_9 : checkIv P ty_w1b iv_w1b_9 = true := by decide +kernel
theorem ok_iv_w1b_10 : checkIv P ty_w1b iv_w1b_10 = true := by decide +kernel
theorem ok_iv_w1b_11 : checkIv P ty_w1b iv_w1b_11 = true := by decide +kernel
theorem ok_iv_w1b_12 : checkIv P ty_w1b iv_w1b_12 = true := by decide +kernel
theorem ok_iv_w1b_13 : checkIv P ty_w1b iv_w1b_13 = true := by decide +kernel
theorem all_w1b : checkAll P ty_w1b tl_w1b ivs_w1b = true := by
  unfold checkAll ivs_w1b
  rw [tail_w1b, show chain P.N tl_w1b.e1 [iv_w1b_0, iv_w1b_1, iv_w1b_2, iv_w1b_3, iv_w1b_4, iv_w1b_5, iv_w1b_6, iv_w1b_7, iv_w1b_8, iv_w1b_9, iv_w1b_10, iv_w1b_11, iv_w1b_12, iv_w1b_13] = true from chain_w1b]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w1b_0, ok_iv_w1b_1, ok_iv_w1b_2, ok_iv_w1b_3, ok_iv_w1b_4, ok_iv_w1b_5, ok_iv_w1b_6, ok_iv_w1b_7, ok_iv_w1b_8, ok_iv_w1b_9, ok_iv_w1b_10, ok_iv_w1b_11, ok_iv_w1b_12, ok_iv_w1b_13]
def tl_w2 : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := (.cut 1 .leaf .leaf) }
def iv_w2_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_w2 : List Iv := [iv_w2_0, iv_w2_1, iv_w2_2, iv_w2_3, iv_w2_4, iv_w2_5, iv_w2_6, iv_w2_7, iv_w2_8, iv_w2_9, iv_w2_10, iv_w2_11, iv_w2_12, iv_w2_13]
def ty_w2 : Typ := tyA ⟨al1, g1, H1⟩ ⟨al1, g1, H1⟩ th1 false true false
theorem tail_w2 : checkTl P ty_w2 tl_w2 = true := by decide +kernel
theorem chain_w2 : chain P.N tl_w2.e1 ivs_w2 = true := by decide +kernel
theorem ok_iv_w2_0 : checkIv P ty_w2 iv_w2_0 = true := by decide +kernel
theorem ok_iv_w2_1 : checkIv P ty_w2 iv_w2_1 = true := by decide +kernel
theorem ok_iv_w2_2 : checkIv P ty_w2 iv_w2_2 = true := by decide +kernel
theorem ok_iv_w2_3 : checkIv P ty_w2 iv_w2_3 = true := by decide +kernel
theorem ok_iv_w2_4 : checkIv P ty_w2 iv_w2_4 = true := by decide +kernel
theorem ok_iv_w2_5 : checkIv P ty_w2 iv_w2_5 = true := by decide +kernel
theorem ok_iv_w2_6 : checkIv P ty_w2 iv_w2_6 = true := by decide +kernel
theorem ok_iv_w2_7 : checkIv P ty_w2 iv_w2_7 = true := by decide +kernel
theorem ok_iv_w2_8 : checkIv P ty_w2 iv_w2_8 = true := by decide +kernel
theorem ok_iv_w2_9 : checkIv P ty_w2 iv_w2_9 = true := by decide +kernel
theorem ok_iv_w2_10 : checkIv P ty_w2 iv_w2_10 = true := by decide +kernel
theorem ok_iv_w2_11 : checkIv P ty_w2 iv_w2_11 = true := by decide +kernel
theorem ok_iv_w2_12 : checkIv P ty_w2 iv_w2_12 = true := by decide +kernel
theorem ok_iv_w2_13 : checkIv P ty_w2 iv_w2_13 = true := by decide +kernel
theorem all_w2 : checkAll P ty_w2 tl_w2 ivs_w2 = true := by
  unfold checkAll ivs_w2
  rw [tail_w2, show chain P.N tl_w2.e1 [iv_w2_0, iv_w2_1, iv_w2_2, iv_w2_3, iv_w2_4, iv_w2_5, iv_w2_6, iv_w2_7, iv_w2_8, iv_w2_9, iv_w2_10, iv_w2_11, iv_w2_12, iv_w2_13] = true from chain_w2]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w2_0, ok_iv_w2_1, ok_iv_w2_2, ok_iv_w2_3, ok_iv_w2_4, ok_iv_w2_5, ok_iv_w2_6, ok_iv_w2_7, ok_iv_w2_8, ok_iv_w2_9, ok_iv_w2_10, ok_iv_w2_11, ok_iv_w2_12, ok_iv_w2_13]
def tl_w2r : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w2r_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_w2r : List Iv := [iv_w2r_0, iv_w2r_1, iv_w2r_2, iv_w2r_3, iv_w2r_4, iv_w2r_5, iv_w2r_6, iv_w2r_7, iv_w2r_8, iv_w2r_9, iv_w2r_10, iv_w2r_11, iv_w2r_12, iv_w2r_13]
def ty_w2r : Typ := tyA nil3 ⟨al1, g1, H1⟩ th1 false true true
theorem tail_w2r : checkTl P ty_w2r tl_w2r = true := by decide +kernel
theorem chain_w2r : chain P.N tl_w2r.e1 ivs_w2r = true := by decide +kernel
theorem ok_iv_w2r_0 : checkIv P ty_w2r iv_w2r_0 = true := by decide +kernel
theorem ok_iv_w2r_1 : checkIv P ty_w2r iv_w2r_1 = true := by decide +kernel
theorem ok_iv_w2r_2 : checkIv P ty_w2r iv_w2r_2 = true := by decide +kernel
theorem ok_iv_w2r_3 : checkIv P ty_w2r iv_w2r_3 = true := by decide +kernel
theorem ok_iv_w2r_4 : checkIv P ty_w2r iv_w2r_4 = true := by decide +kernel
theorem ok_iv_w2r_5 : checkIv P ty_w2r iv_w2r_5 = true := by decide +kernel
theorem ok_iv_w2r_6 : checkIv P ty_w2r iv_w2r_6 = true := by decide +kernel
theorem ok_iv_w2r_7 : checkIv P ty_w2r iv_w2r_7 = true := by decide +kernel
theorem ok_iv_w2r_8 : checkIv P ty_w2r iv_w2r_8 = true := by decide +kernel
theorem ok_iv_w2r_9 : checkIv P ty_w2r iv_w2r_9 = true := by decide +kernel
theorem ok_iv_w2r_10 : checkIv P ty_w2r iv_w2r_10 = true := by decide +kernel
theorem ok_iv_w2r_11 : checkIv P ty_w2r iv_w2r_11 = true := by decide +kernel
theorem ok_iv_w2r_12 : checkIv P ty_w2r iv_w2r_12 = true := by decide +kernel
theorem ok_iv_w2r_13 : checkIv P ty_w2r iv_w2r_13 = true := by decide +kernel
theorem all_w2r : checkAll P ty_w2r tl_w2r ivs_w2r = true := by
  unfold checkAll ivs_w2r
  rw [tail_w2r, show chain P.N tl_w2r.e1 [iv_w2r_0, iv_w2r_1, iv_w2r_2, iv_w2r_3, iv_w2r_4, iv_w2r_5, iv_w2r_6, iv_w2r_7, iv_w2r_8, iv_w2r_9, iv_w2r_10, iv_w2r_11, iv_w2r_12, iv_w2r_13] = true from chain_w2r]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w2r_0, ok_iv_w2r_1, ok_iv_w2r_2, ok_iv_w2r_3, ok_iv_w2r_4, ok_iv_w2r_5, ok_iv_w2r_6, ok_iv_w2r_7, ok_iv_w2r_8, ok_iv_w2r_9, ok_iv_w2r_10, ok_iv_w2r_11, ok_iv_w2r_12, ok_iv_w2r_13]
def tl_w3a : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3a_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3a_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf (.cut 2 .leaf .leaf)) }
def iv_w3a_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3a_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3a_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3a_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := (.cut 2 .leaf .leaf),
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def ivs_w3a : List Iv := [iv_w3a_0, iv_w3a_1, iv_w3a_2, iv_w3a_3, iv_w3a_4, iv_w3a_5, iv_w3a_6, iv_w3a_7, iv_w3a_8, iv_w3a_9, iv_w3a_10, iv_w3a_11, iv_w3a_12, iv_w3a_13]
def ty_w3a : Typ := tyA ⟨al0, g0, H0⟩ ⟨al1, g1, H1⟩ th0 false false false
theorem tail_w3a : checkTl P ty_w3a tl_w3a = true := by decide +kernel
theorem chain_w3a : chain P.N tl_w3a.e1 ivs_w3a = true := by decide +kernel
theorem ok_iv_w3a_0 : checkIv P ty_w3a iv_w3a_0 = true := by decide +kernel
theorem ok_iv_w3a_1 : checkIv P ty_w3a iv_w3a_1 = true := by decide +kernel
theorem ok_iv_w3a_2 : checkIv P ty_w3a iv_w3a_2 = true := by decide +kernel
theorem ok_iv_w3a_3 : checkIv P ty_w3a iv_w3a_3 = true := by decide +kernel
theorem ok_iv_w3a_4 : checkIv P ty_w3a iv_w3a_4 = true := by decide +kernel
theorem ok_iv_w3a_5 : checkIv P ty_w3a iv_w3a_5 = true := by decide +kernel
theorem ok_iv_w3a_6 : checkIv P ty_w3a iv_w3a_6 = true := by decide +kernel
theorem ok_iv_w3a_7 : checkIv P ty_w3a iv_w3a_7 = true := by decide +kernel
theorem ok_iv_w3a_8 : checkIv P ty_w3a iv_w3a_8 = true := by decide +kernel
theorem ok_iv_w3a_9 : checkIv P ty_w3a iv_w3a_9 = true := by decide +kernel
theorem ok_iv_w3a_10 : checkIv P ty_w3a iv_w3a_10 = true := by decide +kernel
theorem ok_iv_w3a_11 : checkIv P ty_w3a iv_w3a_11 = true := by decide +kernel
theorem ok_iv_w3a_12 : checkIv P ty_w3a iv_w3a_12 = true := by decide +kernel
theorem ok_iv_w3a_13 : checkIv P ty_w3a iv_w3a_13 = true := by decide +kernel
theorem all_w3a : checkAll P ty_w3a tl_w3a ivs_w3a = true := by
  unfold checkAll ivs_w3a
  rw [tail_w3a, show chain P.N tl_w3a.e1 [iv_w3a_0, iv_w3a_1, iv_w3a_2, iv_w3a_3, iv_w3a_4, iv_w3a_5, iv_w3a_6, iv_w3a_7, iv_w3a_8, iv_w3a_9, iv_w3a_10, iv_w3a_11, iv_w3a_12, iv_w3a_13] = true from chain_w3a]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w3a_0, ok_iv_w3a_1, ok_iv_w3a_2, ok_iv_w3a_3, ok_iv_w3a_4, ok_iv_w3a_5, ok_iv_w3a_6, ok_iv_w3a_7, ok_iv_w3a_8, ok_iv_w3a_9, ok_iv_w3a_10, ok_iv_w3a_11, ok_iv_w3a_12, ok_iv_w3a_13]
def tl_w3b : Tl :=
  { e1 := 1, Y1 := 554517, h := 554518, cEY := 2167,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_0 : Iv :=
  { e0 := 1, e1 := 4, h0 := 554518, h1 := 415889, cm := some 462888,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_1 : Iv :=
  { e0 := 4, e1 := 8, h0 := 415889, h1 := 346574, cm := some 375341,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_2 : Iv :=
  { e0 := 8, e1 := 16, h0 := 346574, h1 := 277259, cm := some 306027,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_3 : Iv :=
  { e0 := 16, e1 := 24, h0 := 277259, h1 := 236713, cm := some 254944,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_4 : Iv :=
  { e0 := 24, e1 := 32, h0 := 236713, h1 := 207945, cm := some 221297,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_5 : Iv :=
  { e0 := 32, e1 := 48, h0 := 207945, h1 := 167398, cm := some 185629,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_6 : Iv :=
  { e0 := 48, e1 := 64, h0 := 167398, h1 := 138630, cm := some 151982,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_7 : Iv :=
  { e0 := 64, e1 := 80, h0 := 138630, h1 := 116316, cm := some 126851,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := (.cut 1 .leaf (.cut 1 .leaf .leaf)) }
def iv_w3b_8 : Iv :=
  { e0 := 80, e1 := 96, h0 := 116316, h1 := 98083, cm := some 106784,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3b_9 : Iv :=
  { e0 := 96, e1 := 128, h0 := 98083, h1 := 69315, cm := some 82667,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3b_10 : Iv :=
  { e0 := 128, e1 := 160, h0 := 69315, h1 := 47001, cm := some 57536,
    t1 := .leaf,
    t2 := .leaf,
    t3 := (.cut 2 .leaf .leaf),
    t4 := (.cut 2 .leaf .leaf) }
def iv_w3b_11 : Iv :=
  { e0 := 160, e1 := 192, h0 := 47001, h1 := 28769, cm := some 37469,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_12 : Iv :=
  { e0 := 192, e1 := 224, h0 := 28769, h1 := 13354, cm := some 20763,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def iv_w3b_13 : Iv :=
  { e0 := 224, e1 := 256, h0 := 13354, h1 := 0, cm := none,
    t1 := .leaf,
    t2 := .leaf,
    t3 := .leaf,
    t4 := .leaf }
def ivs_w3b : List Iv := [iv_w3b_0, iv_w3b_1, iv_w3b_2, iv_w3b_3, iv_w3b_4, iv_w3b_5, iv_w3b_6, iv_w3b_7, iv_w3b_8, iv_w3b_9, iv_w3b_10, iv_w3b_11, iv_w3b_12, iv_w3b_13]
def ty_w3b : Typ := tyA ⟨al0, g0, H0⟩ ⟨al1, g1, H1⟩ th1 false true false
theorem tail_w3b : checkTl P ty_w3b tl_w3b = true := by decide +kernel
theorem chain_w3b : chain P.N tl_w3b.e1 ivs_w3b = true := by decide +kernel
theorem ok_iv_w3b_0 : checkIv P ty_w3b iv_w3b_0 = true := by decide +kernel
theorem ok_iv_w3b_1 : checkIv P ty_w3b iv_w3b_1 = true := by decide +kernel
theorem ok_iv_w3b_2 : checkIv P ty_w3b iv_w3b_2 = true := by decide +kernel
theorem ok_iv_w3b_3 : checkIv P ty_w3b iv_w3b_3 = true := by decide +kernel
theorem ok_iv_w3b_4 : checkIv P ty_w3b iv_w3b_4 = true := by decide +kernel
theorem ok_iv_w3b_5 : checkIv P ty_w3b iv_w3b_5 = true := by decide +kernel
theorem ok_iv_w3b_6 : checkIv P ty_w3b iv_w3b_6 = true := by decide +kernel
theorem ok_iv_w3b_7 : checkIv P ty_w3b iv_w3b_7 = true := by decide +kernel
theorem ok_iv_w3b_8 : checkIv P ty_w3b iv_w3b_8 = true := by decide +kernel
theorem ok_iv_w3b_9 : checkIv P ty_w3b iv_w3b_9 = true := by decide +kernel
theorem ok_iv_w3b_10 : checkIv P ty_w3b iv_w3b_10 = true := by decide +kernel
theorem ok_iv_w3b_11 : checkIv P ty_w3b iv_w3b_11 = true := by decide +kernel
theorem ok_iv_w3b_12 : checkIv P ty_w3b iv_w3b_12 = true := by decide +kernel
theorem ok_iv_w3b_13 : checkIv P ty_w3b iv_w3b_13 = true := by decide +kernel
theorem all_w3b : checkAll P ty_w3b tl_w3b ivs_w3b = true := by
  unfold checkAll ivs_w3b
  rw [tail_w3b, show chain P.N tl_w3b.e1 [iv_w3b_0, iv_w3b_1, iv_w3b_2, iv_w3b_3, iv_w3b_4, iv_w3b_5, iv_w3b_6, iv_w3b_7, iv_w3b_8, iv_w3b_9, iv_w3b_10, iv_w3b_11, iv_w3b_12, iv_w3b_13] = true from chain_w3b]
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.true_and, ok_iv_w3b_0, ok_iv_w3b_1, ok_iv_w3b_2, ok_iv_w3b_3, ok_iv_w3b_4, ok_iv_w3b_5, ok_iv_w3b_6, ok_iv_w3b_7, ok_iv_w3b_8, ok_iv_w3b_9, ok_iv_w3b_10, ok_iv_w3b_11, ok_iv_w3b_12, ok_iv_w3b_13]
theorem side_al0 : okQ .leaf (sideQ al0) = true := by decide +kernel
theorem side_al1 : okQ .leaf (sideQ al1) = true := by decide +kernel
theorem side_H0 : okQ .leaf (sideQ H0) = true := by decide +kernel
theorem side_H1 : okQ .leaf (sideQ H1) = true := by decide +kernel
theorem side_th1 : okQ .leaf (sideQ th1) = true := by decide +kernel
theorem sides : SideA ⟨al0, g0, H0⟩ ⟨al1, g1, H1⟩ th1 .leaf .leaf .leaf .leaf .leaf :=
  ⟨side_al0, side_al1, side_H0, side_H1, side_th1⟩
/-- `ω ≤ 7/8` for `1/4 ≤ λ ≤ 1/2`. -/
theorem omega_bound {l : ℝ} (h0 : (1:ℝ)/4 ≤ l) (h1 : l ≤ (1:ℝ)/2) {V : Type} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsAcyclic) (hn : 0 < Fintype.card V) (A : Finset V) (hA : Heaviest G l A) :
    omega G l A ≤ (7:ℝ)/8 := by
  have ok : P.Ok := ⟨by decide, by decide, by decide⟩
  have h : InPiece P l := ⟨by refine le_trans (le_of_eq ?_) h0; norm_num [lam0, P],
    by refine le_trans h1 (le_of_eq ?_); norm_num [lam1, P]⟩
  have := omega_piece ok rfl (by decide) sides all_w1a all_w1b all_w2 all_w2r all_w3a all_w3b h G hG hn A hA
  refine this.trans (le_of_eq ?_); norm_num [P]
end FPL.Disp.Joint.PA1
#print axioms FPL.Disp.Joint.PA1.omega_bound
