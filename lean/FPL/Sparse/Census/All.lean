import FPL.Sparse.Cert.Census.Run0
import FPL.Sparse.Cert.Census.Run1
import FPL.Sparse.Cert.Census.Run2
import FPL.Sparse.Cert.Census.Run3
import FPL.Sparse.Cert.Census.Run4
import FPL.Sparse.Cert.Census.Run5
import FPL.Sparse.Cert.Census.Run6
import FPL.Sparse.Cert.Census.Run7
import FPL.Sparse.Cert.Census.Run8
import FPL.Sparse.Cert.Census.Run9
import FPL.Sparse.Cert.Census.Run10
import FPL.Sparse.Cert.Census.Run11
import FPL.Sparse.Cert.Census.Run12
import FPL.Sparse.Cert.Census.Run13
import FPL.Sparse.Cert.Census.Run14
import FPL.Sparse.Cert.Census.Run15

/-!
# 4.4, the census: the pieces put together

The pieces of the search (`FPL/Sparse/Cert/Census/`) joined to one statement.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

theorem drop0 : items.drop 0 = ⟨1, 65537, 1⟩ :: items.drop 1 := by rfl
theorem drop1 : items.drop 1 = ⟨2, 131073, 65537⟩ :: items.drop 2 := by rfl
theorem drop2 : items.drop 2 = ⟨3, 4295163905, 131073⟩ :: items.drop 3 := by rfl
theorem drop3 : items.drop 3 = ⟨3, 4295163905, 4295098369⟩ :: items.drop 4 := by rfl
theorem drop4 : items.drop 4 = ⟨4, 12885164033, 4295163905⟩ :: items.drop 5 := by rfl
theorem drop5 : items.drop 5 = ⟨4, 12885164033, 8590131201⟩ :: items.drop 6 := by rfl
theorem drop6 : items.drop 6 = ⟨4, 281487861874689, 4295163905⟩ :: items.drop 7 := by rfl
theorem drop7 : items.drop 7 = ⟨4, 281487861874689, 281487861809153⟩ :: items.drop 8 := by rfl
theorem drop8 : items.drop 8 = ⟨5, 281500746842113, 12885164033⟩ :: items.drop 9 := by rfl
theorem drop9 : items.drop 9 = ⟨5, 281500746842113, 17180131329⟩ :: items.drop 10 := by rfl
theorem drop10 : items.drop 10 = ⟨5, 281500746842113, 281492156841985⟩ :: items.drop 11 := by rfl
theorem drop11 : items.drop 11 = ⟨5, 562975723552769, 12885164033⟩ :: items.drop 12 := by rfl
theorem drop12 : items.drop 12 = ⟨5, 562975723552769, 281487861874689⟩ :: items.drop 13 := by rfl
theorem drop13 : items.drop 13 = ⟨5, 562975723552769, 281492156841985⟩ :: items.drop 14 := by rfl
theorem drop14 : items.drop 14 = ⟨5, 562975723552769, 562971428519937⟩ :: items.drop 15 := by rfl
theorem drop15 : items.drop 15 = ⟨5, 18447869999386525697, 281487861874689⟩ :: items.drop 16 := by rfl
theorem drop16 : items.drop 16 = ⟨5, 18447869999386525697, 18447869999386460161⟩ :: items.drop 17 := by rfl

theorem node_0_0_0_0_0_0_0_0from0 : loop (df chkTree 9) 9 8 2218456251536587719731638173697 1 (items.drop 0) = true := by
  have h2 : loop (df chkTree 9) 9 8 2218456251536587719731638173697 1 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 9) 9 8 2218456251536587719731638173697 1 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 477 _ piece1 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 9) 9 8 2218456251536587719731638173697 1 (items.drop 0) = true :=
    loop_cut _ _ _ _ _ 5 _ piece0 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0_0_0_0from0 : loop (df chkTree 10) 10 7 554622525687708164661690433537 1 (items.drop 0) = true := by
  have h3 : loop (df chkTree 10) 10 7 554622525687708164661690433537 1 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 10) 10 7 554622525687708164661690433537 1 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 417 _ piece3 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 10) 10 7 554622525687708164661690433537 1 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 64 _ piece2 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 10) 10 7 554622525687708164661690433537 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 10 7 554622525687708164661690433537 1 9 8 2218456251536587719731638173697 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 9 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0_0_0_0_0_0from0
  exact h0

theorem node_0_0_0_0_0_0_1from1 : loop (df chkTree 10) 9 8 1030009635029527513285186289665 65537 (items.drop 1) = true := by
  have h2 : loop (df chkTree 10) 9 8 1030009635029527513285186289665 65537 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 10) 9 8 1030009635029527513285186289665 65537 (items.drop 468) = true :=
    loop_cut _ _ _ _ _ 14 _ piece5 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 10) 9 8 1030009635029527513285186289665 65537 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 467 _ piece4 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0_0_0from0 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 0) = true := by
  have h5 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 482) = true := by
    decide +kernel
  have h4 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece8 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece7 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece6 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 11 6 79235416345888816038194577409 1 9 8 1030009635029527513285186289665 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 10 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_0_0_0_1from1
  have h0 : loop (df chkTree 11) 11 6 79235416345888816038194577409 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 11 6 79235416345888816038194577409 1 10 7 554622525687708164661690433537 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 10 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0_0_0_0_0from0
  exact h0

theorem node_0_0_0_0_0_1from1 : loop (df chkTree 11) 10 7 158469623673721482285949583361 65537 (items.drop 1) = true := by
  have h2 : loop (df chkTree 11) 10 7 158469623673721482285949583361 65537 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 11) 10 7 158469623673721482285949583361 65537 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 417 _ piece10 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 11) 10 7 158469623673721482285949583361 65537 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 64 _ piece9 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0_0from0 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 0) = true := by
  have h8 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 482) = true := by
    decide +kernel
  have h7 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece16 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece15 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece14 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece13 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece12 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 1 _ piece11 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 12 5 1209018056149790439571457 1 10 7 158469623673721482285949583361 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 11 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_0_0_1from1
  have h0 : loop (df chkTree 12) 12 5 1209018056149790439571457 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 12 5 1209018056149790439571457 1 11 6 79235416345888816038194577409 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 11 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0_0_0_0from0
  exact h0

theorem node_0_0_0_0_1_1from1 : loop (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 (items.drop 1) = true := by
  have h2 : loop (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 (items.drop 468) = true :=
    loop_cut _ _ _ _ _ 14 _ piece18 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 11) 9 8 316936829329778534990406483969 4295098369 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 467 _ piece17 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0_1from1 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 1) = true := by
  have h4 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 482) = true := by
    decide +kernel
  have h3 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece21 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece20 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece19 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 12) 11 6 2418017664429581492682753 65537 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 11 6 2418017664429581492682753 65537 9 8 316936829329778534990406483969 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 11 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_0_1_1from1
  exact h0

theorem node_0_0_0_0_2from2 : loop (df chkTree 12) 10 7 79236625345497095829247688705 131073 (items.drop 2) = true := by
  have h2 : loop (df chkTree 12) 10 7 79236625345497095829247688705 131073 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 12) 10 7 79236625345497095829247688705 131073 (items.drop 350) = true :=
    loop_cut _ _ _ _ _ 132 _ piece23 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 12) 10 7 79236625345497095829247688705 131073 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 348 _ piece22 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0_3from3 : loop (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 (items.drop 3) = true := by
  have h2 : loop (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 (items.drop 445) = true :=
    loop_cut _ _ _ _ _ 37 _ piece25 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 442 _ piece24 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_0from0 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 0) = true := by
  have h14 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 482) = true := by
    decide +kernel
  have h13 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece35 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece34 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece33 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece32 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece31 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece30 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece29 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece28 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece27 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece26 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 13 4 18447869999386460161 1 10 7 79236625345497095829247688705 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_0_0_0_3from3
  have h2 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 13 4 18447869999386460161 1 10 7 79236625345497095829247688705 131073 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_0_0_0_2from2
  have h1 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 13 4 18447869999386460161 1 11 6 2418017664429581492682753 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_0_1from1
  have h0 : loop (df chkTree 13) 13 4 18447869999386460161 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 13 4 18447869999386460161 1 12 5 1209018056149790439571457 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0_0_0from0
  exact h0

theorem node_0_0_0_1_1from1 : loop (df chkTree 12) 10 7 4835998433400652074254337 4295098369 (items.drop 1) = true := by
  have h2 : loop (df chkTree 12) 10 7 4835998433400652074254337 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 12) 10 7 4835998433400652074254337 4295098369 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 417 _ piece37 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 12) 10 7 4835998433400652074254337 4295098369 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 64 _ piece36 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_1from1 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 1) = true := by
  have h7 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 482) = true := by
    decide +kernel
  have h6 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece43 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece42 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece41 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece40 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece39 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 1 _ piece38 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 12 5 36895458510911111169 65537 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 12 5 36895458510911111169 65537 10 7 4835998433400652074254337 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_1_1from1
  exact h0

theorem node_0_0_0_2from2 : loop (df chkTree 13) 11 6 1209036503738301964222465 131073 (items.drop 2) = true := by
  have h3 : loop (df chkTree 13) 11 6 1209036503738301964222465 131073 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 13) 11 6 1209036503738301964222465 131073 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece46 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 13) 11 6 1209036503738301964222465 131073 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece45 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 11 6 1209036503738301964222465 131073 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece44 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0_3from3 : loop (df chkTree 13) 11 6 1209036503738301964222465 4295098369 (items.drop 3) = true := by
  have h2 : loop (df chkTree 13) 11 6 1209036503738301964222465 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 13) 11 6 1209036503738301964222465 4295098369 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 469 _ piece48 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 11 6 1209036503738301964222465 4295098369 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 10 _ piece47 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_0from0 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 0) = true := by
  have h25 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 482) = true := by
    decide +kernel
  have h24 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 398 _ piece69 (by rw [List.drop_drop]; exact h25)
  have h23 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 35 _ piece68 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 13 _ piece67 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 4 _ piece66 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 4 _ piece65 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 4 _ piece64 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 3 _ piece63 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 3 _ piece62 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 2 _ piece61 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece60 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece59 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece58 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece57 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece56 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece55 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece54 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece53 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 1 _ piece52 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece51 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece50 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece49 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 14 3 281487861809153 1 11 6 1209036503738301964222465 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_0_0_3from3
  have h2 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 14 3 281487861809153 1 11 6 1209036503738301964222465 131073 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_0_0_2from2
  have h1 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 14 3 281487861809153 1 12 5 36895458510911111169 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_0_1from1
  have h0 : loop (df chkTree 14) 14 3 281487861809153 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 14 3 281487861809153 1 13 4 18447869999386460161 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0_0from0
  exact h0

theorem node_0_0_1_1_1from1 : loop (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 (items.drop 1) = true := by
  have h2 : loop (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 (items.drop 468) = true :=
    loop_cut _ _ _ _ _ 14 _ piece71 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 467 _ piece70 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_1_1from1 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 1) = true := by
  have h4 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h3 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece74 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece73 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece72 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 11 6 73790354050393702401 4295098369 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 11 6 73790354050393702401 4295098369 9 8 9671923076447253754806273 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 12 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_1_1_1from1
  exact h0

theorem node_0_0_1_2from2 : loop (df chkTree 13) 10 7 2418054559325120975273985 8590131201 (items.drop 2) = true := by
  have h2 : loop (df chkTree 13) 10 7 2418054559325120975273985 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 13) 10 7 2418054559325120975273985 8590131201 (items.drop 350) = true :=
    loop_cut _ _ _ _ _ 132 _ piece76 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 10 7 2418054559325120975273985 8590131201 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 348 _ piece75 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_1_3from3 : loop (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 (items.drop 3) = true := by
  have h2 : loop (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 (items.drop 445) = true :=
    loop_cut _ _ _ _ _ 37 _ piece78 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 10 7 2418054559325120975273985 281487861809153 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 442 _ piece77 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_1from1 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 1) = true := by
  have h13 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 482) = true := by
    decide +kernel
  have h12 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece88 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece87 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece86 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece85 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece84 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece83 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece82 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece81 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece80 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece79 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 13 4 562971428519937 65537 10 7 2418054559325120975273985 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_0_1_3from3
  have h1 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 13 4 562971428519937 65537 10 7 2418054559325120975273985 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_0_1_2from2
  have h0 : loop (df chkTree 14) 13 4 562971428519937 65537 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 13 4 562971428519937 65537 11 6 73790354050393702401 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_1_1from1
  exact h0

theorem node_0_0_2from2 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 2) = true := by
  have h6 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 482) = true := by
    decide +kernel
  have h5 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece94 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece93 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece92 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece91 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece90 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 12 5 18448151482953170945 131073 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 1 _ piece89 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_3from3 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 3) = true := by
  have h5 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h4 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece99 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece98 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece97 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece96 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 12 5 18448151482953170945 4295098369 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece95 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_4from4 : loop (df chkTree 14) 11 6 55343047022435762177 4295163905 (items.drop 4) = true := by
  have h2 : loop (df chkTree 14) 11 6 55343047022435762177 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 11 6 55343047022435762177 4295163905 (items.drop 161) = true :=
    loop_cut _ _ _ _ _ 321 _ piece101 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 55343047022435762177 4295163905 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 157 _ piece100 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_5from5 : loop (df chkTree 14) 11 6 55343047022435762177 8590131201 (items.drop 5) = true := by
  have h2 : loop (df chkTree 14) 11 6 55343047022435762177 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 11 6 55343047022435762177 8590131201 (items.drop 243) = true :=
    loop_cut _ _ _ _ _ 239 _ piece103 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 55343047022435762177 8590131201 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 238 _ piece102 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_6from6 : loop (df chkTree 14) 11 6 1209018056431274006282241 4295163905 (items.drop 6) = true := by
  have h2 : loop (df chkTree 14) 11 6 1209018056431274006282241 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 11 6 1209018056431274006282241 4295163905 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece105 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 1209018056431274006282241 4295163905 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece104 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0_7from7 : loop (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 (items.drop 7) = true := by
  have h2 : loop (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 (items.drop 404) = true :=
    loop_cut _ _ _ _ _ 78 _ piece107 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 397 _ piece106 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_0from0 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 0) = true := by
  have h48 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 482) = true := by
    decide +kernel
  have h47 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 83) = true :=
    loop_cut _ _ _ _ _ 399 _ piece147 (by rw [List.drop_drop]; exact h48)
  have h46 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 78) = true :=
    loop_cut _ _ _ _ _ 5 _ piece146 (by rw [List.drop_drop]; exact h47)
  have h45 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 73) = true :=
    loop_cut _ _ _ _ _ 5 _ piece145 (by rw [List.drop_drop]; exact h46)
  have h44 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 68) = true :=
    loop_cut _ _ _ _ _ 5 _ piece144 (by rw [List.drop_drop]; exact h45)
  have h43 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 63) = true :=
    loop_cut _ _ _ _ _ 5 _ piece143 (by rw [List.drop_drop]; exact h44)
  have h42 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 58) = true :=
    loop_cut _ _ _ _ _ 5 _ piece142 (by rw [List.drop_drop]; exact h43)
  have h41 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 54) = true :=
    loop_cut _ _ _ _ _ 4 _ piece141 (by rw [List.drop_drop]; exact h42)
  have h40 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 50) = true :=
    loop_cut _ _ _ _ _ 4 _ piece140 (by rw [List.drop_drop]; exact h41)
  have h39 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 46) = true :=
    loop_cut _ _ _ _ _ 4 _ piece139 (by rw [List.drop_drop]; exact h40)
  have h38 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 42) = true :=
    loop_cut _ _ _ _ _ 4 _ piece138 (by rw [List.drop_drop]; exact h39)
  have h37 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 38) = true :=
    loop_cut _ _ _ _ _ 4 _ piece137 (by rw [List.drop_drop]; exact h38)
  have h36 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 2 _ piece136 (by rw [List.drop_drop]; exact h37)
  have h35 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 35) = true :=
    loop_cut _ _ _ _ _ 1 _ piece135 (by rw [List.drop_drop]; exact h36)
  have h34 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 34) = true :=
    loop_cut _ _ _ _ _ 1 _ piece134 (by rw [List.drop_drop]; exact h35)
  have h33 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 33) = true :=
    loop_cut _ _ _ _ _ 1 _ piece133 (by rw [List.drop_drop]; exact h34)
  have h32 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 1 _ piece132 (by rw [List.drop_drop]; exact h33)
  have h31 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 31) = true :=
    loop_cut _ _ _ _ _ 1 _ piece131 (by rw [List.drop_drop]; exact h32)
  have h30 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 30) = true :=
    loop_cut _ _ _ _ _ 1 _ piece130 (by rw [List.drop_drop]; exact h31)
  have h29 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 29) = true :=
    loop_cut _ _ _ _ _ 1 _ piece129 (by rw [List.drop_drop]; exact h30)
  have h28 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 1 _ piece128 (by rw [List.drop_drop]; exact h29)
  have h27 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 27) = true :=
    loop_cut _ _ _ _ _ 1 _ piece127 (by rw [List.drop_drop]; exact h28)
  have h26 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 26) = true :=
    loop_cut _ _ _ _ _ 1 _ piece126 (by rw [List.drop_drop]; exact h27)
  have h25 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 25) = true :=
    loop_cut _ _ _ _ _ 1 _ piece125 (by rw [List.drop_drop]; exact h26)
  have h24 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 1 _ piece124 (by rw [List.drop_drop]; exact h25)
  have h23 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 1 _ piece123 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 22) = true :=
    loop_cut _ _ _ _ _ 1 _ piece122 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 1 _ piece121 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 20) = true :=
    loop_cut _ _ _ _ _ 1 _ piece120 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 19) = true :=
    loop_cut _ _ _ _ _ 1 _ piece119 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 1 _ piece118 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 17) = true :=
    loop_cut _ _ _ _ _ 1 _ piece117 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 1 _ piece116 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece115 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece114 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece113 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece112 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece111 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece110 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece109 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece108 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 7) = true := by
    rw [drop7]
    refine loop_take _ 15 2 4295098369 1 11 6 1209018056431274006282241 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h8
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop7]
    exact node_0_0_7from7
  have h6 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 6) = true := by
    rw [drop6]
    refine loop_take _ 15 2 4295098369 1 11 6 1209018056431274006282241 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h7
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop6]
    exact node_0_0_6from6
  have h5 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 5) = true := by
    rw [drop5]
    refine loop_take _ 15 2 4295098369 1 11 6 55343047022435762177 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h6
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop5]
    exact node_0_0_5from5
  have h4 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 4) = true := by
    rw [drop4]
    refine loop_take _ 15 2 4295098369 1 11 6 55343047022435762177 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h5
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop4]
    exact node_0_0_4from4
  have h3 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 15 2 4295098369 1 12 5 18448151482953170945 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_0_3from3
  have h2 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 15 2 4295098369 1 12 5 18448151482953170945 131073 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_0_2from2
  have h1 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 15 2 4295098369 1 13 4 562971428519937 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_0_1from1
  have h0 : loop (df chkTree 15) 15 2 4295098369 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 15 2 4295098369 1 14 3 281487861809153 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0_0from0
  exact h0

theorem node_0_1_1_1from1 : loop (df chkTree 13) 10 7 147579582166520496129 281487861809153 (items.drop 1) = true := by
  have h2 : loop (df chkTree 13) 10 7 147579582166520496129 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 13) 10 7 147579582166520496129 281487861809153 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 417 _ piece149 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 10 7 147579582166520496129 281487861809153 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 64 _ piece148 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_1_1from1 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 1) = true := by
  have h7 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h6 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece155 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece154 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece153 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece152 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece151 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 1 _ piece150 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 12 5 1125934266908673 4295098369 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 12 5 1125934266908673 4295098369 10 7 147579582166520496129 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_1_1_1from1
  exact h0

theorem node_0_1_2from2 : loop (df chkTree 14) 11 6 36896021473749499905 8590131201 (items.drop 2) = true := by
  have h3 : loop (df chkTree 14) 11 6 36896021473749499905 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 14) 11 6 36896021473749499905 8590131201 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece158 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 14) 11 6 36896021473749499905 8590131201 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece157 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 36896021473749499905 8590131201 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece156 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_1_3from3 : loop (df chkTree 14) 11 6 36896021473749499905 281487861809153 (items.drop 3) = true := by
  have h2 : loop (df chkTree 14) 11 6 36896021473749499905 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 11 6 36896021473749499905 281487861809153 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 469 _ piece160 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 36896021473749499905 281487861809153 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 10 _ piece159 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_1from1 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 1) = true := by
  have h24 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 482) = true := by
    decide +kernel
  have h23 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 398 _ piece181 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 35 _ piece180 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 13 _ piece179 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 4 _ piece178 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 4 _ piece177 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 4 _ piece176 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 3 _ piece175 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 3 _ piece174 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 2 _ piece173 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece172 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece171 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece170 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece169 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece168 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece167 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece166 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece165 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 1 _ piece164 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece163 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece162 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece161 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 14 3 8590131201 65537 11 6 36896021473749499905 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_1_3from3
  have h1 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 14 3 8590131201 65537 11 6 36896021473749499905 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_1_2from2
  have h0 : loop (df chkTree 15) 14 3 8590131201 65537 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 14 3 8590131201 65537 12 5 1125934266908673 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_1_1from1
  exact h0

theorem node_0_2_2from2 : loop (df chkTree 14) 10 7 1209054951608292760551425 17180131329 (items.drop 2) = true := by
  have h2 : loop (df chkTree 14) 10 7 1209054951608292760551425 17180131329 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 10 7 1209054951608292760551425 17180131329 (items.drop 350) = true :=
    loop_cut _ _ _ _ _ 132 _ piece183 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 10 7 1209054951608292760551425 17180131329 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 348 _ piece182 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_2_3from3 : loop (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 (items.drop 3) = true := by
  have h2 : loop (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 (items.drop 445) = true :=
    loop_cut _ _ _ _ _ 37 _ piece185 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 10 7 1209054951608292760551425 562971428519937 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 442 _ piece184 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_2from2 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 2) = true := by
  have h12 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 482) = true := by
    decide +kernel
  have h11 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece195 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece194 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece193 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece192 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece191 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece190 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece189 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece188 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece187 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece186 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 13 4 281492156841985 131073 10 7 1209054951608292760551425 562971428519937 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_2_3from3
  have h0 : loop (df chkTree 15) 13 4 281492156841985 131073 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 13 4 281492156841985 131073 10 7 1209054951608292760551425 17180131329 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_2_2from2
  exact h0

theorem node_0_3_3from3 : loop (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 (items.drop 3) = true := by
  have h2 : loop (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 (items.drop 445) = true :=
    loop_cut _ _ _ _ _ 37 _ piece197 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 10 7 1209054951608292760551425 18447869999386460161 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 442 _ piece196 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_3from3 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 3) = true := by
  have h11 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h10 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece207 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece206 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece205 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece204 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece203 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece202 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece201 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece200 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece199 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece198 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 13 4 281492156841985 4295098369 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 13 4 281492156841985 4295098369 10 7 1209054951608292760551425 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_3_3from3
  exact h0

theorem node_0_4from4 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 4) = true := by
  have h4 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h3 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece211 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece210 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece209 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 844454995230721 4295163905 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece208 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_5from5 : loop (df chkTree 15) 12 5 844454995230721 8590131201 (items.drop 5) = true := by
  have h3 : loop (df chkTree 15) 12 5 844454995230721 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 15) 12 5 844454995230721 8590131201 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 459 _ piece214 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 844454995230721 8590131201 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 14 _ piece213 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 844454995230721 8590131201 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 4 _ piece212 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_6from6 : loop (df chkTree 15) 12 5 18447870003681492993 4295163905 (items.drop 6) = true := by
  have h3 : loop (df chkTree 15) 12 5 18447870003681492993 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 15) 12 5 18447870003681492993 4295163905 (items.drop 147) = true :=
    loop_cut _ _ _ _ _ 335 _ piece217 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 18447870003681492993 4295163905 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 135 _ piece216 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 18447870003681492993 4295163905 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 6 _ piece215 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0_7from7 : loop (df chkTree 15) 12 5 18447870003681492993 281487861809153 (items.drop 7) = true := by
  have h3 : loop (df chkTree 15) 12 5 18447870003681492993 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 15) 12 5 18447870003681492993 281487861809153 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece220 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 18447870003681492993 281487861809153 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece219 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 18447870003681492993 281487861809153 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece218 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_0from0 : loop (df chkTree 16) 16 1 65537 1 (items.drop 0) = true := by
  have h96 : loop (df chkTree 16) 16 1 65537 1 (items.drop 482) = true := by
    decide +kernel
  have h95 : loop (df chkTree 16) 16 1 65537 1 (items.drop 404) = true :=
    loop_cut _ _ _ _ _ 78 _ piece308 (by rw [List.drop_drop]; exact h96)
  have h94 : loop (df chkTree 16) 16 1 65537 1 (items.drop 169) = true :=
    loop_cut _ _ _ _ _ 235 _ piece307 (by rw [List.drop_drop]; exact h95)
  have h93 : loop (df chkTree 16) 16 1 65537 1 (items.drop 152) = true :=
    loop_cut _ _ _ _ _ 17 _ piece306 (by rw [List.drop_drop]; exact h94)
  have h92 : loop (df chkTree 16) 16 1 65537 1 (items.drop 140) = true :=
    loop_cut _ _ _ _ _ 12 _ piece305 (by rw [List.drop_drop]; exact h93)
  have h91 : loop (df chkTree 16) 16 1 65537 1 (items.drop 130) = true :=
    loop_cut _ _ _ _ _ 10 _ piece304 (by rw [List.drop_drop]; exact h92)
  have h90 : loop (df chkTree 16) 16 1 65537 1 (items.drop 121) = true :=
    loop_cut _ _ _ _ _ 9 _ piece303 (by rw [List.drop_drop]; exact h91)
  have h89 : loop (df chkTree 16) 16 1 65537 1 (items.drop 113) = true :=
    loop_cut _ _ _ _ _ 8 _ piece302 (by rw [List.drop_drop]; exact h90)
  have h88 : loop (df chkTree 16) 16 1 65537 1 (items.drop 106) = true :=
    loop_cut _ _ _ _ _ 7 _ piece301 (by rw [List.drop_drop]; exact h89)
  have h87 : loop (df chkTree 16) 16 1 65537 1 (items.drop 99) = true :=
    loop_cut _ _ _ _ _ 7 _ piece300 (by rw [List.drop_drop]; exact h88)
  have h86 : loop (df chkTree 16) 16 1 65537 1 (items.drop 93) = true :=
    loop_cut _ _ _ _ _ 6 _ piece299 (by rw [List.drop_drop]; exact h87)
  have h85 : loop (df chkTree 16) 16 1 65537 1 (items.drop 87) = true :=
    loop_cut _ _ _ _ _ 6 _ piece298 (by rw [List.drop_drop]; exact h86)
  have h84 : loop (df chkTree 16) 16 1 65537 1 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 3 _ piece297 (by rw [List.drop_drop]; exact h85)
  have h83 : loop (df chkTree 16) 16 1 65537 1 (items.drop 83) = true :=
    loop_cut _ _ _ _ _ 1 _ piece296 (by rw [List.drop_drop]; exact h84)
  have h82 : loop (df chkTree 16) 16 1 65537 1 (items.drop 82) = true :=
    loop_cut _ _ _ _ _ 1 _ piece295 (by rw [List.drop_drop]; exact h83)
  have h81 : loop (df chkTree 16) 16 1 65537 1 (items.drop 81) = true :=
    loop_cut _ _ _ _ _ 1 _ piece294 (by rw [List.drop_drop]; exact h82)
  have h80 : loop (df chkTree 16) 16 1 65537 1 (items.drop 80) = true :=
    loop_cut _ _ _ _ _ 1 _ piece293 (by rw [List.drop_drop]; exact h81)
  have h79 : loop (df chkTree 16) 16 1 65537 1 (items.drop 79) = true :=
    loop_cut _ _ _ _ _ 1 _ piece292 (by rw [List.drop_drop]; exact h80)
  have h78 : loop (df chkTree 16) 16 1 65537 1 (items.drop 78) = true :=
    loop_cut _ _ _ _ _ 1 _ piece291 (by rw [List.drop_drop]; exact h79)
  have h77 : loop (df chkTree 16) 16 1 65537 1 (items.drop 77) = true :=
    loop_cut _ _ _ _ _ 1 _ piece290 (by rw [List.drop_drop]; exact h78)
  have h76 : loop (df chkTree 16) 16 1 65537 1 (items.drop 76) = true :=
    loop_cut _ _ _ _ _ 1 _ piece289 (by rw [List.drop_drop]; exact h77)
  have h75 : loop (df chkTree 16) 16 1 65537 1 (items.drop 75) = true :=
    loop_cut _ _ _ _ _ 1 _ piece288 (by rw [List.drop_drop]; exact h76)
  have h74 : loop (df chkTree 16) 16 1 65537 1 (items.drop 74) = true :=
    loop_cut _ _ _ _ _ 1 _ piece287 (by rw [List.drop_drop]; exact h75)
  have h73 : loop (df chkTree 16) 16 1 65537 1 (items.drop 73) = true :=
    loop_cut _ _ _ _ _ 1 _ piece286 (by rw [List.drop_drop]; exact h74)
  have h72 : loop (df chkTree 16) 16 1 65537 1 (items.drop 72) = true :=
    loop_cut _ _ _ _ _ 1 _ piece285 (by rw [List.drop_drop]; exact h73)
  have h71 : loop (df chkTree 16) 16 1 65537 1 (items.drop 71) = true :=
    loop_cut _ _ _ _ _ 1 _ piece284 (by rw [List.drop_drop]; exact h72)
  have h70 : loop (df chkTree 16) 16 1 65537 1 (items.drop 70) = true :=
    loop_cut _ _ _ _ _ 1 _ piece283 (by rw [List.drop_drop]; exact h71)
  have h69 : loop (df chkTree 16) 16 1 65537 1 (items.drop 69) = true :=
    loop_cut _ _ _ _ _ 1 _ piece282 (by rw [List.drop_drop]; exact h70)
  have h68 : loop (df chkTree 16) 16 1 65537 1 (items.drop 68) = true :=
    loop_cut _ _ _ _ _ 1 _ piece281 (by rw [List.drop_drop]; exact h69)
  have h67 : loop (df chkTree 16) 16 1 65537 1 (items.drop 67) = true :=
    loop_cut _ _ _ _ _ 1 _ piece280 (by rw [List.drop_drop]; exact h68)
  have h66 : loop (df chkTree 16) 16 1 65537 1 (items.drop 66) = true :=
    loop_cut _ _ _ _ _ 1 _ piece279 (by rw [List.drop_drop]; exact h67)
  have h65 : loop (df chkTree 16) 16 1 65537 1 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 1 _ piece278 (by rw [List.drop_drop]; exact h66)
  have h64 : loop (df chkTree 16) 16 1 65537 1 (items.drop 64) = true :=
    loop_cut _ _ _ _ _ 1 _ piece277 (by rw [List.drop_drop]; exact h65)
  have h63 : loop (df chkTree 16) 16 1 65537 1 (items.drop 63) = true :=
    loop_cut _ _ _ _ _ 1 _ piece276 (by rw [List.drop_drop]; exact h64)
  have h62 : loop (df chkTree 16) 16 1 65537 1 (items.drop 62) = true :=
    loop_cut _ _ _ _ _ 1 _ piece275 (by rw [List.drop_drop]; exact h63)
  have h61 : loop (df chkTree 16) 16 1 65537 1 (items.drop 61) = true :=
    loop_cut _ _ _ _ _ 1 _ piece274 (by rw [List.drop_drop]; exact h62)
  have h60 : loop (df chkTree 16) 16 1 65537 1 (items.drop 60) = true :=
    loop_cut _ _ _ _ _ 1 _ piece273 (by rw [List.drop_drop]; exact h61)
  have h59 : loop (df chkTree 16) 16 1 65537 1 (items.drop 59) = true :=
    loop_cut _ _ _ _ _ 1 _ piece272 (by rw [List.drop_drop]; exact h60)
  have h58 : loop (df chkTree 16) 16 1 65537 1 (items.drop 58) = true :=
    loop_cut _ _ _ _ _ 1 _ piece271 (by rw [List.drop_drop]; exact h59)
  have h57 : loop (df chkTree 16) 16 1 65537 1 (items.drop 57) = true :=
    loop_cut _ _ _ _ _ 1 _ piece270 (by rw [List.drop_drop]; exact h58)
  have h56 : loop (df chkTree 16) 16 1 65537 1 (items.drop 56) = true :=
    loop_cut _ _ _ _ _ 1 _ piece269 (by rw [List.drop_drop]; exact h57)
  have h55 : loop (df chkTree 16) 16 1 65537 1 (items.drop 55) = true :=
    loop_cut _ _ _ _ _ 1 _ piece268 (by rw [List.drop_drop]; exact h56)
  have h54 : loop (df chkTree 16) 16 1 65537 1 (items.drop 54) = true :=
    loop_cut _ _ _ _ _ 1 _ piece267 (by rw [List.drop_drop]; exact h55)
  have h53 : loop (df chkTree 16) 16 1 65537 1 (items.drop 53) = true :=
    loop_cut _ _ _ _ _ 1 _ piece266 (by rw [List.drop_drop]; exact h54)
  have h52 : loop (df chkTree 16) 16 1 65537 1 (items.drop 52) = true :=
    loop_cut _ _ _ _ _ 1 _ piece265 (by rw [List.drop_drop]; exact h53)
  have h51 : loop (df chkTree 16) 16 1 65537 1 (items.drop 51) = true :=
    loop_cut _ _ _ _ _ 1 _ piece264 (by rw [List.drop_drop]; exact h52)
  have h50 : loop (df chkTree 16) 16 1 65537 1 (items.drop 50) = true :=
    loop_cut _ _ _ _ _ 1 _ piece263 (by rw [List.drop_drop]; exact h51)
  have h49 : loop (df chkTree 16) 16 1 65537 1 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 1 _ piece262 (by rw [List.drop_drop]; exact h50)
  have h48 : loop (df chkTree 16) 16 1 65537 1 (items.drop 48) = true :=
    loop_cut _ _ _ _ _ 1 _ piece261 (by rw [List.drop_drop]; exact h49)
  have h47 : loop (df chkTree 16) 16 1 65537 1 (items.drop 47) = true :=
    loop_cut _ _ _ _ _ 1 _ piece260 (by rw [List.drop_drop]; exact h48)
  have h46 : loop (df chkTree 16) 16 1 65537 1 (items.drop 46) = true :=
    loop_cut _ _ _ _ _ 1 _ piece259 (by rw [List.drop_drop]; exact h47)
  have h45 : loop (df chkTree 16) 16 1 65537 1 (items.drop 45) = true :=
    loop_cut _ _ _ _ _ 1 _ piece258 (by rw [List.drop_drop]; exact h46)
  have h44 : loop (df chkTree 16) 16 1 65537 1 (items.drop 44) = true :=
    loop_cut _ _ _ _ _ 1 _ piece257 (by rw [List.drop_drop]; exact h45)
  have h43 : loop (df chkTree 16) 16 1 65537 1 (items.drop 43) = true :=
    loop_cut _ _ _ _ _ 1 _ piece256 (by rw [List.drop_drop]; exact h44)
  have h42 : loop (df chkTree 16) 16 1 65537 1 (items.drop 42) = true :=
    loop_cut _ _ _ _ _ 1 _ piece255 (by rw [List.drop_drop]; exact h43)
  have h41 : loop (df chkTree 16) 16 1 65537 1 (items.drop 41) = true :=
    loop_cut _ _ _ _ _ 1 _ piece254 (by rw [List.drop_drop]; exact h42)
  have h40 : loop (df chkTree 16) 16 1 65537 1 (items.drop 40) = true :=
    loop_cut _ _ _ _ _ 1 _ piece253 (by rw [List.drop_drop]; exact h41)
  have h39 : loop (df chkTree 16) 16 1 65537 1 (items.drop 39) = true :=
    loop_cut _ _ _ _ _ 1 _ piece252 (by rw [List.drop_drop]; exact h40)
  have h38 : loop (df chkTree 16) 16 1 65537 1 (items.drop 38) = true :=
    loop_cut _ _ _ _ _ 1 _ piece251 (by rw [List.drop_drop]; exact h39)
  have h37 : loop (df chkTree 16) 16 1 65537 1 (items.drop 37) = true :=
    loop_cut _ _ _ _ _ 1 _ piece250 (by rw [List.drop_drop]; exact h38)
  have h36 : loop (df chkTree 16) 16 1 65537 1 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 1 _ piece249 (by rw [List.drop_drop]; exact h37)
  have h35 : loop (df chkTree 16) 16 1 65537 1 (items.drop 35) = true :=
    loop_cut _ _ _ _ _ 1 _ piece248 (by rw [List.drop_drop]; exact h36)
  have h34 : loop (df chkTree 16) 16 1 65537 1 (items.drop 34) = true :=
    loop_cut _ _ _ _ _ 1 _ piece247 (by rw [List.drop_drop]; exact h35)
  have h33 : loop (df chkTree 16) 16 1 65537 1 (items.drop 33) = true :=
    loop_cut _ _ _ _ _ 1 _ piece246 (by rw [List.drop_drop]; exact h34)
  have h32 : loop (df chkTree 16) 16 1 65537 1 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 1 _ piece245 (by rw [List.drop_drop]; exact h33)
  have h31 : loop (df chkTree 16) 16 1 65537 1 (items.drop 31) = true :=
    loop_cut _ _ _ _ _ 1 _ piece244 (by rw [List.drop_drop]; exact h32)
  have h30 : loop (df chkTree 16) 16 1 65537 1 (items.drop 30) = true :=
    loop_cut _ _ _ _ _ 1 _ piece243 (by rw [List.drop_drop]; exact h31)
  have h29 : loop (df chkTree 16) 16 1 65537 1 (items.drop 29) = true :=
    loop_cut _ _ _ _ _ 1 _ piece242 (by rw [List.drop_drop]; exact h30)
  have h28 : loop (df chkTree 16) 16 1 65537 1 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 1 _ piece241 (by rw [List.drop_drop]; exact h29)
  have h27 : loop (df chkTree 16) 16 1 65537 1 (items.drop 27) = true :=
    loop_cut _ _ _ _ _ 1 _ piece240 (by rw [List.drop_drop]; exact h28)
  have h26 : loop (df chkTree 16) 16 1 65537 1 (items.drop 26) = true :=
    loop_cut _ _ _ _ _ 1 _ piece239 (by rw [List.drop_drop]; exact h27)
  have h25 : loop (df chkTree 16) 16 1 65537 1 (items.drop 25) = true :=
    loop_cut _ _ _ _ _ 1 _ piece238 (by rw [List.drop_drop]; exact h26)
  have h24 : loop (df chkTree 16) 16 1 65537 1 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 1 _ piece237 (by rw [List.drop_drop]; exact h25)
  have h23 : loop (df chkTree 16) 16 1 65537 1 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 1 _ piece236 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 16) 16 1 65537 1 (items.drop 22) = true :=
    loop_cut _ _ _ _ _ 1 _ piece235 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 16) 16 1 65537 1 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 1 _ piece234 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 16) 16 1 65537 1 (items.drop 20) = true :=
    loop_cut _ _ _ _ _ 1 _ piece233 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 16) 16 1 65537 1 (items.drop 19) = true :=
    loop_cut _ _ _ _ _ 1 _ piece232 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 16) 16 1 65537 1 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 1 _ piece231 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 16) 16 1 65537 1 (items.drop 17) = true :=
    loop_cut _ _ _ _ _ 1 _ piece230 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 16) 16 1 65537 1 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 1 _ piece229 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 16) 16 1 65537 1 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece228 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 16) 16 1 65537 1 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece227 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 16) 16 1 65537 1 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece226 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 16) 16 1 65537 1 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece225 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 16) 16 1 65537 1 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece224 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 16) 16 1 65537 1 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece223 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 16) 16 1 65537 1 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece222 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 16) 16 1 65537 1 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece221 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 16 1 65537 1 (items.drop 7) = true := by
    rw [drop7]
    refine loop_take _ 16 1 65537 1 12 5 18447870003681492993 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h8
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop7]
    exact node_0_7from7
  have h6 : loop (df chkTree 16) 16 1 65537 1 (items.drop 6) = true := by
    rw [drop6]
    refine loop_take _ 16 1 65537 1 12 5 18447870003681492993 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h7
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop6]
    exact node_0_6from6
  have h5 : loop (df chkTree 16) 16 1 65537 1 (items.drop 5) = true := by
    rw [drop5]
    refine loop_take _ 16 1 65537 1 12 5 844454995230721 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h6
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop5]
    exact node_0_5from5
  have h4 : loop (df chkTree 16) 16 1 65537 1 (items.drop 4) = true := by
    rw [drop4]
    refine loop_take _ 16 1 65537 1 12 5 844454995230721 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h5
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop4]
    exact node_0_4from4
  have h3 : loop (df chkTree 16) 16 1 65537 1 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 16 1 65537 1 13 4 281492156841985 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_0_3from3
  have h2 : loop (df chkTree 16) 16 1 65537 1 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 16 1 65537 1 13 4 281492156841985 131073 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_0_2from2
  have h1 : loop (df chkTree 16) 16 1 65537 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 16 1 65537 1 14 3 8590131201 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_0_1from1
  have h0 : loop (df chkTree 16) 16 1 65537 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 16 1 65537 1 15 2 4295098369 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0_0from0
  exact h0

theorem node_1_1_1_1from1 : loop (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 (items.drop 1) = true := by
  have h2 : loop (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 (items.drop 468) = true :=
    loop_cut _ _ _ _ _ 14 _ piece310 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 (items.drop 1) = true :=
    loop_cut _ _ _ _ _ 467 _ piece309 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_1_1from1 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 1) = true := by
  have h4 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h3 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece313 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece312 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece311 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 11 6 2251851353686017 281487861809153 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 11 6 2251851353686017 281487861809153 9 8 295156912481687306241 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 13 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_1_1_1_1from1
  exact h0

theorem node_1_1_2from2 : loop (df chkTree 14) 10 7 73791479967480479745 562971428519937 (items.drop 2) = true := by
  have h2 : loop (df chkTree 14) 10 7 73791479967480479745 562971428519937 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 10 7 73791479967480479745 562971428519937 (items.drop 350) = true :=
    loop_cut _ _ _ _ _ 132 _ piece315 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 10 7 73791479967480479745 562971428519937 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 348 _ piece314 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_1_3from3 : loop (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 (items.drop 3) = true := by
  have h2 : loop (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 (items.drop 445) = true :=
    loop_cut _ _ _ _ _ 37 _ piece317 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 14) 10 7 73791479967480479745 18447869999386460161 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 442 _ piece316 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_1from1 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 1) = true := by
  have h13 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h12 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece327 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece326 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece325 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece324 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece323 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece322 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece321 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece320 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece319 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece318 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 13 4 17180131329 4295098369 10 7 73791479967480479745 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_1_1_3from3
  have h1 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 13 4 17180131329 4295098369 10 7 73791479967480479745 562971428519937 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_1_1_2from2
  have h0 : loop (df chkTree 15) 13 4 17180131329 4295098369 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 13 4 17180131329 4295098369 11 6 2251851353686017 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 14 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_1_1_1from1
  exact h0

theorem node_1_2from2 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 2) = true := by
  have h6 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h5 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece333 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece332 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece331 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece330 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece329 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 562980018520065 8590131201 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 1 _ piece328 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_3from3 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 3) = true := by
  have h5 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h4 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece338 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece337 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 7 _ piece336 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 3 _ piece335 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 12 5 562980018520065 281487861809153 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 1 _ piece334 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_4from4 : loop (df chkTree 15) 11 6 1688897105297409 281492156841985 (items.drop 4) = true := by
  have h2 : loop (df chkTree 15) 11 6 1688897105297409 281492156841985 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 1688897105297409 281492156841985 (items.drop 161) = true :=
    loop_cut _ _ _ _ _ 321 _ piece340 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 1688897105297409 281492156841985 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 157 _ piece339 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_5from5 : loop (df chkTree 15) 11 6 1688897105297409 562971428519937 (items.drop 5) = true := by
  have h2 : loop (df chkTree 15) 11 6 1688897105297409 562971428519937 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 1688897105297409 562971428519937 (items.drop 243) = true :=
    loop_cut _ _ _ _ _ 239 _ piece342 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 1688897105297409 562971428519937 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 238 _ piece341 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_6from6 : loop (df chkTree 15) 11 6 36895458519501111297 281492156841985 (items.drop 6) = true := by
  have h2 : loop (df chkTree 15) 11 6 36895458519501111297 281492156841985 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 36895458519501111297 281492156841985 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece344 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 36895458519501111297 281492156841985 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece343 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1_7from7 : loop (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 (items.drop 7) = true := by
  have h2 : loop (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 (items.drop 404) = true :=
    loop_cut _ _ _ _ _ 78 _ piece346 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 397 _ piece345 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_1from1 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 1) = true := by
  have h47 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 482) = true := by
    decide +kernel
  have h46 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 83) = true :=
    loop_cut _ _ _ _ _ 399 _ piece386 (by rw [List.drop_drop]; exact h47)
  have h45 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 78) = true :=
    loop_cut _ _ _ _ _ 5 _ piece385 (by rw [List.drop_drop]; exact h46)
  have h44 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 73) = true :=
    loop_cut _ _ _ _ _ 5 _ piece384 (by rw [List.drop_drop]; exact h45)
  have h43 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 68) = true :=
    loop_cut _ _ _ _ _ 5 _ piece383 (by rw [List.drop_drop]; exact h44)
  have h42 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 63) = true :=
    loop_cut _ _ _ _ _ 5 _ piece382 (by rw [List.drop_drop]; exact h43)
  have h41 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 58) = true :=
    loop_cut _ _ _ _ _ 5 _ piece381 (by rw [List.drop_drop]; exact h42)
  have h40 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 54) = true :=
    loop_cut _ _ _ _ _ 4 _ piece380 (by rw [List.drop_drop]; exact h41)
  have h39 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 50) = true :=
    loop_cut _ _ _ _ _ 4 _ piece379 (by rw [List.drop_drop]; exact h40)
  have h38 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 46) = true :=
    loop_cut _ _ _ _ _ 4 _ piece378 (by rw [List.drop_drop]; exact h39)
  have h37 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 42) = true :=
    loop_cut _ _ _ _ _ 4 _ piece377 (by rw [List.drop_drop]; exact h38)
  have h36 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 38) = true :=
    loop_cut _ _ _ _ _ 4 _ piece376 (by rw [List.drop_drop]; exact h37)
  have h35 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 2 _ piece375 (by rw [List.drop_drop]; exact h36)
  have h34 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 35) = true :=
    loop_cut _ _ _ _ _ 1 _ piece374 (by rw [List.drop_drop]; exact h35)
  have h33 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 34) = true :=
    loop_cut _ _ _ _ _ 1 _ piece373 (by rw [List.drop_drop]; exact h34)
  have h32 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 33) = true :=
    loop_cut _ _ _ _ _ 1 _ piece372 (by rw [List.drop_drop]; exact h33)
  have h31 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 1 _ piece371 (by rw [List.drop_drop]; exact h32)
  have h30 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 31) = true :=
    loop_cut _ _ _ _ _ 1 _ piece370 (by rw [List.drop_drop]; exact h31)
  have h29 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 30) = true :=
    loop_cut _ _ _ _ _ 1 _ piece369 (by rw [List.drop_drop]; exact h30)
  have h28 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 29) = true :=
    loop_cut _ _ _ _ _ 1 _ piece368 (by rw [List.drop_drop]; exact h29)
  have h27 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 1 _ piece367 (by rw [List.drop_drop]; exact h28)
  have h26 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 27) = true :=
    loop_cut _ _ _ _ _ 1 _ piece366 (by rw [List.drop_drop]; exact h27)
  have h25 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 26) = true :=
    loop_cut _ _ _ _ _ 1 _ piece365 (by rw [List.drop_drop]; exact h26)
  have h24 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 25) = true :=
    loop_cut _ _ _ _ _ 1 _ piece364 (by rw [List.drop_drop]; exact h25)
  have h23 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 1 _ piece363 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 1 _ piece362 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 22) = true :=
    loop_cut _ _ _ _ _ 1 _ piece361 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 1 _ piece360 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 20) = true :=
    loop_cut _ _ _ _ _ 1 _ piece359 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 19) = true :=
    loop_cut _ _ _ _ _ 1 _ piece358 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 1 _ piece357 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 17) = true :=
    loop_cut _ _ _ _ _ 1 _ piece356 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 1 _ piece355 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece354 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece353 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece352 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece351 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece350 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece349 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece348 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece347 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 7) = true := by
    rw [drop7]
    refine loop_take _ 15 2 131073 65537 11 6 36895458519501111297 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h7
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop7]
    exact node_1_7from7
  have h5 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 6) = true := by
    rw [drop6]
    refine loop_take _ 15 2 131073 65537 11 6 36895458519501111297 281492156841985 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h6
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop6]
    exact node_1_6from6
  have h4 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 5) = true := by
    rw [drop5]
    refine loop_take _ 15 2 131073 65537 11 6 1688897105297409 562971428519937 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h5
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop5]
    exact node_1_5from5
  have h3 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 4) = true := by
    rw [drop4]
    refine loop_take _ 15 2 131073 65537 11 6 1688897105297409 281492156841985 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop4]
    exact node_1_4from4
  have h2 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 15 2 131073 65537 12 5 562980018520065 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_1_3from3
  have h1 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 15 2 131073 65537 12 5 562980018520065 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_1_2from2
  have h0 : loop (df chkTree 16) 15 2 131073 65537 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 15 2 131073 65537 13 4 17180131329 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_1_1from1
  exact h0

theorem node_2_2from2 : loop (df chkTree 15) 11 6 18448432970814849025 17180131329 (items.drop 2) = true := by
  have h3 : loop (df chkTree 15) 11 6 18448432970814849025 17180131329 (items.drop 482) = true := by
    decide +kernel
  have h2 : loop (df chkTree 15) 11 6 18448432970814849025 17180131329 (items.drop 324) = true :=
    loop_cut _ _ _ _ _ 158 _ piece389 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 15) 11 6 18448432970814849025 17180131329 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 318 _ piece388 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 18448432970814849025 17180131329 (items.drop 2) = true :=
    loop_cut _ _ _ _ _ 4 _ piece387 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_2_3from3 : loop (df chkTree 15) 11 6 18448432970814849025 562971428519937 (items.drop 3) = true := by
  have h2 : loop (df chkTree 15) 11 6 18448432970814849025 562971428519937 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 18448432970814849025 562971428519937 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 469 _ piece391 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 18448432970814849025 562971428519937 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 10 _ piece390 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_2from2 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 2) = true := by
  have h23 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 482) = true := by
    decide +kernel
  have h22 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 398 _ piece412 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 35 _ piece411 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 13 _ piece410 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 4 _ piece409 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 4 _ piece408 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 4 _ piece407 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 3 _ piece406 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 3 _ piece405 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 2 _ piece404 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece403 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece402 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece401 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece400 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece399 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece398 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece397 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece396 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 1 _ piece395 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece394 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece393 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece392 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 14 3 4295163905 131073 11 6 18448432970814849025 562971428519937 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_2_3from3
  have h0 : loop (df chkTree 16) 14 3 4295163905 131073 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 14 3 4295163905 131073 11 6 18448432970814849025 17180131329 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_2_2from2
  exact h0

theorem node_3_3from3 : loop (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 (items.drop 3) = true := by
  have h2 : loop (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 469 _ piece414 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 15) 11 6 18448432970814849025 18447869999386460161 (items.drop 3) = true :=
    loop_cut _ _ _ _ _ 10 _ piece413 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_3from3 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 3) = true := by
  have h22 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 482) = true := by
    decide +kernel
  have h21 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 398 _ piece435 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 35 _ piece434 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 13 _ piece433 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 4 _ piece432 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 4 _ piece431 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 4 _ piece430 (by rw [List.drop_drop]; exact h17)
  have h15 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 3 _ piece429 (by rw [List.drop_drop]; exact h16)
  have h14 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 3 _ piece428 (by rw [List.drop_drop]; exact h15)
  have h13 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 2 _ piece427 (by rw [List.drop_drop]; exact h14)
  have h12 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 1 _ piece426 (by rw [List.drop_drop]; exact h13)
  have h11 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 1 _ piece425 (by rw [List.drop_drop]; exact h12)
  have h10 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 1 _ piece424 (by rw [List.drop_drop]; exact h11)
  have h9 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 1 _ piece423 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 1 _ piece422 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 1 _ piece421 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 1 _ piece420 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 1 _ piece419 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 1 _ piece418 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece417 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece416 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece415 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 14 3 4295163905 4295098369 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 14 3 4295163905 4295098369 11 6 18448432970814849025 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 15 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_3_3from3
  exact h0

theorem node_4from4 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 4) = true := by
  have h10 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h9 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece445 (by rw [List.drop_drop]; exact h10)
  have h8 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece444 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece443 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece442 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece441 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece440 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece439 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece438 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece437 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 13 4 12885164033 4295163905 (items.drop 4) = true :=
    loop_cut _ _ _ _ _ 1 _ piece436 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_5from5 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 5) = true := by
  have h9 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 482) = true := by
    decide +kernel
  have h8 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece454 (by rw [List.drop_drop]; exact h9)
  have h7 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece453 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece452 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece451 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece450 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece449 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece448 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece447 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 13 4 12885164033 8590131201 (items.drop 5) = true :=
    loop_cut _ _ _ _ _ 1 _ piece446 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_6from6 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 6) = true := by
  have h8 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 482) = true := by
    decide +kernel
  have h7 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece462 (by rw [List.drop_drop]; exact h8)
  have h6 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece461 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece460 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece459 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece458 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece457 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece456 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 13 4 281487861874689 4295163905 (items.drop 6) = true :=
    loop_cut _ _ _ _ _ 1 _ piece455 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_7from7 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 7) = true := by
  have h7 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 482) = true := by
    decide +kernel
  have h6 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 477) = true :=
    loop_cut _ _ _ _ _ 5 _ piece469 (by rw [List.drop_drop]; exact h7)
  have h5 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 445 _ piece468 (by rw [List.drop_drop]; exact h6)
  have h4 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 11 _ piece467 (by rw [List.drop_drop]; exact h5)
  have h3 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 6 _ piece466 (by rw [List.drop_drop]; exact h4)
  have h2 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 3 _ piece465 (by rw [List.drop_drop]; exact h3)
  have h1 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 3 _ piece464 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 13 4 281487861874689 281487861809153 (items.drop 7) = true :=
    loop_cut _ _ _ _ _ 2 _ piece463 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_8from8 : loop (df chkTree 16) 12 5 281500746842113 12885164033 (items.drop 8) = true := by
  have h2 : loop (df chkTree 16) 12 5 281500746842113 12885164033 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 281500746842113 12885164033 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 464 _ piece471 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 281500746842113 12885164033 (items.drop 8) = true :=
    loop_cut _ _ _ _ _ 10 _ piece470 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_9from9 : loop (df chkTree 16) 12 5 281500746842113 17180131329 (items.drop 9) = true := by
  have h2 : loop (df chkTree 16) 12 5 281500746842113 17180131329 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 281500746842113 17180131329 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 459 _ piece473 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 281500746842113 17180131329 (items.drop 9) = true :=
    loop_cut _ _ _ _ _ 14 _ piece472 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_10from10 : loop (df chkTree 16) 12 5 281500746842113 281492156841985 (items.drop 10) = true := by
  have h2 : loop (df chkTree 16) 12 5 281500746842113 281492156841985 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 281500746842113 281492156841985 (items.drop 29) = true :=
    loop_cut _ _ _ _ _ 453 _ piece475 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 281500746842113 281492156841985 (items.drop 10) = true :=
    loop_cut _ _ _ _ _ 19 _ piece474 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_11from11 : loop (df chkTree 16) 12 5 562975723552769 12885164033 (items.drop 11) = true := by
  have h2 : loop (df chkTree 16) 12 5 562975723552769 12885164033 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 562975723552769 12885164033 (items.drop 72) = true :=
    loop_cut _ _ _ _ _ 410 _ piece477 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 562975723552769 12885164033 (items.drop 11) = true :=
    loop_cut _ _ _ _ _ 61 _ piece476 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_12from12 : loop (df chkTree 16) 12 5 562975723552769 281487861874689 (items.drop 12) = true := by
  have h2 : loop (df chkTree 16) 12 5 562975723552769 281487861874689 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 562975723552769 281487861874689 (items.drop 147) = true :=
    loop_cut _ _ _ _ _ 335 _ piece479 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 562975723552769 281487861874689 (items.drop 12) = true :=
    loop_cut _ _ _ _ _ 135 _ piece478 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_13from13 : loop (df chkTree 16) 12 5 562975723552769 281492156841985 (items.drop 13) = true := by
  have h2 : loop (df chkTree 16) 12 5 562975723552769 281492156841985 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 562975723552769 281492156841985 (items.drop 221) = true :=
    loop_cut _ _ _ _ _ 261 _ piece481 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 562975723552769 281492156841985 (items.drop 13) = true :=
    loop_cut _ _ _ _ _ 208 _ piece480 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_14from14 : loop (df chkTree 16) 12 5 562975723552769 562971428519937 (items.drop 14) = true := by
  have h2 : loop (df chkTree 16) 12 5 562975723552769 562971428519937 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 562975723552769 562971428519937 (items.drop 294) = true :=
    loop_cut _ _ _ _ _ 188 _ piece483 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 562975723552769 562971428519937 (items.drop 14) = true :=
    loop_cut _ _ _ _ _ 280 _ piece482 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_15from15 : loop (df chkTree 16) 12 5 18447869999386525697 281487861874689 (items.drop 15) = true := by
  have h2 : loop (df chkTree 16) 12 5 18447869999386525697 281487861874689 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 18447869999386525697 281487861874689 (items.drop 366) = true :=
    loop_cut _ _ _ _ _ 116 _ piece485 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 18447869999386525697 281487861874689 (items.drop 15) = true :=
    loop_cut _ _ _ _ _ 351 _ piece484 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_16from16 : loop (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 (items.drop 16) = true := by
  have h2 : loop (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 (items.drop 482) = true := by
    decide +kernel
  have h1 : loop (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 (items.drop 437) = true :=
    loop_cut _ _ _ _ _ 45 _ piece487 (by rw [List.drop_drop]; exact h2)
  have h0 : loop (df chkTree 16) 12 5 18447869999386525697 18447869999386460161 (items.drop 16) = true :=
    loop_cut _ _ _ _ _ 421 _ piece486 (by rw [List.drop_drop]; exact h1)
  exact h0

theorem node_from0 : loop (df chkTree 17) 17 0 1 1 (items.drop 0) = true := by
  have h167 : loop (df chkTree 17) 17 0 1 1 (items.drop 482) = true := by
    decide +kernel
  have h166 : loop (df chkTree 17) 17 0 1 1 (items.drop 328) = true :=
    loop_cut _ _ _ _ _ 154 _ piece637 (by rw [List.drop_drop]; exact h167)
  have h165 : loop (df chkTree 17) 17 0 1 1 (items.drop 197) = true :=
    loop_cut _ _ _ _ _ 131 _ piece636 (by rw [List.drop_drop]; exact h166)
  have h164 : loop (df chkTree 17) 17 0 1 1 (items.drop 195) = true :=
    loop_cut _ _ _ _ _ 2 _ piece635 (by rw [List.drop_drop]; exact h165)
  have h163 : loop (df chkTree 17) 17 0 1 1 (items.drop 193) = true :=
    loop_cut _ _ _ _ _ 2 _ piece634 (by rw [List.drop_drop]; exact h164)
  have h162 : loop (df chkTree 17) 17 0 1 1 (items.drop 191) = true :=
    loop_cut _ _ _ _ _ 2 _ piece633 (by rw [List.drop_drop]; exact h163)
  have h161 : loop (df chkTree 17) 17 0 1 1 (items.drop 189) = true :=
    loop_cut _ _ _ _ _ 2 _ piece632 (by rw [List.drop_drop]; exact h162)
  have h160 : loop (df chkTree 17) 17 0 1 1 (items.drop 187) = true :=
    loop_cut _ _ _ _ _ 2 _ piece631 (by rw [List.drop_drop]; exact h161)
  have h159 : loop (df chkTree 17) 17 0 1 1 (items.drop 185) = true :=
    loop_cut _ _ _ _ _ 2 _ piece630 (by rw [List.drop_drop]; exact h160)
  have h158 : loop (df chkTree 17) 17 0 1 1 (items.drop 183) = true :=
    loop_cut _ _ _ _ _ 2 _ piece629 (by rw [List.drop_drop]; exact h159)
  have h157 : loop (df chkTree 17) 17 0 1 1 (items.drop 181) = true :=
    loop_cut _ _ _ _ _ 2 _ piece628 (by rw [List.drop_drop]; exact h158)
  have h156 : loop (df chkTree 17) 17 0 1 1 (items.drop 179) = true :=
    loop_cut _ _ _ _ _ 2 _ piece627 (by rw [List.drop_drop]; exact h157)
  have h155 : loop (df chkTree 17) 17 0 1 1 (items.drop 177) = true :=
    loop_cut _ _ _ _ _ 2 _ piece626 (by rw [List.drop_drop]; exact h156)
  have h154 : loop (df chkTree 17) 17 0 1 1 (items.drop 175) = true :=
    loop_cut _ _ _ _ _ 2 _ piece625 (by rw [List.drop_drop]; exact h155)
  have h153 : loop (df chkTree 17) 17 0 1 1 (items.drop 173) = true :=
    loop_cut _ _ _ _ _ 2 _ piece624 (by rw [List.drop_drop]; exact h154)
  have h152 : loop (df chkTree 17) 17 0 1 1 (items.drop 171) = true :=
    loop_cut _ _ _ _ _ 2 _ piece623 (by rw [List.drop_drop]; exact h153)
  have h151 : loop (df chkTree 17) 17 0 1 1 (items.drop 169) = true :=
    loop_cut _ _ _ _ _ 2 _ piece622 (by rw [List.drop_drop]; exact h152)
  have h150 : loop (df chkTree 17) 17 0 1 1 (items.drop 167) = true :=
    loop_cut _ _ _ _ _ 2 _ piece621 (by rw [List.drop_drop]; exact h151)
  have h149 : loop (df chkTree 17) 17 0 1 1 (items.drop 165) = true :=
    loop_cut _ _ _ _ _ 2 _ piece620 (by rw [List.drop_drop]; exact h150)
  have h148 : loop (df chkTree 17) 17 0 1 1 (items.drop 163) = true :=
    loop_cut _ _ _ _ _ 2 _ piece619 (by rw [List.drop_drop]; exact h149)
  have h147 : loop (df chkTree 17) 17 0 1 1 (items.drop 161) = true :=
    loop_cut _ _ _ _ _ 2 _ piece618 (by rw [List.drop_drop]; exact h148)
  have h146 : loop (df chkTree 17) 17 0 1 1 (items.drop 159) = true :=
    loop_cut _ _ _ _ _ 2 _ piece617 (by rw [List.drop_drop]; exact h147)
  have h145 : loop (df chkTree 17) 17 0 1 1 (items.drop 157) = true :=
    loop_cut _ _ _ _ _ 2 _ piece616 (by rw [List.drop_drop]; exact h146)
  have h144 : loop (df chkTree 17) 17 0 1 1 (items.drop 155) = true :=
    loop_cut _ _ _ _ _ 2 _ piece615 (by rw [List.drop_drop]; exact h145)
  have h143 : loop (df chkTree 17) 17 0 1 1 (items.drop 153) = true :=
    loop_cut _ _ _ _ _ 2 _ piece614 (by rw [List.drop_drop]; exact h144)
  have h142 : loop (df chkTree 17) 17 0 1 1 (items.drop 151) = true :=
    loop_cut _ _ _ _ _ 2 _ piece613 (by rw [List.drop_drop]; exact h143)
  have h141 : loop (df chkTree 17) 17 0 1 1 (items.drop 149) = true :=
    loop_cut _ _ _ _ _ 2 _ piece612 (by rw [List.drop_drop]; exact h142)
  have h140 : loop (df chkTree 17) 17 0 1 1 (items.drop 147) = true :=
    loop_cut _ _ _ _ _ 2 _ piece611 (by rw [List.drop_drop]; exact h141)
  have h139 : loop (df chkTree 17) 17 0 1 1 (items.drop 145) = true :=
    loop_cut _ _ _ _ _ 2 _ piece610 (by rw [List.drop_drop]; exact h140)
  have h138 : loop (df chkTree 17) 17 0 1 1 (items.drop 143) = true :=
    loop_cut _ _ _ _ _ 2 _ piece609 (by rw [List.drop_drop]; exact h139)
  have h137 : loop (df chkTree 17) 17 0 1 1 (items.drop 141) = true :=
    loop_cut _ _ _ _ _ 2 _ piece608 (by rw [List.drop_drop]; exact h138)
  have h136 : loop (df chkTree 17) 17 0 1 1 (items.drop 139) = true :=
    loop_cut _ _ _ _ _ 2 _ piece607 (by rw [List.drop_drop]; exact h137)
  have h135 : loop (df chkTree 17) 17 0 1 1 (items.drop 137) = true :=
    loop_cut _ _ _ _ _ 2 _ piece606 (by rw [List.drop_drop]; exact h136)
  have h134 : loop (df chkTree 17) 17 0 1 1 (items.drop 135) = true :=
    loop_cut _ _ _ _ _ 2 _ piece605 (by rw [List.drop_drop]; exact h135)
  have h133 : loop (df chkTree 17) 17 0 1 1 (items.drop 133) = true :=
    loop_cut _ _ _ _ _ 2 _ piece604 (by rw [List.drop_drop]; exact h134)
  have h132 : loop (df chkTree 17) 17 0 1 1 (items.drop 132) = true :=
    loop_cut _ _ _ _ _ 1 _ piece603 (by rw [List.drop_drop]; exact h133)
  have h131 : loop (df chkTree 17) 17 0 1 1 (items.drop 131) = true :=
    loop_cut _ _ _ _ _ 1 _ piece602 (by rw [List.drop_drop]; exact h132)
  have h130 : loop (df chkTree 17) 17 0 1 1 (items.drop 130) = true :=
    loop_cut _ _ _ _ _ 1 _ piece601 (by rw [List.drop_drop]; exact h131)
  have h129 : loop (df chkTree 17) 17 0 1 1 (items.drop 129) = true :=
    loop_cut _ _ _ _ _ 1 _ piece600 (by rw [List.drop_drop]; exact h130)
  have h128 : loop (df chkTree 17) 17 0 1 1 (items.drop 128) = true :=
    loop_cut _ _ _ _ _ 1 _ piece599 (by rw [List.drop_drop]; exact h129)
  have h127 : loop (df chkTree 17) 17 0 1 1 (items.drop 127) = true :=
    loop_cut _ _ _ _ _ 1 _ piece598 (by rw [List.drop_drop]; exact h128)
  have h126 : loop (df chkTree 17) 17 0 1 1 (items.drop 126) = true :=
    loop_cut _ _ _ _ _ 1 _ piece597 (by rw [List.drop_drop]; exact h127)
  have h125 : loop (df chkTree 17) 17 0 1 1 (items.drop 125) = true :=
    loop_cut _ _ _ _ _ 1 _ piece596 (by rw [List.drop_drop]; exact h126)
  have h124 : loop (df chkTree 17) 17 0 1 1 (items.drop 124) = true :=
    loop_cut _ _ _ _ _ 1 _ piece595 (by rw [List.drop_drop]; exact h125)
  have h123 : loop (df chkTree 17) 17 0 1 1 (items.drop 123) = true :=
    loop_cut _ _ _ _ _ 1 _ piece594 (by rw [List.drop_drop]; exact h124)
  have h122 : loop (df chkTree 17) 17 0 1 1 (items.drop 122) = true :=
    loop_cut _ _ _ _ _ 1 _ piece593 (by rw [List.drop_drop]; exact h123)
  have h121 : loop (df chkTree 17) 17 0 1 1 (items.drop 121) = true :=
    loop_cut _ _ _ _ _ 1 _ piece592 (by rw [List.drop_drop]; exact h122)
  have h120 : loop (df chkTree 17) 17 0 1 1 (items.drop 120) = true :=
    loop_cut _ _ _ _ _ 1 _ piece591 (by rw [List.drop_drop]; exact h121)
  have h119 : loop (df chkTree 17) 17 0 1 1 (items.drop 119) = true :=
    loop_cut _ _ _ _ _ 1 _ piece590 (by rw [List.drop_drop]; exact h120)
  have h118 : loop (df chkTree 17) 17 0 1 1 (items.drop 118) = true :=
    loop_cut _ _ _ _ _ 1 _ piece589 (by rw [List.drop_drop]; exact h119)
  have h117 : loop (df chkTree 17) 17 0 1 1 (items.drop 117) = true :=
    loop_cut _ _ _ _ _ 1 _ piece588 (by rw [List.drop_drop]; exact h118)
  have h116 : loop (df chkTree 17) 17 0 1 1 (items.drop 116) = true :=
    loop_cut _ _ _ _ _ 1 _ piece587 (by rw [List.drop_drop]; exact h117)
  have h115 : loop (df chkTree 17) 17 0 1 1 (items.drop 115) = true :=
    loop_cut _ _ _ _ _ 1 _ piece586 (by rw [List.drop_drop]; exact h116)
  have h114 : loop (df chkTree 17) 17 0 1 1 (items.drop 114) = true :=
    loop_cut _ _ _ _ _ 1 _ piece585 (by rw [List.drop_drop]; exact h115)
  have h113 : loop (df chkTree 17) 17 0 1 1 (items.drop 113) = true :=
    loop_cut _ _ _ _ _ 1 _ piece584 (by rw [List.drop_drop]; exact h114)
  have h112 : loop (df chkTree 17) 17 0 1 1 (items.drop 112) = true :=
    loop_cut _ _ _ _ _ 1 _ piece583 (by rw [List.drop_drop]; exact h113)
  have h111 : loop (df chkTree 17) 17 0 1 1 (items.drop 111) = true :=
    loop_cut _ _ _ _ _ 1 _ piece582 (by rw [List.drop_drop]; exact h112)
  have h110 : loop (df chkTree 17) 17 0 1 1 (items.drop 110) = true :=
    loop_cut _ _ _ _ _ 1 _ piece581 (by rw [List.drop_drop]; exact h111)
  have h109 : loop (df chkTree 17) 17 0 1 1 (items.drop 109) = true :=
    loop_cut _ _ _ _ _ 1 _ piece580 (by rw [List.drop_drop]; exact h110)
  have h108 : loop (df chkTree 17) 17 0 1 1 (items.drop 108) = true :=
    loop_cut _ _ _ _ _ 1 _ piece579 (by rw [List.drop_drop]; exact h109)
  have h107 : loop (df chkTree 17) 17 0 1 1 (items.drop 107) = true :=
    loop_cut _ _ _ _ _ 1 _ piece578 (by rw [List.drop_drop]; exact h108)
  have h106 : loop (df chkTree 17) 17 0 1 1 (items.drop 106) = true :=
    loop_cut _ _ _ _ _ 1 _ piece577 (by rw [List.drop_drop]; exact h107)
  have h105 : loop (df chkTree 17) 17 0 1 1 (items.drop 105) = true :=
    loop_cut _ _ _ _ _ 1 _ piece576 (by rw [List.drop_drop]; exact h106)
  have h104 : loop (df chkTree 17) 17 0 1 1 (items.drop 104) = true :=
    loop_cut _ _ _ _ _ 1 _ piece575 (by rw [List.drop_drop]; exact h105)
  have h103 : loop (df chkTree 17) 17 0 1 1 (items.drop 103) = true :=
    loop_cut _ _ _ _ _ 1 _ piece574 (by rw [List.drop_drop]; exact h104)
  have h102 : loop (df chkTree 17) 17 0 1 1 (items.drop 102) = true :=
    loop_cut _ _ _ _ _ 1 _ piece573 (by rw [List.drop_drop]; exact h103)
  have h101 : loop (df chkTree 17) 17 0 1 1 (items.drop 101) = true :=
    loop_cut _ _ _ _ _ 1 _ piece572 (by rw [List.drop_drop]; exact h102)
  have h100 : loop (df chkTree 17) 17 0 1 1 (items.drop 100) = true :=
    loop_cut _ _ _ _ _ 1 _ piece571 (by rw [List.drop_drop]; exact h101)
  have h99 : loop (df chkTree 17) 17 0 1 1 (items.drop 99) = true :=
    loop_cut _ _ _ _ _ 1 _ piece570 (by rw [List.drop_drop]; exact h100)
  have h98 : loop (df chkTree 17) 17 0 1 1 (items.drop 98) = true :=
    loop_cut _ _ _ _ _ 1 _ piece569 (by rw [List.drop_drop]; exact h99)
  have h97 : loop (df chkTree 17) 17 0 1 1 (items.drop 97) = true :=
    loop_cut _ _ _ _ _ 1 _ piece568 (by rw [List.drop_drop]; exact h98)
  have h96 : loop (df chkTree 17) 17 0 1 1 (items.drop 96) = true :=
    loop_cut _ _ _ _ _ 1 _ piece567 (by rw [List.drop_drop]; exact h97)
  have h95 : loop (df chkTree 17) 17 0 1 1 (items.drop 95) = true :=
    loop_cut _ _ _ _ _ 1 _ piece566 (by rw [List.drop_drop]; exact h96)
  have h94 : loop (df chkTree 17) 17 0 1 1 (items.drop 94) = true :=
    loop_cut _ _ _ _ _ 1 _ piece565 (by rw [List.drop_drop]; exact h95)
  have h93 : loop (df chkTree 17) 17 0 1 1 (items.drop 93) = true :=
    loop_cut _ _ _ _ _ 1 _ piece564 (by rw [List.drop_drop]; exact h94)
  have h92 : loop (df chkTree 17) 17 0 1 1 (items.drop 92) = true :=
    loop_cut _ _ _ _ _ 1 _ piece563 (by rw [List.drop_drop]; exact h93)
  have h91 : loop (df chkTree 17) 17 0 1 1 (items.drop 91) = true :=
    loop_cut _ _ _ _ _ 1 _ piece562 (by rw [List.drop_drop]; exact h92)
  have h90 : loop (df chkTree 17) 17 0 1 1 (items.drop 90) = true :=
    loop_cut _ _ _ _ _ 1 _ piece561 (by rw [List.drop_drop]; exact h91)
  have h89 : loop (df chkTree 17) 17 0 1 1 (items.drop 89) = true :=
    loop_cut _ _ _ _ _ 1 _ piece560 (by rw [List.drop_drop]; exact h90)
  have h88 : loop (df chkTree 17) 17 0 1 1 (items.drop 88) = true :=
    loop_cut _ _ _ _ _ 1 _ piece559 (by rw [List.drop_drop]; exact h89)
  have h87 : loop (df chkTree 17) 17 0 1 1 (items.drop 87) = true :=
    loop_cut _ _ _ _ _ 1 _ piece558 (by rw [List.drop_drop]; exact h88)
  have h86 : loop (df chkTree 17) 17 0 1 1 (items.drop 86) = true :=
    loop_cut _ _ _ _ _ 1 _ piece557 (by rw [List.drop_drop]; exact h87)
  have h85 : loop (df chkTree 17) 17 0 1 1 (items.drop 85) = true :=
    loop_cut _ _ _ _ _ 1 _ piece556 (by rw [List.drop_drop]; exact h86)
  have h84 : loop (df chkTree 17) 17 0 1 1 (items.drop 84) = true :=
    loop_cut _ _ _ _ _ 1 _ piece555 (by rw [List.drop_drop]; exact h85)
  have h83 : loop (df chkTree 17) 17 0 1 1 (items.drop 83) = true :=
    loop_cut _ _ _ _ _ 1 _ piece554 (by rw [List.drop_drop]; exact h84)
  have h82 : loop (df chkTree 17) 17 0 1 1 (items.drop 82) = true :=
    loop_cut _ _ _ _ _ 1 _ piece553 (by rw [List.drop_drop]; exact h83)
  have h81 : loop (df chkTree 17) 17 0 1 1 (items.drop 81) = true :=
    loop_cut _ _ _ _ _ 1 _ piece552 (by rw [List.drop_drop]; exact h82)
  have h80 : loop (df chkTree 17) 17 0 1 1 (items.drop 80) = true :=
    loop_cut _ _ _ _ _ 1 _ piece551 (by rw [List.drop_drop]; exact h81)
  have h79 : loop (df chkTree 17) 17 0 1 1 (items.drop 79) = true :=
    loop_cut _ _ _ _ _ 1 _ piece550 (by rw [List.drop_drop]; exact h80)
  have h78 : loop (df chkTree 17) 17 0 1 1 (items.drop 78) = true :=
    loop_cut _ _ _ _ _ 1 _ piece549 (by rw [List.drop_drop]; exact h79)
  have h77 : loop (df chkTree 17) 17 0 1 1 (items.drop 77) = true :=
    loop_cut _ _ _ _ _ 1 _ piece548 (by rw [List.drop_drop]; exact h78)
  have h76 : loop (df chkTree 17) 17 0 1 1 (items.drop 76) = true :=
    loop_cut _ _ _ _ _ 1 _ piece547 (by rw [List.drop_drop]; exact h77)
  have h75 : loop (df chkTree 17) 17 0 1 1 (items.drop 75) = true :=
    loop_cut _ _ _ _ _ 1 _ piece546 (by rw [List.drop_drop]; exact h76)
  have h74 : loop (df chkTree 17) 17 0 1 1 (items.drop 74) = true :=
    loop_cut _ _ _ _ _ 1 _ piece545 (by rw [List.drop_drop]; exact h75)
  have h73 : loop (df chkTree 17) 17 0 1 1 (items.drop 73) = true :=
    loop_cut _ _ _ _ _ 1 _ piece544 (by rw [List.drop_drop]; exact h74)
  have h72 : loop (df chkTree 17) 17 0 1 1 (items.drop 72) = true :=
    loop_cut _ _ _ _ _ 1 _ piece543 (by rw [List.drop_drop]; exact h73)
  have h71 : loop (df chkTree 17) 17 0 1 1 (items.drop 71) = true :=
    loop_cut _ _ _ _ _ 1 _ piece542 (by rw [List.drop_drop]; exact h72)
  have h70 : loop (df chkTree 17) 17 0 1 1 (items.drop 70) = true :=
    loop_cut _ _ _ _ _ 1 _ piece541 (by rw [List.drop_drop]; exact h71)
  have h69 : loop (df chkTree 17) 17 0 1 1 (items.drop 69) = true :=
    loop_cut _ _ _ _ _ 1 _ piece540 (by rw [List.drop_drop]; exact h70)
  have h68 : loop (df chkTree 17) 17 0 1 1 (items.drop 68) = true :=
    loop_cut _ _ _ _ _ 1 _ piece539 (by rw [List.drop_drop]; exact h69)
  have h67 : loop (df chkTree 17) 17 0 1 1 (items.drop 67) = true :=
    loop_cut _ _ _ _ _ 1 _ piece538 (by rw [List.drop_drop]; exact h68)
  have h66 : loop (df chkTree 17) 17 0 1 1 (items.drop 66) = true :=
    loop_cut _ _ _ _ _ 1 _ piece537 (by rw [List.drop_drop]; exact h67)
  have h65 : loop (df chkTree 17) 17 0 1 1 (items.drop 65) = true :=
    loop_cut _ _ _ _ _ 1 _ piece536 (by rw [List.drop_drop]; exact h66)
  have h64 : loop (df chkTree 17) 17 0 1 1 (items.drop 64) = true :=
    loop_cut _ _ _ _ _ 1 _ piece535 (by rw [List.drop_drop]; exact h65)
  have h63 : loop (df chkTree 17) 17 0 1 1 (items.drop 63) = true :=
    loop_cut _ _ _ _ _ 1 _ piece534 (by rw [List.drop_drop]; exact h64)
  have h62 : loop (df chkTree 17) 17 0 1 1 (items.drop 62) = true :=
    loop_cut _ _ _ _ _ 1 _ piece533 (by rw [List.drop_drop]; exact h63)
  have h61 : loop (df chkTree 17) 17 0 1 1 (items.drop 61) = true :=
    loop_cut _ _ _ _ _ 1 _ piece532 (by rw [List.drop_drop]; exact h62)
  have h60 : loop (df chkTree 17) 17 0 1 1 (items.drop 60) = true :=
    loop_cut _ _ _ _ _ 1 _ piece531 (by rw [List.drop_drop]; exact h61)
  have h59 : loop (df chkTree 17) 17 0 1 1 (items.drop 59) = true :=
    loop_cut _ _ _ _ _ 1 _ piece530 (by rw [List.drop_drop]; exact h60)
  have h58 : loop (df chkTree 17) 17 0 1 1 (items.drop 58) = true :=
    loop_cut _ _ _ _ _ 1 _ piece529 (by rw [List.drop_drop]; exact h59)
  have h57 : loop (df chkTree 17) 17 0 1 1 (items.drop 57) = true :=
    loop_cut _ _ _ _ _ 1 _ piece528 (by rw [List.drop_drop]; exact h58)
  have h56 : loop (df chkTree 17) 17 0 1 1 (items.drop 56) = true :=
    loop_cut _ _ _ _ _ 1 _ piece527 (by rw [List.drop_drop]; exact h57)
  have h55 : loop (df chkTree 17) 17 0 1 1 (items.drop 55) = true :=
    loop_cut _ _ _ _ _ 1 _ piece526 (by rw [List.drop_drop]; exact h56)
  have h54 : loop (df chkTree 17) 17 0 1 1 (items.drop 54) = true :=
    loop_cut _ _ _ _ _ 1 _ piece525 (by rw [List.drop_drop]; exact h55)
  have h53 : loop (df chkTree 17) 17 0 1 1 (items.drop 53) = true :=
    loop_cut _ _ _ _ _ 1 _ piece524 (by rw [List.drop_drop]; exact h54)
  have h52 : loop (df chkTree 17) 17 0 1 1 (items.drop 52) = true :=
    loop_cut _ _ _ _ _ 1 _ piece523 (by rw [List.drop_drop]; exact h53)
  have h51 : loop (df chkTree 17) 17 0 1 1 (items.drop 51) = true :=
    loop_cut _ _ _ _ _ 1 _ piece522 (by rw [List.drop_drop]; exact h52)
  have h50 : loop (df chkTree 17) 17 0 1 1 (items.drop 50) = true :=
    loop_cut _ _ _ _ _ 1 _ piece521 (by rw [List.drop_drop]; exact h51)
  have h49 : loop (df chkTree 17) 17 0 1 1 (items.drop 49) = true :=
    loop_cut _ _ _ _ _ 1 _ piece520 (by rw [List.drop_drop]; exact h50)
  have h48 : loop (df chkTree 17) 17 0 1 1 (items.drop 48) = true :=
    loop_cut _ _ _ _ _ 1 _ piece519 (by rw [List.drop_drop]; exact h49)
  have h47 : loop (df chkTree 17) 17 0 1 1 (items.drop 47) = true :=
    loop_cut _ _ _ _ _ 1 _ piece518 (by rw [List.drop_drop]; exact h48)
  have h46 : loop (df chkTree 17) 17 0 1 1 (items.drop 46) = true :=
    loop_cut _ _ _ _ _ 1 _ piece517 (by rw [List.drop_drop]; exact h47)
  have h45 : loop (df chkTree 17) 17 0 1 1 (items.drop 45) = true :=
    loop_cut _ _ _ _ _ 1 _ piece516 (by rw [List.drop_drop]; exact h46)
  have h44 : loop (df chkTree 17) 17 0 1 1 (items.drop 44) = true :=
    loop_cut _ _ _ _ _ 1 _ piece515 (by rw [List.drop_drop]; exact h45)
  have h43 : loop (df chkTree 17) 17 0 1 1 (items.drop 43) = true :=
    loop_cut _ _ _ _ _ 1 _ piece514 (by rw [List.drop_drop]; exact h44)
  have h42 : loop (df chkTree 17) 17 0 1 1 (items.drop 42) = true :=
    loop_cut _ _ _ _ _ 1 _ piece513 (by rw [List.drop_drop]; exact h43)
  have h41 : loop (df chkTree 17) 17 0 1 1 (items.drop 41) = true :=
    loop_cut _ _ _ _ _ 1 _ piece512 (by rw [List.drop_drop]; exact h42)
  have h40 : loop (df chkTree 17) 17 0 1 1 (items.drop 40) = true :=
    loop_cut _ _ _ _ _ 1 _ piece511 (by rw [List.drop_drop]; exact h41)
  have h39 : loop (df chkTree 17) 17 0 1 1 (items.drop 39) = true :=
    loop_cut _ _ _ _ _ 1 _ piece510 (by rw [List.drop_drop]; exact h40)
  have h38 : loop (df chkTree 17) 17 0 1 1 (items.drop 38) = true :=
    loop_cut _ _ _ _ _ 1 _ piece509 (by rw [List.drop_drop]; exact h39)
  have h37 : loop (df chkTree 17) 17 0 1 1 (items.drop 37) = true :=
    loop_cut _ _ _ _ _ 1 _ piece508 (by rw [List.drop_drop]; exact h38)
  have h36 : loop (df chkTree 17) 17 0 1 1 (items.drop 36) = true :=
    loop_cut _ _ _ _ _ 1 _ piece507 (by rw [List.drop_drop]; exact h37)
  have h35 : loop (df chkTree 17) 17 0 1 1 (items.drop 35) = true :=
    loop_cut _ _ _ _ _ 1 _ piece506 (by rw [List.drop_drop]; exact h36)
  have h34 : loop (df chkTree 17) 17 0 1 1 (items.drop 34) = true :=
    loop_cut _ _ _ _ _ 1 _ piece505 (by rw [List.drop_drop]; exact h35)
  have h33 : loop (df chkTree 17) 17 0 1 1 (items.drop 33) = true :=
    loop_cut _ _ _ _ _ 1 _ piece504 (by rw [List.drop_drop]; exact h34)
  have h32 : loop (df chkTree 17) 17 0 1 1 (items.drop 32) = true :=
    loop_cut _ _ _ _ _ 1 _ piece503 (by rw [List.drop_drop]; exact h33)
  have h31 : loop (df chkTree 17) 17 0 1 1 (items.drop 31) = true :=
    loop_cut _ _ _ _ _ 1 _ piece502 (by rw [List.drop_drop]; exact h32)
  have h30 : loop (df chkTree 17) 17 0 1 1 (items.drop 30) = true :=
    loop_cut _ _ _ _ _ 1 _ piece501 (by rw [List.drop_drop]; exact h31)
  have h29 : loop (df chkTree 17) 17 0 1 1 (items.drop 29) = true :=
    loop_cut _ _ _ _ _ 1 _ piece500 (by rw [List.drop_drop]; exact h30)
  have h28 : loop (df chkTree 17) 17 0 1 1 (items.drop 28) = true :=
    loop_cut _ _ _ _ _ 1 _ piece499 (by rw [List.drop_drop]; exact h29)
  have h27 : loop (df chkTree 17) 17 0 1 1 (items.drop 27) = true :=
    loop_cut _ _ _ _ _ 1 _ piece498 (by rw [List.drop_drop]; exact h28)
  have h26 : loop (df chkTree 17) 17 0 1 1 (items.drop 26) = true :=
    loop_cut _ _ _ _ _ 1 _ piece497 (by rw [List.drop_drop]; exact h27)
  have h25 : loop (df chkTree 17) 17 0 1 1 (items.drop 25) = true :=
    loop_cut _ _ _ _ _ 1 _ piece496 (by rw [List.drop_drop]; exact h26)
  have h24 : loop (df chkTree 17) 17 0 1 1 (items.drop 24) = true :=
    loop_cut _ _ _ _ _ 1 _ piece495 (by rw [List.drop_drop]; exact h25)
  have h23 : loop (df chkTree 17) 17 0 1 1 (items.drop 23) = true :=
    loop_cut _ _ _ _ _ 1 _ piece494 (by rw [List.drop_drop]; exact h24)
  have h22 : loop (df chkTree 17) 17 0 1 1 (items.drop 22) = true :=
    loop_cut _ _ _ _ _ 1 _ piece493 (by rw [List.drop_drop]; exact h23)
  have h21 : loop (df chkTree 17) 17 0 1 1 (items.drop 21) = true :=
    loop_cut _ _ _ _ _ 1 _ piece492 (by rw [List.drop_drop]; exact h22)
  have h20 : loop (df chkTree 17) 17 0 1 1 (items.drop 20) = true :=
    loop_cut _ _ _ _ _ 1 _ piece491 (by rw [List.drop_drop]; exact h21)
  have h19 : loop (df chkTree 17) 17 0 1 1 (items.drop 19) = true :=
    loop_cut _ _ _ _ _ 1 _ piece490 (by rw [List.drop_drop]; exact h20)
  have h18 : loop (df chkTree 17) 17 0 1 1 (items.drop 18) = true :=
    loop_cut _ _ _ _ _ 1 _ piece489 (by rw [List.drop_drop]; exact h19)
  have h17 : loop (df chkTree 17) 17 0 1 1 (items.drop 17) = true :=
    loop_cut _ _ _ _ _ 1 _ piece488 (by rw [List.drop_drop]; exact h18)
  have h16 : loop (df chkTree 17) 17 0 1 1 (items.drop 16) = true := by
    rw [drop16]
    refine loop_take _ 17 0 1 1 12 5 18447869999386525697 18447869999386460161 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h17
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop16]
    exact node_16from16
  have h15 : loop (df chkTree 17) 17 0 1 1 (items.drop 15) = true := by
    rw [drop15]
    refine loop_take _ 17 0 1 1 12 5 18447869999386525697 281487861874689 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h16
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop15]
    exact node_15from15
  have h14 : loop (df chkTree 17) 17 0 1 1 (items.drop 14) = true := by
    rw [drop14]
    refine loop_take _ 17 0 1 1 12 5 562975723552769 562971428519937 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h15
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop14]
    exact node_14from14
  have h13 : loop (df chkTree 17) 17 0 1 1 (items.drop 13) = true := by
    rw [drop13]
    refine loop_take _ 17 0 1 1 12 5 562975723552769 281492156841985 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h14
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop13]
    exact node_13from13
  have h12 : loop (df chkTree 17) 17 0 1 1 (items.drop 12) = true := by
    rw [drop12]
    refine loop_take _ 17 0 1 1 12 5 562975723552769 281487861874689 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h13
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop12]
    exact node_12from12
  have h11 : loop (df chkTree 17) 17 0 1 1 (items.drop 11) = true := by
    rw [drop11]
    refine loop_take _ 17 0 1 1 12 5 562975723552769 12885164033 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h12
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop11]
    exact node_11from11
  have h10 : loop (df chkTree 17) 17 0 1 1 (items.drop 10) = true := by
    rw [drop10]
    refine loop_take _ 17 0 1 1 12 5 281500746842113 281492156841985 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h11
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop10]
    exact node_10from10
  have h9 : loop (df chkTree 17) 17 0 1 1 (items.drop 9) = true := by
    rw [drop9]
    refine loop_take _ 17 0 1 1 12 5 281500746842113 17180131329 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h10
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop9]
    exact node_9from9
  have h8 : loop (df chkTree 17) 17 0 1 1 (items.drop 8) = true := by
    rw [drop8]
    refine loop_take _ 17 0 1 1 12 5 281500746842113 12885164033 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h9
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop8]
    exact node_8from8
  have h7 : loop (df chkTree 17) 17 0 1 1 (items.drop 7) = true := by
    rw [drop7]
    refine loop_take _ 17 0 1 1 13 4 281487861874689 281487861809153 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h8
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop7]
    exact node_7from7
  have h6 : loop (df chkTree 17) 17 0 1 1 (items.drop 6) = true := by
    rw [drop6]
    refine loop_take _ 17 0 1 1 13 4 281487861874689 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h7
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop6]
    exact node_6from6
  have h5 : loop (df chkTree 17) 17 0 1 1 (items.drop 5) = true := by
    rw [drop5]
    refine loop_take _ 17 0 1 1 13 4 12885164033 8590131201 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h6
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop5]
    exact node_5from5
  have h4 : loop (df chkTree 17) 17 0 1 1 (items.drop 4) = true := by
    rw [drop4]
    refine loop_take _ 17 0 1 1 13 4 12885164033 4295163905 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h5
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop4]
    exact node_4from4
  have h3 : loop (df chkTree 17) 17 0 1 1 (items.drop 3) = true := by
    rw [drop3]
    refine loop_take _ 17 0 1 1 14 3 4295163905 4295098369 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h4
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop3]
    exact node_3from3
  have h2 : loop (df chkTree 17) 17 0 1 1 (items.drop 2) = true := by
    rw [drop2]
    refine loop_take _ 17 0 1 1 14 3 4295163905 131073 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h3
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop2]
    exact node_2from2
  have h1 : loop (df chkTree 17) 17 0 1 1 (items.drop 1) = true := by
    rw [drop1]
    refine loop_take _ 17 0 1 1 15 2 131073 65537 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h2
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop1]
    exact node_1from1
  have h0 : loop (df chkTree 17) 17 0 1 1 (items.drop 0) = true := by
    rw [drop0]
    refine loop_take _ 17 0 1 1 16 1 65537 1 _ _ (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel) ?_ h1
    refine df_node _ 16 _ _ _ _ _ (by decide +kernel) ?_
    rw [← drop0]
    exact node_0from0
  exact h0

/-- The sizes in the table do not decrease and are positive. -/
theorem items_sorted : sorted items 1 = true := by decide +kernel

/-- The table of rooted trees with at most 9 vertices is closed. -/
theorem items_closed : df (chkClosed items) 10 items 8 0 1 1 = true := by decide +kernel

/-- **The census.** Every root joined to rooted trees of the table with at most 17 vertices in all passes. -/
theorem census : df chkTree 18 items 17 0 1 1 = true :=
  df_node _ 17 _ _ _ _ _ (by decide +kernel) (by simpa using node_from0)

end FPL.Sparse.Census
