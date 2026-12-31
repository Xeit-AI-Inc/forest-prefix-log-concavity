import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 8

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 158 search nodes. -/
theorem piece8 : loopN (df chkTree 11) 11 6 79235416345888816038194577409 1 158 (items.drop 324) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece14 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 7 (items.drop 7) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece24 : loopN (df chkTree 12) 10 7 79236625345497095829247688705 4295098369 442 (items.drop 3) = true := by
  decide +kernel

/-- 600 search nodes. -/
theorem piece38 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 1 (items.drop 2) = true := by
  decide +kernel

/-- 472 search nodes. -/
theorem piece56 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 11) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece61 : loopN (df chkTree 14) 14 3 281487861809153 1 2 (items.drop 16) = true := by
  decide +kernel

/-- 682 search nodes. -/
theorem piece65 : loopN (df chkTree 14) 14 3 281487861809153 1 4 (items.drop 28) = true := by
  decide +kernel

/-- 132 search nodes. -/
theorem piece76 : loopN (df chkTree 13) 10 7 2418054559325120975273985 8590131201 132 (items.drop 350) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece106 : loopN (df chkTree 14) 11 6 1209018056431274006282241 281487861809153 397 (items.drop 7) = true := by
  decide +kernel

/-- 493 search nodes. -/
theorem piece111 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 11) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece152 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 3 (items.drop 4) = true := by
  decide +kernel

/-- 469 search nodes. -/
theorem piece171 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 14) = true := by
  decide +kernel

/-- 543 search nodes. -/
theorem piece174 : loopN (df chkTree 15) 14 3 8590131201 65537 3 (items.drop 18) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece200 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 1 (items.drop 6) = true := by
  decide +kernel

/-- 442 search nodes. -/
theorem piece254 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 41) = true := by
  decide +kernel

/-- 435 search nodes. -/
theorem piece261 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 48) = true := by
  decide +kernel

/-- 426 search nodes. -/
theorem piece270 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 57) = true := by
  decide +kernel

/-- 419 search nodes. -/
theorem piece277 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 64) = true := by
  decide +kernel

/-- 414 search nodes. -/
theorem piece282 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 69) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece309 : loopN (df chkTree 13) 9 8 295156912481687306241 18447869999386460161 467 (items.drop 1) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece311 : loopN (df chkTree 14) 11 6 2251851353686017 281487861809153 4 (items.drop 2) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece329 : loopN (df chkTree 15) 12 5 562980018520065 8590131201 1 (items.drop 3) = true := by
  decide +kernel

/-- 460 search nodes. -/
theorem piece362 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 23) = true := by
  decide +kernel

/-- 457 search nodes. -/
theorem piece365 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 26) = true := by
  decide +kernel

/-- 453 search nodes. -/
theorem piece369 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 30) = true := by
  decide +kernel

/-- 449 search nodes. -/
theorem piece373 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 34) = true := by
  decide +kernel

/-- 543 search nodes. -/
theorem piece428 : loopN (df chkTree 16) 14 3 4295163905 4295098369 3 (items.drop 18) = true := by
  decide +kernel

/-- 698 search nodes. -/
theorem piece430 : loopN (df chkTree 16) 14 3 4295163905 4295098369 4 (items.drop 24) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece442 : loopN (df chkTree 16) 13 4 12885164033 4295163905 6 (items.drop 15) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece443 : loopN (df chkTree 16) 13 4 12885164033 4295163905 11 (items.drop 21) = true := by
  decide +kernel

/-- 678 search nodes. -/
theorem piece448 : loopN (df chkTree 16) 13 4 12885164033 8590131201 2 (items.drop 7) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece453 : loopN (df chkTree 16) 13 4 12885164033 8590131201 445 (items.drop 32) = true := by
  decide +kernel

/-- 465 search nodes. -/
theorem piece489 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 18) = true := by
  decide +kernel

/-- 404 search nodes. -/
theorem piece550 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 79) = true := by
  decide +kernel

/-- 397 search nodes. -/
theorem piece557 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 86) = true := by
  decide +kernel

/-- 384 search nodes. -/
theorem piece570 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 99) = true := by
  decide +kernel

/-- 365 search nodes. -/
theorem piece589 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 118) = true := by
  decide +kernel

/-- 352 search nodes. -/
theorem piece602 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 131) = true := by
  decide +kernel

/-- 583 search nodes. -/
theorem piece633 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 191) = true := by
  decide +kernel

end FPL.Sparse.Census
