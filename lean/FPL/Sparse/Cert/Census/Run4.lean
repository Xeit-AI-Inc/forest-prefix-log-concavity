import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 4

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece15 : loopN (df chkTree 12) 12 5 1209018056149790439571457 1 280 (items.drop 14) = true := by
  decide +kernel

/-- 132 search nodes. -/
theorem piece23 : loopN (df chkTree 12) 10 7 79236625345497095829247688705 131073 132 (items.drop 350) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece57 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 12) = true := by
  decide +kernel

/-- 543 search nodes. -/
theorem piece62 : loopN (df chkTree 14) 14 3 281487861809153 1 3 (items.drop 18) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece81 : loopN (df chkTree 14) 13 4 562971428519937 65537 1 (items.drop 6) = true := by
  decide +kernel

/-- 660 search nodes. -/
theorem piece86 : loopN (df chkTree 14) 13 4 562971428519937 65537 11 (items.drop 21) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece98 : loopN (df chkTree 14) 12 5 18448151482953170945 4295098369 280 (items.drop 14) = true := by
  decide +kernel

/-- 463 search nodes. -/
theorem piece120 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 20) = true := by
  decide +kernel

/-- 594 search nodes. -/
theorem piece140 : loopN (df chkTree 15) 15 2 4295098369 1 4 (items.drop 50) = true := by
  decide +kernel

/-- 188 search nodes. -/
theorem piece155 : loopN (df chkTree 14) 12 5 1125934266908673 4295098369 188 (items.drop 294) = true := by
  decide +kernel

/-- 468 search nodes. -/
theorem piece172 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 15) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece216 : loopN (df chkTree 15) 12 5 18447870003681492993 4295163905 135 (items.drop 12) = true := by
  decide +kernel

/-- 641 search nodes. -/
theorem piece223 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 10) = true := by
  decide +kernel

/-- 613 search nodes. -/
theorem piece224 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 11) = true := by
  decide +kernel

/-- 455 search nodes. -/
theorem piece241 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 28) = true := by
  decide +kernel

/-- 407 search nodes. -/
theorem piece289 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 76) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece323 : loopN (df chkTree 15) 13 4 17180131329 4295098369 3 (items.drop 12) = true := by
  decide +kernel

/-- 675 search nodes. -/
theorem piece382 : loopN (df chkTree 16) 15 2 131073 65537 5 (items.drop 63) = true := by
  decide +kernel

/-- 625 search nodes. -/
theorem piece384 : loopN (df chkTree 16) 15 2 131073 65537 5 (items.drop 73) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece388 : loopN (df chkTree 15) 11 6 18448432970814849025 17180131329 318 (items.drop 6) = true := by
  decide +kernel

/-- 543 search nodes. -/
theorem piece405 : loopN (df chkTree 16) 14 3 4295163905 131073 3 (items.drop 18) = true := by
  decide +kernel

/-- 583 search nodes. -/
theorem piece417 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 6) = true := by
  decide +kernel

/-- 682 search nodes. -/
theorem piece431 : loopN (df chkTree 16) 14 3 4295163905 4295098369 4 (items.drop 28) = true := by
  decide +kernel

/-- 498 search nodes. -/
theorem piece447 : loopN (df chkTree 16) 13 4 12885164033 8590131201 1 (items.drop 6) = true := by
  decide +kernel

/-- 261 search nodes. -/
theorem piece481 : loopN (df chkTree 16) 12 5 562975723552769 281492156841985 261 (items.drop 221) = true := by
  decide +kernel

/-- 460 search nodes. -/
theorem piece494 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 23) = true := by
  decide +kernel

/-- 455 search nodes. -/
theorem piece499 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 28) = true := by
  decide +kernel

/-- 447 search nodes. -/
theorem piece507 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 36) = true := by
  decide +kernel

/-- 446 search nodes. -/
theorem piece508 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 37) = true := by
  decide +kernel

/-- 431 search nodes. -/
theorem piece523 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 52) = true := by
  decide +kernel

/-- 430 search nodes. -/
theorem piece524 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 53) = true := by
  decide +kernel

/-- 417 search nodes. -/
theorem piece537 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 66) = true := by
  decide +kernel

/-- 410 search nodes. -/
theorem piece544 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 73) = true := by
  decide +kernel

/-- 399 search nodes. -/
theorem piece555 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 84) = true := by
  decide +kernel

/-- 378 search nodes. -/
theorem piece576 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 105) = true := by
  decide +kernel

/-- 371 search nodes. -/
theorem piece583 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 112) = true := by
  decide +kernel

/-- 699 search nodes. -/
theorem piece604 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 133) = true := by
  decide +kernel

/-- 659 search nodes. -/
theorem piece614 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 153) = true := by
  decide +kernel

/-- 631 search nodes. -/
theorem piece621 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 167) = true := by
  decide +kernel

end FPL.Sparse.Census
