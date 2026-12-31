import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 14

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 678 search nodes. -/
theorem piece29 : loopN (df chkTree 13) 13 4 18447869999386460161 1 2 (items.drop 7) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece31 : loopN (df chkTree 13) 13 4 18447869999386460161 1 3 (items.drop 12) = true := by
  decide +kernel

/-- 666 search nodes. -/
theorem piece66 : loopN (df chkTree 14) 14 3 281487861809153 1 4 (items.drop 32) = true := by
  decide +kernel

/-- 686 search nodes. -/
theorem piece67 : loopN (df chkTree 14) 14 3 281487861809153 1 13 (items.drop 36) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece70 : loopN (df chkTree 12) 9 8 9671923076447253754806273 281487861809153 467 (items.drop 1) = true := by
  decide +kernel

/-- 621 search nodes. -/
theorem piece72 : loopN (df chkTree 13) 11 6 73790354050393702401 4295098369 4 (items.drop 2) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece74 : loopN (df chkTree 13) 11 6 73790354050393702401 4295098369 158 (items.drop 324) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece91 : loopN (df chkTree 14) 12 5 18448151482953170945 131073 3 (items.drop 4) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece114 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 14) = true := by
  decide +kernel

/-- 466 search nodes. -/
theorem piece117 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 17) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece182 : loopN (df chkTree 14) 10 7 1209054951608292760551425 17180131329 348 (items.drop 2) = true := by
  decide +kernel

/-- 525 search nodes. -/
theorem piece186 : loopN (df chkTree 15) 13 4 281492156841985 131073 1 (items.drop 4) = true := by
  decide +kernel

/-- 639 search nodes. -/
theorem piece204 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 6 (items.drop 15) = true := by
  decide +kernel

/-- 440 search nodes. -/
theorem piece256 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 43) = true := by
  decide +kernel

/-- 437 search nodes. -/
theorem piece259 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 46) = true := by
  decide +kernel

/-- 424 search nodes. -/
theorem piece272 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 59) = true := by
  decide +kernel

/-- 421 search nodes. -/
theorem piece275 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 62) = true := by
  decide +kernel

/-- 411 search nodes. -/
theorem piece285 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 72) = true := by
  decide +kernel

/-- 654 search nodes. -/
theorem piece305 : loopN (df chkTree 16) 16 1 65537 1 12 (items.drop 140) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece337 : loopN (df chkTree 15) 12 5 562980018520065 281487861809153 280 (items.drop 14) = true := by
  decide +kernel

/-- 463 search nodes. -/
theorem piece359 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 20) = true := by
  decide +kernel

/-- 459 search nodes. -/
theorem piece363 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 24) = true := by
  decide +kernel

/-- 452 search nodes. -/
theorem piece370 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 31) = true := by
  decide +kernel

/-- 450 search nodes. -/
theorem piece372 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 33) = true := by
  decide +kernel

/-- 471 search nodes. -/
theorem piece400 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 12) = true := by
  decide +kernel

/-- 475 search nodes. -/
theorem piece419 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 8) = true := by
  decide +kernel

/-- 511 search nodes. -/
theorem piece437 : loopN (df chkTree 16) 13 4 12885164033 4295163905 1 (items.drop 5) = true := by
  decide +kernel

/-- 561 search nodes. -/
theorem piece458 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 3 (items.drop 12) = true := by
  decide +kernel

/-- 687 search nodes. -/
theorem piece470 : loopN (df chkTree 16) 12 5 281500746842113 12885164033 10 (items.drop 8) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece482 : loopN (df chkTree 16) 12 5 562975723552769 562971428519937 280 (items.drop 14) = true := by
  decide +kernel

/-- 116 search nodes. -/
theorem piece485 : loopN (df chkTree 16) 12 5 18447869999386525697 281487861874689 116 (items.drop 366) = true := by
  decide +kernel

/-- 407 search nodes. -/
theorem piece547 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 76) = true := by
  decide +kernel

/-- 394 search nodes. -/
theorem piece560 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 89) = true := by
  decide +kernel

/-- 387 search nodes. -/
theorem piece567 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 96) = true := by
  decide +kernel

/-- 362 search nodes. -/
theorem piece592 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 121) = true := by
  decide +kernel

/-- 355 search nodes. -/
theorem piece599 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 128) = true := by
  decide +kernel

/-- 643 search nodes. -/
theorem piece618 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 161) = true := by
  decide +kernel

/-- 603 search nodes. -/
theorem piece628 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 181) = true := by
  decide +kernel

/-- 575 search nodes. -/
theorem piece635 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 195) = true := by
  decide +kernel

end FPL.Sparse.Census
