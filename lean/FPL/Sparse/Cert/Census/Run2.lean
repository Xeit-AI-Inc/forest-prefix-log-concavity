import FPL.Sparse.Census.Items

/-!
# 4.4 (computation): the census, part 2

Pieces of the search over the trees with at most 18 vertices, each a run in the kernel.

S is claimed, not established.
-/

set_option maxRecDepth 100000

namespace FPL.Sparse.Census

/-- 700 search nodes. -/
theorem piece7 : loopN (df chkTree 11) 11 6 79235416345888816038194577409 1 318 (items.drop 6) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece40 : loopN (df chkTree 13) 12 5 36895458510911111169 65537 3 (items.drop 4) = true := by
  decide +kernel

/-- 551 search nodes. -/
theorem piece52 : loopN (df chkTree 14) 14 3 281487861809153 1 1 (items.drop 7) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece83 : loopN (df chkTree 14) 13 4 562971428519937 65537 3 (items.drop 9) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece87 : loopN (df chkTree 14) 13 4 562971428519937 65537 445 (items.drop 32) = true := by
  decide +kernel

/-- 158 search nodes. -/
theorem piece105 : loopN (df chkTree 14) 11 6 1209018056431274006282241 4295163905 158 (items.drop 324) = true := by
  decide +kernel

/-- 460 search nodes. -/
theorem piece123 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 23) = true := by
  decide +kernel

/-- 451 search nodes. -/
theorem piece132 : loopN (df chkTree 15) 15 2 4295098369 1 1 (items.drop 32) = true := by
  decide +kernel

/-- 675 search nodes. -/
theorem piece143 : loopN (df chkTree 15) 15 2 4295098369 1 5 (items.drop 63) = true := by
  decide +kernel

/-- 473 search nodes. -/
theorem piece167 : loopN (df chkTree 15) 14 3 8590131201 65537 1 (items.drop 10) = true := by
  decide +kernel

/-- 682 search nodes. -/
theorem piece177 : loopN (df chkTree 15) 14 3 8590131201 65537 4 (items.drop 28) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece206 : loopN (df chkTree 15) 13 4 281492156841985 4295098369 445 (items.drop 32) = true := by
  decide +kernel

/-- 699 search nodes. -/
theorem piece213 : loopN (df chkTree 15) 12 5 844454995230721 8590131201 14 (items.drop 9) = true := by
  decide +kernel

/-- 647 search nodes. -/
theorem piece218 : loopN (df chkTree 15) 12 5 18447870003681492993 281487861809153 7 (items.drop 7) = true := by
  decide +kernel

/-- 535 search nodes. -/
theorem piece227 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 14) = true := by
  decide +kernel

/-- 465 search nodes. -/
theorem piece231 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 18) = true := by
  decide +kernel

/-- 439 search nodes. -/
theorem piece257 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 44) = true := by
  decide +kernel

/-- 438 search nodes. -/
theorem piece258 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 45) = true := by
  decide +kernel

/-- 423 search nodes. -/
theorem piece273 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 60) = true := by
  decide +kernel

/-- 422 search nodes. -/
theorem piece274 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 61) = true := by
  decide +kernel

/-- 410 search nodes. -/
theorem piece286 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 73) = true := by
  decide +kernel

/-- 408 search nodes. -/
theorem piece288 : loopN (df chkTree 16) 16 1 65537 1 1 (items.drop 75) = true := by
  decide +kernel

/-- 604 search nodes. -/
theorem piece335 : loopN (df chkTree 15) 12 5 562980018520065 281487861809153 3 (items.drop 4) = true := by
  decide +kernel

/-- 700 search nodes. -/
theorem piece345 : loopN (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 397 (items.drop 7) = true := by
  decide +kernel

/-- 78 search nodes. -/
theorem piece346 : loopN (df chkTree 15) 11 6 36895458519501111297 18447869999386460161 78 (items.drop 404) = true := by
  decide +kernel

/-- 501 search nodes. -/
theorem piece349 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 10) = true := by
  decide +kernel

/-- 451 search nodes. -/
theorem piece371 : loopN (df chkTree 16) 15 2 131073 65537 1 (items.drop 32) = true := by
  decide +kernel

/-- 650 search nodes. -/
theorem piece392 : loopN (df chkTree 16) 14 3 4295163905 131073 1 (items.drop 4) = true := by
  decide +kernel

/-- 470 search nodes. -/
theorem piece424 : loopN (df chkTree 16) 14 3 4295163905 4295098369 1 (items.drop 13) = true := by
  decide +kernel

/-- 570 search nodes. -/
theorem piece457 : loopN (df chkTree 16) 13 4 281487861874689 4295163905 3 (items.drop 9) = true := by
  decide +kernel

/-- 489 search nodes. -/
theorem piece475 : loopN (df chkTree 16) 12 5 281500746842113 281492156841985 453 (items.drop 29) = true := by
  decide +kernel

/-- 458 search nodes. -/
theorem piece496 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 25) = true := by
  decide +kernel

/-- 393 search nodes. -/
theorem piece561 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 90) = true := by
  decide +kernel

/-- 388 search nodes. -/
theorem piece566 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 95) = true := by
  decide +kernel

/-- 361 search nodes. -/
theorem piece593 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 122) = true := by
  decide +kernel

/-- 356 search nodes. -/
theorem piece598 : loopN (df chkTree 17) 17 0 1 1 1 (items.drop 127) = true := by
  decide +kernel

/-- 663 search nodes. -/
theorem piece613 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 151) = true := by
  decide +kernel

/-- 635 search nodes. -/
theorem piece620 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 165) = true := by
  decide +kernel

/-- 623 search nodes. -/
theorem piece623 : loopN (df chkTree 17) 17 0 1 1 2 (items.drop 171) = true := by
  decide +kernel

end FPL.Sparse.Census
