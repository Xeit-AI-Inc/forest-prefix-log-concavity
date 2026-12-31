import FPL.Size.RayForm

namespace FPL.Size.Ray
set_option maxHeartbeats 12000000
set_option maxRecDepth 4096

theorem cell0 (u : Bool) : check (rect false u 0 180 163 271) = true := by
  cases u <;> decide +kernel

theorem cell1 (u : Bool) : check (rect false u 180 380 163 271) = true := by
  cases u <;> decide +kernel

theorem cell2 (u : Bool) : check (rect false u 380 850 163 271) = true := by
  cases u <;> decide +kernel

theorem cell3 (u : Bool) : check (rect false u 850 1000 163 271) = true := by
  cases u <;> decide +kernel

end FPL.Size.Ray
