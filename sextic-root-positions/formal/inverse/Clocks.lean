import SpecialRows
import Outer
import Inner

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

set_option maxHeartbeats 40000000
set_option maxRecDepth 30000

/-- Undo the source heat coordinate before comparing to the contact parameter. -/
theorem outer_chart (h t : ℂ) : translated h (t + shift h) = outer h t := by
  unfold translated shift row0 row1 row2 row3 row4 row5 row6 row7 row8 row9 row10 row11 row12 row13 row14 row15
  unfold outer outerE outerJ
  rw [valueW]
  ring

/-- Polynomial before specializing h = 0, not a cancellation at zero. -/
theorem change_clock (h s : ℂ) : outer h (h^2 * s) = h^20 * inner h s := by
  unfold outer outerE outerJ inner innerE innerJ
  rw [valueW,valueA]
  ring

end Positions
