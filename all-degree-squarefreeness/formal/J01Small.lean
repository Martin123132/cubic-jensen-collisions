import G00Direct
import G01Direct
import G02Direct
import G03Direct
import G04Direct
import G05Direct
import G06Direct
import G07Direct
import G08Direct
import G09Direct
import H00Rescue
import I01Trail
import Mathlib.Tactic.IntervalCases

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit Finish CubicAppell.Census


theorem firstBlock (n : ℕ) (lo : 2 ≤ n) (hi : n ≤ 81) : IsEmpty (Bad n) := by
  interval_cases n
  · exact checked (by decide) certified2
  · exact checked (by decide) certified3
  · exact checked (by decide) certified4
  · exact checked (by decide) certified5
  · exact checked (by decide) certified6
  · exact checked (by decide) certified7
  · exact checked (by decide) certified8
  · exact checked (by decide) certified9
  · exact checked (by decide) certified10
  · exact checked (by decide) certified11
  · exact checked (by decide) certified12
  · exact checked (by decide) certified13
  · exact checked (by decide) certified14
  · exact checked (by decide) certified15
  · exact checked (by decide) certified16
  · exact checked (by decide) certified17
  · exact checked (by decide) certified18
  · exact checked (by decide) certified19
  · exact checked (by decide) certified20
  · exact checked (by decide) certified21
  · exact checked (by decide) certified22
  · exact checked (by decide) certified23
  · exact checked (by decide) certified24
  · exact checked (by decide) certified25
  · exact checked (by decide) certified26
  · exact checked (by decide) certified27
  · exact checked (by decide) certified28
  · exact checked (by decide) certified29
  · exact checked (by decide) certified30
  · exact checked (by decide) certified31
  · exact checked (by decide) certified32
  · exact checked (by decide) certified33
  · exact checked (by decide) certified34
  · exact checked (by decide) certified35
  · exact checked (by decide) certified36
  · exact checked (by decide) certified37
  · exact checked (by decide) certified38
  · exact checked (by decide) certified39
  · exact checked (by decide) certified40
  · exact byThree (by decide) trail41
  · exact byThree (by decide) trail42
  · exact byThree (by decide) trail43
  · exact byThree (by decide) trail44
  · exact byThree (by decide) trail45
  · exact byThree (by decide) trail46
  · exact byThree (by decide) trail47
  · exact byThree (by decide) trail48
  · exact byThree (by decide) trail49
  · exact byThree (by decide) trail50
  · exact checked (by decide) certified51
  · exact checked (by decide) certified52
  · exact byThree (by decide) trail53
  · exact byThree (by decide) trail54
  · exact byThree (by decide) trail55
  · exact byThree (by decide) trail56
  · exact checked (by decide) certified57
  · exact checked (by decide) certified58
  · exact byThree (by decide) trail59
  · exact byThree (by decide) trail60
  · exact byThree (by decide) trail61
  · exact byThree (by decide) trail62
  · exact byThree (by decide) trail63
  · exact byThree (by decide) trail64
  · exact checked (by decide) certified65
  · exact checked (by decide) certified66
  · exact byThree (by decide) trail67
  · exact byThree (by decide) trail68
  · exact byThree (by decide) trail69
  · exact byThree (by decide) trail70
  · exact byThree (by decide) trail71
  · exact byThree (by decide) trail72
  · exact byThree (by decide) trail73
  · exact byThree (by decide) trail74
  · exact byThree (by decide) trail75
  · exact byThree (by decide) trail76
  · exact checked (by decide) certified77
  · exact checked (by decide) certified78
  · exact byThree (by decide) trail79
  · exact byThree (by decide) trail80
  · exact byThree (by decide) trail81

theorem through81 (n : ℕ) (hi : n ≤ 81) : Squarefree (heatD n) := by
  by_cases a : n < 2
  · exact (discrCriterion n).mpr (tiny a)
  exact ofExclusion (exclude (firstBlock n (by omega) hi))

end
end CubicHeat.Cert
