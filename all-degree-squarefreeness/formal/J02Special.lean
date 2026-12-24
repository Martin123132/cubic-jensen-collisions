import H01Rescue
import H02Rescue
import H03Rescue
import H04Rescue
import H05Rescue
import H06Rescue
import H07Rescue
import H08Rescue
import H09Rescue
import H10Rescue
import I01Trail

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit Finish CubicAppell.Census


def rescues : List ℕ := [92, 93, 100, 112, 116, 117, 121, 122, 123, 124, 125, 126, 145, 148, 154, 155, 156, 162, 170, 171, 176, 186, 187, 190, 209, 210, 222, 232, 261, 290, 306, 324, 325, 342, 343, 352, 392, 407, 408, 442, 495, 496, 529, 540, 552, 667, 704, 715, 784, 962, 1001, 1276, 1332, 1354, 1355, 1356, 1357, 1358, 1359, 1360, 1445, 1520, 1521, 1666, 1702, 2002, 2025, 2432, 2738, 3250, 3627, 5292, 7106, 9802, 13312, 13456, 17577]

theorem distinct77 : rescues.Nodup ∧ rescues.length = 77 := by decide +kernel

theorem named (n : ℕ) (h : n ∈ rescues) : IsEmpty (Bad n) := by
  simp only [rescues, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact byThree (by decide) trail92
  · exact checked (by decide) certified93
  · exact byThree (by decide) trail100
  · exact byThree (by decide) trail112
  · exact byThree (by decide) trail116
  · exact checked (by decide) certified117
  · exact byThree (by decide) trail121
  · exact checked (by decide) certified122
  · exact checked (by decide) certified123
  · exact checked (by decide) certified124
  · exact checked (by decide) verified125
  · exact checked (by decide) certified126
  · exact byThree (by decide) trail145
  · exact checked (by decide) certified148
  · exact byThree (by decide) trail154
  · exact checked (by decide) certified155
  · exact checked (by decide) certified156
  · exact byThree (by decide) trail162
  · exact byThree (by decide) trail170
  · exact checked (by decide) certified171
  · exact byThree (by decide) trail176
  · exact byThree (by decide) trail186
  · exact checked (by decide) certified187
  · exact checked (by decide) certified190
  · exact byThree (by decide) trail209
  · exact checked (by decide) certified210
  · exact checked (by decide) certified222
  · exact byThree (by decide) trail232
  · exact byThree (by decide) trail261
  · exact byThree (by decide) trail290
  · exact checked (by decide) certified306
  · exact byThree (by decide) trail324
  · exact checked (by decide) certified325
  · exact byThree (by decide) trail342
  · exact checked (by decide) certified343
  · exact byThree (by decide) trail352
  · exact byThree (by decide) trail392
  · exact byThree (by decide) trail407
  · exact checked (by decide) certified408
  · exact byThree (by decide) trail442
  · exact byThree (by decide) trail495
  · exact checked (by decide) certified496
  · exact byThree (by decide) trail529
  · exact checked (by decide) certified540
  · exact byThree (by decide) trail552
  · exact byThree (by decide) trail667
  · exact byThree (by decide) trail704
  · exact byThree (by decide) trail715
  · exact byThree (by decide) trail784
  · exact byThree (by decide) trail962
  · exact byThree (by decide) trail1001
  · exact byThree (by decide) trail1276
  · exact byThree (by decide) trail1332
  · exact checked (by decide) certified1354
  · exact checked (by decide) certified1355
  · exact checked (by decide) certified1356
  · exact checked (by decide) certified1357
  · exact checked (by decide) certified1358
  · exact checked (by decide) certified1359
  · exact checked (by decide) certified1360
  · exact byThree (by decide) trail1445
  · exact byThree (by decide) trail1520
  · exact checked (by decide) certified1521
  · exact byThree (by decide) trail1666
  · exact byThree (by decide) trail1702
  · exact byThree (by decide) trail2002
  · exact byThree (by decide) trail2025
  · exact byThree (by decide) trail2432
  · exact byThree (by decide) trail2738
  · exact byThree (by decide) trail3250
  · exact byThree (by decide) trail3627
  · exact byThree (by decide) trail5292
  · exact byThree (by decide) trail7106
  · exact byThree (by decide) trail9802
  · exact byThree (by decide) trail13312
  · exact byThree (by decide) trail13456
  · exact byThree (by decide) trail17577

theorem namedHeat (n : ℕ) (h : n ∈ rescues) : Squarefree (heatD n) :=
  ofExclusion (exclude (named n h))

end
end CubicHeat.Cert
