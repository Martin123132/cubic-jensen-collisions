import J01Small
import J02Special
import D06Mixed

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit Finish CubicAppell.Census

/-- Only integer witnesses remain. No modular polynomial hypothesis. -/
structure PrimeInputs : Prop where
  initial : ∀ n : ℕ, 82 ≤ n → n ≤ 720751 → n ∉ rescues → Trail n 3
  middle : ∀ n : ℕ, 720752 ≤ n → n ≤ 1000000000 → Middle n
  last : ∀ n : ℕ, 1000000001 ≤ n → n ≤ 10726905040 → Last n

theorem fromTwo {n : ℕ} (t : Trail n 2) : Trail n 3 := by
  generalize eq : 2 = k at t
  cases t with
  | start pr b m q r => exact .start pr b m q (by omega)
  | advance h pr b m r => exact .advance h pr b m (by omega)

theorem primePrefix (h : PrimeInputs) (n : ℕ) (hi : n ≤ 10726905040) :
    Squarefree (heatD n) := by
  by_cases s : n ≤ 81
  · exact through81 n s
  by_cases a : n ∈ rescues
  · exact namedHeat n a
  apply ofExclusion
  apply exclude
  apply byThree (by omega)
  by_cases b : n ≤ 720751
  · exact h.initial n (by omega) b a
  by_cases c : n ≤ 1000000000
  · exact fromTwo (middleTrail (by omega) (h.middle n (by omega) c))
  exact fromTwo (lastTrail (by omega) (h.last n (by omega) hi))

theorem allHeatOfPrimes (h : PrimeInputs) (n : ℕ) : Squarefree (heatD n) := by
  by_cases hi : n ≤ 10726905040
  · exact primePrefix h n hi
  exact upperHeat (by omega)

theorem allNormalizedOfPrimes (h : PrimeInputs) (n : ℕ) :
    Squarefree (normalizedD n) := (normalizedIff n).mpr (allHeatOfPrimes h n)

theorem allUniqueOfPrimes (h : PrimeInputs) (n : ℕ) (q : ℂ) :
    UniqueAt n q := (discrCriterion n).mp (allHeatOfPrimes h n) q

end
end CubicHeat.Cert
