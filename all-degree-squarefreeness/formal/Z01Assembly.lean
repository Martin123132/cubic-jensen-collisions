import D01Windows
import NJob00
import NJob01
import NJob02
import NJob03
import NJob04
import NJob05
import NJob06
import NJob07
import NJob08
import NJob09
import NJob10
import NJob11
import NJob12
import NJob13
import NJob14
import NJob15
import NJob16
import NJob17
import NJob18
import NJob19
import NJob20
import NJob21
import NJob22
import NJob23
import NJob24
import NJob25
import NJob26
import NJob27
import NJob28
import NJob29
import NJob30
import NJob31
import NJob32
import NJob33
import NJob34
import NJob35
import NJob36
import NJob37
import NJob38
import NJob39
import NJob40
import NJob41
import NJob42
import NJob43
import NJob44
import NJob45
import NJob46
import NJob47
import NJob48
import NJob49
import NJob50
import NJob51
import NJob52
import NJob53
import NJob54

namespace CubicHeat.Sieve

open CubicHeat.Finish CubicAppell.Census

set_option maxRecDepth 4096
set_option maxHeartbeats 2400000

theorem middleJobs (i : ℕ) (hi : i < 5) : ticket true i = true := by
  interval_cases i
  · exact evidence01
  · exact evidence02
  · exact evidence03
  · exact evidence04
  · exact evidence05

theorem lastJobs (i : ℕ) (hi : i < 49) : ticket false i = true := by
  interval_cases i
  · exact evidence06
  · exact evidence07
  · exact evidence08
  · exact evidence09
  · exact evidence10
  · exact evidence11
  · exact evidence12
  · exact evidence13
  · exact evidence14
  · exact evidence15
  · exact evidence16
  · exact evidence17
  · exact evidence18
  · exact evidence19
  · exact evidence20
  · exact evidence21
  · exact evidence22
  · exact evidence23
  · exact evidence24
  · exact evidence25
  · exact evidence26
  · exact evidence27
  · exact evidence28
  · exact evidence29
  · exact evidence30
  · exact evidence31
  · exact evidence32
  · exact evidence33
  · exact evidence34
  · exact evidence35
  · exact evidence36
  · exact evidence37
  · exact evidence38
  · exact evidence39
  · exact evidence40
  · exact evidence41
  · exact evidence42
  · exact evidence43
  · exact evidence44
  · exact evidence45
  · exact evidence46
  · exact evidence47
  · exact evidence48
  · exact evidence49
  · exact evidence50
  · exact evidence51
  · exact evidence52
  · exact evidence53
  · exact evidence54

theorem allJobs : AllJobs := by
  intro mid
  cases mid
  · exact lastJobs
  · exact middleJobs

theorem primeInputs : Cert.PrimeInputs := discharge evidence00 allJobs

/-- All degrees. This conclusion uses the 55 compiled Boolean decisions. -/
theorem heat_squarefree (n : ℕ) : Squarefree (heatD n) :=
  Cert.allHeatOfPrimes primeInputs n

theorem normalized_squarefree (n : ℕ) : Squarefree (normalizedD n) :=
  Cert.allNormalizedOfPrimes primeInputs n

theorem unique_at (n : ℕ) (q : ℂ) : UniqueAt n q :=
  Cert.allUniqueOfPrimes primeInputs n q

end CubicHeat.Sieve
