import D03Rescue125
import E02Quick
import F03Orbit

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit Finish

theorem directOfCheck (p n : ℕ) (hp : p.Prime) (big : 41 ≤ p)
    (gt : n+1 < p) (l : Low) (ok : l.ok p n = true) : VerifiedRow (n+1) := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact .inr ⟨p,⟨hp⟩,.inl ⟨big,gt,(l.proves gt ok).1⟩⟩

theorem rescueOfCheck (p n : ℕ) (hp : p.Prime) (big : 41 ≤ p)
    (one : n/p=1) (first : ¬p ∣ 12*(n%p)+1) (nd : ¬p ∣ n)
    (l : Low) (g : Dig) (a : l.ok p (n%p-1) = true)
    (b : g.ok p n = true) : VerifiedRow n := by
  let _ : Fact p.Prime := ⟨hp⟩
  exact .inr ⟨p,⟨hp⟩,.inr (combine l g big one first nd a b)⟩

end
end CubicHeat.Cert
