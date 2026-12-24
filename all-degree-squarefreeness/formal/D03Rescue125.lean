import D01Low125
import D02Digit125

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier

open Orbit Finish CubicAppell.Census

theorem combine {p n : ℕ} [Fact p.Prime] (l : Low) (g : Dig) (big : 41 ≤ p)
    (one : n/p=1) (first : ¬p ∣ 12*(n%p)+1) (nd : ¬p ∣ n)
    (a : l.ok p (n%p-1) = true) (b : g.ok p n = true) : Rescue p n := by
  have eq : n%p-1+1=n%p := Nat.sub_add_cancel
    (Nat.pos_of_ne_zero (fun e => nd (Nat.dvd_of_mod_eq_zero e)))
  have r := l.proves (by rw [eq];exact Nat.mod_lt _ (by omega)) a
  rw [eq] at r
  exact ⟨big,one,first,nd,r.1,r.2,g.proves b⟩

local instance prime109 : Fact (Nat.Prime 109) := ⟨by decide⟩

theorem rescue125 : Rescue 109 125 :=
  combine row16at109 digit125at109 (by decide) (by decide)
    (by decide) (by decide) row16at109_ok digit125at109_ok

theorem verified125 : VerifiedRow 125 :=
  .inr ⟨109,prime109,.inr rescue125⟩

theorem heat125 : Squarefree (heatD 125) := finiteRow (by decide) verified125

theorem normalized125 : Squarefree (normalizedD 125) :=
  (normalizedIff _).mpr heat125

theorem unique125 (q : ℂ) : UniqueAt 125 q := (discrCriterion _).mp heat125 q

end
end CubicHeat.Cert
