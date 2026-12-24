import F02Rotate

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
open Orbit Finish CubicAppell.Multiplicity
attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {n : ℕ}

open scoped Classical

theorem sizeLower (i : Bad n) : 6 < size n := by
  obtain ⟨y,d⟩ := existsPair i
  obtain ⟨σ,e⟩ := move d
  have c := carry σ.toAlgHom.toRingHom d
  let j : Bad n := ⟨(σ (loc i), σ (ht i)),σ y,c⟩
  have ne : ¬ ht j ^ 3 = ht i ^ 3 := by rw [map_pow] at e; exact e
  exact lt_of_le_of_lt (six i)
    (Fintype.card_subtype_lt (p := fun z : Bad n => ht z ^ 3 = ht i ^ 3) ne)

theorem byThree (two : 2 ≤ n) (trail : Trail n 3) : IsEmpty (Bad n) :=
  ⟨fun i => (sizeLower i).not_ge (boundTrail two trail).1⟩

theorem exclude.{v} (h : IsEmpty (Bad n)) : Exclusion.{v} n := by
  intro F _ _ _ x y u d
  let f : F →ₐ[ℚ] A := IsAlgClosed.lift
  have c := carry f.toRingHom d
  exact h.false ⟨(f x,f u),f y,c⟩

end
end CubicHeat.Cert
