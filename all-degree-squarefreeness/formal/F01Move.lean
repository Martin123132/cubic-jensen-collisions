import L16Combined
import Mathlib.FieldTheory.Galois.Infinite

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
open Orbit Finish CubicAppell.Multiplicity
attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {n : ℕ}

lemma cubeNotReal {x y u : ℂ} (d : PairData n x y u) : (u^3).im ≠ 0 := by
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq (4:ℂ) (show 0 < 3 by decide)
  have ht : t ≠ 0 := fun s => by simp [s] at e
  let q := u/(2*t^2)
  have a (z : ℂ) (h : CubicHeat.Place.Contact n z u) : z/t ∈ contacts q n := by
    rw [← transportContact e]
    unfold q
    rwa [mul_div_cancel₀ _ ht, mul_div_cancel₀ _ (show 2*t^2 ≠ 0 from mul_ne_zero (by norm_num) (pow_ne_zero _ ht))]
  have ne : x/t ≠ y/t := fun h => d.ne ((div_left_inj' ht).mp h)
  have bad := (offAxes (a x d.a) (a y d.b) ne).1
  have v : (2*t^2)^3 = (128:ℂ) := by
    rw [mul_pow,← pow_mul,show 2*3=3*2 by decide,pow_mul,e]
    norm_num
  intro r
  apply bad
  unfold q
  rw [div_pow,v]
  simp [r]

theorem move {x y u : A} (d : PairData n x y u) :
    ∃ σ : A ≃ₐ[ℚ] A, σ (u^3) ≠ u^3 := by
  by_contra! h
  obtain ⟨r,t⟩ := (InfiniteGalois.mem_range_algebraMap_iff_fixed (u^3)).mpr h
  let f : A →ₐ[ℚ] ℂ := IsAlgClosed.lift
  have l : PairData n (f x) (f y) (f u) := carry f.toRingHom d
  apply cubeNotReal l
  rw [← map_pow,← t,f.commutes]
  simp

end
end CubicHeat.Cert
