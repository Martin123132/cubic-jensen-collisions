import Periods

noncomputable section
namespace WildTrace.Explicit
open Digit
variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod (p^s)) A] [Algebra (ZMod (p^s)) B]
    {a b : ZMod (p^s)} (M : Model p (p^t) a A) (N : Model p (p^t) b B)
    (W : Digit p t j s)
local notation "π" => red R B

def substMul (v : Bˣ) : A ≃ₗ[R] B := (M.move N 1).trans (unitMul R v)

/-- Preservation by this particular map, not existence of some equivalence. -/
def Preserves (v : Bˣ) : Prop :=
  ∀ z, Algebra.trace R B (substMul M N v z ^ 3) = Algebra.trace R A (z^3)

include W in
lemma pairing_iff (hj : j ≤ t) (v : Bˣ) :
    Preserves M N v ↔
    ∀ z, tr R B ((v:B)^3 * M.move N 1 z) = tr R A z := by
  constructor
  · intro h z
    have H := (cubic_iff_triple (tr R A) (tr R B) (substMul M N v).toAddEquiv
      (six_unit W.large)).mp h z 1 1
    change tr R B ((v:B)*M.move N 1 z * ((v:B)*M.move N 1 1) * ((v:B)*M.move N 1 1)) =
      tr R A (z*1*1) at H
    rw [M.move_one N 1 (by have := W.dim; omega),mul_one,mul_one z,mul_one z] at H
    rw [← H]
    congr 1
    ring
  · intro h z
    change tr R B (((v:B)*M.move N 1 z)^3) = tr R A (z^3)
    rw [mul_pow,← h]
    apply trace_congr (tr R B)
    rw [map_mul,map_mul (red R B) ((v:B)^3),W.cube_transfer M N hj 1 (.inr rfl)]

include W in
lemma weighted_test (hj : j ≤ t) (v : Bˣ) (z : A) :
    tr R B ((v:B)^3 * M.move N 1 (weight M.x b t*z)) =
      tr R B (((v:B)^3 * weight N.x b t)*M.move N 1 z) := by
  apply trace_congr (tr R B)
  rw [map_mul,W.product M N hj 1 (.inr rfl),move_weight M N W,
    map_mul (red R B) _ (M.move N 1 z),map_mul,mul_assoc]

include W in
theorem preserves_iff (hj : j ≤ t) (hb : IsUnit b) (v : Bˣ) :
    Preserves M N v ↔ π ((v:B)^3 * weight N.x b t) = π (weight N.x a t) := by
  rw [pairing_iff M N W hj, proj_eq]
  constructor
  · intro h w
    obtain ⟨z,rfl⟩ := (M.move N 1).surjective w
    rw [← weighted_test M N W hj,h]
    exact W.symmetry M N hj z
  · intro h z
    obtain ⟨w,rfl⟩ : weight M.x b t ∣ z := (W.weight_unit M hb).dvd
    rw [weighted_test M N W hj,h]
    exact (W.symmetry M N hj w).symm

end WildTrace.Explicit
