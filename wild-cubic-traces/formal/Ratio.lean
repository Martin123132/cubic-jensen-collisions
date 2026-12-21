import Raise
import Obstruction

noncomputable section
namespace WildTrace.Explicit
open Digit

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {B : Type*} [CommRing B] [Algebra (ZMod (p^s)) B]
    {a b c : ZMod (p^s)} (N : Model p (p^t) b B) (W : Digit p t j s)
    {u : Bˣ}

/-- Equation specifying U = w_a/(c^3 w_b), with c a scalar lift. -/
def Normal (x : B) (a b c : R) (t : ℕ) (u : Bˣ) : Prop :=
  (u:B) * ((algebraMap R B c)^3 * weight x b t) = weight x a t

include N W in
lemma tangent (hc : W.residue a = W.residue b * W.residue c ^ 3)
    (hu : Normal N.x a b c t u) :
    N.x ^ 2 ∣ ((u:B)-1) * ((algebraMap R B c)^3 * weight N.x b t)
      - N.x * (1-(algebraMap R B c)^3) := by
  have hd : (p:R) ∣ a - b*c^3 := by
    have h : W.residue (a-b*c^3) = 0 := by rw [map_sub,map_mul,map_pow,hc,sub_self]
    generalize a - b*c^3 = z at h ⊢
    obtain ⟨m,rfl⟩ : ∃ m : ℕ, (m:R) = z := ⟨z.val,ZMod.natCast_zmod_val _⟩
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    exact Nat.cast_dvd_cast h
  have h₂ := map_dvd (algebraMap R B) hd
  rw [map_natCast,map_sub,map_mul,map_pow] at h₂
  have he := W.dim
  obtain ⟨v,hv⟩ := dvd_trans (pow_dvd_pow N.x (by omega : 2 ≤ E))
    (dvd_trans (W.ramification N).dvd h₂)
  obtain ⟨w,hw⟩ := pow_dvd_pow N.x (by omega : 2 ≤ E-1)
  rw [sub_mul,one_mul,show (u:B) * _ = _ from hu,weight,weight,hw]
  refine ⟨-v + w*((algebraMap R B c)^3 * algebraMap R B ((p:R)^(t-1)*b^2) -
    algebraMap R B ((p:R)^(t-1)*a^2)),?_⟩
  linear_combination -hv

include N W in
lemma first_layer (hb : IsUnit b) (hcu : IsUnit c)
    (hc : W.residue a = W.residue b * W.residue c ^ 3)
    (hu : Normal N.x a b c t u) :
    N.x ∣ (u:B)-1 ∧ (W.residue a ≠ W.residue b → At N.x 1 ((u:B)-1)) := by
  let C := algebraMap R B c
  let D := C^3 * weight N.x b t
  have hd : IsUnit D := ((hcu.map (algebraMap R B)).pow 3).mul (W.weight_unit N hb)
  obtain ⟨v,hv⟩ := tangent N W hc hu
  obtain ⟨d,hd⟩ := hd
  have h : (u:B)-1 = N.x*((1-C^3+N.x*v)*↑d⁻¹) := by
    have h₁ : ((u:B)-1)*(d:B) = N.x*(1-C^3+N.x*v) := by
      rw [hd]
      dsimp [D,C]
      linear_combination hv
    rw [← mul_assoc,← h₁,mul_assoc,Units.mul_inv,mul_one]
  refine ⟨⟨_,h⟩,fun hne => ?_⟩
  have hn : W.residue (1-c^3) ≠ 0 := by
    rw [map_sub,map_one,map_pow,sub_ne_zero]
    intro h'
    exact hne (by rw [hc,← h',mul_one])
  have hs : IsUnit (1-C^3) := by
    simpa only [map_sub,map_pow,map_one,C] using (W.unit_of_residue hn).map (algebraMap R B)
  have hi : IsUnit (1-C^3+N.x*v) :=
    near_unit hs (nil_of_factor (W.generator_nil N) (by rw [add_sub_cancel_left]; exact dvd_mul_right _ _))
  exact ⟨_,hi.mul d⁻¹.isUnit,by rw [pow_one]; exact h⟩

end WildTrace.Explicit
