import Tests
import Truncation

noncomputable section
namespace WildTrace.Explicit
open Digit
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)

def coeff (s : ℕ) (c : ℤ_[p]ˣ) : (ZMod (p^s))ˣ :=
  Units.map (PadicInt.toZModPow s).toMonoidHom c

def image (t s : ℕ) (b : ℤ_[p]ˣ) (v : (whole t b)ˣ) : (fiber t s b)ˣ :=
  Units.map (reduce t s b).toMonoidHom v

def integralWeight (t : ℕ) (b a : ℤ_[p]ˣ) : whole t b :=
  theta t b - algebraMap Z _ (a:Z) -
    algebraMap Z _ ((p:Z)^(t-1)*(a:Z)^2) * theta t b ^ (p^t-1)

lemma weight_invertible (ht : 0 < t) (b a : ℤ_[p]ˣ) :
    IsUnit (integralWeight t b a) := by
  by_contra h
  obtain ⟨I,hI,hm⟩ := exists_max_ideal_of_mem_nonunits
    (show integralWeight t b a ∈ nonunits (whole t b) from h)
  have he := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow ht.ne' p)
  have hx : theta t b ∈ I := by
    rw [(unique_maximal ht b I).mp hI]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hz := I.mul_mem_left (algebraMap Z (whole t b) ((p:Z)^(t-1)*(a:Z)^2))
    (I.pow_mem_of_mem hx (E-1) (by omega))
  have hc : algebraMap Z (whole t b) (a:Z) ∈ I := by
    have hh := I.sub_mem (I.sub_mem hx hz) hm
    simpa only [integralWeight, sub_right_comm (theta t b) (algebraMap Z _ (a:Z)),
      sub_sub_cancel] using hh
  exact hI.ne_top (I.eq_top_of_isUnit_mem hc (a.isUnit.map _))

/-- The same integral quotient is used for every digit. -/
def ratio (ht : 0 < t) (a b c : ℤ_[p]ˣ) : (whole t b)ˣ :=
  (weight_invertible ht b a).unit /
    ((Units.map (algebraMap Z (whole t b)).toMonoidHom c)^3 * (weight_invertible ht b b).unit)

lemma ratio_eq (ht : 0 < t) (a b c : ℤ_[p]ˣ) :
    (ratio ht a b c : whole t b) *
      ((algebraMap Z _ (c:Z))^3 * integralWeight t b b) = integralWeight t b a := by
  have h := div_mul_cancel (weight_invertible ht b a).unit
    ((Units.map (algebraMap Z (whole t b)).toMonoidHom c)^3 * (weight_invertible ht b b).unit)
  have he := congrArg Units.val h
  rw [Units.val_mul,Units.val_mul,Units.val_pow_eq_pow_val] at he
  exact he

lemma reduce_theta (b : ℤ_[p]ˣ) :
    reduce t s b (theta t b) = AdjoinRoot.root (trinomial p E (coeff s b : R)) :=
  AdjoinRoot.map_root (PadicInt.toZModPow s) _ _ (dvd_of_eq (trinomial_map _).symm)

lemma reduce_weight (b a : ℤ_[p]ˣ) :
    reduce t s b (integralWeight t b a) =
      weight (reduce t s b (theta t b)) (coeff s a : R) t := by
  rw [integralWeight,weight,map_sub,map_sub,map_mul,map_pow,reduce_constant,reduce_constant,
    map_mul (PadicInt.toZModPow s),map_pow (PadicInt.toZModPow s),
    map_pow (PadicInt.toZModPow s),map_natCast]
  rfl

lemma reduce_scale (b c : ℤ_[p]ˣ) (u : (whole t b)ˣ) (k : ℕ) :
    image t s b (scale c u k) = scale (coeff s c) (image t s b u) k := by
  apply Units.ext
  change reduce t s b (scale c u k : whole t b) = _
  rw [scale_val,scale_val,map_mul,map_pow,reduce_constant]
  rfl

theorem normal_image (ht : 0 < t) (a b c : ℤ_[p]ˣ) :
    Normal (reduce t s b (theta t b)) (coeff s a : R) (coeff s b) (coeff s c) t
      (image t s b (ratio ht a b c)) := by
  have h := congrArg (reduce t s b) (ratio_eq ht a b c)
  rw [map_mul,map_mul,map_pow,reduce_constant,reduce_weight,reduce_weight] at h
  exact h

end WildTrace.Explicit
