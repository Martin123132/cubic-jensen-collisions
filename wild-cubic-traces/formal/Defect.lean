import Closed

noncomputable section
namespace WildTrace.Explicit
open Digit
variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)

section
variable {B : Type*} [CommRing B] [Algebra (ZMod (p^s)) B]
    {a b : ZMod (p^s)} (N : Model p (p^t) b B) (W : Digit p t j s)
    (c : (ZMod (p^s))ˣ) {u : Bˣ}

include W in
lemma exact_error (hb : IsUnit b) (hc : W.residue a = W.residue b * W.residue c ^ 3)
    (hu : Normal N.x a b c t u) (hd : W.residue a ≠ W.residue b) :
    At (p:B) (t+1) ((scale c u (index p (2*t)) : B)^3 * weight N.x b t - weight N.x a t) := by
  let k := index p (2*t)
  let D := (algebraMap R B (c:R))^3 * weight N.x b t
  let q := (u:B)^(p^(2*t))
  have eq : (scale c u k : B)^3 * weight N.x b t - weight N.x a t =
      (q-1)*((q+1)*(u:B)*D) := by
    rw [scale_val,mul_pow,← pow_mul,Nat.mul_comm k,show 3*k = _ from trace_mul W.large W.pos,
      pow_succ,Nat.mul_comm 2,pow_mul,← (show (u:B)*D = _ from hu)]
    dsimp [q,D]
    ring
  have hx := (first_layer N W hb c.isUnit hc hu).2 hd
  have h := climb_exact W.large (W.generator_nil N) (W.ramification N) hx t
  rw [← two_mul] at h
  have hq : At (p:B) (t+1) (q-1) := by
    obtain ⟨d,hd,hp⟩ := (W.ramification N).pow (t+1)
    obtain ⟨e,he,heq⟩ := h
    obtain ⟨v,rfl⟩ := hd
    refine ⟨↑v⁻¹*e,v⁻¹.isUnit.mul he,?_⟩
    rw [hp,← mul_assoc,mul_assoc _ (v:B),Units.mul_inv,mul_one]
    exact heq
  have h₂ : IsUnit (2:B) := by
    have h6 := (six_unit (s := s) W.large).map (algebraMap R B)
    have H : IsUnit ((2:B)*3) := by
      have : IsUnit (6:B) := by
        change IsUnit (algebraMap R B ((6:ℕ):R)) at h6
        rw [map_natCast] at h6
        exact h6
      norm_num; exact this
    exact (IsUnit.mul_iff.mp H).1
  have hi : IsUnit (q+1) := by
    apply near_unit h₂
    rw [show q+1-2 = q-1 by ring]
    exact nil_of_factor (W.generator_nil N)
      (dvd_trans (dvd_pow_self _ (Nat.mul_pos (pow_pos (Fact.out : p.Prime).pos t)
        (Nat.succ_pos t)).ne') h.dvd)
  have hD : IsUnit D := ((c.isUnit.map (algebraMap R B)).pow 3).mul (W.weight_unit N hb)
  rw [eq]
  exact hq.unit ((hi.mul u.isUnit).mul hD)
end

def defect (ht : 0 < t) (s : ℕ) (a b c : ℤ_[p]ˣ) : fiber t s b :=
  reduce t s b ((multiplier ht a b c (index p (2*t)) : whole t b)^3 * integralWeight t b b -
    integralWeight t b a)

/-- The least trace exponent leaves an exact and nonvanishing p^(t+1)
error on every middle digit, yet its substitution preserves the cubic. -/
theorem exact_saving (hp : 3 < p) (ht : 0 < t) (hs : Middle t s)
    {a b c : ℤ_[p]ˣ} (hc : Admissible a b c) (hd : label a ≠ label b) :
    Works ht hs.pos a b c (index p (2*t)) ∧
    defect ht s a b c ≠ 0 ∧
    At (p:fiber t s b) (t+1) (defect ht s a b c) := by
  obtain ⟨ok,bad⟩ := strict_saving hp ht hc hd hs
  refine ⟨ok,?_,?_⟩
  · rwa [defect,map_sub,Ne,sub_eq_zero]
  have h := hs.pos
  have hn := hs.1
  have W : Digit p t (s-(t+1)) s := ⟨hp,ht,by omega⟩
  have hu := normal_image (s := s) ht a b c
  rw [image_point h] at hu
  have he := exact_error (finiteModel t h b) W (coeff s c) (coeff s b).isUnit
    (coeff_admissible W hc) hu (by rw [coeff_label,coeff_label,Ne,Units.val_inj]; exact hd)
  rw [← reduce_scale] at he
  rw [defect,map_sub,map_mul,map_pow,reduce_weight,reduce_weight,image_point h]
  exact he

end WildTrace.Explicit
