import Ratio

noncomputable section
namespace WildTrace.Explicit
open Digit
variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {B : Type*} [CommRing B] [Algebra (ZMod (p^s)) B]
    {a b c : ZMod (p^s)} (N : Model p (p^t) b B) (W : Digit p t j s)
    {u : Bˣ}
local notation "π" => red R B

def Bound {D : Type*} [CommRing D] (v : Dˣ) (q : ℕ) (distinct : Prop) : Prop :=
  (v:D)^q = 1 ∧ (distinct → orderOf v = q)

include N W in
lemma full_live : (p:B)^(s-1) ≠ 0 := by
  have he := W.dim
  have hs := W.level
  let i : Fin E := ⟨0,by omega⟩
  intro h
  have hh : (p:R)^(s-1) • N.b i = 0 := by
    rw [Algebra.smul_def,map_pow,map_natCast,h,zero_mul]
  have h0 : (p:R)^(s-1) = 0 := by simpa using congrArg (fun z => N.b.repr z i) hh
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff] at h0
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt
    (by omega : s-1 < s))) (Nat.le_of_dvd (pow_pos (Fact.out : p.Prime).pos _) h0)

include N W in
lemma visible_live (hb : IsUnit b) : (p:Reduced (tr R B))^j ≠ 0 := by
  intro h
  have h0 : π ((p:B)^j*N.x) = 0 := by rw [map_mul,map_pow,map_natCast,h,zero_mul]
  exact W.tr_nonzero N hb ((trace_congr (tr R B)
    (h0.trans (map_zero π).symm)).trans (map_zero _))

include N W in
theorem periods (hb : IsUnit b) (hcu : IsUnit c)
    (hc : W.residue a = W.residue b * W.residue c ^ 3)
    (hu : Normal N.x a b c t u) (hj : 0 < j) :
    Bound u (p^(s+t-1)) (W.residue a ≠ W.residue b) ∧
    Bound (Units.map (red R B).toMonoidHom u) (p^(s-1)) (W.residue a ≠ W.residue b) := by
  obtain ⟨h,hex⟩ := first_layer N W hb hcu hc hu
  have hp := W.ramification N
  have hn := W.generator_nil N
  have hs := W.level
  have h₀ : (p:B)^(s-1+1) = 0 := by
    rw [Nat.sub_add_cancel (by omega : 1 ≤ s)]
    rw [← Nat.cast_pow, ← map_natCast (algebraMap R B),ZMod.natCast_self,map_zero]
  constructor
  · rw [show s+t-1 = t+(s-1) by omega]
    exact ⟨power_bound hp h h₀, fun hd =>
      period W.large hn hp (hex hd) (by omega) (full_live N W) h₀⟩
  · have hp' : At (π N.x) E (p:Reduced (tr R B)) := by
      obtain ⟨v,hv,hv'⟩ := hp
      exact ⟨π v,hv.map π,by simpa only [map_mul,map_pow,map_natCast] using congrArg π hv'⟩
    have h₁ : (p:Reduced (tr R B))^(j+1) = 0 := by
      simpa only [map_pow,map_natCast] using N.kill_p W.hz
    have h' := map_dvd π h
    rw [map_sub,map_one] at h'
    rw [show s-1 = t+j by omega]
    refine ⟨power_bound hp' h' h₁, fun hd =>
      period W.large (hn.map π) hp' ?_ hj (visible_live N W hb) h₁⟩
    change At (π N.x) 1 (π (u:B) - 1)
    obtain ⟨v,hv,hv'⟩ := hex hd
    exact ⟨π v,hv.map π,by simpa only [map_sub,map_one,map_mul,map_pow] using congrArg π hv'⟩

end WildTrace.Explicit
