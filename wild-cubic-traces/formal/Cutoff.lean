import Truncation

noncomputable section
namespace WildTrace
variable {p t L : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "E" => (p^t)
local notation "H" => ((t+1)*p^t)
local notation "R" => ZMod (p^(t+1))

section
variable {B : Type*} [CommRing B] [Algebra (ZMod (p^(t+1))) B] {a b : ZMod (p^(t+1))}
    (N : Model p (p^t) b B) (W : Digit p t 0 (t+1))

include W in
lemma last_power : N.x^(E*t+(E-1)) ≠ 0 := by
  have he := W.dim
  let i : Fin E := ⟨E-1,by omega⟩
  intro hz
  obtain ⟨u,_,hu⟩ := (W.ramification N).pow t
  have h : ((p:R)^t) • N.b i = 0 := by
    rw [Algebra.smul_def, map_pow, map_natCast, hu, N.basis_pow]
    change N.x^(E*t) * u * N.x^(E-1) = 0
    rw [mul_right_comm,← pow_add,hz,zero_mul]
  have h0 := congrArg (fun z => N.b.repr z i) h
  have h1 : (p:R)^t = 0 := by simpa using h0
  rw [← Nat.cast_pow,ZMod.natCast_eq_zero_iff] at h1
  exact (Nat.not_le.mpr (Nat.pow_lt_pow_right (Fact.out : p.Prime).one_lt (Nat.lt_succ_self t))) (Nat.le_of_dvd
    (pow_pos (Fact.out : p.Prime).pos _) h1)

include W in
lemma last_local (z : B) : IsUnit z ∨ N.x ∣ z := by
  obtain ⟨c,y,rfl⟩ := N.split z
  by_cases h : W.residue c = 0
  · exact Or.inr (dvd_add (W.residue_dvd N h) (dvd_mul_right _ _))
  apply Or.inl
  apply near_unit ((W.unit_of_residue h).map (algebraMap R B))
  rw [add_sub_cancel_left]
  exact nil_of_factor (W.generator_nil N) (dvd_mul_right _ _)

include N W in
lemma boundary_label {y : B} (hy : evalAt p E (algebraMap R B a) y = 0) :
    W.residue a = W.residue b := by
  by_contra hne
  have hd := W.unit_of_residue (u := a-b) (by rw [map_sub]; exact sub_ne_zero.mpr hne)
  have diff := hd.map (algebraMap R B)
  rw [map_sub] at diff
  have hdiv : N.x ∣ y := by
    rcases last_local N W y with h|h
    · have hnil : IsNilpotent y := by
        apply IsNilpotent.of_pow (m := E)
        have hd₁ := N.x_dvd_p (by have := W.dim; omega)
        have hd₂ : N.x ∣ (↑E:B) := dvd_trans hd₁ (Nat.cast_dvd_cast W.dvd)
        apply nil_of_factor (W.generator_nil N)
        unfold evalAt at hy
        rw [add_assoc] at hy
        rw [eq_neg_of_add_eq_zero_left hy]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd₂ _) _) hd₁)
      obtain ⟨k,hk⟩ := hnil
      have hzero : (1:B) = 0 := (h.pow k).mul_right_inj.mp (by rw [mul_one,mul_zero]; exact hk)
      exact False.elim (last_power N W (by rw [← mul_one (N.x^_),hzero,mul_zero]))
    · exact h
  exact obstruction Fact.out W.large W.pos (W.generator_nil N) (last_local N W)
    (W.ramification N) (last_power N W) hdiv diff (Digit.root N) hy

end

lemma factor_through (ht : 0 < t) (hl : H ≤ L) (b : ℤ_[p]ˣ) :
    ∃ F : trunc t L b →+* fiber t (t+1) b, ∀ z, F (cut t L b z) = reduce t (t+1) b z := by
  have he := pow_pos (Fact.out : p.Prime).pos t
  let M := standard p (b:Z) he
  let f := reduce t (t+1) b
  have hk : ∀ z ∈ primeIdeal t b ^ L, f z = 0 := by
    intro z hz
    rw [primeIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton] at hz
    have hd := pow_dvd_pow_of_dvd (M.p_dvd_pow (dvd_pow_self _ ht.ne')) (t+1)
    rw [← pow_mul,mul_comm E] at hd
    exact ((field_bridge b ht (Nat.succ_pos t)).2.2.2.2.1 _).mpr
      (dvd_trans hd (dvd_trans (pow_dvd_pow M.x hl) hz))
  exact ⟨Ideal.Quotient.lift _ f hk,fun _ => rfl⟩

theorem long_rings (hp : 3 < p) (ht : 0 < t) (hl : H ≤ L) (a b : ℤ_[p]ˣ)
    (F : trunc t L a →+* trunc t L b) : label a = label b := by
  have W : Digit p t 0 (t+1) := ⟨hp,ht,by omega⟩
  have pr := (Fact.out : p.Prime)
  have hs := Nat.succ_pos t
  have : Fact (1 < p^(t+1)) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  let N := standard p (PadicInt.toZModPow (t+1) (b:Z)) (pow_pos pr.pos t)
  obtain ⟨g,_⟩ := factor_through ht hl b
  let f := g.comp F
  have hc : f (algebraMap Z _ (a:Z)) =
      algebraMap R (fiber t (t+1) b) (PadicInt.toZModPow (t+1) (a:Z)) := by
    let n := (PadicInt.toZModPow (t+1) (a:Z)).val
    have h : PadicInt.toZModPow (t+1) (a:Z) = (n:R) := (ZMod.natCast_zmod_val _).symm
    have hd : (p:Z)^(t+1) ∣ (a:Z)-n := by
      rw [← Ideal.mem_span_singleton,← PadicInt.ker_toZModPow,RingHom.mem_ker,map_sub,
        map_natCast,h,sub_self]
    have heq := map_dvd f (map_dvd (algebraMap Z (trunc t L a)) hd)
    have hz : (p:fiber t (t+1) b)^(t+1) = 0 := by
      rw [← Nat.cast_pow, ← map_natCast (algebraMap R _),ZMod.natCast_self,map_zero]
    simp only [map_sub,map_natCast,map_pow,hz,zero_dvd_iff,sub_eq_zero] at heq
    rw [h,map_natCast,heq]
  have h := congrArg f (point_eqn (L := L) (t := t) a)
  simp only [evalAt,map_add,map_mul,map_pow,map_natCast,map_zero,hc] at h
  have hr := boundary_label N W h
  change residue p (t+1) hs (PadicInt.toZModPow (t+1) (a:Z)) =
    residue p (t+1) hs (PadicInt.toZModPow (t+1) (b:Z)) at hr
  rw [digit_label,digit_label] at hr
  exact Units.ext hr

theorem ring_cutoff (hp : 3 < p) (ht : 0 < t) {a b : ℤ_[p]ˣ} (hd : label a ≠ label b) :
    Nonempty (trunc t L a ≃+* trunc t L b) ↔ L < H := by
  refine ⟨?_,fun h => small_rings ht h a b⟩
  rintro ⟨F⟩
  exact lt_of_not_ge (fun h => hd (long_rings hp ht h a b F.toRingHom))

end WildTrace
