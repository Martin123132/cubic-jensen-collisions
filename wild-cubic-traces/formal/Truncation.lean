import Fields
import Mathlib.RingTheory.Ideal.GoingUp

noncomputable section
namespace WildTrace
variable {p t L : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "E" => (p^t)
local notation "H" => ((t+1)*p^t)

abbrev theta (t : ℕ) (a : ℤ_[p]ˣ) : whole t a :=
  AdjoinRoot.root (trinomial p (p^t) (a:Z))

abbrev primeIdeal (t : ℕ) (a : ℤ_[p]ˣ) := Ideal.span {theta t a}

theorem unique_maximal (ht : 0 < t) (a : ℤ_[p]ˣ) (I : Ideal (whole t a)) :
    I.IsMaximal ↔ I = primeIdeal t a := by
  have pr := (Fact.out : p.Prime)
  let M := standard p (a:Z) (pow_pos pr.pos t)
  have : Module.Finite Z (whole t a) := Module.Finite.of_basis M.b
  have eq (J : Ideal (whole t a)) (hJ : J.IsMaximal) : J = primeIdeal t a := by
    have hc := IsLocalRing.eq_maximalIdeal
      (Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := Z) J)
    rw [PadicInt.maximalIdeal_eq_span_p] at hc
    have hp : (p:whole t a) ∈ J := by
      rw [← map_natCast (algebraMap Z (whole t a))]
      change (p:Z) ∈ Ideal.comap (algebraMap Z (whole t a)) J
      rw [hc,Ideal.mem_span_singleton]
    have hx : M.x ∈ J := by
      apply hJ.isPrime.mem_of_pow_mem E
      obtain ⟨u,hu⟩ := M.p_dvd_pow (dvd_pow_self _ ht.ne')
      rw [hu]
      exact J.mul_mem_right _ hp
    apply le_antisymm _ ((Ideal.span_singleton_le_iff_mem _).mpr hx)
    intro z hz
    obtain ⟨c,y,rfl⟩ := M.split z
    have hm : c ∈ Ideal.comap (algebraMap Z (whole t a)) J := by
      exact (J.add_mem_iff_left (J.mul_mem_right y hx)).mp hz
    rw [hc, Ideal.mem_span_singleton] at hm
    have hd := map_dvd (algebraMap Z (whole t a)) hm
    rw [map_natCast] at hd
    change _ ∈ Ideal.span {M.x}
    rw [Ideal.mem_span_singleton]
    exact dvd_add (dvd_trans (M.x_dvd_p (pr.two_le.trans (Nat.le_self_pow ht.ne' p))) hd)
      (dvd_mul_right _ _)
  refine ⟨eq I,?_⟩
  rintro rfl
  have : Nontrivial (whole t a) :=
    Function.Injective.nontrivial (f := M.b.equivFun.symm) M.b.equivFun.symm.injective
  obtain ⟨J,hJ⟩ := Ideal.exists_maximal (whole t a)
  exact eq J hJ ▸ hJ

abbrev trunc (t L : ℕ) (a : ℤ_[p]ˣ) := whole t a ⧸ (primeIdeal t a)^L
abbrev cut (t L : ℕ) (a : ℤ_[p]ˣ) := Ideal.Quotient.mkₐ Z ((primeIdeal t a)^L)
abbrev point (t L : ℕ) (a : ℤ_[p]ˣ) := cut t L a (theta t a)

lemma point_zero (a : ℤ_[p]ˣ) : point t L a ^ L = 0 := by
  rw [point, ← map_pow,cut,Ideal.Quotient.mkₐ_eq_mk,Ideal.Quotient.eq_zero_iff_mem,
    primeIdeal,Ideal.span_singleton_pow,Ideal.mem_span_singleton]

lemma point_eqn (a : ℤ_[p]ˣ) :
    evalAt p E (algebraMap Z (trunc t L a) (a:Z)) (point t L a) = 0 := by
  have h : Polynomial.aeval (theta t a) (trinomial p E (a:Z)) = 0 := by
    rw [AdjoinRoot.aeval_eq,AdjoinRoot.mk_self]
  rw [eval_trinomial,← add_assoc] at h
  simpa only [evalAt,point,map_pow,map_add,map_mul,map_natCast,AlgHom.commutes,map_zero] using
    congrArg (cut t L a) h

lemma small_equation {D : Type*} [CommRing D] (ht : 0 < t) (hl : L < H)
    (a b x : D) (h0 : x^L = 0) (hx : x^E + (↑E:D)*b*x^(E-1) + p = 0) :
    x^E + (↑E:D)*a*x^(E-1) + p = 0 := by
  have hn : IsNilpotent x := ⟨L,h0⟩
  have he := (Fact.out : p.Prime).two_le.trans (Nat.le_self_pow ht.ne' p)
  obtain ⟨k,hk⟩ := (dvd_pow_self p ht.ne' : p ∣ E)
  let z := x^(E-2)*(k:D)*b
  have hpow : x^E = (p:D)*(-(1+x*z)) := by
    have hz : (↑E:D) = (p:D)*k := by rw [hk,Nat.cast_mul]
    rw [hz, show E-1 = E-2+1 by omega,pow_succ] at hx
    dsimp [z]
    linear_combination hx
  have hu := (nil_of_factor hn (dvd_mul_right x z)).isUnit_one_add.neg
  have hd : x^E ∣ (p:D) := by
    obtain ⟨u,hu⟩ := hu
    exact ⟨↑u⁻¹,by rw [hpow,← hu,mul_assoc,Units.mul_inv,mul_one]⟩
  have hz : (↑E:D)*x^(E-1) = 0 := by
    rw [Nat.cast_pow]
    have h := mul_dvd_mul (pow_dvd_pow_of_dvd hd t) (dvd_refl (x^(E-1)))
    rw [← pow_mul,← pow_add] at h
    have hle : L ≤ E*t+(E-1) := by rw [Nat.succ_mul,mul_comm t] at hl; omega
    have hh := dvd_trans (pow_dvd_pow x hle) h
    rw [show x^L = 0 from h0,zero_dvd_iff] at hh
    exact hh
  linear_combination hx + (a-b)*hz

lemma point_small (ht : 0 < t) (hl : L < H) (a b : ℤ_[p]ˣ) :
    Polynomial.aeval (point t L b) (trinomial p E (a:Z)) = 0 := by
  rw [eval_trinomial,← add_assoc]
  exact small_equation ht hl _ _ _ (point_zero b) (point_eqn b)

lemma small_map (ht : 0 < t) (hl : L < H) (a b : ℤ_[p]ˣ) :
    ∃ F : trunc t L a →ₐ[Z] trunc t L b, F (point t L a) = point t L b := by
  let f : whole t a →ₐ[Z] trunc t L b :=
    AdjoinRoot.liftAlgHom _ (Algebra.ofId Z _) (point t L b) (point_small ht hl a b)
  have hf : f (theta t a) = point t L b := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hk : ∀ z ∈ primeIdeal t a ^ L, f z = 0 := by
    intro z hz
    rw [primeIdeal, Ideal.span_singleton_pow, Ideal.mem_span_singleton] at hz
    obtain ⟨w,rfl⟩ := hz
    rw [map_mul,map_pow,hf,point_zero,zero_mul]
  exact ⟨Ideal.Quotient.liftₐ _ f hk,hf⟩

lemma trunc_ext (a : ℤ_[p]ˣ) (F : trunc t L a →ₐ[Z] trunc t L a)
    (hf : F (point t L a) = point t L a) : F = AlgHom.id _ _ := by
  apply Ideal.Quotient.algHom_ext Z
  apply AdjoinRoot.algHom_ext
  exact hf

theorem small_rings (ht : 0 < t) (hl : L < H) (a b : ℤ_[p]ˣ) :
    Nonempty (trunc t L a ≃+* trunc t L b) := by
  obtain ⟨F,hf⟩ := small_map ht hl a b
  obtain ⟨G,hg⟩ := small_map ht hl b a
  exact ⟨(AlgEquiv.ofAlgHom F G
    (trunc_ext b _ (by rw [AlgHom.comp_apply,hg,hf]))
    (trunc_ext a _ (by rw [AlgHom.comp_apply,hf,hg]))).toRingEquiv⟩

end WildTrace
