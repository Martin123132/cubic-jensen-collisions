import Change
import Mathlib.RingTheory.Polynomial.Eisenstein.IsIntegral
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import Mathlib.RingTheory.Polynomial.GaussLemma

noncomputable section
namespace WildTrace
open Polynomial Algebra
open scoped nonZeroDivisors

variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "K" => ℚ_[p]
local notation "E" => (p^t)

omit [Fact p.Prime] in
lemma monic_tri {R : Type*} [CommRing R] [Nontrivial R] (a : R)
    (he : 0 < E) : (trinomial p E a).Monic :=
  monic_X_pow_add (lower_degree p a he)

lemma eisenstein (a : ℤ_[p]) (ht : 0 < t) :
    (trinomial p E a).IsEisensteinAt (Ideal.span {(p:Z)}) := by
  have pr := (Fact.out : p.Prime)
  have he := pr.one_lt.trans_le (Nat.le_self_pow ht.ne' p)
  have pp : Prime (p:Z) := PadicInt.prime_p
  have hd : (trinomial p E a).natDegree = E := by
    unfold trinomial
    rw [natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
    rw [degree_X_pow]
    exact lower_degree p a (by omega)
  constructor
  · rw [(monic_tri a (by omega : 0 < E)).leadingCoeff, Ideal.mem_span_singleton]
    exact pp.not_dvd_one
  · intro i hi
    rw [hd] at hi
    rw [trinomial, coeff_add, coeff_X_pow, ite_eq_right hi.ne, zero_add, coeff_add,
      coeff_C_mul_X_pow, coeff_C, Ideal.mem_span_singleton]
    apply dvd_add
    · split
      · exact dvd_mul_of_dvd_left (Nat.cast_dvd_cast (dvd_pow_self _ ht.ne')) _
      · exact dvd_zero _
    · split <;> simp
  · rw [trinomial, coeff_add, coeff_X_pow, ite_eq_right (by omega), zero_add, coeff_add,
        coeff_C_mul_X_pow, ite_eq_right (by omega), zero_add, coeff_C_zero,
        Ideal.span_singleton_pow, Ideal.mem_span_singleton, sq]
    rintro ⟨w,hw⟩
    exact pp.not_dvd_one ⟨w,mul_left_cancel₀ pp.ne_zero
      (by rw [mul_one, ← mul_assoc]; exact hw)⟩

lemma irreducible (a : ℤ_[p]) (ht : 0 < t) :
    Irreducible (trinomial p E (algebraMap Z K a)) := by
  have pr := (Fact.out : p.Prime)
  have pp : Prime (p:Z) := PadicInt.prime_p
  have he : 0 < E := pow_pos pr.pos _
  rw [← trinomial_map]
  apply (monic_tri a he).irreducible_iff_irreducible_map_fraction_map.mp
  apply (eisenstein a ht).irreducible ((Ideal.span_singleton_prime pp.ne_zero).mpr pp)
    (monic_tri a he).isPrimitive
  rw [trinomial, natDegree_add_eq_left_of_degree_lt, natDegree_X_pow]
  · exact he
  · rw [degree_X_pow]; exact lower_degree p a he

/-- Clear a common denominator, then remove its unit part. -/
lemma clear_denom {L : Type*} [Field L] [Algebra K L] [Algebra Z L] [IsScalarTower Z K L]
    (B : PowerBasis K L) (z : L) :
    ∃ n : ℕ, (p:Z)^n • z ∈ Algebra.adjoin Z ({B.gen} : Set L) := by
  obtain ⟨r,hr⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors Z)
    Finset.univ (fun i => B.basis.repr z i)
  let D := Algebra.adjoin Z ({B.gen} : Set L)
  have h : (r:Z) • z ∈ D := by
    rw [← B.basis.sum_repr z, Finset.smul_sum]
    apply Subalgebra.sum_mem
    intro i hi
    obtain ⟨c,hc⟩ := hr i hi
    rw [← smul_assoc, ← hc, IsScalarTower.algebraMap_smul K c, B.basis_eq_pow]
    exact D.smul_mem (D.pow_mem (Algebra.subset_adjoin (Set.mem_singleton B.gen)) i.val) c
  have hn := nonZeroDivisors.ne_zero r.property
  refine ⟨PadicInt.valuation r.val,?_⟩
  have hh := D.smul_mem h ((↑(PadicInt.unitCoeff hn)⁻¹):Z)
  have hu := congrArg (fun w : Z => ((↑(PadicInt.unitCoeff hn)⁻¹):Z) * w) (PadicInt.unitCoeff_spec hn)
  rw [← mul_assoc, Units.inv_mul, one_mul] at hu
  rw [← mul_smul, hu] at hh
  exact hh

abbrev extRing (t : ℕ) (a : ℤ_[p]) := Order p (p^t) (algebraMap ℤ_[p] ℚ_[p] a)

lemma integral_adjoin (a : ℤ_[p]) (ht : 0 < t) {z : extRing t a} (hz : IsIntegral Z z) :
    z ∈ Algebra.adjoin Z ({AdjoinRoot.root (trinomial p E (algebraMap Z K a))} : Set (extRing t a)) := by
  have hi := irreducible a ht
  have : Fact (Irreducible (trinomial p E (algebraMap Z K a))) := ⟨hi⟩
  let B := AdjoinRoot.powerBasis hi.ne_zero
  have he : 0 < E := pow_pos (Fact.out : p.Prime).pos _
  have hf : aeval B.gen (trinomial p E (algebraMap Z K a)) = 0 := by
    rw [show B.gen = AdjoinRoot.root _ from AdjoinRoot.powerBasis_gen _, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
  have hg : IsIntegral Z B.gen := ⟨trinomial p E a,monic_tri a he,by
    change aeval B.gen (trinomial p E a) = 0
    rw [← aeval_map_algebraMap K, trinomial_map]; exact hf⟩
  have hm : minpoly Z B.gen = trinomial p E a := by
    apply Polynomial.map_injective _ (IsFractionRing.injective Z K)
    rw [← minpoly.isIntegrallyClosed_eq_field_fractions' K hg, trinomial_map]
    exact (minpoly.eq_of_irreducible_of_monic hi hf (monic_tri _ he)).symm
  obtain ⟨n,hn⟩ := clear_denom B z
  exact mem_adjoin_of_smul_prime_pow_smul_of_minpoly_isEisensteinAt
    PadicInt.prime_p hg hz hn (by rw [hm]; exact eisenstein a ht)

end WildTrace
