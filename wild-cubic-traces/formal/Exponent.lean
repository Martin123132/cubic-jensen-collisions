import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.NormNum

namespace WildTrace.Explicit
variable {p n m k : ℕ} [Fact p.Prime]

/-- Least nonnegative inverse of 3 modulo the indicated prime power. -/
def index (p n : ℕ) := ((3 : ZMod (p^n))⁻¹).val

lemma three_unit (hp : 3 < p) (n : ℕ) : IsUnit (3 : ZMod (p^n)) := by
  have h : Nat.Coprime 3 p :=
    (Nat.coprime_primes Nat.prime_three (Fact.out : p.Prime)).mpr (by omega)
  exact_mod_cast (ZMod.isUnit_iff_coprime 3 (p^n)).mpr (h.pow_right n)

lemma criterion_index (hp : 3 < p) :
    (3*k ≡ 1 [MOD p^n]) ↔ k % (p^n) = index p n := by
  rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat,
      ← ZMod.val_natCast, index]
  have h := three_unit hp n
  have hi := ZMod.mul_inv_of_unit (3 : ZMod (p^n)) h
  constructor
  · intro he
    exact congrArg ZMod.val (h.mul_right_inj.mp (he.trans hi.symm))
  · intro he
    rw [ZMod.val_injective _ he, hi]

lemma index_spec (hp : 3 < p) (n : ℕ) : 3 * index p n ≡ 1 [MOD p^n] := by
  rw [criterion_index hp, Nat.mod_eq_of_lt (show index p n < p^n from ZMod.val_lt _)]

lemma index_le (hp : 3 < p) (h : 3*k ≡ 1 [MOD p^n]) : index p n ≤ k := by
  rw [← (criterion_index hp).mp h]
  exact Nat.mod_le _ _

lemma index_reduce (hp : 3 < p) (hm : m ≤ n) : index p n % p^m = index p m :=
  (criterion_index hp).mp ((index_spec hp n).of_dvd (pow_dvd_pow p hm))

section
variable {D : Type*} [CommRing D] {u : Dˣ}

omit [Fact p.Prime] in
lemma sufficient (h : (u:D)^(p^n) = 1) (hk : 3*k ≡ 1 [MOD p^n]) :
    (u:D)^(3*k) = (u:D) := by
  have he : u^(p^n) = 1 := Units.ext (by rwa [Units.val_pow_eq_pow_val])
  have hh : u^(3*k) = u^1 :=
    pow_eq_pow_iff_modEq.mpr (hk.of_dvd (orderOf_dvd_of_pow_eq_one he))
  simpa only [pow_one,Units.val_pow_eq_pow_val] using congrArg Units.val hh

lemma exact_period (hn : 0 < n) (h₀ : (u:D)^(p^(n-1)) ≠ 1)
    (h₁ : (u:D)^(p^n) = 1) : orderOf u = p^n := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  apply orderOf_eq_prime_pow
  · intro h
    apply h₀
    rw [Nat.succ_sub_one, ← Units.val_pow_eq_pow_val, h,Units.val_one]
  · exact Units.ext (by rwa [Units.val_pow_eq_pow_val])

omit [Fact p.Prime] in
lemma exact_index (h : orderOf u = p^n) :
    (u:D)^(3*k) = (u:D) ↔ 3*k ≡ 1 [MOD p^n] := by
  rw [← Units.val_pow_eq_pow_val, Units.val_inj]
  simpa only [pow_one,h] using (pow_eq_pow_iff_modEq (x := u) (n := 3*k) (m := 1))

end
end WildTrace.Explicit
