import Layer

noncomputable section
namespace WildTrace

/-- Precision strictly above the vanishing range. Length in uniformizer
layers and precision in base-p digits are different quantities. -/
structure Digit (p t j s : ℕ) : Prop where
  large : 3 < p
  pos : 0 < t
  level : s = j+t+1

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)

lemma six_unit (hp : 3 < p) : IsUnit (6 : R) := by
  have h := (Fact.out : Nat.Prime p)
  have h₂ : Nat.Coprime 2 p := (Nat.coprime_primes Nat.prime_two h).mpr (by omega)
  have h₃ : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three h).mpr (by omega)
  have h₆ : Nat.Coprime 6 p := h₂.mul_left h₃
  simpa using (ZMod.isUnit_iff_coprime 6 (p^s)).mpr (h₆.pow_right s)

namespace Digit

variable (W : Digit p t j s)

omit [Fact p.Prime] in
include W in
lemma dim : 3 < p^t := by
  exact lt_of_lt_of_le W.large (Nat.le_self_pow (by exact W.pos.ne') p)

omit [Fact p.Prime] in
include W in
lemma dvd : p ∣ p^t := dvd_pow_self _ W.pos.ne'

omit [Fact p.Prime] in
include W in
lemma hz : (p:R)^(j+1) * (↑(p^t) : R) = 0 := by
  rw [Nat.cast_pow, ← pow_add, show j+1+t = s by have := W.level; omega,
    ← Nat.cast_pow, ZMod.natCast_self]

def residue : R →+* ZMod p :=
  ZMod.castHom (dvd_pow_self _ (show s ≠ 0 by have := W.level; omega)) _

/-- Exact cancellation of the last nonzero scalar digit. -/
lemma last_zero (z : R) : (p:R)^j * (↑(p^t) : R) * z = 0 ↔ W.residue z = 0 := by
  have hn : ∃ n : ℕ, (n:R) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
  obtain ⟨n,rfl⟩ := hn
  rw [map_natCast, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul,
    ZMod.natCast_eq_zero_iff, ZMod.natCast_eq_zero_iff, ← pow_add, W.level, pow_succ]
  exact ⟨Nat.dvd_of_mul_dvd_mul_left (pow_pos (Fact.out : Nat.Prime p).pos _),
    fun h => Nat.mul_dvd_mul_left _ h⟩

lemma last_eq (z w : R) :
    (p:R)^j * (↑(p^t) : R) * z = (p:R)^j * (↑(p^t) : R) * w ↔
    W.residue z = W.residue w := by
  rw [← sub_eq_zero, ← mul_sub, W.last_zero, map_sub, sub_eq_zero]

lemma unit_residue (u : R) (hu : IsUnit u) : W.residue u ≠ 0 :=
  (hu.map W.residue).ne_zero

lemma unit_of_residue {u : R} (h : W.residue u ≠ 0) : IsUnit u := by
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:R) = u := ⟨u.val, ZMod.natCast_zmod_val u⟩
  rw [map_natCast, Ne, ZMod.natCast_eq_zero_iff] at h
  exact (ZMod.isUnit_iff_coprime n _).mpr
    (((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr h).symm.pow_right s)

variable {A : Type*} [CommRing A] [Algebra (ZMod (p^s)) A] {a : ZMod (p^s)}
    (M : Model p (p^t) a A)

omit [Fact p.Prime] in
include W in
lemma tr_last : tr R A ((p:A)^j * M.x) = -((p:R)^j * (↑(p^t) : R) * a) := by
  have hx : (p:A)^j * M.x = (p:R)^j • M.x := by
    rw [Algebra.smul_def, map_pow, map_natCast]
  change Algebra.trace R A _ = _
  have ht := M.trace_pow (k := 1) (by decide) (by have := W.dim; omega)
  rw [pow_one, pow_one] at ht
  rw [hx, map_smul, ht, smul_eq_mul]
  ring

lemma last_cancel (ha : IsUnit a) (z : R) :
    red R A (((p:A)^j * M.x) * algebraMap R A z) = 0 ↔ W.residue z = 0 := by
  constructor
  · intro h
    have h' := trace_congr (tr R A)
      (h.trans ((map_zero (red R A)).symm))
    rw [map_zero, mul_comm, ← Algebra.smul_def] at h'
    change Algebra.trace R A (z • _) = 0 at h'
    rw [map_smul, smul_eq_mul] at h'
    have ht := W.tr_last M
    change Algebra.trace R A _ = _ at ht
    rw [ht] at h'
    have h'' := (W.last_zero (z*a)).mp (by linear_combination -h')
    rw [map_mul] at h''
    exact (mul_eq_zero.mp h'').resolve_right (W.unit_residue a ha)
  · intro h
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:R) = z := ⟨z.val, ZMod.natCast_zmod_val z⟩
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    obtain ⟨k,rfl⟩ := h
    rw [map_natCast, Nat.cast_mul, show (p:A)^j*M.x*(p*k) = (p:A)^(j+1)*(M.x*k) by ring,
        map_mul, M.kill_p W.hz, zero_mul]

include W in
lemma tr_nonzero (ha : IsUnit a) : tr R A ((p:A)^j * M.x) ≠ 0 := by
  rw [W.tr_last M, neg_ne_zero]
  exact mt (W.last_zero a).mp (W.unit_residue a ha)

include W M in
/-- Nonvanishing of the cubic itself follows from polarization, not
from presuming that a nonzero trace takes a nonzero value on a cube. -/
theorem cubic_nonzero (ha : IsUnit a) : ∃ z : A, Algebra.trace R A (z^3) ≠ 0 := by
  by_contra h
  have hall : ∀ z : A, tr R A (z^3) = 0 := by
    intro z
    exact Classical.byContradiction (fun hn => h ⟨z,hn⟩)
  have hzero : ∀ x : A, tr R A x = 0 := by
    intro x
    have ht := polar (tr R A) x 1 1
    simp only [hall, mul_one, sub_zero, add_zero] at ht
    exact (six_unit (s := s) W.large).mul_right_inj.mp (ht.trans (mul_zero _).symm)
  exact W.tr_nonzero M ha (hzero _)

end Digit
end WildTrace
