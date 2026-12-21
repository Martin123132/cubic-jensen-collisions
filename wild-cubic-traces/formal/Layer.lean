import Powers
import Mathlib.FieldTheory.Finite.Basic

noncomputable section
namespace WildTrace

abbrev tr (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] : A →+ R :=
  (Algebra.trace R A).toAddMonoidHom

abbrev red (R A : Type*) [CommRing R] [CommRing A] [Algebra R A] :=
  proj (tr R A)

variable {p e j : ℕ} {R A : Type*} [CommRing R] [CommRing A]
    [Algebra R A] {a : R}

namespace Model
variable (M : Model p e a A)

include M in
lemma kill_scalar {r : R} (hr : r * (e : R) = 0) (z : A) :
    Algebra.trace R A (r • z) = 0 := by
  have H : r • Algebra.trace R A = 0 := by
    apply M.b.ext
    intro i
    rw [LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul, M.basis_pow]
    by_cases hz : i.val = 0
    · rw [hz, pow_zero, M.trace_one, hr]
    rw [M.trace_pow (Nat.pos_of_ne_zero hz) i.isLt]
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hz
    rw [hk, pow_succ', ← mul_assoc, ← mul_assoc, mul_neg, hr, neg_zero, zero_mul, zero_mul]
  rw [map_smul]
  exact DFunLike.congr_fun H z

include M in
lemma kill_p (hz : (p : R)^(j+1) * e = 0) : red R A ((p:A)^(j+1)) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  intro z
  change Algebra.trace R A ((p:A)^(j+1)*z) = 0
  simpa only [Algebra.smul_def, map_pow, map_natCast] using M.kill_scalar hz z

lemma p_dvd_pow (hd : p ∣ e) : (p:A) ∣ M.x ^ e := by
  obtain ⟨k,hk⟩ := hd
  refine ⟨-(k:A) * algebraMap R A a * M.x^(e-1) - 1, ?_⟩
  rw [M.eqn, Algebra.smul_def, map_mul, map_neg, map_natCast,
    show (e:A) = (p:A)*k by rw [hk, Nat.cast_mul]]
  ring

lemma x_dvd_p (he : 2 ≤ e) : M.x ∣ (p:A) := by
  have hr := M.eqn
  rw [Algebra.smul_def] at hr
  rw [show (p:A) = algebraMap R A (-(e:R)*a) * M.x^(e-1) - M.x^e
        from by linear_combination hr]
  exact dvd_sub (dvd_mul_of_dvd_right (dvd_pow_self _ (by omega)) _)
    (dvd_pow_self _ (by omega))

/-- The next layer vanishes in the radical quotient, not only under
the single evaluation at 1. -/
lemma kill_xsq (hd : p ∣ e) (hz : (p : R)^(j+1) * e = 0) :
    red R A ((p:A)^j * M.x^2) = 0 := by
  apply Ideal.Quotient.eq_zero_iff_mem.mpr
  let f : A →ₗ[R] R := (Algebra.trace R A).comp
    (LinearMap.mul R A ((p:A)^j * M.x^2))
  have H : f = 0 := by
    apply M.b.ext
    intro i
    change Algebra.trace R A ((p:A)^j * M.x^2 * M.b i) = 0
    rw [M.basis_pow, mul_assoc, ← pow_add]
    by_cases hi : 2 + i.val < e
    · have h₁ : (p:A)^j * M.x^(2+i.val) = ((p:R)^j) • M.x^(2+i.val) := by
        rw [Algebra.smul_def, map_pow, map_natCast]
      rw [h₁, map_smul, smul_eq_mul, M.trace_pow (by omega) hi, pow_add, sq]
      have hz' : (p:R)^j * (e:R) * e = 0 := by
        obtain ⟨k,hk⟩ := hd
        rw [mul_comm ((p:R)^j), mul_assoc]
        conv => rhs; rw [← zero_mul (k:R), ← hz]
        conv => lhs; lhs; rw [hk, Nat.cast_mul]
        ring
      linear_combination (a^2 * (-(e:R)*a)^i.val) * hz'
    · obtain ⟨z,hz'⟩ := dvd_trans (M.p_dvd_pow hd)
        (pow_dvd_pow M.x (le_of_not_gt hi))
      rw [hz', ← mul_assoc, ← pow_succ]
      simpa only [Algebra.smul_def, map_pow, map_natCast] using M.kill_scalar hz z
  intro z
  exact DFunLike.congr_fun H z

/-- Separate a scalar from the part divisible by the generator. -/
lemma split (z : A) : ∃ r : R, ∃ y : A, z = algebraMap R A r + M.x * y := by
  rw [← M.b.sum_repr z]
  apply Finset.sum_induction _ (fun w => ∃ r : R, ∃ y : A, w = algebraMap R A r + M.x * y)
  · intro z w hz hw
    obtain ⟨r,y,rfl⟩ := hz
    obtain ⟨s,u,rfl⟩ := hw
    exact ⟨r+s,y+u,by rw [map_add]; ring⟩
  · exact ⟨0,0,by simp⟩
  · intro i _
    let r := M.b.repr z i
    rw [M.basis_pow, Algebra.smul_def]
    by_cases h : i.val = 0
    · exact ⟨r,0,by rw [h]; simp [r]⟩
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero h
    exact ⟨0,algebraMap R A r * M.x^k,by rw [hk, pow_succ, map_zero]; ring⟩

lemma x_nilpotent (hd : p ∣ e) {s : ℕ} (hp : (p:R)^s = 0) : IsNilpotent M.x := by
  apply IsNilpotent.of_pow (m := e)
  obtain ⟨z,hz⟩ := M.p_dvd_pow hd
  have hp' : (p:A)^s = 0 := by simpa using congrArg (algebraMap R A) hp
  exact ⟨s, by rw [hz, mul_pow, hp', zero_mul]⟩

end Model
end WildTrace
