import Transfer

noncomputable section
namespace WildTrace

def Equivalent (R A B : Type*) [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] : Prop :=
  ∃ F : A ≃ₗ[R] B, ∀ z, Algebra.trace R B (F z ^ 3) = Algebra.trace R A (z^3)

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B)

omit [Fact p.Prime] in
include M N in
theorem invisible (h : s ≤ t) : Equivalent R A B := by
  have hz : (↑(p^t) : R) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr
    (pow_dvd_pow p h)
  exact ⟨M.move N 1, fun z => by rw [M.trace_vanish hz, N.trace_vanish hz]; rfl⟩

namespace Digit
variable (W : Digit p t j s)

local notation "E" => (p^t)
local notation "πB" => red (ZMod (p^s)) B

omit [Fact p.Prime] in
include W in
lemma kill_high (hj : j ≤ t) (v : B) :
    πB ((↑E:B) * (v*N.x)^(E-1)) = 0 := by
  have h := N.kill_xsq W.dvd W.hz
  have hd := W.dim
  have h1 : (↑E:B) = (p:B)^j * p^(t-j) := by
    rw [Nat.cast_pow, ← pow_add, Nat.add_sub_of_le hj]
  rw [h1, mul_pow,
    show N.x^(E-1) = N.x^2*N.x^(E-3) by rw [← pow_add, show 2+(E-3) = E-1 by omega]]
  rw [show (p:B)^j*p^(t-j)*(v^(E-1)*(N.x^2*N.x^(E-3))) =
    ((p:B)^j*N.x^2)*(p^(t-j)*v^(E-1)*N.x^(E-3)) by ring]
  rw [map_mul, h, zero_mul]

omit [Fact p.Prime] in
include W in
lemma pure (hj : j ≤ t) :
    πB (N.x^E) = πB (-(p:B)) := by
  have h := W.kill_high N hj 1
  rw [one_mul] at h
  rw [N.eqn, Algebra.smul_def, map_mul, map_neg, map_natCast,
    show -(↑E:B)*algebraMap R B b*N.x^(E-1) =
      (↑E:B)*N.x^(E-1)*(-algebraMap R B b) by ring, map_sub, map_mul,
    h, zero_mul, zero_sub, map_neg]

include W in
lemma product (hj : j ≤ t) (u : Rˣ) (hu : j = 0 ∨ u = 1) :
    ∀ v w, πB (M.move N u (v*w)) = πB (M.move N u v) * πB (M.move N u w) := by
  apply M.mod_mul (red R B) (M.move N u) ((u:R) • N.x) (fun _ h => M.move_pow N u h)
  have hd := W.dim
  have h := W.kill_high N hj (algebraMap R B (u:R))
  have h₀ : πB (((u:R) • N.x)^E) = πB (-(p:B)) := by
    rcases hu with h₀|h₀
    · have hp := N.kill_p W.hz
      rw [h₀, zero_add, pow_one] at hp
      rw [Algebra.smul_def, mul_pow, map_mul, W.pure N hj, map_neg, hp, neg_zero, mul_zero]
    · rw [h₀, Units.val_one, one_smul, W.pure N hj]
  rw [h₀, M.eqn, map_sub, map_smul, M.move_pow N u (by omega : E-1 < E),
    M.move_nat N u (by omega), Algebra.smul_def, Algebra.smul_def, map_mul, map_neg, map_natCast]
  let y := algebraMap R B (u:R) * N.x
  rw [show -(↑E:B)*algebraMap R B a*y^(E-1) =
      (↑E:B)*y^(E-1)*(-algebraMap R B a) by ring, map_sub, map_mul, h,
      zero_mul, zero_sub, map_neg]

include W in
lemma cube_transfer (hj : j ≤ t) (u : Rˣ) (hu : j = 0 ∨ u = 1) (v : A) :
    πB (M.move N u (v^3)) = πB (M.move N u v ^ 3) := by
  rw [pow_succ, W.product M N hj u hu, sq, W.product M N hj u hu, map_pow, pow_succ, sq]

include M N in
theorem first (W₀ : Digit p t 0 s) (ha : IsUnit a) (hb : IsUnit b) :
    Equivalent R A B := by
  let u : Rˣ := ha.unit * hb.unit⁻¹
  have hu : (u:R) * b = a := by
    dsimp [u]
    rw [mul_assoc, show (↑hb.unit⁻¹:R)*b = 1 from hb.unit.inv_val, mul_one]
  let F := M.move N u
  have pair : ∀ z, Algebra.trace R B (F z) = Algebra.trace R A z := by
    intro z
    induction z using M.by_powers with
    | zero => simp
    | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]
    | h k hk =>
      rw [show F (M.x^k) = _ from M.move_pow N u hk]
      by_cases h0 : k = 0
      · rw [h0, pow_zero, pow_zero, M.trace_one, N.trace_one]
      by_cases h1 : k = 1
      · subst k
        have hA := M.trace_pow (k := 1) (by decide) hk
        have hB := N.trace_pow (k := 1) (by decide) hk
        rw [pow_one, pow_one] at hA hB
        rw [pow_one, pow_one, map_smul, hA, hB, smul_eq_mul]
        linear_combination (-(↑E:R)) * hu
      have hm := M.kill_xsq W₀.dvd W₀.hz
      have hn := N.kill_xsq W₀.dvd W₀.hz
      rw [pow_zero, one_mul] at hm hn
      have hA : red R A (M.x^k) = 0 := by
        rw [show M.x^k = M.x^2 * M.x^(k-2) by rw [← pow_add]; congr 1; omega,
          map_mul, hm, zero_mul]
      have hB : πB (((u:R) • N.x)^k) = 0 := by
        rw [Algebra.smul_def, mul_pow,
          show N.x^k = N.x^2 * N.x^(k-2) by rw [← pow_add]; congr 1; omega,
          map_mul, map_mul, hn, zero_mul, mul_zero]
      exact (trace_congr (tr R B) (hB.trans (map_zero πB).symm)).trans
        ((map_zero (tr R B)).trans ((map_zero (tr R A)).symm.trans
          (trace_congr (tr R A) (hA.trans (map_zero (red R A)).symm)).symm))
  exact ⟨F, fun z =>
    (trace_congr (tr R B) (W₀.cube_transfer M N (Nat.zero_le t) u (.inl rfl) z)).symm.trans
      (pair _)⟩

end Digit
end WildTrace
