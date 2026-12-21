import Lift

noncomputable section
namespace WildTrace
namespace Digit

variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B) (W : Digit p t j s)

/-- The final term corrects the quadratic trace at the last middle digit. -/
def weight (x : A) (c : R) (t : ℕ) : A :=
  x - algebraMap R A c - algebraMap R A ((p:R)^(t-1)*c^2) * x^(p^t-1)

omit [Fact p.Prime] in
include W in
lemma cube_dim (hj : j ≤ t) : (↑E:R)^3 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff, ← pow_mul]
  apply pow_dvd_pow
  have := W.level
  have := W.pos
  omega

omit [Fact p.Prime] in
include W in
lemma trace_large (hj : j ≤ t) {k : ℕ} (hl : 3 ≤ k) (hh : k < E) :
    Algebra.trace R A (M.x^k) = 0 := by
  rw [M.trace_pow (by omega) hh, show k = 3+(k-3) by omega, pow_add, mul_pow, neg_pow,
    W.cube_dim hj]
  ring

omit [Fact p.Prime] in
include W in
lemma cross (hj : j ≤ t) (z : A) :
    Algebra.trace R A (M.x^E*z) = -(p:R) * Algebra.trace R A z := by
  have h : tr R A (M.x^E*z) = tr R A (-(p:A)*z) :=
    trace_congr (tr R A) (by rw [map_mul, W.pure M hj, ← map_mul])
  change Algebra.trace R A _ = Algebra.trace R A _ at h
  rw [h, show -(p:A)*z = (-(p:R)) • z by rw [Algebra.smul_def, map_neg, map_natCast],
    map_smul, smul_eq_mul]

omit [Fact p.Prime] in
include W in
lemma weight_zero (hj : j ≤ t) (c : R) :
    Algebra.trace R A (weight M.x c t) = -(↑E:R)*a - c*↑E := by
  have hd := W.dim
  have ht := M.trace_pow (k := 1) (by decide) (by omega)
  rw [pow_one, pow_one] at ht
  rw [weight, map_sub, map_sub, ht, ← Algebra.smul_def,
      map_smul, W.trace_large M hj (by omega : 3 ≤ E-1) (by omega),
      smul_zero, sub_zero, Algebra.trace_algebraMap_of_basis M.b,
      Fintype.card_fin, nsmul_eq_mul, mul_comm c]

omit [Fact p.Prime] in
include W in
lemma weight_step (hj : j ≤ t) (c : R) (k : ℕ) :
    Algebra.trace R A (weight M.x c t * M.x^(k+1)) =
      Algebra.trace R A (M.x^(k+2)) - c * Algebra.trace R A (M.x^(k+1))
        + (↑E:R)*c^2*Algebra.trace R A (M.x^k) := by
  have hd := W.dim
  have hp : (p:R)^(t-1)*p = (↑E:R) := by
    rw [← pow_succ, Nat.sub_add_cancel W.pos, Nat.cast_pow]
  rw [weight, sub_mul, sub_mul, mul_assoc, ← pow_add, show E-1+(k+1) = E+k by omega,
    pow_add M.x E k, ← pow_succ', ← Algebra.smul_def, ← Algebra.smul_def, map_sub,
    map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul, W.cross M hj, ← hp]
  ring

omit [Fact p.Prime] in
include W in
theorem symmetry_basis (hj : j ≤ t) {k : ℕ} (hk : k < E) :
    Algebra.trace R A (weight M.x b t * M.x^k) =
      Algebra.trace R B (weight N.x a t * N.x^k) := by
  have hd := W.dim
  cases k with
  | zero =>
    rw [pow_zero, pow_zero, mul_one, mul_one, W.weight_zero M hj, W.weight_zero N hj]
    ring
  | succ k =>
    rw [W.weight_step M hj, W.weight_step N hj]
    cases k with
    | zero =>
      rw [pow_zero, pow_zero, M.trace_one, N.trace_one, M.trace_pow (by omega) (by omega),
        M.trace_pow (by omega) (by omega), N.trace_pow (by omega) (by omega),
        N.trace_pow (by omega) (by omega)]
      ring
    | succ k =>
      have hhead : Algebra.trace R A (M.x^(k+1+2)) = Algebra.trace R B (N.x^(k+1+2)) := by
        by_cases hl : k+1+2 < E
        · rw [W.trace_large M hj (by omega) hl, W.trace_large N hj (by omega) hl]
        have h₁ := W.cross M hj 1
        have h₂ := W.cross N hj 1
        rw [mul_one, M.trace_one] at h₁
        rw [mul_one, N.trace_one] at h₂
        rw [show k+1+2 = E by omega, h₁, h₂]
      rw [hhead]
      cases k with
      | zero =>
        rw [M.trace_pow (by omega) (by omega), M.trace_pow (by omega) (by omega),
          N.trace_pow (k := 2) (by omega) (by omega),
          N.trace_pow (k := 1) (by omega) (by omega)]
        ring
      | succ k =>
        have tail (x : R) : (↑E:R) * (-(↑E:R)*x)^(k+1+1) = 0 := by
          rw [show k+1+1 = 2+k by omega, pow_add]
          linear_combination (x^2 * (-(↑E:R)*x)^k) * W.cube_dim hj
        rw [W.trace_large M hj (by omega : 3 ≤ k+1+1+1) (by omega),
          W.trace_large N hj (by omega : 3 ≤ k+1+1+1) (by omega),
          M.trace_pow (by omega) (by omega),
          N.trace_pow (k := k+1+1) (by omega) (by omega)]
        linear_combination b^2 * tail a - a^2 * tail b

include W in
theorem symmetry (hj : j ≤ t) (z : A) :
    Algebra.trace R A (weight M.x b t*z) =
      Algebra.trace R B (weight N.x a t*M.move N 1 z) := by
  induction z using M.by_powers with
  | zero => simp
  | add x y hx hy => rw [map_add, mul_add, mul_add, map_add, map_add, hx, hy]
  | h k hk => rw [M.move_pow N 1 hk, Units.val_one, one_smul, W.symmetry_basis M N hj hk]

end Digit
end WildTrace
