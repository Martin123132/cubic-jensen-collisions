import Slope
import Mathlib.LinearAlgebra.Basis.SMul

noncomputable section
namespace WildTrace
namespace Model
variable {n p e : ℕ} [NeZero n]
variable {A B : Type*} [CommRing A] [CommRing B]
    [Algebra (ZMod n) A] [Algebra (ZMod n) B]
    {a b : ZMod n} (M : Model p e a A) (N : Model p e b B)

include M in
lemma by_powers (P : A → Prop)
    (h : ∀ k : ℕ, k < e → P (M.x^k)) (zero : P 0)
    (add : ∀ x y, P x → P y → P (x+y)) (z : A) : P z := by
  rw [← M.b.sum_repr z]
  apply Finset.sum_induction _ P add zero
  intro i _
  rw [M.basis_pow]
  have hn (l : ℕ) : P (l • (M.x^i.val)) := by
    induction l with
    | zero => simpa using zero
    | succ l ih => rw [succ_nsmul]; exact add _ _ ih (h i i.isLt)
  have h' := hn (M.b.repr z i).val
  rw [← Nat.cast_smul_eq_nsmul (ZMod n), ZMod.natCast_zmod_val] at h'
  exact h'

def move (u : (ZMod n)ˣ) : A ≃ₗ[ZMod n] B :=
  M.b.equiv (N.b.unitsSMul (fun i => u^i.val)) (Equiv.refl _)

omit [NeZero n] in
lemma move_pow (u : (ZMod n)ˣ) {k : ℕ} (hk : k < e) :
    M.move N u (M.x^k) = ((u : ZMod n) • N.x)^k := by
  rw [show M.x^k = M.b ⟨k,hk⟩ from (M.basis_pow ⟨k,hk⟩).symm, move, Module.Basis.equiv_apply,
    Module.Basis.unitsSMul_apply, Units.smul_def, N.basis_pow]
  simp [Algebra.smul_def, mul_pow]

omit [NeZero n] in
lemma move_one (u : (ZMod n)ˣ) (he : 0 < e) : M.move N u 1 = 1 := by
  simpa using M.move_pow N u (k := 0) he

omit [NeZero n] in
lemma move_nat (u : (ZMod n)ˣ) (he : 0 < e) (k : ℕ) :
    M.move N u (k:A) = (k:B) := by
  simpa [nsmul_eq_mul, M.move_one N u he] using map_nsmul (M.move N u) k (1:A)

omit [NeZero n] in
lemma move_scalar (u : (ZMod n)ˣ) (he : 0 < e) (r : ZMod n) :
    M.move N u (algebraMap (ZMod n) A r) = algebraMap (ZMod n) B r := by
  simpa only [M.move_one N u he, Algebra.smul_def, mul_one] using map_smul (M.move N u) r (1:A)

include M in
lemma mod_mul {D : Type*} [CommRing D] (π : B →+* D)
    (F : A ≃ₗ[ZMod n] B) (y : B)
    (base : ∀ k, k < e → F (M.x^k) = y^k)
    (last : π (F (M.x^e)) = π (y^e)) :
    ∀ v w : A, π (F (v*w)) = π (F v) * π (F w) := by
  have step (w : A) : π (F (M.x*w)) = π y * π (F w) := by
    induction w using M.by_powers with
    | h k hk =>
      rw [base k hk, ← map_mul, ← pow_succ', ← pow_succ']
      rcases (Nat.succ_le_of_lt hk).eq_or_lt with h|h
      · change k+1 = e at h; rw [h]; exact last
      · rw [base _ h]
    | zero => simp
    | add x y hx hy => rw [mul_add, map_add, map_add, hx, hy, map_add, map_add, mul_add]
  have step' (k : ℕ) (w : A) : π (F (M.x^k*w)) = π (y^k) * π (F w) := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ', mul_assoc, step, ih, pow_succ', map_mul, mul_assoc]
  intro v w
  induction v using M.by_powers with
  | h k hk => rw [base k hk]; exact step' k w
  | zero => simp
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, map_add, add_mul]

end Model
end WildTrace
