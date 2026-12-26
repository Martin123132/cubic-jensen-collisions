import Points
import Assemble
import Pivots

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [Field K] [CharZero K]

/-- Finite heat exponential through order six, with heat X and spatial variable outermost. -/
def heat (p : K[X]) : K[X][X] :=
  p.map C + C (C (1/2 : K) * X) * ((derivative^[2]) p).map C +
    C (C (1/8 : K) * X^2) * ((derivative^[4]) p).map C +
    C (C (1/48 : K) * X^3) * ((derivative^[6]) p).map C

def record (p : K[X]) : K[X] :=
  C ((-4031078400000 : K)⁻¹) * (heat p).discr

theorem heat_F (t a b c d : K) :
    heat (F t a b c d) = F (X + C t) (C a) (C b) (C c) (C d) := by
  apply mul_left_cancel₀ (show (48 : K[X][X]) ≠ 0 by norm_num)
  have h2 : (48 : K[X][X]) * C (C (1/2 : K)) = 24 := by
    rw [← C_ofNat 48, ← map_mul, ← C_ofNat 48, ← map_mul]
    norm_num
    simp only [C_ofNat]
  have h8 : (48 : K[X][X]) * C (C (1/8 : K)) = 6 := by
    rw [← C_ofNat 48, ← map_mul, ← C_ofNat 48, ← map_mul]
    norm_num
    simp only [C_ofNat]
  have h48 : (48 : K[X][X]) * C (C (1/48 : K)) = 1 := by
    rw [← C_ofNat 48, ← map_mul, ← C_ofNat 48, ← map_mul]
    norm_num
  simp only [heat, map_mul, mul_add, ← mul_assoc, h2, h8, h48]
  simp only [F, Function.iterate_succ_apply', Function.iterate_zero_apply, derivative_add,
    derivative_C_mul, derivative_X_pow, derivative_X, derivative_C, Nat.reduceSub,
    pow_zero, derivative_one, derivative_zero, mul_zero]
  norm_num [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow,
    Polynomial.map_C, Polynomial.map_X]
  simp only [C_ofNat]
  ring

def rho (a b c d : K) : K[X] :=
  C (r0 a b c d) * X^15 +
  C (r1 a b c d) * X^14 +
  C (r2 a b c d) * X^13 +
  C (r3 a b c d) * X^12 +
  C (r4 a b c d) * X^11 +
  C (r5 a b c d) * X^10 +
  C (r6 a b c d) * X^9 +
  C (r7 a b c d) * X^8 +
  C (r8 a b c d) * X^7 +
  C (r9 a b c d) * X^6 +
  C (r10 a b c d) * X^5 +
  C (r11 a b c d) * X^4 +
  C (r12 a b c d) * X^3 +
  C (r13 a b c d) * X^2 +
  C (r14 a b c d) * X^1 +
  C (r15 a b c d) * X^0

theorem record_F (t a b c d : K) :
    record (F t a b c d) = (rho a b c d).comp (X + C t) := by
  rw [record, heat_F, finish _ _ _ _ _ (pivot1 t a b c d) (pivot2 t a b c d) (pivot3 t a b c d) (pivot4 t a b c d), f00]
  have h : C ((-4031078400000 : K)⁻¹) * (-4031078400000 : K[X]) = 1 := by
    rw [← C_ofNat, ← map_neg, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  rw [← neg_mul, ← mul_assoc, h, one_mul]
  simp only [rho, add_comp, mul_comp, C_comp, pow_comp, X_comp]
  simp only [recVal,
    r0, r1, r2, r3, r4, r5, r6, r7, r8, r9, r10, r11, r12, r13, r14, r15,
    map_mul, map_add, map_sub, map_neg, map_ofNat, map_zero, map_one, map_pow]

end Sextic
