import Family

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- One spatial dilation, with the four original weights. -/
def dilate (r : ℝ) (x : Source) : Source :=
  ((r:ℂ)^3*x.1,(r:ℂ)^4*x.2.1,(r:ℂ)^5*x.2.2.1,(r:ℂ)^6*x.2.2.2)

theorem cancel_dilation {r : ℝ} (hr : r ≠ 0) (x : Source) :
    dilate r⁻¹ (dilate r x) = x := by
  have h := Complex.ofReal_ne_zero.mpr hr
  simp only [dilate, Complex.ofReal_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀
    (pow_ne_zero _ h),one_mul]

theorem dilate_zero (r : ℝ) : dilate r 0 = 0 := by simp [dilate]

open Sextic

theorem spatial_scaling (r : ℝ) (x : Source) (z : ℂ) :
    let y := dilate r x
    (F 0 y.1 y.2.1 y.2.2.1 y.2.2.2).eval (r*z) =
      (r:ℂ)^6 * (F 0 x.1 x.2.1 x.2.2.1 x.2.2.2).eval z := by
  simp only [dilate,F,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

/-- Homogeneity checked row by row in the genuine discriminant. -/
theorem record_scaling (r : ℝ) (x : Source) (z : ℂ) :
    (sample (dilate r x)).eval ((r:ℂ)^2*z) = (r:ℂ)^30 * (sample x).eval z := by
  rcases x with ⟨a,b,c,d⟩
  have e0 : r0 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^0 * r0 a b c d := by unfold r0; ring
  have e1 : r1 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^2 * r1 a b c d := by unfold r1; ring
  have e2 : r2 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^4 * r2 a b c d := by unfold r2; ring
  have e3 : r3 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^6 * r3 a b c d := by unfold r3; ring
  have e4 : r4 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^8 * r4 a b c d := by unfold r4; ring
  have e5 : r5 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^10 * r5 a b c d := by unfold r5; ring
  have e6 : r6 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^12 * r6 a b c d := by unfold r6; ring
  have e7 : r7 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^14 * r7 a b c d := by unfold r7; ring
  have e8 : r8 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^16 * r8 a b c d := by unfold r8; ring
  have e9 : r9 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^18 * r9 a b c d := by unfold r9; ring
  have e10 : r10 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^20 * r10 a b c d := by unfold r10; ring
  have e11 : r11 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^22 * r11 a b c d := by unfold r11; ring
  have e12 : r12 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^24 * r12 a b c d := by unfold r12; ring
  have e13 : r13 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^26 * r13 a b c d := by unfold r13; ring
  have e14 : r14 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^28 * r14 a b c d := by unfold r14; ring
  have e15 : r15 ((r:ℂ)^3*a) ((r:ℂ)^4*b) ((r:ℂ)^5*c) ((r:ℂ)^6*d) =
      (r:ℂ)^30 * r15 a b c d := by unfold r15; ring
  simp only [sample_eq,dilate,rho,eval_add,eval_mul,eval_pow,eval_C,eval_X,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
  ring

end Global
end Timing
