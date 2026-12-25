import Family
import Mathlib.FieldTheory.Separable

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Sharp
open Sextic
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- Record in the pure fifth coordinate, with w = c^2. -/
def quint (z w : ℂ[X]) := z^15 + 72*w*z^10 + 432*w^2*z^5 - 6912*w^3

def quintSlope (z w : ℂ[X]) := 15*z^14 + 720*w*z^9 + 2160*w^2*z^4

theorem fifth_record (t c : ℂ) :
    record (F t 0 0 c 0) = quint (X+C t) (C c ^ 2) := by
  rw [record_F]
  simp [rho,quint,r0,r1,r2,r3,r4,r5,r6,r7,r8,r9,r10,r11,r12,r13,r14,r15]
  simp only [C_ofNat]
  ring

theorem quint_derivative (t c : ℂ) :
    derivative (quint (X+C t) (C c ^ 2)) = quintSlope (X+C t) (C c ^ 2) := by
  have h : quint (X+C t) (C c ^ 2) =
      (quint X (C c ^ 2)).comp (X+C t) := by
    simp [quint,add_comp,sub_comp,mul_comp,pow_comp]
  rw [h,derivative_comp]
  unfold quint quintSlope
  simp only [derivative_add,derivative_sub,derivative_mul,derivative_X,derivative_C,
    derivative_ofNat,derivative_pow,add_comp,sub_comp,mul_comp,pow_comp,X_comp,C_comp,
    ofNat_comp,zero_comp,one_comp]
  norm_num
  simp only [C_ofNat]
  ring

/-- No restriction on the shift or the value of z. -/
theorem short_identity (z w : ℂ[X]) :
    (-540*w-15*z^5)*quint z w + ((60*w+z^5)*z)*quintSlope z w = 3732480*w^4 := by
  unfold quint quintSlope
  ring

theorem fifth_separable (t c : ℂ) (hc : c ≠ 0) :
    (record (F t 0 0 c 0)).Separable := by
  let z := X+C t
  let w := C c ^ 2
  let s : ℂ[X] := C ((3732480*c^8)⁻¹)
  have hn : (3732480 : ℂ)*c^8 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ hc)
  have unit : s * (3732480*w^4) = 1 := by
    have h : (3732480 : ℂ[X])*w^4 = C (3732480*c^8) := by
      rw [map_mul,C_ofNat,map_pow]
      unfold w
      ring
    rw [h]
    exact (map_mul C _ _).symm.trans (by rw [inv_mul_cancel₀ hn,map_one])
  rw [fifth_record,separable_def',quint_derivative]
  refine ⟨s*(-540*w-15*z^5),s*((60*w+z^5)*z),?_⟩
  change s * _ * quint z w + s * _ * quintSlope z w = 1
  rw [mul_assoc,mul_assoc s _ (quintSlope z w),← mul_add,short_identity,unit]

theorem fifteen (t c : ℂ) (hc : c ≠ 0) :
    let R := record (F t 0 0 c 0)
    R.roots.card = 15 ∧ R.roots.Nodup ∧ Squarefree R := by
  have h := fifth_separable t c hc
  exact ⟨(IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans
    (record_monic (sext_F ..)).2, nodup_roots h, h.squarefree⟩

end Sharp
end Timing
