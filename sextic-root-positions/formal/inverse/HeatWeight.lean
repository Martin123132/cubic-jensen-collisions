import ActualRecord
import Mathlib.RingTheory.Polynomial.ScaleRoots

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

set_option maxHeartbeats 5500000

/-- Scaling the roots preserves monicity, degree and the zero centroid. -/
theorem scale_sext {K : Type} [Field K] {p : K[X]} (hp : Sext p) (r : K) :
    Sext (p.scaleRoots r) := by
  exact ⟨(monic_scaleRoots_iff _).mpr hp.1, (natDegree_scaleRoots _ _).trans hp.2.1,
    by rw [coeff_scaleRoots,hp.2.2,zero_mul]⟩

theorem chart_scale {r : ℂ} (hr : r ≠ 0) (t a b c d : ℂ) :
    (F t a b c d).scaleRoots r = F (r^2*t) (r^3*a) (r^4*b) (r^5*c) (r^6*d) := by
  apply Polynomial.funext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, r*x = y := ⟨y/r, by field_simp⟩
  rw [scaleRoots_eval_mul,(sext_F ..).2.1]
  simp only [F,eval_add,eval_mul,eval_pow,eval_C,eval_X]
  ring

/-- Homogeneity in the translated heat coordinate; cf. T5 Dilation. -/
theorem rows_scale (r a b c d z : ℂ) :
    (rho (r^3*a) (r^4*b) (r^5*c) (r^6*d)).eval (r^2*z) =
      r^30 * (rho a b c d).eval z := by
  have e0 : r0 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^0 * r0 a b c d := by unfold r0; ring
  have e1 : r1 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^2 * r1 a b c d := by unfold r1; ring
  have e2 : r2 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^4 * r2 a b c d := by unfold r2; ring
  have e3 : r3 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^6 * r3 a b c d := by unfold r3; ring
  have e4 : r4 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^8 * r4 a b c d := by unfold r4; ring
  have e5 : r5 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^10 * r5 a b c d := by unfold r5; ring
  have e6 : r6 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^12 * r6 a b c d := by unfold r6; ring
  have e7 : r7 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^14 * r7 a b c d := by unfold r7; ring
  have e8 : r8 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^16 * r8 a b c d := by unfold r8; ring
  have e9 : r9 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^18 * r9 a b c d := by unfold r9; ring
  have e10 : r10 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^20 * r10 a b c d := by unfold r10; ring
  have e11 : r11 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^22 * r11 a b c d := by unfold r11; ring
  have e12 : r12 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^24 * r12 a b c d := by unfold r12; ring
  have e13 : r13 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^26 * r13 a b c d := by unfold r13; ring
  have e14 : r14 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^28 * r14 a b c d := by unfold r14; ring
  have e15 : r15 (r^3*a) (r^4*b) (r^5*c) (r^6*d) = r^30 * r15 a b c d := by unfold r15; ring
  simp only [rho,eval_add,eval_mul,eval_pow,eval_C,eval_X,
    e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11,e12,e13,e14,e15]
  ring

theorem scale_record {p : ℂ[X]} (hp : Sext p) {r : ℂ} (hr : r ≠ 0) :
    record (p.scaleRoots r) = (record p).scaleRoots (r^2) := by
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hp
  apply Polynomial.funext
  intro y
  obtain ⟨z,rfl⟩ : ∃ z, r^2*z = y := ⟨y/r^2, by field_simp⟩
  rw [scaleRoots_eval_mul,(record_monic hp).2,chart_scale hr,record_F,record_F,
    eval_comp,eval_comp,eval_add,eval_add,eval_X,eval_X,eval_C,eval_C,← mul_add,rows_scale]
  ring

def events (p : ℂ[X]) : Multiset ℂ := (heat p).discr.roots

theorem event_eq (p : ℂ[X]) : events p = (record p).roots := by
  rw [events,record,roots_C_mul _ (by norm_num)]

theorem event_card {p : ℂ[X]} (hp : Sext p) : (events p).card = 15 := by
  rw [event_eq,← (IsAlgClosed.splits _).natDegree_eq_card_roots,(record_monic hp).2]

/-- All fifteen, including repetitions, in the original clock. -/
theorem event_scale {p : ℂ[X]} (hp : Sext p) {r : ℂ} (hr : r ≠ 0) :
    events (p.scaleRoots r) = (events p).map (r^2 * ·) := by
  rw [event_eq,event_eq,scale_record hp hr, roots_scaleRoots _ (isUnit_iff_ne_zero.mpr (pow_ne_zero 2 hr))]

end Slice
