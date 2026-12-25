import Observations

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500
open Sextic

/-- Pure fifth coordinate, varied in b. Check all sixteen entries, not just row twelve. -/
theorem pure_polynomial (c : ℂ) (i : Fin 16) :
    ∃ p : ℂ[X], (∀ z, row i.val (0,z,c,0) = p.eval z) ∧
      p.derivative.eval 0 = if i.val = 12 then 12960*c^4 else 0 := by
  fin_cases i
  · refine ⟨r0 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 0 _ = _
      rw [read0]
      simp [r0]
    · norm_num [r0,derivative_mul,derivative_pow]
  · refine ⟨r1 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 1 _ = _
      rw [read1]
      simp [r1]
    · norm_num [r1,derivative_mul,derivative_pow]
  · refine ⟨r2 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 2 _ = _
      rw [read2]
      simp [r2]
    · norm_num [r2,derivative_mul,derivative_pow]
  · refine ⟨r3 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 3 _ = _
      rw [read3]
      simp [r3]
    · norm_num [r3,derivative_mul,derivative_pow]
  · refine ⟨r4 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 4 _ = _
      rw [read4]
      simp [r4]
    · norm_num [r4,derivative_mul,derivative_pow]
  · refine ⟨r5 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 5 _ = _
      rw [read5]
      simp [r5]
    · norm_num [r5,derivative_mul,derivative_pow]
  · refine ⟨r6 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 6 _ = _
      rw [read6]
      simp [r6]
    · norm_num [r6,derivative_mul,derivative_pow]
  · refine ⟨r7 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 7 _ = _
      rw [read7]
      simp [r7]
    · norm_num [r7,derivative_mul,derivative_pow]
  · refine ⟨r8 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 8 _ = _
      rw [read8]
      simp [r8]
    · norm_num [r8,derivative_mul,derivative_pow]
  · refine ⟨r9 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 9 _ = _
      rw [read9]
      simp [r9]
    · norm_num [r9,derivative_mul,derivative_pow]
  · refine ⟨r10 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 10 _ = _
      rw [read10]
      simp [r10]
    · norm_num [r10,derivative_mul,derivative_pow]
  · refine ⟨r11 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 11 _ = _
      rw [read11]
      simp [r11]
    · norm_num [r11,derivative_mul,derivative_pow]
  · refine ⟨r12 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 12 _ = _
      rw [read12]
      simp [r12]
    · norm_num [r12,derivative_mul,derivative_pow]
  · refine ⟨r13 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 13 _ = _
      rw [read13]
      simp [r13]
    · norm_num [r13,derivative_mul,derivative_pow]
  · refine ⟨r14 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 14 _ = _
      rw [read14]
      simp [r14]
    · norm_num [r14,derivative_mul,derivative_pow]
  · refine ⟨r15 0 X (C c) 0,?_,?_⟩
    · intro z
      change row 15 _ = _
      rw [read15]
      simp [r15]
    · norm_num [r15,derivative_mul,derivative_pow]

theorem pure_response (c u : ℂ) (i : Fin 16) :
    fderiv ℂ (row i.val) (0,0,c,0) (0,u,0,0) =
      if i.val = 12 then 12960*c^4*u else 0 := by
  obtain ⟨p,hp,h0⟩ := pure_polynomial c i
  have line := ((smooth_row i.val i.isLt).differentiable (by decide) (0,0,c,0)).hasFDerivAt
  have dh := line.comp_hasDerivAt_of_eq 0 (ray ((0,0,c,0) : Source) (0,u,0,0)) (by simp)
  have pp : HasDerivAt (fun z => p.eval (z*u)) (p.derivative.eval 0 * u) 0 := by
      have h := (p.hasDerivAt (0*u)).comp 0 ((hasDerivAt_id' (0:ℂ)).mul_const u)
      simpa [Function.comp_def] using h
  have e : row i.val ∘ (fun z : ℂ => (0,0,c,0) + z • ((0,u,0,0) : Source)) =
      (fun z => p.eval (z*u)) := by
    funext z
    simpa [smul_eq_mul] using hp (z*u)
  rw [e] at dh
  rw [dh.unique pp,h0]
  split <;> simp

theorem pure_blind11 (c u : ℂ) : Blind 11 (0,0,c,0) (0,u,0,0) := by
  intro j hj
  have h := pure_response c u ⟨j,by omega⟩
  simpa [show j ≠ 12 by omega] using h

theorem pure_b_visible (c : ℂ) (hc : c ≠ 0) :
    fderiv ℂ (row 12) (0,0,c,0) (0,1,0,0) ≠ 0 := by
  rw [pure_response c 1 ⟨12,by decide⟩,ite_eq_left rfl]
  exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 4 hc)) one_ne_zero


end Rank
end Timing
