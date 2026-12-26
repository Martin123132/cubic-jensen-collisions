import SixBridge
import Prices
import CoprimeRows

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


set_option maxHeartbeats 8000000

theorem left_record : (symbolic (seed 6 1 0)).discr = leftD := by
  rw [exact_six]
  apply Polynomial.funext
  intro t
  simp only [Sextic.rho,leftD,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_neg,eval_ofNat]
  norm_num [Sextic.r0,Sextic.r1,Sextic.r2,Sextic.r3,Sextic.r4,Sextic.r5,Sextic.r6,Sextic.r7,Sextic.r8,Sextic.r9,Sextic.r10,Sextic.r11,Sextic.r12,Sextic.r13,Sextic.r14,Sextic.r15]
  ring

theorem right_record : (symbolic (seed 6 1 1)).discr = rightD := by
  rw [exact_six]
  apply Polynomial.funext
  intro t
  simp only [Sextic.rho,rightD,eval_add,eval_mul,eval_pow,eval_C,eval_X,eval_neg,eval_ofNat]
  norm_num [Sextic.r0,Sextic.r1,Sextic.r2,Sextic.r3,Sextic.r4,Sextic.r5,Sextic.r6,Sextic.r7,Sextic.r8,Sextic.r9,Sextic.r10,Sextic.r11,Sextic.r12,Sextic.r13,Sextic.r14,Sextic.r15]
  ring

theorem six_apart : Apart (times (seed 6 1 0)) (times (seed 6 1 1)) := by
  rw [times,times,left_record,right_record]
  intro x u v
  have h : leftD.eval x = 0 := (isRoot_of_mem_roots u)
  have k : rightD.eval x = 0 := (isRoot_of_mem_roots v)
  obtain ⟨A,B,e⟩ := apart
  have he := congrArg (eval x) e
  simp [h,k] at he

theorem six_simple {h : ℝ} (hp : 0 < h) :
    (times (input 6 1 0 h)).Nodup ∧ (times (input 6 1 1 h)).Nodup := by
  rw [times_input (by decide) _ _ hp,times_input (by decide) _ _ hp,
    times,times,left_record,right_record]
  exact ⟨Multiset.Nodup.map (clock_inj hp) (nodup_roots left_simple),
    Multiset.Nodup.map (clock_inj hp) (nodup_roots right_simple)⟩

end Sharp
