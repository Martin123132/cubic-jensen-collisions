import ArcSix
import Measures

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K]
variable {v w : Arc K} {k m : ℕ}

lemma uniformFinite {z : ℕ → K → ℝ} (k : ℕ)
    (h : ∀ i ≤ k, ∃ M : ℝ, ∀ x, ‖x‖ ≤ 1 → z i x ≤ M) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ 1 → box k (fun i => z i x) ≤ M := by
  have H : ∀ i, ∃ M : ℝ, ∀ x, i ≤ k → ‖x‖ ≤ 1 → z i x ≤ M := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨M,m⟩ := h i hi
      exact ⟨M,fun x _ => m x⟩
    exact ⟨0,fun x he => (hi he).elim⟩
  choose M hm using H
  exact ⟨max 1 (box k M),lt_of_lt_of_le zero_lt_one (le_max_left ..),
    fun x h => boxLe fun i hi => (hm i x hi h).trans ((leBox M hi).trans (le_max_right ..))⟩

lemma pBound (p : K[X]) : ∃ M : ℝ, ∀ x : K, ‖x‖ ≤ 1 → ‖p.eval x‖ ≤ M := by
  obtain ⟨m,h⟩ := (isCompact_closedBall (0:K) 1).exists_bound_of_continuousOn p.continuousOn
  exact ⟨m,fun x hx => h x (by simpa [Metric.mem_closedBall] using hx)⟩

lemma Arc.bdd (v : Arc K) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ 1 → size (v.point x) ≤ M := by
  apply uniformFinite (z:=fun i x => ‖(v.point x).coeff i‖)
  intro i _
  simp only [Arc.input]
  exact pBound _

lemma DivRecord.bdd (h : DivRecord v w k m) :
    ∃ M : ℝ, 0 < M ∧ ∀ x, ‖x‖ ≤ 1 →
      noise k (v.point x) (w.point x) ≤ ‖x‖^m*M := by
  have g : ∀ i, ∃ q : K[X], i ≤ k →
      v.data.coeff (15-i)-w.data.coeff (15-i) = X^m*q := by
    intro i
    by_cases hi : i ≤ k
    · obtain ⟨q,hq⟩ := h i hi
      exact ⟨q,fun _ => hq⟩
    exact ⟨0,fun e => (hi e).elim⟩
  choose q hq using g
  obtain ⟨M,hm,hh⟩ := uniformFinite (z:=fun i x => ‖(q i).eval x‖) k (fun i _ => pBound _)
  refine ⟨M,hm,?_⟩
  intro x hx
  unfold noise
  apply boxLe
  intro i hi
  rw [Arc.output,Arc.output,← eval_sub,hq i hi,eval_mul,eval_pow,eval_X,norm_mul,norm_pow]
  exact mul_le_mul_of_nonneg_left ((leBox (fun i => ‖(q i).eval x‖) hi).trans (hh x hx)) (by positivity)

def Separated (v w : Arc K) := ∀ x : K, ‖x‖ ≤ dst (v.point x) (w.point x)

lemma separateB (v w : Arc K) {n : ℕ} (hn : 1 ≤ n) (hb : v.b-w.b = C (n:K)*X) :
    Separated v w := by
  intro x
  have l : ‖x‖ ≤ ‖(90:K)*(v.b.eval x-w.b.eval x)‖ := by
    rw [←eval_sub,hb,eval_mul,eval_C,eval_X,norm_mul,norm_mul]
    norm_num
    have hh : (1:ℝ) ≤ n := by exact_mod_cast hn
    nlinarith [norm_nonneg x,mul_le_mul_of_nonneg_right hh (norm_nonneg x)]
  have test (u y : K) : ‖x‖ ≤ gap (v.point x) (F (-100) u (w.b.eval x) y (w.d.eval x)) := by
    apply le_trans _ (sizeAt _ (by decide : 2 ≤ 6))
    rw [coeff_sub,Arc.point]
    refine l.trans (le_of_eq ?_)
    apply congrArg (fun z : K => ‖z‖)
    simp only [F,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X]
    norm_num
    ring
  unfold dst
  apply le_min
  · exact test _ _
  · unfold Arc.point; rw [Sextic.flip]; exact test _ _

lemma fiveSeparated : Separated (test5L K) (test5R K) :=
  separateB _ _ (by decide : 1 ≤ 16) (by simp [test5L,test5R,C_ofNat];ring)

lemma nineSeparated : Separated (test9L K) (test9R K) :=
  separateB _ _ (by decide : 1 ≤ 40) (by simp [test9L,test9R,C_ofNat];ring)
end S4
