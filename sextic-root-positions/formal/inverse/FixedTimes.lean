import Restrictions

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- Actual collision times after the common even dilation. -/
def labelled (Y : Charts) (h : ℝ) (i : Label) : ℂ :=
  (factor h : ℂ)^2 * Y.times (h:ℂ) i

theorem factor_balance (h : ℝ) :
    (factor h:ℂ)^2 * (1 + 12*(h:ℂ)^2) = 36 := by
  have e : (factor h)^2 * (1+12*h^2) = 36 := by
    rw [factor_sq,div_mul_cancel₀ _ (by positivity)]
  exact_mod_cast e

theorem priced (Y : Charts) (i : Label) :
    ∃ E : ℝ → ℂ, ContinuousAt E 0 ∧ ∀ h,
      labelled Y h i - labelled Y (-h) i =
        36 * price i * (h:ℂ)^5 + (h:ℂ)^7 * E h := by
  obtain ⟨r,⟨U,hU,dr⟩,e⟩ := Y.seventh i
  refine ⟨fun h => (factor h:ℂ)^2 * (r (h:ℂ) - 12*price i),?_,?_⟩
  · have c : ContinuousAt factor 0 := by
      unfold factor
      exact continuousAt_const.div (by fun_prop) (by norm_num)
    have rc : ContinuousAt r ((0:ℝ):ℂ) := by
      simpa using (dr.differentiableAt hU).continuousAt
    exact ((Complex.continuous_ofReal.continuousAt.comp c).pow 2).mul
      ((rc.comp Complex.continuous_ofReal.continuousAt).sub continuousAt_const)
  intro h
  rw [labelled,labelled,factor_even,Complex.ofReal_neg,← mul_sub,e]
  linear_combination price i * (h:ℂ)^5 * factor_balance h

theorem labels_correct (Y : Charts) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      listOf (labelled Y h) = events (lift (source h)) ∧
      listOf (labelled Y (-h)) = events (lift (source (-h))) ∧
      T h = ‖labelled Y h - labelled Y (-h)‖ ∧
      ∀ i j, i ≠ j → T h < dist (labelled Y h i) (labelled Y (-h) j) := by
  filter_upwards [approach.eventually Y.exhaust,(neg_near.comp approach).eventually Y.exhaust,
    approach.eventually Y.best] with h lhs rhs best
  have eq : labelled Y h - labelled Y (-h) =
      (factor h:ℂ)^2 • (Y.times (h:ℂ) - Y.times (-(h:ℂ))) := by
    funext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,labelled,factor_even,Complex.ofReal_neg,mul_sub]
  refine ⟨?_,?_,?_,?_⟩
  · rw [lift_source,preserved,← lhs.1,listOf,listOf,Multiset.map_map]
    rfl
  · simp only [Function.comp_apply] at rhs
    rw [lift_other,preserved,← rhs.1,listOf,listOf,Multiset.map_map]
    unfold labelled
    rw [factor_even,Complex.ofReal_neg]
    rfl
  · rw [T_eq,best.1,eq,norm_smul,norm_pow,factor_norm]
    rfl
  intro i j ne
  rw [T_eq,labelled,labelled,factor_even,Complex.ofReal_neg,dist_eq_norm_sub,
    ← mul_sub,norm_mul,norm_pow,factor_norm,← dist_eq_norm_sub]
  exact mul_lt_mul_of_pos_left (best.2 i j ne) (pow_pos (factor_pos h) _)

end Slice
