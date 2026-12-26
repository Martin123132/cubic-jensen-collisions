import Observations
import Lower

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- Project the tall differential back by a fixed linear left inverse.
This makes no continuous choice of a nonzero minor as x varies. -/
theorem injective_lower {m : ℕ} {f : Source → Fin m → ℂ} {x : Source}
    (h : ContDiffAt ℂ 1 f x) (hi : Function.Injective (fderiv ℂ f x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist y z ≤ K * dist (f y) (f z) := by
  obtain ⟨L,hL⟩ := (fderiv ℂ f x).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr hi)
  let P := L.toContinuousLinearMap
  have hinj : Function.Injective (fderiv ℂ (P ∘ f) x) := by
    rw [fderiv_comp x P.differentiableAt (h.differentiableAt (by decide)),P.hasFDerivAt.fderiv]
    intro u v he
    change L.comp (fderiv ℂ f x).toLinearMap u = L.comp (fderiv ℂ f x).toLinearMap v at he
    rw [hL] at he
    exact he
  obtain ⟨C,hC,U,hU,le⟩ := lower (P.contDiff.contDiffAt.comp x h) hinj
  refine ⟨C * ‖P‖,mul_nonneg hC (norm_nonneg _),U,hU,?_⟩
  intro y hy z hz
  apply (le y hy z hz).trans
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (P.lipschitzWith.dist_le_mul _ _) hC

end Rank
end Timing
