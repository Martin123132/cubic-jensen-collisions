import Implicit
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

theorem lower {f : Source → Source} {x : Source} (h : ContDiffAt ℂ 1 f x)
    (inj : Function.Injective (fderiv ℂ f x)) :
    ∃ K : ℝ, 0 ≤ K ∧ ∃ s ∈ 𝓝 x,
      ∀ y ∈ s, ∀ z ∈ s, dist y z ≤ K * dist (f y) (f z) := by
  have inv : (fderiv ℂ f x).IsInvertible :=
    invert _ (fun y hy => inj (hy.trans (map_zero _).symm))
  obtain ⟨A,hA⟩ := inv
  have dh := h.hasStrictFDerivAt (by decide)
  rw [← hA] at dh
  obtain ⟨s,hs,op,ha⟩ := dh.approximates_deriv_on_open_nhds
  have hc := ha.antilipschitz (A.subsingleton_or_nnnorm_symm_pos.imp id
    (fun hu => NNReal.half_lt_self (inv_pos.mpr hu).ne'))
  refine ⟨_,?_,s,op.mem_nhds hs,fun y hy z hz =>
    hc.le_mul_dist ⟨y,hy⟩ ⟨z,hz⟩⟩
  positivity

end Timing
