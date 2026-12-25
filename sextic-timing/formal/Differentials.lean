import Branch
import Closure
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

namespace Branch

variable {b d : ℂ} {p : Probe b d} (g : Branch p)

def mean (q : Source) := centre (g.pair q)
def split (q : Source) := gap (g.pair q)

theorem smoothMean : ContDiffAt ℂ 1 g.mean (base b d) :=
  (g.pair_smooth.fst.add g.pair_smooth.snd).div_const _

theorem smoothSplit : ContDiffAt ℂ 1 g.split (base b d) :=
  (g.pair_smooth.fst.sub g.pair_smooth.snd).div_const _

theorem other_ray (v : Source) :
    HasDerivAt (fun z => (g.root (mirror (ray b d v z))).2) (g.J (mirror v)) 0 := by
  have e : ∀ z, mirror (ray b d v z) = ray b d (mirror v) z := by
    intro z; simp [ray,mirror]
  simp_rw [e]
  exact g.time_ray (mirror v)

theorem mean_ray (v : Source) :
    HasDerivAt (g.mean ∘ ray b d v) (p.sDot v.2.1 v.2.2.2) 0 := by
  rw [← (g.signed v).1]
  exact ((g.time_ray v).add (g.other_ray v)).div_const _

theorem split_ray (v : Source) :
    HasDerivAt (g.split ∘ ray b d v) (p.zDot v.1 v.2.2.1) 0 := by
  rw [← (g.signed v).2]
  exact ((g.time_ray v).sub (g.other_ray v)).div_const _

theorem dMean (v : Source) :
    fderiv ℂ g.mean (base b d) v = p.sDot v.2.1 v.2.2.2 := by
  have h := (g.smoothMean.differentiableAt (by decide)).hasFDerivAt
  exact (h.comp_hasDerivAt_of_eq 0 (ray_deriv b d v) (ray_zero b d v).symm).unique
    (g.mean_ray v)

theorem dSplit (v : Source) :
    fderiv ℂ g.split (base b d) v = p.zDot v.1 v.2.2.1 := by
  have h := (g.smoothSplit.differentiableAt (by decide)).hasFDerivAt
  exact (h.comp_hasDerivAt_of_eq 0 (ray_deriv b d v) (ray_zero b d v).symm).unique
    (g.split_ray v)

theorem frequent_separation :
    ∀ᶠ q in 𝓝 (base b d), ∃ᶠ y in 𝓝 q, (g.pair y).1 ≠ (g.pair y).2 := by
  have hz : fderiv ℂ g.split (base b d) ≠ 0 := by
    intro h
    have h₁ := g.dSplit (0,0,1,0)
    rw [h] at h₁
    exact p.zDot_c h₁.symm
  filter_upwards [(g.smoothSplit.continuousAt_fderiv (by decide)).eventually
    (eventually_ne_nhds hz)] with q hq
  by_contra bad
  have h : ∀ᶠ y in 𝓝 q, (g.pair y).1 = (g.pair y).2 := by simpa using bad
  have eq : g.split =ᶠ[𝓝 q] fun _ => (0:ℂ) := by
    filter_upwards [h] with y hy
    simp [split,gap,hy]
  apply hq
  exact ((hasFDerivAt_const (𝕜 := ℂ) (0:ℂ) q).congr_of_eventuallyEq eq).fderiv

end Branch
end Timing
