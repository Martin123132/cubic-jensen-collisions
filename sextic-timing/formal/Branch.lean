import Implicit
import Directions
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

variable {b d : ℂ}

/-- A single local contact. The opposite label will be obtained by an actual reflection. -/
structure Branch (p : Probe b d) where
  root : Source → Pair
  smooth : ContDiffAt ℂ 1 root (base b d)
  here : root (base b d) = (p.x,p.t)
  solves : ∀ᶠ q in 𝓝 (base b d), eqs (q,root q) = 0

theorem branch_at (p : Probe b d) : Nonempty (Branch p) := by
  have cd : ContDiffAt ℂ 1 eqs p.atProbe := smooth_eqs.contDiffAt
  have h : (1 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨⟨cd.implicitFunction h p.vertical,cd.contDiffAt_implicitFunction h p.vertical,
    cd.implicitFunction_apply_self h p.vertical,?_⟩⟩
  exact (cd.eventually_apply_implicitFunction h p.vertical).mono fun _ hq => hq.trans p.zero

theorem mirror_base (b d : ℂ) : mirror (base b d) = base b d := by simp [mirror,base]

theorem smooth_mirror : ContDiff ℂ 1 mirror := by unfold mirror; fun_prop

theorem mirror_near (b d : ℂ) : Tendsto mirror (𝓝 (base b d)) (𝓝 (base b d)) := by
  simpa only [mirror_base] using smooth_mirror.continuous.tendsto (base b d)

namespace Branch
variable {p : Probe b d} (g : Branch p)

def pair (q : Source) : Pair := ((g.root q).2,(g.root (mirror q)).2)

theorem swapped (s : Bool) (q : Source) : g.pair (act s q) = reflect s (g.pair q) := by
  cases s
  · rfl
  · simp [act,pair,mirror_involutive,reflect]

theorem pair_here : g.pair (base b d) = (p.t,p.t) := by
  rw [pair,mirror_base,g.here]

theorem pair_smooth : ContDiffAt ℂ 1 g.pair (base b d) := by
  have hu : ContDiffAt ℂ 1 g.root (mirror (base b d)) := by rw [mirror_base]; exact g.smooth
  have hm := hu.comp (base b d) smooth_mirror.contDiffAt
  exact g.smooth.snd.prodMk hm.snd

theorem pair_roots :
    ∀ᶠ q in 𝓝 (base b d), (g.pair q).1 ∈ (sample q).roots ∧
      (g.pair q).2 ∈ (sample q).roots := by
  filter_upwards [g.solves,(mirror_near b d).eventually g.solves] with q h h'
  refine ⟨contact_time (x := (g.root q).1) h,?_⟩
  have z := refl_contact (q := mirror q) (x := (g.root (mirror q)).1)
    (t := (g.root (mirror q)).2) h'
  rw [mirror_involutive] at z
  exact contact_time z

def ray (b d : ℂ) (v : Source) (z : ℂ) : Source :=
  (0+z*v.1,b+z*v.2.1,0+z*v.2.2.1,d+z*v.2.2.2)

theorem ray_zero (b d : ℂ) (v : Source) : ray b d v 0 = base b d := by simp [ray,base]

theorem ray_deriv (b d : ℂ) (v : Source) : HasDerivAt (ray b d v) v 0 :=
  combine (affine 0 _) (combine (affine b _) (combine (affine 0 _) (affine d _)))

def J (v : Source) := (fderiv ℂ g.root (base b d) v).2

theorem time_ray (v : Source) :
    HasDerivAt (fun z => (g.root (ray b d v z)).2) (g.J v) 0 := by
  have h := (g.smooth.differentiableAt (by decide)).hasFDerivAt.snd
  exact h.comp_hasDerivAt_of_eq 0 (ray_deriv b d v) (ray_zero b d v).symm

theorem value_ray (v : Source) :
    p.D * g.J v + p.evenRow v.2.1 v.2.2.2 + p.x * p.oddRow v.1 v.2.2.1 = 0 := by
  have h := (g.smooth.differentiableAt (by decide)).hasFDerivAt.fst
  have hx := h.comp_hasDerivAt_of_eq 0 (ray_deriv b d v) (ray_zero b d v).symm
  apply p.velocity hx (g.time_ray v) (affine 0 _) (affine b _) (affine 0 _) (affine d _)
  · simp [ray_zero,g.here]
  · simp [ray_zero,g.here]
  · simp
  · simp
  · simp
  · simp
  · have hq := (ray_deriv b d v).continuousAt.tendsto
    rw [ray_zero] at hq
    filter_upwards [hq.eventually g.solves] with z hz
    exact congrArg Prod.fst hz

theorem signed (v : Source) :
    (g.J v + g.J (mirror v))/2 = p.sDot v.2.1 v.2.2.2 ∧
    (g.J v - g.J (mirror v))/2 = p.zDot v.1 v.2.2.1 := by
  apply p.slopes (g.value_ray v)
  have h := g.value_ray (mirror v)
  simp only [mirror,Probe.flip,Probe.L,Probe.M,Probe.evenRow,Probe.oddRow,Probe.D,
    neg_sq,mul_neg,← neg_add] at h ⊢
  linear_combination h

end Branch
end Timing
