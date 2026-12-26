import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.Banach
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

import Mathlib.Analysis.Complex.AbsMax
import Mathlib.Tactic.FunProp

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- The simple-root implicit function, adapted from the frozen R2 local chart. -/
theorem implicit_root {f : ℂ → ℂ → ℂ} {a b : ℂ}
    (cf : ContDiff ℂ 1 (fun x : ℂ × ℂ => f x.1 x.2))
    (ha : f 0 a = 0) (hd : HasDerivAt (f 0) b a) (hb : b ≠ 0) :
    ∃ z : ℂ → ℂ, z 0 = a ∧ ContDiffAt ℂ 1 z 0 ∧ ∀ᶠ h in 𝓝 0, f h (z h) = 0 := by
  let F : ℂ × ℂ → ℂ := fun x => f x.1 x.2
  have cd : ContDiffAt ℂ 1 F (0,a) := cf.contDiffAt
  let L := fderiv ℂ F (0,a) ∘L ContinuousLinearMap.inr ℂ ℂ ℂ
  have hi : Function.Injective L.toLinearMap := by
    suffices hin : ∀ x, L x = 0 → x = 0 by
      intro x y e
      apply sub_eq_zero.mp
      apply hin
      rw [map_sub]; exact sub_eq_zero.mpr e
    intro x hx
    have hv : HasDerivAt (fun z : ℂ => a+z*x) x 0 := by
      simpa using (((hasDerivAt_id' (0:ℂ)).mul_const x).const_add a)
    have hv' : HasDerivAt (fun z : ℂ => ((0:ℂ),a+z*x)) (0,x) 0 := by
      simpa using (((hasDerivAt_const (0:ℂ) (0:ℂ)).hasFDerivAt.prodMk hv.hasFDerivAt).hasDerivAt)
    have h := (cd.differentiableAt (by decide)).hasFDerivAt.comp_hasDerivAt_of_eq 0 hv' (by simp)
    change fderiv ℂ F (0,a) (0,x) = 0 at hx
    rw [hx] at h
    have d : HasDerivAt (f 0) b (a+0*x) := by simpa using hd
    exact (mul_eq_zero.mp ((d.comp 0 hv).unique h)).resolve_left hb
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  have inv : L.IsInvertible :=
    ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩
  have ne : (1 : WithTop ℕ∞) ≠ 0 := by decide
  refine ⟨cd.implicitFunction ne inv, cd.implicitFunction_apply_self ne inv,
    cd.contDiffAt_implicitFunction ne inv, ?_⟩
  exact (cd.eventually_apply_implicitFunction ne inv).mono fun _ h => h.trans ha


end Nearby
