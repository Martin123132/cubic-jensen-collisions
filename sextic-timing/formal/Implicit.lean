import Contact
import Variation
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Normed.Operator.Banach

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology
variable {b d : ℂ}

abbrev base (b d : ℂ) : Source := (0,b,0,d)

theorem smooth_eqs : ContDiff ℂ 1 eqs := by
  unfold eqs
  simp [spatialPoly,Sextic.F,derivative_mul,derivative_pow]
  fun_prop

theorem combine {E F : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [NormedAddCommGroup F] [NormedSpace ℂ F] {f : ℂ → E} {g : ℂ → F} {x : E} {y : F}
    (h : HasDerivAt f x 0) (k : HasDerivAt g y 0) :
    HasDerivAt (fun z => (f z,g z)) (x,y) 0 := by
  simpa using (h.hasFDerivAt.prodMk k.hasFDerivAt).hasDerivAt

theorem affine (a s : ℂ) : HasDerivAt (fun z => a + z*s) s 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).mul_const s).const_add a)

theorem invert {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
    (L : E →L[ℂ] E) (h : ∀ x, L x = 0 → x = 0) : L.IsInvertible := by
  have hi : Function.Injective L.toLinearMap := by
    intro x y he
    apply sub_eq_zero.mp
    apply h
    rw [map_sub]; exact sub_eq_zero.mpr he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hi
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi,hs⟩).toContinuousLinearEquiv,rfl⟩

namespace Probe

def atProbe (p : Probe b d) : Source × Pair := (base b d,p.x,p.t)

theorem zero (p : Probe b d) : eqs p.atProbe = 0 :=
  Prod.ext p.spatial.1 p.spatial.2.1

theorem vertical (p : Probe b d) :
    (fderiv ℂ eqs p.atProbe ∘L ContinuousLinearMap.inr ℂ Source Pair).IsInvertible := by
  apply invert
  rintro ⟨X,T⟩ h
  change fderiv ℂ eqs p.atProbe (0,X,T) = 0 at h
  have deriv := (smooth_eqs.differentiable (by decide) p.atProbe).hasFDerivAt
  have along := deriv.comp_hasDerivAt_of_eq 0
    (combine (hasDerivAt_const (0:ℂ) (base b d)) (combine (affine p.x X) (affine p.t T)))
    (by simp [atProbe])
  rw [h] at along
  have fst := along.hasFDerivAt.fst.hasDerivAt
  have e := p.variation (affine p.x X) (affine p.t T)
    (hasDerivAt_const 0 0) (hasDerivAt_const 0 b) (hasDerivAt_const 0 0)
    (hasDerivAt_const 0 d) (by simp) (by simp) rfl rfl rfl rfl (by simp at fst; exact fst)
  simp only [evenRow,oddRow,mul_zero,add_zero] at e
  have ht := (mul_eq_zero.mp e).resolve_left p.D_ne
  subst T
  have snd := along.hasFDerivAt.snd.hasDerivAt
  have hv : HasDerivAt (fun z => (derivative (spatialPoly (base b d) p.t)).eval (p.x + z*X))
      0 0 := by simpa [Function.comp_def,eqs] using snd
  have hh := ((derivative (spatialPoly (base b d) p.t)).hasDerivAt (p.x+0*X)).comp 0
    (affine p.x X)
  have z := hh.unique hv
  rw [zero_mul,add_zero] at z
  have zz : (derivative (derivative (spatialPoly (base b d) p.t))).eval p.x ≠ 0 :=
    p.spatial.2.2.1.symm ▸ p.spatial.2.2.2
  have := (mul_eq_zero.mp z).resolve_left zz
  exact Prod.ext this rfl

end Probe
end Timing
