import Implicit
import RankSix

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

abbrev Five := ℂ × ℂ × ℂ × ℂ × ℂ

def invariant (x : Source) : Five :=
  (x.1^2,x.2.1,x.2.2.1^2,x.1*x.2.2.1,x.2.2.2)

def tangent (x v : Source) : Five :=
  (2*x.1*v.1,v.2.1,2*x.2.2.1*v.2.2.1,x.1*v.2.2.1+x.2.2.1*v.1,v.2.2.2)

def NonEven (x : Source) : Prop := x.1 ≠ 0 ∨ x.2.2.1 ≠ 0

def Pure (x : Source) : Prop :=
  x.1 = 0 ∧ x.2.1 = 0 ∧ x.2.2.2 = 0 ∧ x.2.2.1 ≠ 0

theorem smooth_inv : ContDiff ℂ 1 invariant := by unfold invariant; fun_prop

theorem ray {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (x v : E) :
    HasDerivAt (fun z : ℂ => x + z • v) v 0 := by
  simpa using (((hasDerivAt_id' (0:ℂ)).smul_const v).const_add x)

/-- Differentiate the map into the invariant cone on the actual four coordinates. -/
theorem d_inv (x v : Source) : fderiv ℂ invariant x v = tangent x v := by
  have h := (smooth_inv.differentiable (by decide) x).hasFDerivAt
  have z := h.comp_hasDerivAt_of_eq 0 (ray x v) (by simp)
  have a := affine x.1 v.1
  have c := affine x.2.2.1 v.2.2.1
  have e := combine (a.pow 2) (combine (affine x.2.1 v.2.1)
    (combine (c.pow 2) (combine (a.mul c) (affine x.2.2.2 v.2.2.2))))
  apply z.unique
  simpa [tangent,invariant,Function.comp_def,smul_eq_mul,add_comm,mul_comm] using e

theorem tangent_rel (x v : Source) :
    2*(invariant x).2.2.2.1*(tangent x v).2.2.2.1 =
    (invariant x).1*(tangent x v).2.2.1 + (invariant x).2.2.1*(tangent x v).1 := by
  simp only [invariant,tangent]
  ring

theorem odd_pivot {a c h k : ℂ} (hne : a ≠ 0 ∨ c ≠ 0)
    (z : 2*a*h = 0) (q : 2*c*k = 0) (m : a*k+c*h = 0) :
    h = 0 ∧ k = 0 := by
  rcases hne with ha|hc
  · have hh := (mul_eq_zero.mp z).resolve_left (mul_ne_zero (by norm_num) ha)
    rw [hh,mul_zero,add_zero] at m
    exact ⟨hh,(mul_eq_zero.mp m).resolve_left ha⟩
  · have hk := (mul_eq_zero.mp q).resolve_left (mul_ne_zero (by norm_num) hc)
    rw [hk,mul_zero,zero_add] at m
    exact ⟨(mul_eq_zero.mp m).resolve_left hc,hk⟩

theorem invariant_inj (x : Source) (h : NonEven x) :
    Function.Injective (fderiv ℂ invariant x) := by
  intro v w e
  have t : tangent x (v-w) = 0 := by rw [← d_inv,map_sub,e,sub_self]
  apply sub_eq_zero.mp
  simp only [tangent,Prod.mk_eq_zero] at t
  have g := odd_pivot h t.1 t.2.2.1 t.2.2.2.1
  exact Prod.ext g.1 (Prod.ext t.2.1 (Prod.ext g.2 t.2.2.2.2))

/-- Extract the derivative from an exact symmetric secant identity at the invariant point. -/
theorem secant {g : Five → ℂ} {x v : Five} (J : ℂ → ℂ)
    (hg : DifferentiableAt ℂ g x) (hj : DifferentiableAt ℂ J 0)
    (he : ∀ z : ℂ, g (x+z • v) - g (x-z • v) = (2*z)*J z) :
    fderiv ℂ g x v = J 0 := by
  have plus := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray x v) (by simp)
  have minus := hg.hasFDerivAt.comp_hasDerivAt_of_eq 0 (ray x (-v)) (by simp)
  have diff := plus.sub minus
  have eq : ((g ∘ (fun z : ℂ => x + z • v)) - (g ∘ (fun z : ℂ => x + z • -v))) =
      (fun z : ℂ => (2*z)*J z) := by
    funext z
    simpa only [Pi.sub_apply,Function.comp_apply,smul_neg,← sub_eq_add_neg] using he z
  rw [eq] at diff
  have val := diff.unique (((hasDerivAt_id' (0:ℂ)).const_mul 2).mul hj.hasDerivAt)
  simp only [map_neg,mul_one,mul_zero,zero_mul,add_zero] at val
  linear_combination val/2

theorem transfer {g : Five → ℂ} {r : Source → ℂ} (x v : Source)
    (hg : DifferentiableAt ℂ g (invariant x)) (he : r = g ∘ invariant) :
    fderiv ℂ r x v = fderiv ℂ g (invariant x) (tangent x v) := by
  rw [he,fderiv_comp x hg (smooth_inv.differentiable (by decide) _),
    ContinuousLinearMap.comp_apply,d_inv]

end Rank
end Timing
