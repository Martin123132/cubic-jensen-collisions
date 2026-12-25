import Slopes
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Add

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology
namespace Probe
variable {b d : ℂ}

def D (p : Probe b d) := 12*p.x^2*(p.x^2+5*p.t)

theorem D_ne (p : Probe b d) : p.D ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ p.nx)) p.w_ne

def evenRow (p : Probe b d) (B E : ℂ) := 90*p.M*B+120*E
def oddRow (p : Probe b d) (A C : ℂ) := 40*p.L*A+144*C

/-- Differentiate the sextic value along any differentiable contact path.
There is no assumption on the spatial velocity. -/
theorem variation (p : Probe b d) {x t a b' c d' : ℂ → ℂ} {X T A B C E : ℂ}
    (hx : HasDerivAt x X 0) (ht : HasDerivAt t T 0)
    (ha : HasDerivAt a A 0) (hb : HasDerivAt b' B 0)
    (hc : HasDerivAt c C 0) (hd : HasDerivAt d' E 0)
    (x0 : x 0 = p.x) (t0 : t 0 = p.t) (a0 : a 0 = 0) (b0 : b' 0 = b)
    (c0 : c 0 = 0) (_d0 : d' 0 = d)
    (contact : HasDerivAt (fun z =>
      (Sextic.F (t z) (a z) (b' z) (c z) (d' z)).eval (x z)) 0 0) :
    p.D*T + p.evenRow B E + p.x*p.oddRow A C = 0 := by
  have h₁ := (hx.pow 6).add ((ht.const_mul 15).mul (hx.pow 4))
  have h₂ := h₁.add ((ha.const_mul 40).mul (hx.pow 3))
  have h₃ := h₂.add ((((ht.pow 2).const_mul 45).add (hb.const_mul 90)).mul (hx.pow 2))
  have h₄ := h₃.add ((((ha.const_mul 120).mul ht).add (hc.const_mul 144)).mul hx)
  have h₅ := h₄.add (((((ht.pow 3).const_mul 15).add ((hb.const_mul 90).mul ht)).add
    ((ha.pow 2).const_mul 40)).add (hd.const_mul 120))
  have z := h₅.unique (by
    simp only [Sextic.F,eval_add,eval_mul,eval_pow,eval_C,eval_X] at contact
    exact contact)
  norm_num [Pi.pow_apply,Pi.add_apply,Pi.mul_apply,x0,t0,a0,b0,c0] at z
  have g := p.sq
  unfold U at g
  unfold D evenRow oddRow M L
  linear_combination z - (6*p.x*X+3*T)*g

theorem velocity (p : Probe b d) {x t a b' c d' : ℂ → ℂ} {X T A B C E : ℂ}
    (hx : HasDerivAt x X 0) (ht : HasDerivAt t T 0)
    (ha : HasDerivAt a A 0) (hb : HasDerivAt b' B 0)
    (hc : HasDerivAt c C 0) (hd : HasDerivAt d' E 0)
    (x0 : x 0 = p.x) (t0 : t 0 = p.t) (a0 : a 0 = 0) (b0 : b' 0 = b)
    (c0 : c 0 = 0) (_d0 : d' 0 = d)
    (contact : ∀ᶠ z in 𝓝 (0:ℂ),
      (Sextic.F (t z) (a z) (b' z) (c z) (d' z)).eval (x z) = 0) :
    p.D*T + p.evenRow B E + p.x*p.oddRow A C = 0 := by
  apply p.variation hx ht ha hb hc hd x0 t0 a0 b0 c0 _d0
  exact (hasDerivAt_const (0:ℂ) (0:ℂ)).congr_of_eventuallyEq contact

theorem slopes (p : Probe b d) {t₁ t₂ A B C E : ℂ}
    (pos : p.D*t₁ + p.evenRow B E + p.x*p.oddRow A C = 0)
    (neg : p.flip.D*t₂ + p.flip.evenRow B E + p.flip.x*p.flip.oddRow A C = 0) :
    (t₁+t₂)/2 = -(p.evenRow B E)/p.D ∧
    (t₁-t₂)/2 = -p.x*(p.oddRow A C)/p.D := by
  have hn : p.D*t₂ + p.evenRow B E - p.x*p.oddRow A C = 0 := by
    simpa [D,M,L,evenRow,oddRow,flip,sub_eq_add_neg] using neg
  constructor
  · apply (eq_div_iff p.D_ne).mpr
    linear_combination (pos + hn)/2
  · apply (eq_div_iff p.D_ne).mpr
    linear_combination (pos - hn)/2

end Probe
end Timing
