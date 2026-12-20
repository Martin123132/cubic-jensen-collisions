import LeadingSign
import TripleResult

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Leading
open Quartic Triple Polynomial Census Filter Topology
open scoped Classical

/-- Canonical quotient, with no rescaling of the residual polynomial. -/
def remainder (p : ℂ[X]) (v : ℂ) := p /ₘ ((X-C v)^3)

theorem residual_facts {p : ℂ[X]} {v : ℂ} (hp : p ≠ 0) (hv : p.rootMultiplicity v = 3) :
    p = (X-C v)^3 * remainder p v ∧ remainder p v = rem3 p v v v ∧
    (remainder p v).eval v ≠ 0 := by
  obtain ⟨e,h⟩ := peel_same hp hv
  have h0 : p = (X-C v)^3 * rem3 p v v v := by
    unfold Triple.factor at e
    simpa only [pow_succ,pow_zero,one_mul,mul_assoc] using e
  have h1 : remainder p v = rem3 p v v v := by
    unfold remainder
    conv_lhs => lhs; rw [h0]
    exact mul_divByMonic_cancel_left _ ((monic_X_sub_C v).pow 3)
  rw [h1]
  exact ⟨h0,rfl,h⟩

/-- The cofactor of the monic cubic discriminant in the full discriminant.
    The only division is by the fixed nonzero derivative-resultant normalizer. -/
def weight (p g : ℂ[X]) (x y z : ℂ) (d : ℕ) (L : ℂ) : ℂ :=
  (g.eval x * g.eval y * g.eval z) * (-regular p g d / L)

theorem split_discr {p g : ℂ[X]} {x y z : ℂ}
    (hp : p ≠ 0) (hf : factor p g x y z) :
    p.discr = ((x-y)^2*(x-z)^2*(y-z)^2) *
      weight p g x y z p.natDegree (normalizer p) := by
  obtain ⟨hd,hs⟩ := result_three hf hp
  have hpos : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (by omega)
  rw [natDegree_derivative,resultant_deriv hpos,val_three hf,
    show g.natDegree = p.natDegree-3 by omega] at hs
  change normalizer p * p.discr =
    -((x-y)^2*(x-z)^2*(y-z)^2) * (g.eval x*g.eval y*g.eval z) *
      regular p g p.natDegree at hs
  apply mul_left_cancel₀ (normalizer_ne hp)
  rw [hs,weight]
  have hu := normalizer_ne hp
  field_simp

theorem joined_weight {p g : ℂ[X]} {v : ℂ} (hp : p ≠ 0)
    (he : p = (X-C v)^3*g) (hd : 3 < p.natDegree) :
    weight p g v v v p.natDegree (normalizer p) = g.discr * g.eval v^6 := by
  rw [weight,regular,signed_resultant he hd,neg_neg]
  have hu := normalizer_ne hp
  field_simp

theorem residual_zero_iff {p : ℂ[X]} {v : ℂ} (hp : p ≠ 0)
    (hv : p.rootMultiplicity v = 3) (hd : 3 < p.natDegree) :
    regular p (remainder p v) p.natDegree = 0 ↔ (remainder p v).discr = 0 := by
  obtain ⟨he,_,hn⟩ := residual_facts hp hv
  rw [regular,signed_resultant he hd]
  simp [normalizer_ne hp,hn]

variable {p : ℂ → ℂ[X]} {a : ℂ} {u v w : ℂ → ℂ} {k : ℕ}

def adjust (p : ℂ → ℂ[X]) (a : ℂ) (k : ℕ) (u v w : ℂ → ℂ) (t : ℂ) :=
  weight (p t) (tail3 p a k u v w t) (loc a k u t) (loc a k v t) (loc a k w t)
    (p 0).natDegree (normalizer (p 0))

theorem adjust_cont (c : Cluster p a k u v w) (hp : Varies p) :
    ContinuousAt (adjust p a k u v w) 0 := by
  have hc := c.varies hp
  have j (f : ℂ → ℂ) (hf : ContinuousAt f 0) :
      ContinuousAt (fun t => (tail3 p a k u v w t).eval (loc a k f t)) 0 :=
    (hc.cont (a := loc a k f 0)).comp (f := fun t => (t,loc a k f t))
      (continuousAt_id.prodMk_nhds (loc_cont a k hf))
  have hr := hp.res hc ((p 0).natDegree-3) ((p 0).natDegree-1)
  exact (((j u c.cu).mul (j v c.cv)).mul (j w c.cw)).mul
    (hr.neg.div_const (normalizer (p 0)))

theorem adjust_zero (c : Cluster p a k u v w) (hp : p 0 ≠ 0)
    (hv : (p 0).rootMultiplicity a = 3) (hd : 3 < (p 0).natDegree) :
    adjust p a k u v w 0 = (remainder (p 0) a).discr * (remainder (p 0) a).eval a ^ 6 := by
  obtain ⟨he,hq,_⟩ := residual_facts hp hv
  simp only [adjust,tail3,loc_zero a c.pos,← hq]
  exact joined_weight hp he hd

#print axioms residual_zero_iff
#print axioms split_discr
#print axioms adjust_zero
#print axioms adjust_cont

end CubicAppell.Leading
