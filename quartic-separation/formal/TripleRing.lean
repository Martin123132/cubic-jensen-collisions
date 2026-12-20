import TripleDivide
import QuarticGaps

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

/-- Continuous at zero only: no global continuation of branches is needed. -/
def coeffRing : Subring (ℂ → ℂ) where
  carrier := {f | ContinuousAt f 0}
  one_mem' := continuousAt_const
  zero_mem' := continuousAt_const
  add_mem' := fun {_ _} hf hg => ContinuousAt.add hf hg
  mul_mem' := fun {_ _} hf hg => ContinuousAt.mul hf hg
  neg_mem' := fun {_} hf => ContinuousAt.neg hf

abbrev R := ↥coeffRing

def ev (t : ℂ) : R →+* ℂ := (Pi.evalRingHom _ t).comp coeffRing.subtype

def lift (b : ℂ → ℂ) (hb : ContinuousAt b 0) : ℂ[X] →+* R where
  toFun p := ⟨fun t => p.eval (b t),(smooth_eval p).continuous.continuousAt.comp hb⟩
  map_one' := by ext t; change eval _ (1:ℂ[X]) = 1; simp
  map_zero' := by ext t; change eval _ (0:ℂ[X]) = 0; simp
  map_add' p q := by ext t; change eval (b t) (p+q) = p.eval (b t)+q.eval (b t); simp
  map_mul' p q := by ext t; change eval (b t) (p*q) = p.eval (b t)*q.eval (b t); simp

def Varies (p : ℂ → ℂ[X]) := ∃ g : R[X], ∀ t, p t = g.map (ev t)

theorem from_spec (p : ℂ[X][X]) (b : ℂ → ℂ) (hb : ContinuousAt b 0) :
    Varies (fun t => specP p (b t)) := by
  refine ⟨p.map (lift b hb),fun t => ?_⟩
  rw [Polynomial.map_map]
  rfl

theorem Varies.cont {p : ℂ → ℂ[X]} (h : Varies p) {a : ℂ} :
    ContinuousAt (fun t : ℂ × ℂ => (p t.1).eval t.2) (0,a) := by
  obtain ⟨g,hg⟩ := h
  simp only [hg]
  clear hg
  induction g using Polynomial.induction_on' with
  | add g f ih ig =>
    simp only [Polynomial.map_add,eval_add]
    exact ih.add ig
  | monomial i b =>
    simp only [← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      map_C,map_X,eval_mul,eval_pow,eval_C,eval_X]
    have hb : ContinuousAt b.val (Prod.fst ((0:ℂ),a)) := b.property
    exact (hb.comp (f := Prod.fst) continuousAt_fst).mul (continuousAt_snd.pow _)

theorem Varies.res {p g : ℂ → ℂ[X]} (hp : Varies p) (hg : Varies g) (d n : ℕ) :
    ContinuousAt (fun t => resultant (g t) (p t).derivative d n) 0 := by
  obtain ⟨f,hf⟩ := hp
  obtain ⟨l,hl⟩ := hg
  have e : (fun t => resultant (g t) (p t).derivative d n) =
      (resultant l f.derivative d n).val := by
    funext t
    change resultant (g t) (p t).derivative d n = ev t _
    rw [hf,hl,derivative_map,resultant_map_map]
  rw [e]
  exact (resultant l f.derivative d n).property

theorem Varies.peel_root {p : ℂ → ℂ[X]} (h : Varies p) (b : ℂ → ℂ) (hb : ContinuousAt b 0) :
    Varies (fun t => p t /ₘ (X-C (b t))) := by
  obtain ⟨f,hf⟩ := h
  let c : R := ⟨b,hb⟩
  refine ⟨f /ₘ (X-C c),fun t => ?_⟩
  dsimp only
  rw [map_divByMonic _ (monic_X_sub_C c),Polynomial.map_sub,map_X,map_C,hf]
  rfl

theorem vary_x (m : ℕ) (v r : ℂ) : Varies (fun t => F m (v+t^2) r) := by
  simpa only [specialize] using from_spec (family m r) (fun t => v+t^2) (by fun_prop)

theorem vary_q (m : ℕ) (r : ℂ) : Varies (fun t => D m (r+t^3)) := by
  simpa only [specP,spec] using from_spec (universal m) (fun t => r+t^3) (by fun_prop)

end CubicAppell.Triple
