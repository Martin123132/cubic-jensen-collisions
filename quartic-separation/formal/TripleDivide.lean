import TripleEuler
import Mathlib.Analysis.Calculus.ContDiff.Polynomial

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem smooth_eval (p : ℂ[X]) : ContDiff ℂ ⊤ (fun x => p.eval x) := by
  simpa only [coe_aeval_eq_eval] using (p.contDiff_aeval (𝕜 := ℂ) ⊤)

def specP (g : ℂ[X][X]) (t : ℂ) := g.map (evalRingHom t)

theorem peel (p : ℂ[X][X]) (v : ℂ) :
    ∃ g : ℂ[X][X], ∀ t, specP p t = specP p v + C (t-v) * specP g t := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    obtain ⟨f,hf⟩ := hp
    obtain ⟨g,hg⟩ := hq
    refine ⟨f+g,fun t => ?_⟩
    unfold specP at *
    simp only [Polynomial.map_add,hf t,hg t]
    ring
  | monomial i p =>
    have hd : X - C v ∣ p - C (p.eval v) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨g,e⟩ := hd
    refine ⟨monomial i g,fun t => ?_⟩
    have h := congrArg (eval t) e
    simp only [eval_sub,eval_mul,eval_C,eval_X] at h
    simp only [specP,← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      map_C,map_X,coe_evalRingHom,sub_eq_iff_eq_add.mp h,map_add,map_mul]
    ring

theorem smooth_spec {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (g : ℂ[X][X]) (u w : E → ℂ) (hu : ContDiff ℂ ⊤ u) (hw : ContDiff ℂ ⊤ w) :
    ContDiff ℂ ⊤ (fun b => (specP g (u b)).eval (w b)) := by
  induction g using Polynomial.induction_on' with
  | add g f ih ig =>
    unfold specP at *
    simp only [Polynomial.map_add,eval_add]
    exact ih.add ig
  | monomial i p =>
    simp only [specP,← C_mul_X_pow_eq_monomial,Polynomial.map_mul,Polynomial.map_pow,
      map_C,map_X,coe_evalRingHom,eval_mul,eval_pow,eval_C,eval_X]
    exact ((smooth_eval p).comp hu).mul (hw.pow _)

def family (m : ℕ) (r : ℂ) := U C X (C (1/4)) (C r) m

theorem specialize (m : ℕ) (r v : ℂ) : specP (family m r) v = F m v r := by
  rw [specP,family,U_map]
  have hc : (evalRingHom v).comp C = RingHom.id ℂ := by ext; simp
  simp [F,hc]

theorem heat_tail (m : ℕ) (v r : ℂ) :
    ∃ g : ℂ[X][X], ∀ q, F m q r = F m v r + C (q-v)*(F m v r).derivative.derivative +
      C ((q-v)^2)*specP g q := by
  obtain ⟨f,hf⟩ := peel (family m r) v
  simp only [specialize] at hf
  obtain ⟨g,hg⟩ := peel f v
  have e : specP f v = (F m v r).derivative.derivative := by
    apply Polynomial.funext
    intro a
    have hd :=
      ((smooth_spec f id (fun _ : ℂ => a) contDiff_id contDiff_const).differentiable
        (by simp) v).hasDerivAt
    have ht := (((hasDerivAt_id' v).sub_const v).mul hd).const_add ((F m v r).eval a)
    have he : (fun q => (F m v r).eval a + (q-v)*(specP f q).eval a) =
        (fun q => (F m q r).eval a) := by
      funext q
      conv_rhs => rw [hf q,eval_add,eval_mul,eval_C]
    simp only [Pi.mul_apply,id_eq,he,sub_self,one_mul,zero_mul,add_zero] at ht
    exact ht.unique (thermal m v a r)
  refine ⟨g,fun q => ?_⟩
  rw [hf q,hg q,e,map_pow]
  ring

theorem pow_tail (r : ℂ) (j : ℕ) : ∃ g : ℂ[X], ∀ s : ℂ,
    s^(j+1) = r^(j+1) + (s-r)*g.eval s := by
  obtain ⟨g,hg⟩ : X - C r ∣ X^(j+1) - C (r^(j+1)) :=
    dvd_iff_isRoot.mpr (by simp [IsRoot])
  refine ⟨g,fun s => ?_⟩
  have he := congrArg (eval s) hg
  simp only [eval_sub,eval_pow,eval_X,eval_C,eval_mul] at he
  linear_combination he

def Rad (m : ℕ) (g : ℕ → ℂ[X]) (q s : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.range (m/4), C (wt m j * (g j).eval s) * P q (m-4*(j+1))

theorem rad_tail (m : ℕ) (r : ℂ) : ∃ g : ℕ → ℂ[X], ∀ q s,
    F m q s = F m q r + C (s-r)*Rad m g q s := by
  choose g hg using pow_tail r
  refine ⟨g,fun q s => ?_⟩
  simp only [F,U,at_quarter,RingHom.id_apply,Rad,Finset.mul_sum,add_assoc]
  congr 1
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [hg i s,mul_add,map_add,map_mul (C : ℂ →+* ℂ[X]) (wt m i) ((s-r)*_),
    map_mul (C : ℂ →+* ℂ[X]) (s-r),map_mul (C : ℂ →+* ℂ[X]) (wt m i) ((g i).eval s)]
  ring

#print axioms heat_tail
#print axioms rad_tail

end CubicAppell.Triple
