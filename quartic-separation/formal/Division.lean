import Discriminant
import Mathlib.Analysis.Analytic.Polynomial

/- A6 | Martin Ollett | Private formalization by OpenAI Codex.
   Exact two-variable division before any local inversion. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Event

theorem heat_factor (G : (ℂ[X])[X]) (q a : ℂ) :
    ∃ S : ℂ × ℂ → ℂ, AnalyticAt ℂ S (q,a) ∧ ∀ t z : ℂ,
      (G.eval (C z)).eval t = (G.eval (C z)).eval q + (t-q)*S (t,z) := by
  induction G using Polynomial.induction_on' with
  | add G H ih ik =>
    obtain ⟨U,hu,eu⟩ := ih
    obtain ⟨V,hv,ev⟩ := ik
    refine ⟨U+V,hu.add hv,fun t z => ?_⟩
    simp only [eval_add,Pi.add_apply,eu t z,ev t z]
    ring
  | monomial i p =>
    have hd : X - C q ∣ p - C (p.eval q) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨h,he⟩ := hd
    refine ⟨fun v => h.eval v.1 * v.2^i,?_,fun t z => ?_⟩
    · have h1 : AnalyticAt ℂ (fun v : ℂ × ℂ => h.eval v.1) (q,a) := by
        simpa only [coe_aeval_eq_eval] using
          (analyticAt_fst (𝕜 := ℂ) (p := (q,a))).aeval_polynomial h
      exact h1.mul (analyticAt_snd.pow i)
    · have hval := congrArg (eval t) he
      simp only [eval_mul,eval_sub,eval_C,eval_X] at hval
      simp only [eval_monomial,eval_mul,eval_pow,eval_C]
      rw [sub_eq_iff_eq_add.mp hval]
      ring

theorem location_factor (p : ℂ[X]) (a : ℂ) (hz : p.eval a = 0)
    (hd : p.derivative.eval a = 0) :
    ∃ r : ℂ[X], p = (X-C a)*((X-C a)*r) ∧
      p.derivative.derivative.eval a = 2*r.eval a := by
  obtain ⟨h,e⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hz)
  have hh : h.IsRoot a := by
    rw [e] at hd
    simpa [IsRoot,derivative_mul] using hd
  obtain ⟨r,er⟩ := dvd_iff_isRoot.mpr hh
  refine ⟨r,by rw [e,er],?_⟩
  rw [e,er]
  simp [derivative_mul]
  ring

theorem division (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ (r : ℂ[X]) (S : ℂ × ℂ → ℂ), AnalyticAt ℂ S (q,a) ∧ S (q,a) ≠ 0 ∧
      S (q,a) = 2*r.eval a ∧ ∀ t z : ℂ,
      cubic t (n+2) z = (z-a)^2 * r.eval z + (t-q)*S (t,z) := by
  rw [cubic_as_eval] at hz
  rw [cubic_deriv] at hd
  obtain ⟨r,hr,hr2⟩ := location_factor (P q (n+2)) a hz hd
  obtain ⟨S,hS,he⟩ := heat_factor (F (n+2)) q a
  have hsa : S (q,a) = (P q (n+2)).derivative.derivative.eval a := by
    have hder : DifferentiableAt ℂ (fun t => S (t,a)) q :=
      hS.differentiableAt.comp q (differentiableAt_id.prodMk (differentiableAt_const a))
    have h := (hasDerivAt_const q (((F (n+2)).eval (C a)).eval q)).add
      (((hasDerivAt_id' q).sub_const q).mul hder.hasDerivAt)
    have hh := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => he t a))
    have hh' := hh.unique (((F (n+2)).eval (C a)).hasDerivAt q)
    simpa [heat] using hh'
  refine ⟨r,S,hS, hsa.symm ▸ noTriple q a n hz hd, hsa.trans hr2,fun t z => ?_⟩
  have H := he t z
  rw [spec_eval,spec_eval,hr] at H
  rw [cubic_as_eval]
  simpa only [eval_mul,eval_sub,eval_X,eval_C,pow_two,mul_assoc] using H

#print axioms division
end CubicAppell.Split
