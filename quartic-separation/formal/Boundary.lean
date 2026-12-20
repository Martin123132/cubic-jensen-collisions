import Core
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.SpecialFunctions.PolynomialExp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/- Martin Ollett | A5 | private proof by OpenAI Codex.
   Eight times the manuscript boundary expression, in the original polynomial. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Boundary
open Polynomial Filter Topology

def gauge (q : ℝ) : ℝ := -8*q/3
def weight (c : ℝ) (m : ℕ) (x : ℝ) : ℝ := 8*m+4+4*c^3-8*c*x

def R (c : ℝ) (p : ℝ[X]) : ℝ[X] :=
  C 2*p*p.derivative.derivative - p.derivative*p.derivative -
  C (2*c)*p*p.derivative + (C 4*X-C (2*c^2))*p*p

def energy (c : ℝ) (p : ℝ[X]) (x : ℝ) : ℝ :=
  Real.exp (-2*c*x) * (R c p).eval x

theorem ode (q x : ℝ) (m : ℕ) :
    (P q m).derivative.derivative.derivative.eval x =
      4*m*(P q m).eval x - 4*x*(P q m).derivative.eval x -
      8*q*(P q m).derivative.derivative.eval x := by
  match m with
  | 0 => simp [P]
  | 1 => simp [P]
  | 2 => simp [P,pow_two,derivative_mul]; ring
  | j+3 =>
    simp only [appell,derivative_mul,derivative_C,zero_mul,zero_add]
    rw [P.eq_4 q j]
    simp only [eval_add,eval_mul,eval_X,eval_C,Nat.cast_add,Nat.cast_one,Nat.cast_ofNat]
    ring

theorem identity (q x : ℝ) (m : ℕ) :
    (R (gauge q) (P q m)).derivative.eval x -
      2*gauge q*(R (gauge q) (P q m)).eval x =
      weight (gauge q) m x * ((P q m).eval x)^2 := by
  simp only [R,map_sub,map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
    mul_one,eval_zero,eval_add,eval_sub,eval_mul,eval_X,eval_C,ode,weight,gauge]
  ring

theorem energy_deriv (q : ℝ) (m : ℕ) (x : ℝ) :
    HasDerivAt (energy (gauge q) (P q m))
      (weight (gauge q) m x * (Real.exp (-2*gauge q*x)*((P q m).eval x)^2)) x := by
  have h := (((hasDerivAt_id' x).const_mul (-2*gauge q)).exp).mul
    ((R (gauge q) (P q m)).hasDerivAt x)
  rw [mul_left_comm (weight _ _ _), ← identity q x m]
  have e (w d r : ℝ) : w * (d - 2*gauge q*r) = w * (-2*gauge q*1)*r + w*d := by ring
  rw [e]
  exact h

theorem at_root {p : ℝ[X]} {x : ℝ} (c : ℝ) (hz : p.eval x = 0) :
    energy c p x = -Real.exp (-2*c*x) * (p.derivative.eval x)^2 := by
  simp only [energy,R,eval_add,eval_sub,eval_mul,hz]
  ring

/-- One scaled limit covers both ends. The variable t always tends to +infinity. -/
theorem end_limit {c : ℝ} (hc : c ≠ 0) (p : ℝ[X]) :
    Tendsto (fun t : ℝ => energy c p (t/(2*c))) atTop (𝓝 0) := by
  have h := ((R c p).comp (C ((2*c)⁻¹)*X)).tendsto_div_exp_atTop
  have e (t : ℝ) : -2*c*(t/(2*c)) = -t := by field_simp
  refine h.congr (fun t => ?_)
  simp only [energy,e,eval_comp,eval_mul,eval_C,eval_X,Real.exp_neg]
  simp only [div_eq_mul_inv]
  rw [mul_comm (2*c)⁻¹ t, mul_comm]

#print axioms ode
#print axioms energy_deriv
#print axioms end_limit
end CubicAppell.Boundary
