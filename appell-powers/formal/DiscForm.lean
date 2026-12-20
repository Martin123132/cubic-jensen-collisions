import PowerCensus

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- The polynomial in the parameter, with the scaling fixed by resultant_deriv. -/
def discForm (A B : ℂ[X]) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => C (((-1:ℂ)^((n+1)*n/2))⁻¹) * (C (((n:ℂ)+1)^(n+1)) *
      resultant (Q A B (n+1)) (Q A B n) (n+1) n)

theorem form_eval (A B : ℂ[X]) (m : ℕ) (t : ℂ) :
    (discForm A B m).eval t = (Q (A.eval t) (B.eval t) m).discr := by
  cases m with
  | zero =>
    have h := discr_C (1:ℂ)
    simp only [map_one] at h
    simp [discForm,Q,h]
  | succ n =>
    have he := resultant_map_map (f := Q A B (n+1)) (g := Q A B n)
      (m := n+1) (n := n) (evalRingHom t)
    rw [Q_map,Q_map] at he
    simp only [coe_evalRingHom] at he
    rw [discForm,eval_mul,eval_mul,eval_C,eval_C,← he,res_Q]

def heatD (m : ℕ) := discForm X (C (1/4)) m
def powerD (m : ℕ) (l : ℂ) :=
  discForm (C (-1/(2*(m:ℂ))) * X) (C (-l/(m:ℂ)^2) * X) m

theorem heatD_eval (m : ℕ) (q : ℂ) : (heatD m).eval q = (P q m).discr := by
  rw [heatD,form_eval,eval_C,eval_X,at_quarter]

theorem powerD_eval (m : ℕ) (l t : ℂ) : (powerD m l).eval t = (power m l t).discr := by
  rw [powerD,form_eval,power,eval_mul,eval_mul,eval_X,eval_C,eval_C]
  congr 2 <;> ring

def mass (m : ℕ) := m*(m-1)

theorem off_zero (f g : ℂ[X]) (h : ∀ x : ℂ, x ≠ 0 → f.eval x = g.eval x) :
    f = g := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro x hx
  exact h x hx.2

theorem clock_poly {m : ℕ} (hm : 0 < m) {l : ℂ} (hl : l ≠ 0) :
    (powerD m l).comp (C (-128*l^2/m)*X^3) =
    (C (8*l/m)*X)^mass m * heatD m := by
  apply off_zero
  intro x hx
  rw [eval_comp,eval_mul,eval_C,eval_pow,eval_X,powerD_eval,eval_mul,eval_pow,
    eval_mul,eval_C,eval_X,heatD_eval,mass]
  rw [show 8*l/m*x = 8*l*x/m by ring]
  exact disc_clock m l x hm hl hx

#print axioms form_eval
#print axioms heatD_eval
#print axioms powerD_eval
#print axioms clock_poly
end CubicAppell.Census
