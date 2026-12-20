import PowerPoly

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- The coefficients here multiply D^2 and D^3 directly. -/
def op (q v : ℂ) (f : ℂ[X]) : ℂ[X] :=
  C q * f.derivative.derivative + C v * f.derivative.derivative.derivative

def shift (q v : ℂ) (f : ℂ[X]) : ℂ[X] :=
  C (2*q) * f.derivative + C (3*v) * f.derivative.derivative

variable (q v : ℂ) (f g : ℂ[X])

theorem op_add : op q v (f+g) = op q v f + op q v g := by
  simp only [op,map_add]
  ring

theorem op_const (z : ℂ) : op q v (C z * f) = C z * op q v f := by
  simp only [op,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

theorem op_X : op q v (X*f) = X * op q v f + shift q v f := by
  simp only [op,shift,derivative_mul,derivative_X,one_mul,map_add,map_mul,map_ofNat]
  ring

theorem op_shift : op q v (shift q v f) = shift q v (op q v f) := by
  simp only [op,shift,map_add,derivative_mul,derivative_C,zero_mul,zero_add]
  ring

theorem iterate_X (j : ℕ) :
    (op q v)^[j+1] (X*f) = X * (op q v)^[j+1] f +
      C ((j:ℂ)+1)*shift q v ((op q v)^[j] f) := by
  induction j with
  | zero => simpa using op_X q v f
  | succ j ih =>
    rw [Function.iterate_succ_apply' _ (j+1),ih,op_add,op_X,op_const,op_shift]
    rw [Function.iterate_succ_apply' _ (j+1),Function.iterate_succ_apply' _ j]
    simp only [Nat.cast_succ,map_add,map_one]
    ring

theorem op_drop : op q v f = 0 ∨ (op q v f).natDegree + 2 ≤ f.natDegree := by
  by_cases h : f.natDegree < 2
  · have he : f.derivative.derivative = 0 := by
      have he' : f.degree < (2:ℕ) := lt_of_le_of_lt degree_le_natDegree (by exact_mod_cast h)
      exact iterate_derivative_eq_zero_of_degree_lt he'
    left
    simp [op,he]
  right
  have h1 := natDegree_derivative_le f
  have h2 := natDegree_derivative_le f.derivative
  have h3 := natDegree_derivative_le f.derivative.derivative
  have ha := natDegree_add_le (C q * f.derivative.derivative)
    (C v * f.derivative.derivative.derivative)
  have hb := natDegree_C_mul_le q f.derivative.derivative
  have hc := natDegree_C_mul_le v f.derivative.derivative.derivative
  unfold op
  omega

theorem finite_tail (j : ℕ) (h : f.natDegree < 2*j) : (op q v)^[j] f = 0 := by
  induction j generalizing f with
  | zero => omega
  | succ j ih =>
    rw [Function.iterate_succ_apply]
    rcases op_drop q v f with he | hd
    · rw [he]
      exact Function.iterate_fixed (show op q v 0 = 0 by simp [op]) j
    exact ih _ (by omega)

#print axioms op_X
#print axioms op_shift
#print axioms iterate_X
#print axioms op_drop
#print axioms finite_tail
end CubicAppell.Transfer
