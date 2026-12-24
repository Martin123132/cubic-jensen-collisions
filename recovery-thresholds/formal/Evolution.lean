import Time
import Mathlib.RingTheory.PowerSeries.Derivative
open Finset Polynomial
noncomputable section
namespace InverseI3

def charge (i : ℕ) : U := C ((2^i * (i.factorial : ℂ))⁻¹)*X^i

theorem charge_next (i : ℕ) :
    charge (i+1) * ((2*(i+1) : ℕ) : U) = X * charge i := by
  have e : (2^(i+1) * (((i+1).factorial : ℕ) : ℂ))⁻¹ * ↑(2*(i+1) : ℕ) =
      (2^i * (i.factorial : ℂ))⁻¹ := by
    rw [Nat.factorial_succ,pow_succ]
    push_cast
    have ne : (i.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero i
    have ne' : (i:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp
  unfold charge
  rw [← e,map_mul,map_natCast,pow_succ]
  ring

def evolve (N : ℕ) (p : U[X]) :=
  ∑ i ∈ range (N+1), C (charge i) * derivative^[2*i] p

set_option maxHeartbeats 650000 in
theorem raise (N : ℕ) (p : U[X]) (hp : p.natDegree ≤ N) :
    evolve N (p*X) = evolve N p * X + C X * evolve N (derivative p) := by
  have short : evolve N (derivative p) =
      ∑ i ∈ range N, C (charge i) * derivative^[2*i] (derivative p) := by
    have l : derivative^[2*N] (derivative p) = 0 := by
      rw [← Function.iterate_succ_apply]
      apply iterate_derivative_eq_zero
      omega
    rw [evolve,sum_range_succ,l,mul_zero,add_zero]
  rw [short,evolve,evolve,sum_mul,mul_sum]
  simp_rw [iterate_derivative_mul_X,mul_add,← mul_assoc]
  rw [sum_add_distrib]
  apply congrArg (_ + ·)
  rw [sum_range_succ']
  simp only [mul_zero,zero_smul,add_zero]
  apply sum_congr rfl
  intro i _
  rw [nsmul_eq_mul,← mul_assoc,← C_eq_natCast (R:=U) (2*(i+1)),← map_mul,charge_next,map_mul,
      show 2*(i+1)-1 = 2*i+1 by omega,Function.iterate_succ_apply]

theorem evolve_C (N : ℕ) (a : U) (p : U[X]) :
    evolve N (C a * p) = C a * evolve N p := by
  simp only [evolve,iterate_derivative_C_mul,mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem evolve_pow (N m : ℕ) (hm : m ≤ N) :
    evolve N (X^m) = flow m := by
  induction m using Nat.twoStepInduction with
  | zero =>
    rw [evolve,flow,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [charge]
    · intro i _ hi
      rw [iterate_derivative_eq_zero (by simp;omega),mul_zero]
  | one =>
    rw [evolve,flow,sum_eq_single_of_mem 0 (mem_range.mpr (by omega))]
    · simp [charge]
    · intro i _ hi
      rw [iterate_derivative_eq_zero (by simp;omega),mul_zero]
  | more m h0 h1 =>
    rw [pow_succ, raise _ _ (by rw [natDegree_X_pow];omega),h1 (by omega),
        derivative_X_pow,Nat.add_sub_cancel,evolve_C,h0 (by omega),flow,
        Nat.cast_succ]
    simp only [map_mul]
    ring


def source (n : ℕ) (b : ℕ → ℂ) : U[X] :=
  ∑ t ∈ range (n+1), C (C (b t)) * X^(n-t)

theorem finite_heat (n : ℕ) (b : ℕ → ℂ) :
    evolve n (source n b) = time n b := by
  have eq : ∀ (ι : Type) (s : Finset ι) (g : ι → U[X]),
      evolve n (∑ i ∈ s, g i) = ∑ i ∈ s, evolve n (g i) := by
    intro ι s g
    simp only [evolve,iterate_derivative_sum,mul_sum]
    rw [Finset.sum_comm]
  rw [source,eq,time]
  exact sum_congr rfl fun t _ => by rw [evolve_C,evolve_pow n _ (by omega)]


theorem log_coordinate (n : ℕ) (b : ℕ → ℂ) (i : ℕ) :
    kappa n b i =
      PowerSeries.coeff i (H * PowerSeries.derivative ℂ (B n b) * (B n b)⁻¹) := by
  have e : euler n b = H * PowerSeries.derivative ℂ (B n b) := by
    ext t
    cases t with
    | zero => simp [euler,H]
    | succ t =>
      rw [euler,PowerSeries.coeff_mk,show H = PowerSeries.X^1 by simp [H],
        PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),Nat.succ_sub_one,
        PowerSeries.coeff_derivative,B,PowerSeries.coeff_mk,Nat.cast_succ,mul_comm]
  rw [kappa,logSeries,e]

end InverseI3
