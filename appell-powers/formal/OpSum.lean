import OpAction

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Transfer
open Polynomial Filter Topology Census

/-- Partial sum through j=N, including the identity. -/
def expN (q v : ℂ) (N : ℕ) (f : ℂ[X]) :=
  ∑ j ∈ Finset.range (N+1), C ((j.factorial:ℂ)⁻¹) * (op q v)^[j] f

def expD (q v : ℂ) (f : ℂ[X]) := expN q v (f.natDegree/2) f

variable (q v : ℂ)

theorem stable (f : ℂ[X]) (N : ℕ) (h : f.natDegree/2 ≤ N) :
    expN q v N f = expD q v f := by
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ h))
  intro j _ hj
  rw [Finset.mem_range] at hj
  rw [finite_tail q v f j (by omega),mul_zero]

theorem shift_sum (s : Finset ℕ) (F : ℕ → ℂ[X]) (w : ℕ → ℂ) :
    shift q v (∑ j ∈ s, C (w j) * F j) = ∑ j ∈ s, C (w j) * shift q v (F j) := by
  simp only [shift,map_sum,derivative_mul,derivative_C,zero_mul,zero_add,
    Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem factorial_step (j : ℕ) :
    C (((j+1).factorial:ℂ)⁻¹)*C ((j:ℂ)+1) = C ((j.factorial:ℂ)⁻¹) := by
  rw [← map_mul,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  have hn : (j:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel₀ hn, mul_one]

theorem expN_X (N : ℕ) (f : ℂ[X]) :
    expN q v (N+1) (X*f) = X * expN q v (N+1) f + shift q v (expN q v N f) := by
  unfold expN
  rw [Finset.sum_range_succ', Finset.sum_range_succ' _ (N+1),shift_sum]
  rw [mul_add,add_right_comm,Finset.mul_sum,← Finset.sum_add_distrib]
  congr 1
  · apply Finset.sum_congr rfl
    intro j _
    rw [iterate_X,mul_add,← mul_assoc _ (C _),factorial_step]
    ring
  · simp

theorem Q_step (m : ℕ) :
    Q q (3*v) (m+1) = X * Q q (3*v) m + shift q v (Q q (3*v) m) := by
  match m with
  | 0 | 1 => simp [Q,shift,pow_two]
  | j+2 =>
    rw [Q.eq_4,shift,Q_diff,derivative_mul,derivative_C,zero_mul,zero_add,Q_diff]
    simp only [Nat.cast_succ,map_mul,map_add,map_one,map_ofNat]
    ring

theorem partial_eq (m N : ℕ) (h : m ≤ N) : expN q v N (X^m) = Q q (3*v) m := by
  induction m generalizing N with
  | zero =>
    rw [pow_zero,Q.eq_1,stable q v _ _ (by simp)]
    simp [expD,expN]
  | succ m ih =>
    cases N with
    | zero => omega
    | succ N =>
      rw [pow_succ',expN_X,ih (N+1) (by omega),ih N (by omega),Q_step]

theorem expD_eq (m : ℕ) : expD q v (X^m) = Q q (3*v) m := by
  rw [← stable q v _ m (by rw [natDegree_X_pow]; omega),partial_eq q v m m le_rfl]

#print axioms stable
#print axioms factorial_step
#print axioms expN_X
#print axioms Q_step
#print axioms expD_eq
end CubicAppell.Transfer
