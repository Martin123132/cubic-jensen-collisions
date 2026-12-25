import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.ComputeDegree

noncomputable section
open Polynomial
namespace Sextic


set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]

def F (u a b c d : K) : K[X] :=
  X^6 + C (15*u)*X^4 + C (40*a)*X^3 + C (45*u^2+90*b)*X^2 +
    C (120*a*u+144*c)*X + C (15*u^3+90*b*u+40*a^2+120*d)

theorem shape (u a b c d : K) [Nontrivial K] :
    (F u a b c d).Monic ∧ (F u a b c d).natDegree = 6 := by
  have h : (F u a b c d).natDegree ≤ 6 := by unfold F; compute_degree!
  have k : (F u a b c d).coeff 6 = 1 := by
    simp only [F, coeff_add, coeff_C_mul, coeff_X_pow, coeff_C, coeff_X]
    norm_num
  exact ⟨monic_of_natDegree_le_of_coeff_eq_one 6 h k,
    natDegree_eq_of_le_of_coeff_ne_zero h (k ▸ one_ne_zero)⟩

theorem descend [IsDomain K] (m : ℕ) (f g h p : K[X]) (l r v : K)
    (hb : g.natDegree ≤ m+1) (ht : h.natDegree ≤ m)
    (hp : p.natDegree ≤ 1) (hc : g.coeff (m+1) = r) (hr : r ≠ 0)
    (he : C (r^2) * f = C (l^2) * h + g * p)
    (hi : g.resultant h (m+1) m = r^(2*m) * v) :
    f.resultant g (m+2) (m+1) = l^(2*(m+1)) * v := by
  have sign : (-1:K)^((m+2)*(m+1)) = 1 := by
    rw [mul_comm]
    exact (Nat.even_mul_succ_self (m+1)).neg_one_pow
  apply mul_left_cancel₀ (pow_ne_zero (2*(m+1)) hr)
  conv_lhs => lhs; rw [pow_mul]
  rw [← resultant_C_mul_left, he,
    resultant_add_mul_left _ _ _ _ _ (by omega) hb,
    resultant_C_mul_left, resultant_comm, sign, one_mul, resultant_add_right_deg g h (m+1) m 2 ht,
    hc, hi]
  ring
end Sextic
