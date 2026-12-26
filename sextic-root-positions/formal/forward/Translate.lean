import Heat
import Contact

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem degree_heat (t : ℂ) {P : ℂ[X]} (hp : 0 < P.natDegree) :
    (heat t P).natDegree = P.natDegree := by
  unfold heat series
  rw [Finset.sum_range_succ']
  simp only [Nat.mul_zero,Function.iterate_zero_apply,show multiplier t 0 = 1 by simp [multiplier],
    C_1,one_mul,add_comm _ P]
  refine natDegree_add_eq_left_of_natDegree_lt (lt_of_le_of_lt
    (natDegree_sum_le_of_forall_le _ _ (n := P.natDegree - 1) ?_) (by omega))
  intro j _
  exact (natDegree_C_mul_le _ _).trans ((natDegree_iterate_derivative _ _).trans (by omega))

theorem series_sum (n : ℕ) (t : ℂ) (p : Fin (n+1) → ℂ[X]) :
    series n t (∑ i, p i) = ∑ i, series n t (p i) := by
  simp only [series,iterate_derivative_sum,Finset.mul_sum]
  rw [Finset.sum_comm]

theorem expansion {P : ℂ[X]} {n : ℕ} (hp : P.natDegree ≤ n) (u : Plane) :
    (series n u.1 P).eval u.2 = act J (n := n) (fun i => P.coeff i.val) u := by
  have e : P = ∑ i : Fin (n+1), C (P.coeff i.val) * X^i.val := by
    rw [Fin.sum_univ_eq_sum_range (fun i => C (P.coeff i) * X^i)]
    exact P.as_sum_range_C_mul_X_pow' (by omega)
  conv_lhs => rw [e,series_sum,eval_finsetSum]
  unfold act
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [series_smul,eval_mul,eval_C,mono_eval _ _ i.val (Nat.le_of_lt_succ i.isLt)]

theorem taylor_jet (a : ℂ) (P : ℂ[X]) (k : ℕ) :
    derivative^[k] (taylor a P) = taylor a (derivative^[k] P) := by
  induction k with
  | zero => rfl
  | succ i h =>
    rw [Function.iterate_succ_apply',h,Function.iterate_succ_apply']
    simp [taylor_apply,derivative_comp]

def shifted (n : ℕ) (a : ℂ) (P : ℂ[X]) : Row n :=
  fun i => (taylor a P).coeff i.val

theorem translated {P : ℂ[X]} {n : ℕ} (hp : P.natDegree = n) (a : ℂ) (u : Plane) :
    (heat u.1 P).eval (u.2+a) = act J (shifted n a P) u := by
  have h : (taylor a P).natDegree ≤ n := by rw [natDegree_taylor,hp]
  unfold shifted heat
  rw [hp,← expansion h,series_eval,series_eval]
  simp only [taylor_jet,taylor_eval]

theorem translated_deriv {P : ℂ[X]} {n : ℕ} (hp : P.natDegree = n) (a : ℂ) (u : Plane) :
    (heat u.1 P).derivative.eval (u.2+a) = act K (shifted n a P) u := by
  have h := ((heat u.1 P).hasDerivAt (u.2+a)).comp u.2
    ((hasDerivAt_id' u.2).add_const a)
  have eq : (fun y => (heat u.1 P).eval (y+a)) =
      (fun y => act J (shifted n a P) (u.1,y)) := funext fun y => translated hp a (u.1,y)
  have ha := act_jet (shifted n a P) u
  rw [← eq] at ha
  simpa using h.unique ha

end Nearby
