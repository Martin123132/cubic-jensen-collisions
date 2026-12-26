import Profile
import Mathlib.RingTheory.Polynomial.Resultant.Basic

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

/-- This works without a root-labelling hypothesis or a lower bound on the
derivative polynomial's degree. -/
theorem discriminant_zero {P : ℂ[X]} (hp : 0 < P.natDegree) {x : ℂ}
    (hx : P.eval x = 0) (hd : P.derivative.eval x = 0) : P.discr = 0 := by
  have pn : P ≠ 0 := by intro h; simp [h] at hp
  have z : (P.roots.map P.derivative.eval).prod = 0 :=
    Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨x,(mem_roots pn).mpr hx,hd⟩)
  have h := resultant_deriv (f := P) (natDegree_pos_iff_degree_pos.mp hp)
  rw [resultant_eq_prod_eval P P.derivative _ (natDegree_derivative_le P)
    (IsAlgClosed.splits P),z,mul_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left
    (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
      (leadingCoeff_ne_zero.mpr pn))

end Nearby
