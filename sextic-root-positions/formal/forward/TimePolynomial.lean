import Transport

noncomputable section
open Polynomial Filter Topology Metric
open Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

/-- Second polynomial variable is space. The coefficient variable is time. -/
def symbolic (P : ℂ[X]) : Polynomial ℂ[X] :=
  ∑ j ∈ Finset.range (P.natDegree+1),
    C ((X*C (2:ℂ)⁻¹ : ℂ[X])^j * C (j.factorial : ℂ)⁻¹) *
      (derivative^[2*j] P).map (C : ℂ →+* ℂ[X])

theorem specialize (P : ℂ[X]) (t : ℂ) :
    (symbolic P).map (evalRingHom t) = heat t P := by
  unfold symbolic heat series
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Polynomial.map_mul,Polynomial.map_C,Polynomial.map_map]
  have h : (evalRingHom t).comp (C : ℂ →+* ℂ[X]) = RingHom.id ℂ := by ext x; simp
  rw [h,Polynomial.map_id]
  simp [multiplier,div_eq_mul_inv]
  exact Or.inl (Or.inl (congrArg (fun x : ℂ[X] => x^j) (mul_comm _ _)))

def count (n : ℕ) := n*(n-1)/2

def record (P : ℂ[X]) : ℂ[X] :=
  C ((-1:ℂ)^count P.natDegree) *
    resultant (symbolic P) (symbolic P).derivative P.natDegree (P.natDegree-1)

theorem rec_eval (P : ℂ[X]) (t : ℂ) :
    (record P).eval t = (-1:ℂ)^count P.natDegree *
    resultant (heat t P) (heat t P).derivative P.natDegree (P.natDegree-1) := by
  rw [record,eval_mul,eval_C]
  congr 1
  rw [← coe_evalRingHom,← resultant_map_map,← derivative_map,specialize]

theorem rec_discr {P : ℂ[X]} (hm : P.Monic) (hp : 0 < P.natDegree) (t : ℂ) :
    (record P).eval t = (heat t P).discr := by
  rw [rec_eval]
  have d := degree_heat t hp
  have h := resultant_deriv (f := heat t P) (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [d,(heat_monic hp hm t).leadingCoeff,mul_one] at h
  unfold count
  rw [h,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,one_pow,one_mul]

end Forward
