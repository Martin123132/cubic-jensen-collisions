import Degree

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

/-- The coefficient of r^(j+1) after applying exp(r D^4). -/
def wt (m j : ℕ) : ℂ :=
  (m.descFactorial (4*(j+1)) : ℂ) / ((j+1).factorial : ℂ)

def U {R : Type*} [CommRing R] (e : ℂ →+* R) (q k r : R) (m : ℕ) : R[X] :=
  Q q k m + ∑ j ∈ Finset.range (m/4),
    C (e (wt m j) * r^(j+1)) * Q q k (m-4*(j+1))

def F (m : ℕ) (q r : ℂ) := U (RingHom.id ℂ) q (1/4) r m

theorem U_zero {R : Type*} [CommRing R] (e : ℂ →+* R) (q k : R) (m : ℕ) :
    U e q k 0 m = Q q k m := by simp [U]

theorem at_zero (m : ℕ) (q : ℂ) : F m q 0 = P q m := by
  rw [F,U_zero,at_quarter]

theorem U_map {R S : Type*} [CommRing R] [CommRing S] (e : ℂ →+* R) (q k r : R)
    (m : ℕ) (φ : R →+* S) :
    (U e q k r m).map φ = U (φ.comp e) (φ q) (φ k) (φ r) m := by
  simp only [U,Polynomial.map_add,Polynomial.map_sum,Polynomial.map_mul,map_C,Q_map,
    Polynomial.map_pow,map_mul,map_pow,RingHom.comp_apply]

theorem U_shape {R : Type*} [CommRing R] [Nontrivial R] (e : ℂ →+* R) (q k r : R)
    (m : ℕ) : (U e q k r m).Monic ∧ (U e q k r m).natDegree = m := by
  unfold U
  by_cases hm : m = 0
  · subst m
    simpa using Q_shape q k 0
  have h : (∑ j ∈ Finset.range (m/4),
      C (e (wt m j) * r^(j+1)) * Q q k (m-4*(j+1))).natDegree < (Q q k m).natDegree := by
    rw [(Q_shape q k m).2]
    refine lt_of_le_of_lt (natDegree_sum_le_of_forall_le _ _ ?_) (show m-1 < m by omega)
    intro j _
    apply (natDegree_C_mul_le _ _).trans
    rw [(Q_shape q k _).2]
    omega
  exact ⟨(Q_shape q k m).1.add_of_left (degree_lt_degree h),
    (natDegree_add_eq_left_of_natDegree_lt h).trans (Q_shape q k m).2⟩

theorem F_shape (m : ℕ) (q r : ℂ) :
    (F m q r).Monic ∧ (F m q r).natDegree = m := U_shape _ _ _ _ _

theorem U_eval (m : ℕ) (q k r b x : ℂ) :
    (U (RingHom.id ℂ) (q*b^2) (k*b^3) (r*b^4) m).eval (b*x) =
      b^m * (U (RingHom.id ℂ) q k r m).eval x := by
  simp only [U,eval_add,eval_finsetSum,eval_mul,eval_C,Q_eval,mul_add,Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  rw [Finset.mem_range] at hj
  have h : 4*(j+1)+(m-4*(j+1)) = m := by omega
  rw [mul_pow,← pow_mul]
  conv_rhs => lhs; rw [← h,pow_add]
  simp only [mul_add]
  ring

theorem U_scale (m : ℕ) (q k r b : ℂ) (hb : b ≠ 0) :
    U (RingHom.id ℂ) (q*b^2) (k*b^3) (r*b^4) m =
      (U (RingHom.id ℂ) q k r m).scaleRoots b := by
  apply Polynomial.funext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, y = b*x := ⟨y/b,(mul_div_cancel₀ _ hb).symm⟩
  rw [U_eval]
  have h := scaleRoots_eval₂_mul (p := U (RingHom.id ℂ) q k r m) (RingHom.id ℂ) x b
  rw [(U_shape _ _ _ _ _).2] at h
  exact h.symm

/-- Discriminant specializes if the leading degree survives. -/
theorem discr_map {R S : Type*} [CommRing R] [CommRing S] [IsDomain S]
    (p : R[X]) (φ : R →+* S) (hd : (p.map φ).natDegree = p.natDegree) :
    φ p.discr = (p.map φ).discr := by
  by_cases he : p.natDegree = 0
  · rw [eq_C_of_natDegree_eq_zero he,map_C,discr_C,discr_C,map_one]
  have h : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero he)
  have h' : 0 < (p.map φ).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hd]; omega)
  have hl : (p.map φ).leadingCoeff = φ p.leadingCoeff := by
    rw [leadingCoeff,hd,coeff_map,leadingCoeff]
  have hn : (p.map φ).leadingCoeff ≠ 0 :=
    leadingCoeff_ne_zero.mpr (ne_zero_of_degree_gt h')
  apply mul_left_cancel₀ (mul_ne_zero
    (pow_ne_zero (p.natDegree*(p.natDegree-1)/2) (neg_ne_zero.mpr (one_ne_zero : (1:S) ≠ 0))) hn)
  have hmap := congrArg φ (resultant_deriv h)
  rw [← resultant_map_map,← derivative_map,map_mul,map_mul,map_pow,map_neg,map_one,← hl] at hmap
  have hres := resultant_deriv h'
  rw [hd] at hres
  exact hmap.symm.trans hres

theorem discr_scale (p : ℂ[X]) (hp : p.Monic) (b : ℂ) :
    (p.scaleRoots b).discr = b^(p.natDegree*(p.natDegree-1)) * p.discr := by
  by_cases he : p.natDegree = 0
  · have e := eq_C_of_natDegree_eq_zero he
    rw [e,scaleRoots_C,natDegree_C,zero_mul,pow_zero,one_mul]
  have h : 0 < p.degree := natDegree_pos_iff_degree_pos.mp (Nat.pos_of_ne_zero he)
  have h' : 0 < (p.scaleRoots b).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [natDegree_scaleRoots]; omega)
  have dr : (p.scaleRoots b).derivative = p.derivative.scaleRoots b := by
    ext i
    rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,
      natDegree_derivative,show p.natDegree-1-i=p.natDegree-(i+1) by omega]
    ring
  have eqn := resultant_scaleRoots p p.derivative b
  rw [← dr,natDegree_derivative,natDegree_scaleRoots,natDegree_derivative,
    ← natDegree_scaleRoots p b,resultant_deriv h',natDegree_scaleRoots,
    resultant_deriv h,leadingCoeff_scaleRoots,hp.leadingCoeff,mul_one] at eqn
  apply mul_left_cancel₀ (pow_ne_zero (p.natDegree*(p.natDegree-1)/2)
    (by norm_num : (-1:ℂ) ≠ 0))
  rw [eqn,mul_left_comm]

#print axioms U_scale
#print axioms discr_map
#print axioms discr_scale

end CubicAppell.Quartic
