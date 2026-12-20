import PackSecond

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]

theorem highH {P : F[X]} (hp : P ≠ 0) (t : F) (h4 : (4:F) ≠ 0) :
    (H P t).natDegree = 2*P.natDegree + 1 := by
  let R := 2*P*P.derivative.derivative - P.derivative^2 + 2*C t*P*P.derivative -
    2*(C t)^2*P^2
  have hr : R.natDegree ≤ 2*P.natDegree := by
    have h1 := natDegree_derivative_le P
    have h2 := natDegree_derivative_le P.derivative
    unfold R
    refine (natDegree_sub_le_of_le (natDegree_add_le_of_le
      (natDegree_sub_le_of_le (natDegree_mul_le_of_le natDegree_mul_le le_rfl) le_rfl)
      (natDegree_mul_le_of_le (natDegree_mul_le_of_le natDegree_mul_le le_rfl) le_rfl))
      (natDegree_mul_le_of_le natDegree_mul_le le_rfl)).trans ?_
    simp only [natDegree_pow,natDegree_C,natDegree_ofNat]
    omega
  have eq : H P t = (C 4*X)*P^2 + R := by unfold R H; rw [map_ofNat]; ring
  have h : (C (4:F)*X*P^2).natDegree = 2*P.natDegree+1 := by
    rw [natDegree_mul (mul_ne_zero (C_ne_zero.mpr h4) X_ne_zero) (pow_ne_zero 2 hp),
      natDegree_C_mul_X _ h4,natDegree_pow,add_comm]
  rw [eq,natDegree_add_eq_left_of_natDegree_lt (by rw [h]; omega),h]

private theorem product_diff (B D : F[X]) (h : 0 < B.natDegree + D.natDegree) :
    (B*D.derivative).natDegree < B.natDegree + D.natDegree := by
  by_cases hd : D.natDegree = 0
  · have e : D.derivative = 0 := by
      conv => lhs; rw [eq_C_of_natDegree_eq_zero hd,derivative_C]
    rw [e,mul_zero,natDegree_zero]
    exact h
  exact lt_of_le_of_lt natDegree_mul_le (Nat.add_lt_add_left (natDegree_derivative_lt hd) _)

private def remW (B D : F[X]) (t m : F) :=
  L t m * (6*(B*D.derivative) - 15*(D*B.derivative)) -
    5*((B*D)*(L t m).derivative)

private theorem rem_low (B D : F[X]) (t m : F) (hb : B ≠ 0) (hd : D ≠ 0) (h : 0 < B.natDegree + D.natDegree) :
    (remW B D t m).natDegree < (L t m).natDegree+B.natDegree+D.natDegree := by
  have h1 := product_diff B D h
  have h2 := product_diff D B (by omega)
  have h3 := product_diff (B*D) (L t m) (by
    rw [natDegree_mul hb hd]; omega)
  have h4 : (B*D).natDegree ≤ _ := natDegree_mul_le
  unfold remW
  refine lt_of_le_of_lt (natDegree_sub_le_of_le (natDegree_mul_le_of_le le_rfl
    (natDegree_sub_le_of_le natDegree_mul_le natDegree_mul_le))
    (natDegree_mul_le_of_le le_rfl le_rfl)) ?_
  simp only [natDegree_ofNat]
  omega

theorem w_degree (B D : F[X]) (t m : F) (hb : B ≠ 0) (hd : D ≠ 0)
    (h : 0 < B.natDegree) (h2 : (2:F) ≠ 0) (h3 : (3:F) ≠ 0) :
    (W B D t m).natDegree ≤ B.natDegree + D.natDegree + 1 ∧
    (t ≠ 0 → W B D t m ≠ 0) ∧
    (t = 0 → (W B D t m).natDegree < B.natDegree+D.natDegree) := by
  have e : W B D t m = C (-3*t)*L t m*B*D + remW B D t m := by
    unfold W remW
    simp only [map_mul,map_neg,map_ofNat]
    ring
  have hr := rem_low B D t m hb hd (by omega)
  by_cases ht : t = 0
  · subst t
    have he : L (0:F) m = C (4+8*m) := by simp [L,map_ofNat]
    rw [he,natDegree_C] at hr
    rw [e,mul_zero,map_zero,zero_mul,zero_mul,zero_mul,zero_add]
    exact ⟨by omega,fun hh => (hh rfl).elim,fun _ => by omega⟩
  have h8 : (8:F) ≠ 0 := by convert pow_ne_zero 3 h2 using 1; norm_num
  have hl : (L t m).natDegree = 1 := by
    have hl' : L t m = C (8*t)*X+C (4+8*m-4*t^3) := by
      simp only [map_mul,map_ofNat,map_add,map_sub,map_pow,L]; ring
    rw [hl',natDegree_add_eq_left_of_natDegree_lt,natDegree_C_mul_X _ (mul_ne_zero h8 ht)]
    rw [natDegree_C,natDegree_C_mul_X _ (mul_ne_zero h8 ht)]
    decide
  have l0 : L t m ≠ 0 := by intro hz; rw [hz,natDegree_zero] at hl; contradiction
  have c0 := C_ne_zero.mpr (mul_ne_zero (neg_ne_zero.mpr h3) ht)
  have ha : (C (-3*t)*L t m*B*D).natDegree = 1+B.natDegree+D.natDegree := by
    rw [natDegree_mul (mul_ne_zero (mul_ne_zero c0 l0) hb) hd,
      natDegree_mul (mul_ne_zero c0 l0) hb,natDegree_mul c0 l0,natDegree_C,hl,zero_add]
  have hw : (W B D t m).natDegree = 1+B.natDegree+D.natDegree := by
    rw [e,natDegree_add_eq_left_of_natDegree_lt (by omega),ha]
  exact ⟨by omega,fun _ hz => by rw [hz,natDegree_zero] at hw; omega,fun hz => (ht hz).elim⟩

end Packing
