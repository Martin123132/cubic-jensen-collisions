import QuarticFamily

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

/-- Polynomial in heat for a fixed quartic coefficient. -/
def D (m : ℕ) (r : ℂ) : ℂ[X] :=
  (U C X (C (1/4)) (C r) m).discr

theorem U_discr_map {R T : Type*} [CommRing R] [Nontrivial R] [CommRing T] [IsDomain T]
    (e : ℂ →+* R) (q k r : R) (m : ℕ) (φ : R →+* T) :
    φ (U e q k r m).discr = (U (φ.comp e) (φ q) (φ k) (φ r) m).discr := by
  rw [discr_map _ φ ((U_shape _ _ _ _ _).1.natDegree_map _),U_map]

theorem D_eval (m : ℕ) (q r : ℂ) : (D m r).eval q = (F m q r).discr := by
  change evalRingHom q _ = _
  rw [D,U_discr_map]
  have h : (evalRingHom q).comp C = RingHom.id ℂ := by ext x; simp
  rw [h]
  simp only [coe_evalRingHom,eval_X,eval_C,F]

theorem D_zero (m : ℕ) : D m 0 = heatD m := by
  apply Polynomial.funext
  intro q
  rw [D_eval,at_zero,heatD_eval]

def scaled (m : ℕ) (r : ℂ) :=
  (U C 1 (C (1/4)*X^3) (C r*X^4) m).discr

def lead (m : ℕ) : ℂ := (Q 1 0 m).discr

theorem lead_ne (m : ℕ) : lead m ≠ 0 := herm_discr one_ne_zero _

theorem scaled_eval (m : ℕ) (r x : ℂ) : (scaled m r).eval x =
    (U (RingHom.id ℂ) 1 ((1/4)*x^3) (r*x^4) m).discr := by
  change evalRingHom x _ = _
  rw [scaled,U_discr_map]
  have h : (evalRingHom x).comp C = RingHom.id ℂ := by ext a; simp
  rw [h]
  simp only [coe_evalRingHom,eval_one,eval_mul,eval_pow,eval_C,eval_X]

theorem scaled_zero (m : ℕ) (r : ℂ) : (scaled m r).eval 0 = lead m := by
  simp [scaled_eval,U_zero,lead]

theorem scaled_ne (m : ℕ) (r : ℂ) : (scaled m r).eval 0 ≠ 0 := by
  rw [scaled_zero]; exact lead_ne _

theorem scaled_value (m : ℕ) (r x : ℂ) (hx : x ≠ 0) :
    (scaled m r).eval x = x^(mass m) * (D m r).eval ((x^2)⁻¹) := by
  have h := U_scale m ((x^2)⁻¹) (1/4) r x hx
  rw [inv_mul_cancel₀ (pow_ne_zero 2 hx)] at h
  rw [scaled_eval,h,discr_scale _ (U_shape _ _ _ _ _).1,(U_shape _ _ _ _ _).2,
    D_eval,F,mass]

theorem D_ne (m : ℕ) (r : ℂ) : D m r ≠ 0 := by
  intro h
  have h0 : scaled m r = 0 := by
    apply off_zero
    intro x hx
    rw [scaled_value _ _ _ hx,h,eval_zero,mul_zero,eval_zero]
  exact scaled_ne m r (by rw [h0,eval_zero])

theorem rev (m : ℕ) (r : ℂ) :
    X^(mass m) * (D m r).reverse.comp (X^2) =
      X^(2*(D m r).natDegree) * scaled m r := by
  apply off_zero
  intro x hx
  rw [eval_mul,eval_comp,eval_mul,eval_pow,eval_pow,eval_pow,eval_X,
    reverse_value _ _ (pow_ne_zero 2 hx),scaled_value _ _ _ hx,← pow_mul]
  ring

def d (m : ℕ) := m*(m-1)/2

theorem fixed_degree (m : ℕ) (r : ℂ) :
    (D m r).natDegree = d m ∧ (D m r).leadingCoeff = lead m := by
  have hz : ((D m r).reverse.comp (X^2)).eval 0 = (D m r).leadingCoeff := by
    rw [eval_comp,eval_pow,eval_X,zero_pow (by decide : 2 ≠ 0),
      ← coeff_zero_eq_eval_zero,coeff_zero_reverse]
  have hn := hz.trans_ne (leadingCoeff_ne_zero.mpr (D_ne m r))
  have h := exact_ord (rev m r) (scaled_ne m r)
  rw [exact_ord (k := mass m) rfl hn] at h
  refine ⟨by unfold d; unfold mass at h; omega, ?_⟩
  have he := rev m r
  rw [← h] at he
  have eqn := mul_left_cancel₀ (pow_ne_zero _ (X_ne_zero (R := ℂ))) he
  rw [← hz,eqn,scaled_zero]

/-- Heat polynomial with polynomial coefficients in the quartic parameter. -/
def universal (m : ℕ) : (ℂ[X])[X] :=
  (U (C.comp C) X (C (C (1/4))) (C X) m).discr

def outer (m : ℕ) : ℂ[X] := (universal m).discr

theorem spec (m : ℕ) (r : ℂ) :
    (universal m).map (evalRingHom r) = D m r := by
  let φ := mapRingHom (evalRingHom r)
  have hc : φ.comp (C.comp C) = C := by
    apply RingHom.ext
    intro a
    simp [φ]
  change φ _ = _
  rw [universal,U_discr_map,hc]
  simp [φ,D]

theorem universal_degree (m : ℕ) : (universal m).natDegree = d m := by
  refine le_antisymm ?_ ?_
  · apply natDegree_le_iff_coeff_eq_zero.mpr
    intro k hk
    apply Polynomial.funext
    intro r
    have h := coeff_eq_zero_of_natDegree_lt
      (show (D m r).natDegree < k from (fixed_degree m r).1.trans_lt hk)
    rw [← spec,coeff_map,coe_evalRingHom] at h
    exact h.trans (eval_zero.symm)
  · rw [← (fixed_degree m 0).1,← spec]
    exact natDegree_map_le

theorem outer_eval (m : ℕ) (r : ℂ) : (outer m).eval r = (D m r).discr := by
  change evalRingHom r _ = _
  have h : ((universal m).map (evalRingHom r)).natDegree = (universal m).natDegree := by
    rw [spec,universal_degree,(fixed_degree m r).1]
  rw [outer,discr_map _ _ h,spec]

#print axioms D_eval
#print axioms fixed_degree
#print axioms outer_eval

end CubicAppell.Quartic
