import ClockSimple

/- The actual polynomial discriminant with its ordinary complex heat derivative. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell
namespace Event
open Polynomial

def scale (n : ℕ) : ℂ :=
  ((-1:ℂ)^((n+2)*(n+1)/2))⁻¹ *
    ((((n+1:ℕ):ℂ)+1)^(n+2) * (-1:ℂ)^((n+2)*(n+1)))

theorem scale_ne (n : ℕ) : scale n ≠ 0 := by
  have h : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  unfold scale
  exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
    (mul_ne_zero (pow_ne_zero _ h) (pow_ne_zero _ (by norm_num)))

theorem discr_identity (n : ℕ) (t : ℂ) :
    (P t (n+2)).discr = scale n * (clock n).eval t := by
  obtain ⟨hm,hdeg⟩ := shape_P t (n+2)
  have hp : 0 < (P t (n+2)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have he := resultant_deriv hp
  rw [hdeg,hm.leadingCoeff,mul_one,show n+2-1 = n+1 by omega,appell _ (n+1),
    resultant_C_mul_right,resultant_comm] at he
  rw [scale,clock_eval,mul_assoc]
  apply (eq_inv_mul_iff_mul_eq₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))).mpr
  rw [← he]; ring

end Event
open Event

theorem discr_contact (t : ℂ) (n : ℕ) :
    (P t (n+2)).discr = 0 ↔ ∃ a : ℂ, cubic t (n+2) a = 0 ∧
      deriv (cubic t (n+2)) a = 0 := by
  rw [discr_identity,mul_eq_zero,clock_zero]
  simp only [scale_ne,false_or]

theorem simple_heat (q : ℝ) (n : ℕ) (hz : (P (q:ℂ) (n+2)).discr = 0) :
    deriv (fun t : ℂ => (P t (n+2)).discr) (q:ℂ) ≠ 0 := by
  obtain ⟨a,ha,hd⟩ := (discr_contact _ n).mp hz
  have hf : (fun t : ℂ => (P t (n+2)).discr) =
      fun t => scale n * (clock n).eval t := funext (discr_identity n)
  rw [hf,(((clock n).hasDerivAt (q:ℂ)).const_mul (scale n)).deriv]
  exact mul_ne_zero (scale_ne n) (clock_simple q n a ha hd)

/-- At any real zero of the degree n+2 heat discriminant the parameter
    derivative is nonzero and there is precisely one double location.
    All other zeros are simple and all other real zeros are smaller. -/
theorem real_event (q : ℝ) (n : ℕ) (hz : (P (q:ℂ) (n+2)).discr = 0) :
    deriv (fun t : ℂ => (P t (n+2)).discr) (q:ℂ) ≠ 0 ∧
    ∃ a : ℂ, cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      a.im = 0 ∧ deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      ∀ b : ℂ, cubic q (n+2) b = 0 → b ≠ a →
        deriv (cubic q (n+2)) b ≠ 0 ∧ (b.im = 0 → b.re < a.re) := by
  obtain ⟨a,ha,hd⟩ := (discr_contact _ n).mp hz
  exact ⟨simple_heat q n hz,a,ha,hd,collision_location q n a ha hd⟩

#check discr_contact
#check real_event
#print axioms Event.discr_identity
#print axioms discr_contact
#print axioms simple_heat
#print axioms real_event
end CubicAppell
