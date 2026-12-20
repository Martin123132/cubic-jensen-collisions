import ContactFactor

/- A unique double point gives a first-order zero of the adjacent resultant. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Event
open Polynomial

theorem moving_factor (q a : ℂ) (n : ℕ)
    (hz : (P q (n+2)).eval a = 0) (hd : (P q (n+2)).derivative.eval a = 0) :
    ∃ (d : ℂ) (h : E[X]), liftP q (n+1) = (X - C (pair a d))*h := by
  have hn := noTriple q a n hz hd
  have he : (P q (n+1)).derivative.eval a ≠ 0 := by
    intro hh
    apply hn
    rw [appell _ (n+1),derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,hh,mul_zero]
  have hc : ((n+1:ℕ):ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (n+1)
  rw [appell,eval_mul,eval_C] at hd
  have hg := (mul_eq_zero.mp hd).resolve_left hc
  refine ⟨-(P q (n+1)).derivative.derivative.eval a / (P q (n+1)).derivative.eval a, ?_⟩
  apply dvd_iff_isRoot.mpr
  rw [IsRoot,eval_lift,hg]
  apply TrivSqZeroExt.ext
  · simp
  · simp only [vel_pair,TrivSqZeroExt.snd_zero]
    field_simp
    ring

private theorem split_clock (q a d : ℂ) (n : ℕ) (h : E[X])
    (fac : liftP q (n+1) = (X - C (pair a d))*h) :
    atHeat q (clock n) = (liftP q (n+2)).eval (pair a d) *
      resultant h (liftP q (n+2)) h.natDegree (n+2) := by
  have hh := (monic_X_sub_C _).of_mul_monic_left (show ((X-C (pair a d))*h).Monic by
    rw [← fac]; exact (lift_shape q (n+1)).1)
  have deg : (X-C (pair a d)).natDegree + h.natDegree = n+1 := by
    rw [← (monic_X_sub_C _).natDegree_mul hh, ← fac,(lift_shape q (n+1)).2]
  have hf := (lift_shape q (n+2)).2.le
  have split := resultant_mul_left (X-C (pair a d)) h (liftP q (n+2)) (n+2) hf
  rw [deg,← fac,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ hf] at split
  rw [clock,← resultant_map_map]
  exact split

theorem clock_simple (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    (clock n).derivative.eval (q:ℂ) ≠ 0 := by
  have hu := hz
  have hv := hd
  rw [cubic_as_eval] at hu
  rw [cubic_deriv] at hv
  dsimp only at hu hv
  have hn := noTriple (q:ℂ) a n hu hv
  obtain ⟨d,h,fac⟩ := moving_factor (q:ℂ) a n hu hv
  have hr := residual_unit q n a d h hz hd fac
  change (atHeat q (clock n)).snd ≠ 0
  rw [split_clock _ _ _ _ _ fac,eval_lift,DualNumber.snd_mul,val_pair,vel_pair,hu,hv,
    zero_mul,zero_add,zero_mul,add_zero]
  exact mul_ne_zero hn hr

#print axioms moving_factor
#print axioms clock_simple
end CubicAppell.Event
