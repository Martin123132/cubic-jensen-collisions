import Splitting

/- Compactify the exterior ray without assuming continuous labels for the roots. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Filter Topology

def reversedAt (a t u : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1+a*u
  | 2 => (1+a*u)^2 + 2*t*u^2
  | j+3 => (1+a*u)*reversedAt a t u (j+2) +
      2*t*((j:ℂ)+2)*u^2*reversedAt a t u (j+1) +
      (((j:ℂ)+2)*(j+1)/4)*u^3*reversedAt a t u j

theorem rev_zero (a t : ℂ) (m : ℕ) : reversedAt a t 0 m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [reversedAt]
    | j+3 => simp [reversedAt,ih (j+2) (by omega)]

theorem rev_cont (a : ℂ) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => reversedAt a p.1 p.2 m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp only [reversedAt]; fun_prop
    | j+3 =>
      have h2 := ih (j+2) (by omega)
      have h1 := ih (j+1) (by omega)
      have h0 := ih j (by omega)
      simp only [reversedAt.eq_4]
      fun_prop

theorem rev_eval (a t u : ℂ) (hu : u ≠ 0) (m : ℕ) :
    reversedAt a t u m = u^m * cubic t m (a + u⁻¹) := by
  simp only [cubic_as_eval]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [reversedAt,P]
    | 1 | 2 => simp [reversedAt,P]; field_simp; ring
    | j+3 =>
      rw [reversedAt.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      simp only [eval_add,eval_mul,eval_C,eval_X,pow_add]
      field_simp
      ring

/-- A uniform exclusion on the whole closed ray, including its finite endpoint. -/
theorem clear_ray {q a r : ℝ} {n : ℕ} (hr : 0 < r)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∀ᶠ t : ℝ in 𝓝 q, ∀ x : ℝ, a+r ≤ x → cubic t (n+2) x ≠ 0 := by
  have h : ∀ᶠ t : ℝ in 𝓝 q, ∀ u ∈ Set.Icc (0:ℝ) r⁻¹,
      reversedAt a t u (n+2) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t u : ℝ => reversedAt a t u (n+2) ≠ 0)
    intro u hu
    apply (rev_cont a (n+2)).continuousAt.eventually_ne
    change reversedAt a q u (n+2) ≠ 0
    by_cases h0 : u = 0
    · simp [h0,rev_zero]
    have hp := lt_of_le_of_ne hu.1 (Ne.symm h0)
    have hc := Complex.ofReal_ne_zero.mpr h0
    rw [rev_eval _ _ _ hc]
    apply mul_ne_zero (pow_ne_zero _ hc)
    intro hx
    have hne : (a:ℂ) + (u:ℂ)⁻¹ ≠ a := by
      intro he
      exact inv_ne_zero hc (add_left_cancel (he.trans (add_zero _).symm))
    have hlt := rightmost q n a hz hd _ hx (by simp) hne
    rw [← Complex.ofReal_inv,← Complex.ofReal_add,Complex.ofReal_re,Complex.ofReal_re] at hlt
    exact (not_lt_of_ge (le_add_of_nonneg_right (inv_pos.mpr hp).le)) hlt
  filter_upwards [h] with t ht
  intro x hx he
  have hx' : r ≤ x-a := by linarith
  have hp := hr.trans_le hx'
  have hu := ht (x-a)⁻¹ ⟨(inv_pos.mpr hp).le,by
    simpa only [one_div] using one_div_le_one_div_of_le hr hx'⟩
  apply hu
  rw [rev_eval _ _ _ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne'),
    Complex.ofReal_inv,inv_inv,Complex.ofReal_sub,add_sub_cancel,he,mul_zero]

#print axioms rev_eval
#print axioms clear_ray
end CubicAppell.Split
