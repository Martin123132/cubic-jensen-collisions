import Family

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem scale (c d b x : ℝ) (m : ℕ) :
    val (c*b^2) (d*b^3) m (b*x) = b^m * val c d m x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [val,W] <;> ring
    | j+3 =>
      unfold val at *
      rw [W.eq_4 _ _ j,W.eq_4 c d j]
      simp only [eval_add,eval_mul,eval_X,eval_C,ih (j+2) (by omega),ih (j+1) (by omega),
        ih j (by omega),pow_add]
      ring

theorem scale_card (c d b : ℝ) (hb : b ≠ 0) (m : ℕ) :
    (rootsR c d m).card = (rootsR (c*b^2) (d*b^3) m).card := by
  apply Finset.card_bij (fun x _ => b*x)
  · intro x hx
    rw [in_roots,scale,(in_roots _ _ _ _).mp hx,mul_zero]
  · intro x _ y _ h
    exact mul_left_cancel₀ hb h
  · intro y hy
    refine ⟨y/b,?_,mul_div_cancel₀ _ hb⟩
    rw [in_roots] at hy ⊢
    have e := scale c d b (y/b) m
    rw [mul_div_cancel₀ _ hb,hy] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m hb)

@[simp] theorem pure (n : ℕ) (x : ℝ) : val 0 0 n x = x^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [val,W]
    | j+3 =>
      unfold val at *
      rw [W.eq_4]
      simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,ih (j+2) (by omega)]
      ring

theorem lead (c d : ℝ) (n : ℕ) {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    ∀ᶠ x in l, 0 < (x⁻¹)^n * val c d n x := by
  have hc : Continuous (fun u : ℝ => val (c*u^2) (d*u^3) n 1) :=
    val_cont (by fun_prop) (by fun_prop) continuous_const _
  have he : 0 < val (c*0^2) (d*0^3) n 1 := by simp
  filter_upwards [h.eventually (hc.continuousAt.eventually (Ioi_mem_nhds he)),hne] with x hx h0
  rw [← scale,inv_mul_cancel₀ h0]
  exact hx

theorem flag_bot (c d : ℝ) (n : ℕ) :
    ∀ᶠ x in atBot, flag (val c d (n+1)) (val c d n) x = 1 := by
  have hn : ∀ᶠ x : ℝ in atBot, x ≠ 0 := (eventually_lt_atBot 0).mono fun _ h => h.ne
  filter_upwards [lead c d (n+1) tendsto_inv_atBot_zero hn,
    lead c d n tendsto_inv_atBot_zero hn,eventually_lt_atBot 0] with x h1 h2 hx
  have e := mul_pos h1 h2
  rw [mul_mul_mul_comm,pow_succ,mul_right_comm ((x⁻¹)^n),← pow_two] at e
  have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((x⁻¹)^n)) (inv_nonpos.mpr hx.le)
  apply flag_one
  by_contra! hge
  exact e.not_ge (mul_nonpos_of_nonpos_of_nonneg hl hge)

theorem flag_top (c d : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, flag (val c d (n+1)) (val c d n) x = 0 := by
  have hn : ∀ᶠ x : ℝ in atTop, x ≠ 0 := (eventually_gt_atTop 0).mono fun _ h => h.ne'
  filter_upwards [lead c d (n+1) tendsto_inv_atTop_zero hn,
    lead c d n tendsto_inv_atTop_zero hn,eventually_gt_atTop 0] with x h1 h2 hx
  have hp := inv_pos.mpr hx
  exact flag_zero (mul_pos (pos_of_mul_pos_right h1 (by positivity))
    (pos_of_mul_pos_right h2 (by positivity)))

#print axioms scale
#print axioms scale_card
#print axioms flag_bot
#print axioms flag_top
end CubicAppell.Census
