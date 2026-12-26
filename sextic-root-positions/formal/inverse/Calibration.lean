import SliceCosts

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000


theorem from_right : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

theorem ray (f : Five) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), D h = factor h * (h*f.gap) ∧ 0 < D h := by
  filter_upwards [approach.eventually f.exact_cost,self_mem_nhdsWithin] with h eq hp
  have pos : 0 < h := hp
  rw [D_eq,eq.1,Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos]
  exact ⟨rfl,mul_pos (factor_pos h) (mul_pos pos f.gap_pos)⟩

theorem distance_price (f : Five) :
    Tendsto (fun h => D h / h) (𝓝[>] (0:ℝ)) (𝓝 (6 * f.gap)) := by
  apply (factor_limit.mul_const f.gap).congr'
  filter_upwards [ray f,self_mem_nhdsWithin] with h e hp
  have pos : 0 < h := hp
  rw [e.1]
  field_simp

theorem time_price :
    Tendsto (fun h => T h / h^5) (𝓝[>] (0:ℝ)) (𝓝 (36 * ‖price‖)) := by
  have lim := (factor_limit.pow 2).mul (sharp_timing.2.comp approach)
  norm_num only [show (6:ℝ)^2 = 36 from by norm_num] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  have pos : 0 < h := hp
  change (factor h)^2 * (timingCost (h:ℂ) / ‖(h:ℂ)‖^5) = _
  rw [Complex.norm_real,Real.norm_eq_abs,abs_of_pos pos,T_eq,mul_div_assoc]

theorem positive_time : ∀ᶠ h in 𝓝[>] (0:ℝ), 0 < T h := by
  have pos : 0 < 36 * ‖price‖ := mul_pos (by norm_num) positive_price
  filter_upwards [time_price.eventually (lt_mem_nhds pos),self_mem_nhdsWithin] with h t hp
  have ph : 0 < h := hp
  exact (div_pos_iff_of_pos_right (pow_pos ph 5)).mp t

theorem small_time : Tendsto T (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have t := time_price.mul (from_right.pow 5)
  norm_num at t
  apply t.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  exact div_mul_cancel₀ _ (pow_ne_zero 5 (ne_of_gt (show 0 < h from hp)))

theorem small_space : Tendsto D (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨f⟩ := five_real
  have d := (distance_price f).mul from_right
  rw [mul_zero] at d
  apply d.congr'
  filter_upwards [self_mem_nhdsWithin] with h hp
  exact div_mul_cancel₀ _ (ne_of_gt (show 0 < h from hp))

/-- The timing-to-spatial calibration loses precisely a factor 6^3. -/
theorem calibration (f : Five) :
    0 < ‖price‖ / (216 * f.gap^5) ∧
    Tendsto (fun h => T h / D h ^ 5) (𝓝[>] (0:ℝ)) (𝓝 (‖price‖ / (216*f.gap^5))) := by
  have g := f.gap_pos
  have p := positive_price
  refine ⟨by positivity,?_⟩
  have c := time_price.div ((distance_price f).pow 5) (by positivity)
  rw [show 36*‖price‖ / (6*f.gap)^5 = ‖price‖ / (216*f.gap^5) by field_simp; ring] at c
  apply c.congr'
  filter_upwards [ray f,self_mem_nhdsWithin] with h e hp
  have pos : 0 < h := hp
  have hd := e.2
  change T h / h^5 / (D h / h)^5 = _
  field_simp

end Slice
