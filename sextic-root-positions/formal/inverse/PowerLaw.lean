import Calibration

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- The scalar identity used before passing to the limit. -/
theorem split_power {h x y : ℝ} (hp : 0 < h) (hx : 0 < x) (hy : 0 < y) (a : ℝ) :
    (x / h^5)^a * h^((5:ℝ)*a - 1) / (y/h) = x^a / y := by
  have scale : h^((5:ℝ)*a) = (h^(5:ℕ))^a := by
    simpa using Real.rpow_natCast_mul hp.le 5 a
  rw [Real.div_rpow hx.le (by positivity),Real.rpow_sub_one hp.ne',scale]
  have nz := (Real.rpow_pos_of_pos (pow_pos hp 5) a).ne'
  field_simp

/-- No parameter or base sextic depends on the proposed constant. -/
theorem relative {a : ℝ} (ha : 1/5 < a) :
    Tendsto (fun h => T h ^ a / D h) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  obtain ⟨f⟩ := five_real
  have g := f.gap_pos
  have p := positive_price
  have t := time_price.rpow_const (p := a) (.inl (by positivity))
  have s := from_right.rpow_const_nhds_zero (show 0 < (5:ℝ)*a - 1 by linarith)
  have lim := (t.mul s).div (distance_price f) (by positivity)
  rw [mul_zero,zero_div] at lim
  apply lim.congr'
  filter_upwards [self_mem_nhdsWithin,positive_time,ray f] with h hp ht hd
  exact split_power (show 0 < h from hp) ht hd.2 a

theorem beats {a : ℝ} (ha : 1/5 < a) (C : ℝ) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), C*T h^a < D h := by
  obtain ⟨f⟩ := five_real
  have lim := (relative ha).const_mul C
  rw [mul_zero] at lim
  filter_upwards [lim.eventually (gt_mem_nhds (show (0:ℝ) < 1 by norm_num)),
    ray f] with h bound hd
  have b : C*(T h^a / D h) < 1 := bound
  rw [← mul_div_assoc,div_lt_iff₀ hd.2,one_mul] at b
  exact b

end Slice
