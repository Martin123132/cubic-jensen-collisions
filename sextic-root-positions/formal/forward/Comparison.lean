import LocalBound
import Prices

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


variable {n : ℕ}

/-- Compare the two orders, with no sign restriction on the proposed constant. -/
theorem asymptotic (hn : 2 ≤ n) {α B L ε : ℝ} (ha : 2/(n:ℝ) < α) (C : ℝ)
    (hb : 0 < B) (hl : 0 ≤ L) (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ d : ℝ, 0 ≤ d → d ≤ L*h^n →
      d < ε ∧ h^2*B < ε ∧ C*d^α < h^2*B := by
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have ap : 0 < α := (by positivity : 0 < 2/(n:ℝ)).trans ha
  have pos : 0 < (n:ℝ)*α - 2 := sub_pos.mpr ((div_lt_iff₀' npos).mp ha)
  have lim : Tendsto (fun h : ℝ => h) (𝓝[>] 0) (𝓝 0) := tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  have sm : Tendsto (fun h : ℝ => L*h^n) (𝓝[>] 0) (𝓝 0) := by
    simpa [zero_pow (show n ≠ 0 by omega)] using (lim.pow n).const_mul L
  have tm : Tendsto (fun h : ℝ => h^2*B) (𝓝[>] 0) (𝓝 0) := by
    simpa using (lim.pow 2).mul_const B
  have frac := (lim.rpow_const_nhds_zero pos).const_mul (|C| * L^α)
  rw [mul_zero] at frac
  filter_upwards [self_mem_nhdsWithin,sm.eventually (gt_mem_nhds he),
    tm.eventually (gt_mem_nhds he),frac.eventually (gt_mem_nhds hb)] with h hh sh th fh
  have hp : 0 < h := hh
  intro d hd ed
  refine ⟨ed.trans_lt sh,th,?_⟩
  calc
    C*d^α ≤ |C| *(L*h^n)^α := mul_le_mul (le_abs_self _) (Real.rpow_le_rpow hd ed ap.le)
      (Real.rpow_nonneg hd _) (abs_nonneg _)
    _ = h^2*(|C| *L^α*h^((n:ℝ)*α-2)) := by
      have e : h^2 * h^((n:ℝ)*α-2) = h^((n:ℝ)*α) := by
        rw [← Real.rpow_natCast h 2,← Real.rpow_add hp]
        norm_num
      rw [Real.mul_rpow hl (pow_nonneg hp.le n),← Real.rpow_natCast_mul hp.le,← e]
      ring
    _ < h^2*B := mul_lt_mul_of_pos_left fh (by positivity)

theorem spatial_pos {P Q : ℂ[X]} {R : ℝ} (hn : 2 ≤ n) (hr : 0 < R)
    (p : P.Monic) (q : Q.Monic) (dp : P.natDegree = n) (dq : Q.natDegree = n)
    (bp : Bounded P R) (bq : Bounded Q R) (ht : 0 < bottleneck (times P) (times Q)) :
    0 < spatial P Q := by
  obtain ⟨u,v,_,_,_,_,h⟩ := oriented hn hr.le p q dp dq bp bq
  apply lt_of_le_of_ne (dist_nonneg.trans h)
  intro e
  obtain ⟨K,_,k⟩ := forward_bound n hn
  have z := ht.trans_le (k P Q R p q dp dq hr.le bp bq)
  have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [← e,Real.zero_rpow (by positivity),mul_zero] at z
  exact lt_irrefl _ z

end Sharp
