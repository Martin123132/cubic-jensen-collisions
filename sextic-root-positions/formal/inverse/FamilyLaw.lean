import Seventh

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Sextic

namespace Charts
variable (Y : Charts)

/-- One constant for all fifteen remainders, and no common time even across lists. -/
theorem uniform :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ h in 𝓝[≠] (0:ℂ),
      ∀ i, ‖Y.times h i - Y.times (-h) i - price i * h^5‖ ≤ C * ‖h‖^7 ∧
        Y.times h i ≠ Y.times (-h) i := by
  choose r hr using Y.seventh
  let c : Label → ℝ := fun i => ‖r i 0‖
  refine ⟨‖c‖ + 1, by positivity, eventually_all.mpr fun i => ?_⟩
  obtain ⟨⟨U,hU,dr⟩, eq⟩ := hr i
  have bound := (dr.differentiableAt hU).continuousAt.tendsto.norm.eventually
    (gt_mem_nhds (show ‖r i 0‖ < ‖c‖ + 1 from lt_of_le_of_lt
      (by simpa [c] using norm_le_pi_norm c i) (lt_add_one _)))
  filter_upwards [bound.filter_mono nhdsWithin_le_nhds,
    (Y.signed i).eventually_ne (price_ne i)] with h b ne
  refine ⟨?_,fun e => ne (by rw [e,sub_self,zero_div])⟩
  rw [eq,add_sub_cancel_left,norm_mul,norm_pow,mul_comm]
  exact mul_le_mul_of_nonneg_right (le_of_lt b) (by positivity)

include Y in
theorem cross_free : ∀ᶠ h in 𝓝[≠] (0:ℂ), ∀ t ∈ collisions h, t ∉ collisions (-h) := by
  obtain ⟨_,_,hu⟩ := Y.uniform
  filter_upwards [hu,Y.exhaust,neg_near.eventually Y.exhaust,Y.best] with h b e g m
  rw [← e.1, ← g.1]
  intro t ht neg
  obtain ⟨i,rfl⟩ := list_mem.mp ht
  obtain ⟨j,eq⟩ := list_mem.mp neg
  by_cases same : i = j
  · subst j; exact (b i).2 eq.symm
  have w := m.2 i j same
  rw [eq,dist_self,m.1] at w
  exact w.not_ge (norm_nonneg _)

end Charts

/-- The signed coefficient, the error, the labels, the geometry and the optimum
    all refer to one family, in the original heat coordinate. -/
theorem family_law :
    ∃ (f : Five) (Y : Charts) (C : ℝ), 0 < C ∧
      Fintype.card Label = 15 ∧ (∀ i, price i ≠ 0) ∧
      (∀ h : ℝ, 0 < h → h < 1/3 → SixReal (Q h) ∧ SixReal (Q (-h))) ∧
      (0 < ‖price‖ / f.gap^5 ∧ Tendsto (fun h => timingCost h / (rootCost h)^5)
        (𝓝[≠] (0:ℂ)) (𝓝 (‖price‖ / f.gap^5))) ∧
      ∀ᶠ h in 𝓝[≠] (0:ℂ),
        rootCost h = ‖h‖ * f.gap ∧
        listOf (Y.times h) = (heat (Q h)).discr.roots ∧
        listOf (Y.times (-h)) = (heat (Q (-h))).discr.roots ∧
        (collisions h).Nodup ∧ (collisions (-h)).Nodup ∧
        (∀ t ∈ collisions h, t ∉ collisions (-h)) ∧
        (∀ i, ‖Y.times h i - Y.times (-h) i - price i * h^5‖ ≤ C * ‖h‖^7) ∧
        timingCost h = ‖Y.times h - Y.times (-h)‖ ∧
        ∀ i j, i ≠ j → timingCost h < dist (Y.times h i) (Y.times (-h) j) := by
  obtain ⟨f⟩ := five_real
  obtain ⟨Y⟩ := build_charts
  obtain ⟨C,hC,b⟩ := Y.uniform
  refine ⟨f,Y,C,hC,fifteen,price_ne,fun _ hp hs => f.real_pair hp hs,f.calibrated,?_⟩
  filter_upwards [f.exact_cost,Y.exhaust,neg_near.eventually Y.exhaust,
    Y.cross_free,b,Y.best] with h s e g x r m
  exact ⟨s.1,e.1,g.1,e.2,g.2,x,fun i => (r i).1,m.1,m.2⟩

end Positions
