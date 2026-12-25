import Charts

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

def quotientDist (x y : Source) := min (dist x y) (dist x (mirror y))

theorem quot_le (x y : Source) (s : Bool) : quotientDist x y ≤ dist x (act s y) := by
  cases s
  · exact min_le_left _ _
  · exact min_le_right _ _

variable {b d : ℂ}

/-- The three discs and the two even pivots are fixed on a common source ball.
The matching and common sign can change with both inputs. -/
theorem three_disc_law (h0 : b ≠ 0 ∨ d ≠ 0) :
    ∃ (f : Frame b d) (g : f.System) (k l : Fin 3) (δ K : ℝ),
      (f.point k).M ≠ (f.point l).M ∧ 0 < δ ∧ 0 ≤ K ∧
      (∀ x ∈ Metric.ball (base b d) δ, Frame.Stable g x) ∧
      ∀ x ∈ Metric.ball (base b d) δ, ∀ y ∈ Metric.ball (base b d) δ,
        ∃ (s : Bool) (i j : Fin 3), i ≠ j ∧ (f.point i).L ≠ (f.point j).L ∧
          (∀ u, dist ((g u).mean x) ((g u).mean (act s y)) ≤ timing x y) ∧
          dist ((g i).split x) ((g i).split (act s y)) ≤ timing x y ∧
          dist ((g j).split x) ((g j).split (act s y)) ≤ timing x y ∧
          dist x (act s y) ≤ K * timing x y := by
  obtain ⟨f⟩ := three_discs h0
  obtain ⟨g⟩ := f.system_exists
  obtain ⟨k,l,ev⟩ := f.even
  obtain ⟨K,hK,U,hU,lower⟩ := Frame.common_lower g ev
  obtain ⟨δ,hδ,h⟩ := Metric.eventually_nhds_iff_ball.mp
    ((Frame.stable_near g).and (show ∀ᶠ x in 𝓝 (base b d), x ∈ U from hU))
  refine ⟨f,g,k,l,δ,K,ev,hδ,hK,fun x hx => (h x hx).1,?_⟩
  intro x hx y hy
  obtain ⟨s,i,j,ne,od,hm,hi,hj⟩ := Frame.align g (h x hx).1 (h y hy).1
  refine ⟨s,i,j,ne,od,hm,hi,hj,?_⟩
  apply (lower i j ne x (h x hx).2 _ (h _ (Frame.ball_act s hy)).2).trans
  apply mul_le_mul_of_nonneg_left _ hK
  simp only [Frame.chart,Prod.dist_eq,max_le_iff]
  exact ⟨hm k,hm l,hi,hj⟩

/-- T1 (9) on the slice, at every nonzero even base, including singular records. -/
theorem even_timing_bound (h0 : b ≠ 0 ∨ d ≠ 0) :
    ∃ δ K : ℝ, 0 < δ ∧ 0 ≤ K ∧
      ∀ x ∈ Metric.ball (base b d) δ, ∀ y ∈ Metric.ball (base b d) δ,
        quotientDist x y ≤ K * timing x y := by
  obtain ⟨_,_,_,_,δ,K,_,hδ,hK,_,h⟩ := three_disc_law h0
  refine ⟨δ,K,hδ,hK,?_⟩
  intro x hx y hy
  obtain ⟨s,_,_,_,_,_,_,_,le⟩ := h x hx y hy
  exact (quot_le _ _ s).trans le

end Timing
