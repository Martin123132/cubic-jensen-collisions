import Clocks
import Tally
import Prefix

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Sextic Timing

/-- Actual degree-fifteen time polynomial, with its original leading coefficient. -/
def delta (h : ℂ) := (heat (Q h)).discr

def collisions (h : ℂ) := (delta h).roots

theorem normalized (h : ℂ) : (record (Q h)).roots = collisions h := by
  unfold record collisions delta
  rw [roots_C_mul _ (by norm_num)]

theorem evaluated (h t : ℂ) : (delta h).eval t = outer h t := by
  have hu : (record (Q h)).eval t =
      recVal (t + shift h) (a3 h) (b4 h) (c5 h) (d6 h) := by
    rw [Q,record_F]
    simp [rho,recVal]
  rw [← outer_chart,← exact_translation,← hu, record,eval_mul,eval_C]
  unfold delta
  rw [← mul_assoc, mul_inv_cancel₀ (by norm_num), one_mul]

theorem evaluated_inner (h s : ℂ) :
    (delta h).eval (h^2 * s) = h^20 * inner h s := by
  rw [evaluated,change_clock]

theorem card_times (h : ℂ) : (collisions h).card = 15 := by
  rw [← normalized, ← (IsAlgClosed.splits _).natDegree_eq_card_roots,
    (record_monic (centred h)).2]

theorem actual_root {h t : ℂ} (e : (delta h).eval t = 0) :
    t ∈ collisions h := by
  have hn : delta h ≠ 0 := by
    intro he
    have hc := card_times h
    simp [collisions,he] at hc
  exact (mem_roots hn).mpr e

def timingCost (h : ℂ) := bottleneck (collisions h) (collisions (-h))

namespace Charts
variable (Y : Charts)

theorem all_solve : ∀ᶠ h in 𝓝 (0:ℂ), ∀ i, Y.times h i ∈ collisions h := by
  apply eventually_all.mpr
  rintro (v|u)
  · filter_upwards [Y.outer_eq v] with h he
    apply actual_root
    rw [evaluated]; exact he
  filter_upwards [Y.inner_eq u] with h he
  apply actual_root
  rw [times,evaluated_inner,he,mul_zero]

theorem exhaust :
    ∀ᶠ h in 𝓝[≠] (0:ℂ), listOf (Y.times h) = collisions h ∧ (collisions h).Nodup := by
  filter_upwards [Y.distinct,Y.all_solve.filter_mono nhdsWithin_le_nhds] with h inj sol
  refine full_list (delta h) ?_ inj sol
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots, fifteen]
  exact card_times h

/-- Every wrong edge costs more than the optimum over all couplings. -/
theorem best :
    ∀ᶠ h in 𝓝[≠] (0:ℂ),
      timingCost h = Y.cost h ∧
      ∀ i j, i ≠ j → timingCost h < dist (Y.times h i) (Y.times (-h) j) := by
  filter_upwards [Y.exhaust,neg_near.eventually Y.exhaust,Y.natural,Y.off_diagonal]
    with h e f n off
  have eq : timingCost h = Y.cost h := by
    rw [timingCost, ← e.1, ← f.1, n]
  rw [eq]
  exact ⟨rfl,off⟩

end Charts

theorem signed_separation :
    ∃ Y : Charts,
      (∀ᶠ h in 𝓝[≠] (0:ℂ),
        listOf (Y.times h) = (heat (Q h)).discr.roots ∧
        listOf (Y.times (-h)) = (heat (Q (-h))).discr.roots ∧
        (collisions h).Nodup ∧ (collisions (-h)).Nodup ∧
        timingCost h = ‖Y.times h - Y.times (-h)‖ ∧
        ∀ i j, i ≠ j → timingCost h < dist (Y.times h i) (Y.times (-h) j)) ∧
      ∀ i, price i ≠ 0 ∧ Tendsto (fun h => (Y.times h i - Y.times (-h) i) / h^5)
          (𝓝[≠] (0:ℂ)) (𝓝 (price i)) := by
  obtain ⟨Y⟩ := build_charts
  refine ⟨Y,?_,fun i => ⟨price_ne i,Y.signed i⟩⟩
  filter_upwards [Y.exhaust,neg_near.eventually Y.exhaust,Y.best] with h e f b
  exact ⟨e.1,f.1,e.2,f.2,b.1,b.2⟩

theorem sharp_timing :
    0 < ‖price‖ ∧ Tendsto (fun h => timingCost h / ‖h‖^5)
      (𝓝[≠] (0:ℂ)) (𝓝 ‖price‖) := by
  obtain ⟨Y⟩ := build_charts
  refine ⟨positive_price,Y.cost_limit.congr' ?_⟩
  filter_upwards [Y.best] with h b
  rw [b.1]

end Positions
