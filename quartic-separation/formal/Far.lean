import Endpoints
import Stable

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def count (m : ℕ) (t : ℝ) := (rootsR (2*t) 1 m).card

theorem far {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, count m (c*b^2/2) = (rootsR c 0 m).card := by
  have h := stable_all (c := fun _ => c) (d := fun t => t) continuous_const continuous_id
    m 0 (fun x => herm_simple c x hc m)
  have ht : Tendsto (fun b : ℝ => (b⁻¹)^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
  filter_upwards [ht.eventually h,eventually_gt_atTop 0] with b hb hpos
  rw [count,show 2*(c*b^2/2) = c*b^2 by ring]
  have he := scale_card c ((b⁻¹)^3) b hpos.ne' m
  rw [← mul_pow,inv_mul_cancel₀ hpos.ne',one_pow] at he
  exact he.symm.trans hb

theorem far_ends (m : ℕ) (S : Finset ℝ) :
    (∃ q, count m q = m ∧ q ∉ S ∧ cut S q = 0) ∧
    (∃ q, count m q = m%2 ∧ q ∉ S ∧ cut S q = S.card) := by
  have hp : Tendsto (fun b : ℝ => 1*b^2/2) atTop atTop := by
    simp only [one_mul]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hn : Tendsto (fun b : ℝ => -1*b^2/2) atTop atBot := by
    simpa only [Function.comp_def,neg_one_mul,one_mul,neg_div] using tendsto_neg_atTop_atBot.comp hp
  constructor
  · obtain ⟨a,ha⟩ := S.bddBelow
    obtain ⟨b,hb,hb',hcut⟩ := ((far (by norm_num : (-1:ℝ) ≠ 0) m).and
      ((hn.eventually (eventually_lt_atBot a)).and (hn.eventually (cut_bot S)))).exists
    exact ⟨_,hb.trans (herm_neg m),fun h => hb'.not_ge (ha h),hcut⟩
  · obtain ⟨a,ha⟩ := S.bddAbove
    obtain ⟨b,hb,hb',hcut⟩ := ((far (by norm_num : (1:ℝ) ≠ 0) m).and
      ((hp.eventually (eventually_gt_atTop a)).and (hp.eventually (cut_top S)))).exists
    exact ⟨_,hb.trans (herm_pos m),fun h => hb'.not_ge (ha h),hcut⟩

#print axioms far
#print axioms far_ends
end CubicAppell.Census
