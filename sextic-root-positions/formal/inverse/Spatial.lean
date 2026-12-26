import FiveReal
import ActualRecord

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Timing

def rootCost (h : ℂ) := min (bottleneck (Q h).roots (Q (-h)).roots)
    (bottleneck (Q h).roots ((Q (-h)).roots.map Neg.neg))

namespace Five
variable (f : Five)

def input (h : ℂ) : Option (Fin 5) → ℂ
  | none => 5/6
  | some i => -1/6 + h * (f.z i : ℂ)

def flip : Option (Fin 5) → Option (Fin 5) := Option.map Fin.rev

theorem flip_inj : Function.Injective flip := by
  apply Function.LeftInverse.injective (g := flip)
  intro i
  cases i <;> simp [flip]

theorem mem_input (h : ℂ) (i) : f.input h i ∈ (Q h).roots := by
  rw [mem_roots (centred h).1.ne_zero, IsRoot.def]
  cases i with
  | none => exact fixed _
  | some i =>
    have ez : cluster (f.z i : ℂ) = 0 := by simpa [cluster] using congrArg Complex.ofReal (f.root i)
    rw [input,at_cluster,ez,mul_zero]

theorem cont (i) : Continuous (fun h => f.input h i) := by
  cases i <;> simp only [input] <;> fun_prop

theorem separated : ∀ᶠ h in 𝓝[≠] (0:ℂ), Function.Injective (f.input h) := by
  have sep : ∀ᶠ h in 𝓝 (0:ℂ), ∀ i, f.input h (some i) ≠ 5/6 :=
    eventually_all.mpr fun i => ((f.cont (some i)).tendsto 0).eventually_ne (by norm_num [input])
  filter_upwards [self_mem_nhdsWithin,sep.filter_mono nhdsWithin_le_nhds] with h hn nh
  intro i j e
  cases i <;> cases j
  · rfl
  · exact ((nh _ ) e.symm).elim
  · exact ((nh _ ) e).elim
  simp only [input,add_right_inj] at e
  exact congrArg some (f.inc.injective (Complex.ofReal_injective (mul_left_cancel₀ (show h ≠ 0 from hn) e)))

theorem spacing (h : ℂ) (i j : Fin 5) :
    dist (f.input h (some i)) (f.input (-h) (some j)) = ‖h‖ * |f.z i + f.z j| := by
  rw [dist_eq_norm_sub, show f.input h (some i) - f.input (-h) (some j) =
    h * ((f.z i+f.z j : ℝ):ℂ) by simp only [input,Complex.ofReal_add]; ring,
    norm_mul, Complex.norm_real, Real.norm_eq_abs]

theorem gap_pos : 0 < f.gap := lt_trans (by norm_num) f.gap_range.1

theorem remote :
    ∀ᶠ h in 𝓝 (0:ℂ), ‖h‖*f.gap < dist (f.input h (some 2)) (5/6) ∧
      ∀ j, ‖h‖*f.gap < dist (5/6) (-f.input (-h) j) := by
  have small : Tendsto (fun h : ℂ => ‖h‖*f.gap) (𝓝 0) (𝓝 0) := by
    simpa using! ((continuous_norm.mul continuous_const :
      Continuous (fun h : ℂ => ‖h‖*f.gap)).tendsto 0)
  apply Eventually.and
  · exact small.eventually_lt (((f.cont (some 2)).dist continuous_const).tendsto 0)
      (dist_pos.mpr (by norm_num [input]))
  apply eventually_all.mpr
  intro j
  exact small.eventually_lt ((continuous_const.dist
    ((f.cont j).comp continuous_neg).neg).tendsto 0)
    (dist_pos.mpr (by cases j <;> norm_num [Function.comp_def,input]))

theorem exact_cost :
    ∀ᶠ h in 𝓝[≠] (0:ℂ), rootCost h = ‖h‖ * f.gap ∧
      ‖h‖ * f.gap < bottleneck (Q h).roots ((Q (-h)).roots.map Neg.neg) := by
  filter_upwards [f.separated, neg_near.eventually f.separated,
    f.remote.filter_mono nhdsWithin_le_nhds] with h inj inj' far
  let a := f.input h
  let b := f.input (-h) ∘ flip
  have deg (t : ℂ) : (Q t).natDegree = Fintype.card (Option (Fin 5)) := by
    rw [(centred t).2.1]; simp
  have ea := (full_list (Q h) (z := a) (deg h) inj (f.mem_input h)).1
  have eb := (full_list (Q (-h)) (z := b) (deg _) (inj'.comp flip_inj)
    (fun i => f.mem_input _ (flip i))).1
  have eq : bottleneck (listOf a) (listOf b) = ‖h‖ * f.gap := by
    apply le_antisymm
    · apply below (mul_nonneg (norm_nonneg _) f.gap_pos.le)
      refine ⟨Finset.univ.val.map (fun i => (a i,b i)),?_,?_,?_⟩
      · rw [Multiset.map_map]; rfl
      · rw [Multiset.map_map]; rfl
      intro z hz
      obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
      cases i with
      | none =>
        change dist (5/6:ℂ) (5/6) ≤ _
        rw [dist_self]; exact mul_nonneg (norm_nonneg _) f.gap_pos.le
      | some i =>
        change dist (f.input h (some i)) (f.input (-h) (some i.rev)) ≤ _
        rw [spacing]; exact mul_le_mul_of_nonneg_left (f.upper i) (norm_nonneg _)
    have m := optimal (show (listOf a).card = (listOf b).card by rw [list_card,list_card])
    obtain ⟨y,hy,e⟩ := hit m.2 (list_mem.mpr ⟨some 2,rfl⟩)
    obtain ⟨j,rfl⟩ := list_mem.mp hy
    apply le_trans _ e
    cases j with
    | none => exact far.1.le
    | some j =>
      change _ ≤ dist (f.input h (some 2)) (f.input (-h) (some j.rev))
      rw [spacing]; exact mul_le_mul_of_nonneg_left (f.lower _) (norm_nonneg _)
  have r : ‖h‖ * f.gap < bottleneck (listOf a) ((listOf b).map Neg.neg) := by
    have m := optimal (show (listOf a).card = ((listOf b).map Neg.neg).card by
      rw [Multiset.card_map,list_card,list_card])
    obtain ⟨y,hy,e⟩ := hit m.2 (list_mem.mpr ⟨none,rfl⟩)
    obtain ⟨x,hx,rfl⟩ := Multiset.mem_map.mp hy
    obtain ⟨j,rfl⟩ := list_mem.mp hx
    exact lt_of_lt_of_le (far.2 (flip j)) e
  rw [rootCost, ← ea, ← eb,eq,min_eq_left r.le]
  exact ⟨rfl,r⟩

theorem calibrated :
    0 < ‖price‖/f.gap^5 ∧ Tendsto (fun h => timingCost h / (rootCost h)^5)
      (𝓝[≠] (0:ℂ)) (𝓝 (‖price‖ / f.gap^5)) := by
  refine ⟨div_pos positive_price (pow_pos f.gap_pos _), (sharp_timing.2.div_const (f.gap^5)).congr' ?_⟩
  filter_upwards [f.exact_cost] with h e
  rw [e.1,mul_pow]
  simp only [div_eq_mul_inv,mul_inv_rev]
  ring

end Five
end Positions
