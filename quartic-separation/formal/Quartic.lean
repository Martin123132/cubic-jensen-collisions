import QuarticGaps
import QTotal

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

open Multiplicity

/-- Count locations, not roots with repetition. -/
def K (m : ℕ) (v : ℂ) := {a : ℂ | (P v m).rootMultiplicity a = 2}.ncard

theorem k_eq (m : ℕ) (v : ℂ) : K m v = (contacts v m).card :=
  (all_heats m v).2.symm.trans (contacts_order v m)

def points (m : ℕ) : Finset Point :=
  (heatD m).roots.toFinset.sigma (fun v => contacts v m)

theorem card_points (m : ℕ) : (points m).card = d m := by
  rw [points,Finset.card_sigma]
  simp_rw [← k_eq]
  exact total_contacts m

theorem row_sum (m : ℕ) (i : Point) (hi : i ∈ points m) :
    (∑ j ∈ (points m).erase i, charge i j) = K m i.1 - 1 := by
  have hv := (Finset.mem_sigma.mp hi).1
  have hs : (∑ j ∈ points m, charge i j) = K m i.1 := by
    rw [points,Finset.sum_sigma,k_eq,Finset.sum_eq_single_of_mem i.1 hv]
    · simp [charge]
    · intro v _ hv'
      simp [charge,Ne.symm hv']
  have he := Finset.add_sum_erase (points m) (charge i) hi
  rw [hs,show charge i i = 1 by simp [charge]] at he
  omega

theorem energy_points (m : ℕ) : energy (points m) =
    ∑ v ∈ (heatD m).roots.toFinset, K m v * (K m v - 1) := by
  unfold energy
  rw [Finset.sum_congr rfl (row_sum m),points,Finset.sum_sigma]
  apply Finset.sum_congr rfl
  intro v _
  simp [k_eq]

theorem tracks (m : ℕ) : ∃ q x, Tracks m (points m) q x := by
  have hh : ∀ i : Point, ∃ q x, i ∈ points m → Branch m i.1 i.2 q x := by
    intro i
    by_cases hi : i ∈ points m
    · obtain ⟨h,hd⟩ := (mem_contacts _ _ _).mp (Finset.mem_sigma.mp hi).2
      obtain ⟨q,x,hx⟩ := branch m i.1 i.2 h hd
      exact ⟨q,x,fun _ => hx⟩
    exact ⟨0,0,fun he => (hi he).elim⟩
  choose q x h using hh
  exact ⟨q,x,h⟩

theorem small (m : ℕ) (hm : ¬ 2 ≤ m) : d m = 0 ∧ points m = ∅ := by
  have hd : d m = 0 := by interval_cases m <;> rfl
  exact ⟨hd,Finset.card_eq_zero.mp ((card_points m).trans hd)⟩

/-- These branches exhaust the multiset of heat roots on one punctured neighbourhood. -/
theorem complete (m : ℕ) {q x : Point → ℂ → ℂ} (h : Tracks m (points m) q x) :
    ∀ᶠ r in 𝓝[≠] (0:ℂ), (D m r).roots = (points m).val.map (fun i => q i r) ∧
      (D m r).Separable := by
  have he : ∀ᶠ r in 𝓝[≠] (0:ℂ), (∀ i ∈ points m, (D m r).eval (q i r) = 0) ∧
      Set.InjOn (fun i => q i r) (points m) := by
    by_cases hm : 2 ≤ m
    · exact separated hm h
    · exact Eventually.of_forall fun r => by simp [(small m hm).2]
  filter_upwards [he] with r hr
  have hc := (card_points m).trans (fixed_degree m r).1.symm
  exact ⟨all_roots (points m) _ _ (D_ne m r) hc hr.1 hr.2,
    separable_of_roots (points m) _ _ (D_ne m r) hc hr.1 hr.2⟩

/-- Every sufficiently small nonzero complex quartic coefficient separates the heat roots. -/
theorem quartic_separation (m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ r : ℂ, r ≠ 0 → ‖r‖ < ε →
      (D m r).Separable ∧ Squarefree (D m r) := by
  obtain ⟨q,x,h⟩ := tracks m
  have he : ∀ᶠ r in 𝓝[≠] (0:ℂ), (D m r).Separable := (complete m h).mono fun _ hr => hr.2
  obtain ⟨ε,hε,hsub⟩ := Metric.mem_nhdsWithin_iff.mp he
  refine ⟨ε,hε,fun r hr hnorm => ?_⟩
  have hs : (D m r).Separable := hsub (a := r) ⟨by simpa [Metric.mem_ball] using hnorm,hr⟩
  exact ⟨hs,hs.squarefree⟩

theorem outer_limit (m : ℕ) :
    Exact (fun r => (outer m).eval r) (energy (points m)) := by
  by_cases hm : 2 ≤ m
  · obtain ⟨q,x,h⟩ := tracks m
    exact product_order hm h (card_points m)
  obtain ⟨hd,hp⟩ := small m hm
  rw [hp,show energy ∅ = 0 by simp [energy]]
  apply (Exact.const (one_ne_zero : (1:ℂ) ≠ 0)).congr
  exact Eventually.of_forall fun r => by
    change 1 = (outer m).eval r
    rw [outer_eval,eq_C_of_natDegree_eq_zero ((fixed_degree m r).1.trans hd),discr_C]

/-- Order in r of discr_q(discr_x F), valid also for the empty contact set. -/
theorem outer_order (m : ℕ) :
    outer m ≠ 0 ∧ (outer m).rootMultiplicity 0 =
      ∑ v ∈ (heatD m).roots.toFinset, K m v * (K m v - 1) := by
  rw [← energy_points]
  exact (outer_limit m).polynomial

#check quartic_separation
#check outer_order
#print axioms card_points
#print axioms energy_points
#print axioms tracks
#print axioms complete
#print axioms quartic_separation
#print axioms outer_limit
#print axioms outer_order

end CubicAppell.Quartic
