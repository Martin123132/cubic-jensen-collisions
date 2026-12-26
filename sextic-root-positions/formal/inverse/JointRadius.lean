import Oriented

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Sextic Positions Timing Slice
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

variable {p q : ℂ[X]} {S T : Multiset ℂ}

theorem swap_cost (h : S.card = T.card) : bottleneck S T = bottleneck T S := by
  have one {U V : Multiset ℂ} (e : U.card = V.card) :
      bottleneck V U ≤ bottleneck U V := by
    obtain ⟨pos,w,h1,h2,b⟩ := optimal e
    apply below pos
    refine ⟨w.map Prod.swap,?_,?_,?_⟩
    · rw [Multiset.map_map]; exact h2
    · rw [Multiset.map_map]; exact h1
    intro z hz
    obtain ⟨a,ha,rfl⟩ := Multiset.mem_map.mp hz
    exact (dist_comm _ _).trans_le (b a ha)
  exact le_antisymm (one h.symm) (one h)

theorem negate_cost (h : S.card = T.card) :
    bottleneck (S.map Neg.neg) (T.map Neg.neg) = bottleneck S T := by
  simpa only [neg_one_mul,norm_neg,norm_one,one_mul] using
    cost_scale h (by norm_num : (-1:ℂ) ≠ 0)

theorem space_comm (hp : Sext p) (hq : Sext q) : space p q = space q p := by
  have h := (count hp).trans (count hq).symm
  have f := negate_cost (show p.roots.card = (q.roots.map Neg.neg).card by
    rw [Multiset.card_map,h])
  have g : (q.roots.map Neg.neg).map Neg.neg = q.roots := by
    rw [Multiset.map_map,show (Neg.neg ∘ Neg.neg : ℂ → ℂ) = id by funext; simp,Multiset.map_id]
  rw [g] at f
  rw [space,space,swap_cost h,← f,swap_cost (show (p.roots.map Neg.neg).card = q.roots.card by rw [Multiset.card_map,h])]

theorem time_comm (hp : Sext p) (hq : Sext q) : time p q = time q p :=
  swap_cost ((event_card hp).trans (event_card hq).symm)

theorem time_nonneg (hp : Sext p) (hq : Sext q) : 0 ≤ time p q :=
  (optimal ((event_card hp).trans (event_card hq).symm)).1

theorem outermost (hp : Sext p) :
    ∃ r : ℝ, 0 ≤ r ∧ Inside p r ∧ Touch p r := by
  classical
  have hn : p.roots.toFinset.Nonempty := by
    obtain ⟨u,hu⟩ := Timing.enumerate p.roots (count hp)
    refine ⟨u 0,Multiset.mem_toFinset.mpr ?_⟩
    rw [← hu,entries]
    exact Multiset.mem_map_of_mem _ (Finset.mem_univ (0 : Fin 6))
  obtain ⟨z,hz,m⟩ := Finset.exists_max_image _ (fun z : ℂ => ‖z‖) hn
  exact ⟨‖z‖,norm_nonneg _,fun x hx => m _ (Multiset.mem_toFinset.mpr hx),
    z,Multiset.mem_toFinset.mp hz,rfl⟩

theorem expand_ball {r R : ℝ} (h : Inside p r) (le : r ≤ R) : Inside p R :=
  fun z hz => (h z hz).trans le

/-- The smaller exact radius is chosen before using an arbitrary common upper bound. -/
theorem joint (hp : Sext p) (hq : Sext q) :
    ∃ r : ℝ, 0 ≤ r ∧ Inside p r ∧ Inside q r ∧ (Touch p r ∨ Touch q r) := by
  obtain ⟨a,ha,pa,ta⟩ := outermost hp
  obtain ⟨b,hb,qb,tb⟩ := outermost hq
  rcases le_total a b with h|h
  · exact ⟨b,hb,expand_ball pa h,qb,.inr tb⟩
  exact ⟨a,ha,pa,expand_ball qb h,.inl ta⟩

theorem at_origin (hp : Sext p) (hq : Sext q) (bp : Inside p 0) (bq : Inside q 0) :
    space p q = 0 := by
  apply le_antisymm _ (space_nonneg hp hq)
  apply le_trans (min_le_left ..)
  apply below le_rfl
  obtain ⟨_,w,h1,h2,_⟩ := has_match ((count hp).trans (count hq).symm)
  refine ⟨w,h1,h2,?_⟩
  intro z hz
  have a : ‖z.1‖ ≤ 0 := bp _ (by rw [← h1]; exact Multiset.mem_map_of_mem _ hz)
  have b : ‖z.2‖ ≤ 0 := bq _ (by rw [← h2]; exact Multiset.mem_map_of_mem _ hz)
  exact (dist_le_norm_add_norm _ _).trans (by linarith)

end Inverse
