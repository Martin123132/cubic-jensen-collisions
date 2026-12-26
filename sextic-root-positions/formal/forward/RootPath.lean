import Lists
import Mathlib.Topology.LocallyConstant.Basic

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

abbrev Segment := Set.Icc (0:ℝ) 1

variable {n : ℕ} {P : Segment → ℂ[X]}

def graph (P : Segment → ℂ[X]) (n : ℕ) : Set (Segment × (Fin n → ℂ)) :=
  {u | entries u.2 = (P u.1).roots}

theorem graph_closed (hm : ∀ t, (P t).Monic)
    (hc : ∀ z, Continuous (fun t => (P t).eval z)) : IsClosed (graph P n) := by
  have he : graph P n = ⋂ z : ℂ, {u : Segment × (Fin n → ℂ) |
      (P u.1).eval z = ∏ i, (z - u.2 i)} := by
    ext u
    simp only [graph, Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨entries_eval (hm _) ,fun h => entries_of_eval h⟩
  rw [he]
  apply isClosed_iInter
  intro z
  exact isClosed_eq ((hc z).comp continuous_fst)
    (continuous_finsetProd _ (fun i _ => continuous_const.sub
      ((continuous_apply i).comp continuous_snd)))

theorem graph_compact (hm : ∀ t, (P t).Monic)
    (hc : ∀ z, Continuous (fun t => (P t).eval z))
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t, ∀ w ∈ (P t).roots, ‖w‖ ≤ B) :
    IsCompact (graph P n) := by
  apply (isCompact_univ.prod (isCompact_closedBall (0 : Fin n → ℂ) B)).of_isClosed_subset
    (graph_closed hm hc)
  intro u hu
  refine ⟨Set.mem_univ _,?_⟩
  rw [Metric.mem_closedBall,dist_zero_right]
  apply (pi_norm_le_iff_of_nonneg hb).mpr
  intro i
  apply bound u.1
  rw [← (show entries u.2 = (P u.1).roots from hu),entries]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

/-- A locally constant tag near each possible root gives a conserved multiset.
    Enumeration is temporary: its compact graph projects by a quotient map. -/
theorem conserve {A : Type} (tag : ℂ → A) (hm : ∀ t, (P t).Monic)
    (hd : ∀ t, (P t).natDegree = n) (hc : ∀ z, Continuous (fun t => (P t).eval z))
    {B : ℝ} (hb : 0 ≤ B) (bound : ∀ t, ∀ w ∈ (P t).roots, ‖w‖ ≤ B)
    (stay : ∀ t, ∀ w ∈ (P t).roots, ∀ᶠ z in 𝓝 w, tag z = tag w)
    (a b : Segment) :
    (P a).roots.map tag = (P b).roots.map tag := by
  let : CompactSpace (graph P n) := isCompact_iff_compactSpace.mp (graph_compact hm hc hb bound)
  let π := fun u : graph P n => u.val.1
  have cπ : Continuous π := continuous_fst.comp continuous_subtype_val
  have onto : Function.Surjective π := by
    intro t
    obtain ⟨v,hv⟩ := Timing.enumerate (P t).roots
      (((IsAlgClosed.splits _).natDegree_eq_card_roots).symm.trans (hd t))
    exact ⟨⟨(t,v),hv⟩,rfl⟩
  have quot := cπ.isClosedMap.isQuotientMap cπ onto
  let L := fun t => (P t).roots.map tag
  have E (u : graph P n) : L (π u) = Finset.univ.val.map (fun i => tag (u.val.2 i)) := by
    change ((P u.val.1).roots).map tag = _
    rw [← (show entries u.val.2 = _ from u.property),entries,Multiset.map_map]
    rfl
  have hloc : IsLocallyConstant (L ∘ π) := by
    apply (IsLocallyConstant.iff_eventually_eq _).mpr
    intro u
    have all : ∀ᶠ v in 𝓝 u, ∀ i, tag (v.val.2 i) = tag (u.val.2 i) := by
      apply eventually_all.mpr
      intro i
      have c : Continuous (fun v : graph P n => v.val.2 i) :=
        (continuous_apply i).comp (continuous_snd.comp continuous_subtype_val)
      refine (c.tendsto u).eventually (stay (π u) (u.val.2 i) ?_)
      change u.val.2 i ∈ (P u.val.1).roots
      rw [← (show entries u.val.2 = _ from u.property),entries]
      exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
    filter_upwards [all] with v hv
    rw [Function.comp_apply,Function.comp_apply,E,E,funext hv]
  have desc : IsLocallyConstant L := fun s => quot.isOpen_preimage.mp (hloc s)
  exact desc.apply_eq_of_preconnectedSpace a b

end Inverse
