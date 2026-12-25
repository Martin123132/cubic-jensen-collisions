import Lists

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Finset

theorem has_match {S T : Multiset ℂ} (h : S.card = T.card) : ∃ e, Matched e S T := by
  obtain ⟨u,hu⟩ := enumerate S rfl
  obtain ⟨v,hv⟩ := enumerate T h.symm
  rw [← hu,← hv]
  refine ⟨dist u v,entries_match ?_⟩
  intro i
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact norm_le_pi_norm (u-v) i

variable {S T : Multiset ℂ}

def costs (S T : Multiset ℂ) : Finset ℝ :=
  insert 0 ((S.toFinset ×ˢ T.toFinset).image (fun z => dist z.1 z.2))

theorem Matched.realise {e : ℝ} (h : Matched e S T) (he : 0 ≤ e) :
    ∃ r ∈ costs S T, 0 ≤ r ∧ Matched r S T ∧ r ≤ e := by
  obtain ⟨m,rfl,rfl,bound⟩ := h
  let c := insert (0:ℝ) (m.toFinset.image (fun z => dist z.1 z.2))
  have nz : c.Nonempty := ⟨0,mem_insert_self ..⟩
  have hm := c.max'_mem nz
  refine ⟨c.max' nz,?_,le_max' c _ (mem_insert_self ..),⟨m,rfl,rfl,?_⟩,?_⟩
  · rcases mem_insert.mp hm with h|h
    · rw [h]; exact mem_insert_self ..
    obtain ⟨z,hz,h⟩ := mem_image.mp h
    apply mem_insert_of_mem
    exact mem_image.mpr ⟨z,mem_product.mpr
      ⟨Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hz)),
       Multiset.mem_toFinset.mpr (Multiset.mem_map_of_mem _ (Multiset.mem_toFinset.mp hz))⟩,h⟩
  · intro z hz
    exact le_max' c _ (mem_insert_of_mem (mem_image.mpr ⟨z,Multiset.mem_toFinset.mpr hz,rfl⟩))
  · apply max'_le
    intro r hr
    rcases mem_insert.mp hr with rfl|hr
    · exact he
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hr
    exact bound _ (Multiset.mem_toFinset.mp hz)

def bottleneck (S T : Multiset ℂ) : ℝ := sInf {e | 0 ≤ e ∧ Matched e S T}

theorem optimal (h : S.card = T.card) :
    0 ≤ bottleneck S T ∧ Matched (bottleneck S T) S T := by
  classical
  let c := (costs S T).filter (fun r => 0 ≤ r ∧ Matched r S T)
  have hn : c.Nonempty := by
    obtain ⟨e,m,hs,ht,he⟩ := has_match h
    have hmax : Matched (max 0 e) S T :=
      ⟨m,hs,ht,fun z hz => (he z hz).trans (le_max_right _ _)⟩
    obtain ⟨r,hr,h₀,hm,_⟩ := hmax.realise (le_max_left _ _)
    exact ⟨r,mem_filter.mpr ⟨hr,h₀,hm⟩⟩
  have mem := (mem_filter.mp (c.min'_mem hn)).2
  have lo : IsLeast {e | 0 ≤ e ∧ Matched e S T} (c.min' hn) := by
    refine ⟨mem,?_⟩
    intro e he
    obtain ⟨r,hr,h₀,hm,le⟩ := Matched.realise he.2 he.1
    exact (min'_le c _ (mem_filter.mpr ⟨hr,h₀,hm⟩)).trans le
  rw [bottleneck,lo.csInf_eq]
  exact mem

end Timing
