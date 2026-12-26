import Bottleneck
import Fifteen

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

open Timing

variable {I : Type} [Fintype I]

def listOf (z : I → ℂ) : Multiset ℂ := Finset.univ.val.map z

theorem list_mem {z : I → ℂ} {x : ℂ} :
    x ∈ listOf z ↔ ∃ i, z i = x := by
  simp [listOf]

theorem list_card (z : I → ℂ) : (listOf z).card = Fintype.card I := by
  simp [listOf]

theorem full_list (p : ℂ[X]) {z : I → ℂ} (deg : p.natDegree = Fintype.card I)
    (inj : Function.Injective z) (all : ∀ i, z i ∈ p.roots) :
    listOf z = p.roots ∧ p.roots.Nodup := by
  have nd : (listOf z).Nodup :=
    (Multiset.nodup_map_iff_of_injective inj).mpr Finset.univ.nodup
  have h : listOf z = p.roots := by
    apply Multiset.eq_of_le_of_card_le
    · apply (Multiset.le_iff_subset nd).mpr
      intro x hx
      obtain ⟨i,rfl⟩ := list_mem.mp hx
      exact all i
    rw [list_card, ← (IsAlgClosed.splits p).natDegree_eq_card_roots, deg]
  exact ⟨h,h ▸ nd⟩

variable {S T : Multiset ℂ} {d : ℝ}

theorem hit (m : Matched d S T) {x : ℂ} (hx : x ∈ S) :
    ∃ y ∈ T, dist x y ≤ d := by
  obtain ⟨w,rfl,rfl,hw⟩ := m
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  exact ⟨z.2,Multiset.mem_map_of_mem _ hz,hw z hz⟩

theorem below (hd : 0 ≤ d) (m : Matched d S T) : bottleneck S T ≤ d := by
  apply csInf_le _ (show d ∈ {r | 0 ≤ r ∧ Matched r S T} from ⟨hd,m⟩)
  exact ⟨0,fun _ h => h.1⟩

theorem pair_bound (f g : I → ℂ) (i : I) :
    dist (f i) (g i) ≤ ‖f - g‖ := by
  rw [dist_eq_norm_sub]
  exact norm_le_pi_norm (f-g) i

theorem pair_best (f g : I → ℂ)
    (sep : ∀ i j, i ≠ j → ‖f-g‖ < dist (f i) (g j)) :
    bottleneck (listOf f) (listOf g) = ‖f-g‖ := by
  have om := optimal (show (listOf f).card = (listOf g).card by rw [list_card,list_card])
  apply le_antisymm
  · apply below (norm_nonneg _)
    refine ⟨Finset.univ.val.map (fun i => (f i,g i)),?_,?_,?_⟩
    · rw [Multiset.map_map]; rfl
    · rw [Multiset.map_map]; rfl
    intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact pair_bound f g i
  apply (pi_norm_le_iff_of_nonneg om.1).mpr
  intro i
  obtain ⟨y,hy,b⟩ := hit om.2 (list_mem.mpr ⟨i,rfl⟩)
  obtain ⟨j,rfl⟩ := list_mem.mp hy
  change ‖f i - g i‖ ≤ _
  rw [← dist_eq_norm_sub]
  by_cases e : i = j
  · subst j; exact b
  exact (pair_bound f g i).trans ((sep i j e).le.trans b)

theorem neg_near : Tendsto (fun h : ℂ => -h) (𝓝[≠] 0) (𝓝[≠] 0) := by
  apply tendsto_nhdsWithin_iff.mpr
  constructor
  · simpa using ((tendsto_id : Tendsto (fun h : ℂ => h) (𝓝 0) (𝓝 0)).neg.mono_left
      (nhdsWithin_le_nhds (s := ({0}ᶜ : Set ℂ))))
  filter_upwards [self_mem_nhdsWithin] with h hh
  simpa using hh

namespace Charts
variable (Y : Charts)

theorem distinct : ∀ᶠ h in 𝓝[≠] (0:ℂ), Function.Injective (Y.times h) := by
  filter_upwards [Y.off_diagonal] with h sep i j eq
  by_contra he
  have e := sep i j he
  rw [eq] at e
  exact e.not_ge (pair_bound _ _ j)

theorem natural :
    ∀ᶠ h in 𝓝[≠] (0:ℂ),
      bottleneck (listOf (Y.times h)) (listOf (Y.times (-h))) = Y.cost h :=
  Y.off_diagonal.mono fun _ sep => pair_best _ _ sep

end Charts
end Positions
