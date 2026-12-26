import RootCharts

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

variable {n : ℕ}

theorem simple_origin (hn : 2 ≤ n) : (origin n).roots.Nodup := by
  apply Polynomial.nodup_roots
  change IsCoprime (origin n) (origin n).derivative
  rw [Polynomial.isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
  intro a
  simp only [coe_aeval_eq_eval]
  exact or_iff_not_imp_left.mpr fun h =>
    regular hn ((mem_roots (origin_monic hn).ne_zero).mpr (not_not.mp h))

theorem labels (hn : 2 ≤ n) :
    ∃ g : Plane → Tuple n, ContDiffAt ℂ 1 g 0 ∧
      ∀ᶠ w in 𝓝 (0:Plane), entries (g w) = (perturb n w).roots := by
  have card := (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans (origin_degree hn)
  obtain ⟨u,eu⟩ := Timing.enumerate _ card
  have nd : (entries u).Nodup := eu.symm ▸ simple_origin hn
  have inj : Function.Injective u := by
    intro i j h
    exact (Multiset.nodup_map_iff_inj_on Finset.univ.nodup).mp nd
      i (Finset.mem_univ i) j (Finset.mem_univ j) h
  have hu (i : Fin n) : u i ∈ (origin n).roots := by
    rw [← eu]
    exact Multiset.mem_map_of_mem u (Finset.mem_univ i)
  choose v e c z using fun i => chart hn (hu i)
  let g := fun w : Plane => fun i => v i w
  have iv : ∀ᶠ w in 𝓝 (0 : Plane), ∀ i j, i ≠ j → v i w ≠ v j w := by
    refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    by_cases h : i = j
    · simp [h]
    have ne : v i 0 - v j 0 ≠ 0 := by rw [e,e]; exact sub_ne_zero.mpr (inj.ne h)
    filter_upwards [((c i).continuousAt.sub (c j).continuousAt).eventually_ne ne]
      with w hw _ using sub_ne_zero.mp hw
  refine ⟨g,contDiffAt_pi.mpr c,?_⟩
  filter_upwards [iv,eventually_all.mpr z] with w iw zw
  have ig : Function.Injective (g w) := fun i j hij => by
    by_contra h
    exact iw i j h hij
  have ndg : (entries (g w)).Nodup := Multiset.Nodup.map ig Finset.univ.nodup
  obtain ⟨m,d⟩ := pert_shape hn w
  apply Multiset.eq_of_le_of_card_le
  · apply (Multiset.le_iff_subset ndg).mpr
    intro x hx
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
    exact (mem_roots m.ne_zero).mpr (zw i)
  · simpa [entries] using (card_roots' (perturb n w)).trans_eq d

end Sharp
