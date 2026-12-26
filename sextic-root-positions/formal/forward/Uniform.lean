import Drop

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

def family (n : ℕ) : Set (Row n) :=
  closedBall 0 1 ∩ ⋃ i : Fin (n+1), {f | 2 ≤ i.val ∧ ‖f i‖ = 1}

theorem compact_family (n : ℕ) : IsCompact (family n) := by
  refine (isCompact_closedBall _ _).inter_right (isClosed_iUnion_of_finite fun i => ?_)
  exact IsClosed.inter isClosed_const (isClosed_eq (continuous_apply i).norm continuous_const)

/-- The constant is uniform across all true degrees in the compact set. -/
theorem uniform (n : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ f ∈ family n, Hits f C := by
  let U := fun B : ℝ => interior {a : Row n | Hits a B}
  have cover : family n ⊆ ⋃ b, U b := by
    intro f hf
    obtain ⟨i,hi,hu⟩ := Set.mem_iUnion.mp hf.2
    have ne : f i ≠ 0 := norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero)
    obtain ⟨B,hB⟩ := local_bound (f := f) ⟨i,hi,ne⟩
    exact Set.mem_iUnion.mpr ⟨B,mem_interior_iff_mem_nhds.mpr hB⟩
  obtain ⟨s,hs⟩ := (compact_family n).elim_finite_subcover U (fun _ => isOpen_interior) cover
  refine ⟨1 + ∑ b ∈ s, |b|,by positivity,?_⟩
  intro f hf
  obtain ⟨B,hB⟩ := Set.mem_iUnion.mp (hs hf)
  obtain ⟨bs,h⟩ := Set.mem_iUnion.mp hB
  obtain ⟨u,hu,hj,hk⟩ := (show f ∈ {a : Row n | Hits a B} from interior_subset h)
  have le := Finset.single_le_sum (f := fun b : ℝ => |b|) (fun b _ => abs_nonneg b) bs
  exact ⟨u,hu.trans ((le_abs_self B).trans (le.trans (le_add_of_nonneg_left zero_le_one))),hj,hk⟩

/-- Versions with integral powers are convenient for subsequent path estimates. -/
def small {n : ℕ} (f : Row n) (r : ℝ) :=
  ∀ i : Fin (n+1), i.val < 2 → ‖f i‖ * r^i.val ≤ r^n

theorem normalise {n : ℕ} (hn : 2 ≤ n) {f : Row n} (top : f (Fin.last n) = 1)
    {r : ℝ} (hr : 0 < r) (low : small f r) :
    ∃ a : ℂ, a ≠ 0 ∧ weight a r f ∈ family n := by
  let S := Finset.univ.filter (fun i : Fin (n+1) => 2 ≤ i.val)
  let score := fun i : Fin (n+1) => ‖f i‖ * r^i.val
  have sn : Fin.last n ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩
  obtain ⟨j,hj,mj⟩ := S.exists_max_image score ⟨_,sn⟩
  have hnr : r^n ≤ score j := by simpa [score,top] using mj _ sn
  have pos : 0 < score j := (pow_pos hr _).trans_le hnr
  let a : ℂ := (score j : ℂ)⁻¹
  have ne : a ≠ 0 := inv_ne_zero (by exact_mod_cast pos.ne')
  have id (i : Fin (n+1)) : ‖weight a r f i‖ = (score j)⁻¹ * score i := by
    simp only [weight,a,norm_mul,norm_pow,norm_inv,Complex.norm_real,Real.norm_eq_abs,
      abs_of_pos pos,abs_of_pos hr,mul_assoc]
    rfl
  refine ⟨a,ne,?_,Set.mem_iUnion.mpr ⟨j,(Finset.mem_filter.mp hj).2,?_⟩⟩
  · rw [mem_closedBall,dist_zero_right,pi_norm_le_iff_of_nonneg zero_le_one]
    intro i
    rw [id,inv_mul_le_iff₀ pos,mul_one]
    by_cases h : 2 ≤ i.val
    · exact mj _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
    · exact (low i (lt_of_not_ge h)).trans hnr
  · rw [id,inv_mul_cancel₀ pos.ne']

end Nearby
