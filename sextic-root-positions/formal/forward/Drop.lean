import Boundary

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

variable {n : ℕ}

def reverseRow (f : Row n) (m : Fin (n+1)) (d : ℂ) : Row n :=
  fun i => f i * d^(m.val-i.val)

theorem leading {m : Fin (n+1)} {f : Row n} (top : ∀ i, m < i → f i = 0)
    (A : ℕ → Plane → ℂ) (u : Plane) :
    act A (reverseRow f m 0) u = f m * A m.val u := by
  unfold act reverseRow
  rw [Finset.sum_eq_single_of_mem m (Finset.mem_univ _)]
  · simp
  intro i _ ne
  rcases ne.lt_or_gt with hi|hi
  · have hj : m.val - i.val ≠ 0 := (Nat.sub_pos_of_lt hi).ne'
    simp [zero_pow hj]
  · simp [top i hi]

theorem leading_persists {m : Fin (n+1)} {f : Row n} (top : ∀ i, m < i → f i = 0)
    (nz : f m ≠ 0) (hm : 2 ≤ m.val) :
    ∀ᶠ a in 𝓝 (reverseRow f m 0), Hits a 1 := by
  apply persists
  · rw [leading top]
    have h : J m.val (0:Plane) = 0 := (initial m.val 0).trans (zero_pow (by omega))
    rw [h,mul_zero]
  · rw [leading top]
    have h : K m.val (0:Plane) = 0 := by
      generalize hv : m.val = i at *
      cases i with
      | zero => rfl
      | succ i =>
        rw [K,show J i (0:Plane) = 0 from (initial i 0).trans (zero_pow (by omega)),mul_zero]
    rw [h,mul_zero]
  · intro z hz
    rw [leading top,initial]
    exact mul_ne_zero nz (pow_ne_zero _ hz)
  · intro u hj hk
    rw [leading top] at hj hk
    exact isolated hm ((mul_eq_zero.mp hj).resolve_left nz) ((mul_eq_zero.mp hk).resolve_left nz)

theorem local_bound {f : Row n} (high : ∃ i : Fin (n+1), 2 ≤ i.val ∧ f i ≠ 0) :
    ∃ B : ℝ, ∀ᶠ g in 𝓝 f, Hits g B := by
  obtain ⟨j,hj,nj⟩ := high
  let S := Finset.univ.filter fun i => f i ≠ 0
  have js : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,nj⟩
  obtain ⟨m,ms,hm⟩ := S.exists_max_image Fin.val ⟨j,js⟩
  have top : ∀ i, m < i → f i = 0 := by
    intro i hi
    by_contra ne
    exact hi.not_ge (hm i (Finset.mem_filter.mpr ⟨Finset.mem_univ _,ne⟩))
  have ev := leading_persists top (Finset.mem_filter.mp ms).2 (hj.trans (hm _ js))
  have cr : Continuous (reverseRow f m) := by unfold reverseRow; fun_prop
  -- Choose a nonzero scale inside the open hit region, not merely a scale
  -- that happens to give a collision for f.
  have op : ∀ᶠ d in 𝓝 (0:ℂ), reverseRow f m d ∈ interior {a | Hits a 1} :=
    (cr.tendsto 0).eventually (isOpen_interior.eventually_mem (mem_interior_iff_mem_nhds.mpr ev))
  obtain ⟨c,nc,hc⟩ := ((show ∀ᶠ d in 𝓝[≠] (0:ℂ), d ≠ 0 from self_mem_nhdsWithin).and
    (op.filter_mono nhdsWithin_le_nhds)).exists
  have eq : reverseRow f m c = weight (c^m.val) c⁻¹ f := by
    funext i
    unfold reverseRow weight
    rcases le_or_gt i m with h|h
    · rw [pow_sub₀ _ nc (show i.val ≤ m.val from h),inv_pow]
      ring
    · simp [top i h]
  rw [eq] at hc
  have cw : Continuous (weight (n := n) (c^m.val) c⁻¹) := by unfold weight; fun_prop
  refine ⟨‖c⁻¹‖^2 * 1,?_⟩
  exact ((cw.tendsto f).eventually (mem_interior_iff_mem_nhds.mp hc : ∀ᶠ a in
    𝓝 (weight (c^m.val) c⁻¹ f), Hits a 1)).mono fun _ h =>
      unscale (pow_ne_zero _ nc) (inv_ne_zero nc) h

end Nearby
