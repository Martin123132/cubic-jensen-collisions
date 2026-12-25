import Prescribed
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Sharp
open Global Sextic
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem reference : Regular (path 1) := regular_path le_rfl (by norm_num)

/-- No proposed local modulus can beat linear order, even against
one fixed admissible reference. The modulus need not be monotone. -/
theorem necessary_modulus {g : ℝ → ℝ} {δ : ℝ}
    (h : ∀ P, Regular P → timeDist P (path 1) ≤ δ →
      sourceDist P (path 1) ≤ g (timeDist P (path 1))) :
    ∀ t : ℝ, 0 ≤ t → t ≤ min δ (3*price) → 360*t ≤ g t * price := by
  intro t ht hle
  obtain ⟨c,_,_,hc,hT,lo,_⟩ := prescribed ht (le_min_iff.mp hle).2
  have hu := h _ hc (hT.trans_le (le_min_iff.mp hle).1)
  rw [hT] at hu
  exact lo.trans (mul_le_mul_of_nonneg_right hu price_pos.le)

/-- Choose the exponent and constant first. Both distances can then
be arbitrarily small, and the same reference works for every choice. -/
theorem local_failure {α : ℝ} (hα : 1 < α) (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ P, Regular P ∧ 0 < timeDist P (path 1) ∧ timeDist P (path 1) < ε ∧
      0 < sourceDist P (path 1) ∧ sourceDist P (path 1) < ε ∧
      K * timeDist P (path 1) ^ α < sourceDist P (path 1) := by
  have hC := price_pos
  have ha : 0 < α - 1 := sub_pos.mpr hα
  have hc : Continuous (fun t : ℝ => K * t^(α-1) * price) :=
    (continuous_const.mul (Real.continuous_rpow_const ha.le)).mul continuous_const
  have he : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), K * t^(α-1) * price < 360 :=
    (hc.continuousWithinAt (x := 0) (s := Set.Ioi 0)).eventually
      (gt_mem_nhds (by simp [Real.zero_rpow ha.ne']))
  have small : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t < min ε (min (3*price) (ε*price/1488)) :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by positivity))
  obtain ⟨t,hh,hs,ht⟩ := (he.and (small.and self_mem_nhdsWithin)).exists
  change 0 < t at ht
  obtain ⟨htε,hl⟩ := lt_min_iff.mp hs
  obtain ⟨hb,hq⟩ := lt_min_iff.mp hl
  obtain ⟨c,_,_,hc',hT,lo,hi⟩ := prescribed ht.le hb.le
  refine ⟨path c,hc',hT.symm ▸ ht,hT.trans_lt htε,?_,?_,?_⟩
  · apply pos_of_mul_pos_left ((mul_pos (by norm_num) ht).trans_le lo) hC.le
  · apply lt_of_mul_lt_mul_right _ hC.le
    exact hi.trans_lt (by linarith)
  · rw [hT]
    apply lt_of_mul_lt_mul_right _ hC.le
    apply lt_of_lt_of_le _ lo
    have ep : t^α = t^(α-1)*t := by
      rw [← Real.rpow_add_one ht.ne',sub_add_cancel]
    rw [ep]
    calc
      _ = K * t^(α-1) * price * t := by ring
      _ < _ := mul_lt_mul_of_pos_right hh ht

def Holds (S : ℂ[X] → Prop) (α : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ P Q, S P → S Q →
    sourceDist P Q ≤ K * timeDist P Q ^ α

def Ball (M : ℝ) (P : ℂ[X]) := Sext P ∧ ‖raw P‖ ≤ M

theorem regular_fails {α : ℝ} (ha : 1 < α) : ¬ Holds Regular α := by
  rintro ⟨K,_,h⟩
  obtain ⟨P,hP,_,_,_,_,hbad⟩ := local_failure ha K zero_lt_one
  exact (h P _ hP reference).not_gt hbad

theorem bounded_positive (M : ℝ) {α : ℝ} (ha : 0 < α) (hb : α ≤ 1) :
    Holds (Ball M) α := by
  obtain ⟨K,hK,h⟩ := global_timing M
  refine ⟨max K (2*M),hK.trans (le_max_left ..),?_⟩
  rintro P Q ⟨hp,hp'⟩ ⟨hq,hq'⟩
  have card (p : ℂ[X]) (hs : Sext p) : (record p).roots.card = 15 :=
    (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (record_monic hs).2
  have ht : 0 ≤ timeDist P Q := (optimal ((card P hp).trans (card Q hq).symm)).1
  rcases le_total (timeDist P Q) 1 with h₁|h₁
  · apply (h P Q hp hq hp' hq').trans
    have e := Real.rpow_le_rpow_of_exponent_ge' ht h₁ ha.le hb
    rw [Real.rpow_one] at e
    exact mul_le_mul (le_max_left ..) e ht (hK.trans (le_max_left ..))
  · have b : sourceDist P Q ≤ 2*M := by
      apply (min_le_left _ _).trans
      apply (dist_le_norm_add_norm ..).trans
      linarith
    exact (b.trans (le_max_right K _)).trans
      (le_mul_of_one_le_right (hK.trans (le_max_left ..)) (Real.one_le_rpow h₁ ha.le))

/-- Sharp positive-exponent spectrum in the small regular class and
in the full bounded-set problem. The upper bound uses T4. -/
theorem spectrum {α : ℝ} (ha : 0 < α) :
    (Holds Regular α ↔ α ≤ 1) ∧ ((∀ M, Holds (Ball M) α) ↔ α ≤ 1) := by
  have restrict : (∀ M, Holds (Ball M) α) → Holds Regular α := by
    intro h
    obtain ⟨K,hK,b⟩ := h 15000000
    exact ⟨K,hK,fun P Q hp hq => b P Q ⟨hp.1,hp.2.1⟩ ⟨hq.1,hq.2.1⟩⟩
  have necessary : Holds Regular α → α ≤ 1 := fun h =>
    le_of_not_gt (fun hα => regular_fails hα h)
  have sufficient : α ≤ 1 → ∀ M, Holds (Ball M) α :=
    fun h M => bounded_positive M ha h
  exact ⟨⟨necessary,fun h => restrict (sufficient h)⟩,
    ⟨fun h => necessary (restrict h),sufficient⟩⟩

end Sharp
end Timing
