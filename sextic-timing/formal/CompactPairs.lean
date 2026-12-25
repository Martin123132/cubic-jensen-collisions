import Punctured
import Exceptional

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- Paper ten, applied to the actual first twelve rows, not to a derivative. -/
theorem identify {x y : Source} (h : Rank.observe 13 x = Rank.observe 13 y) :
    ∃ s, act s y = x := by
  rcases x with ⟨a,b,c,d⟩
  rcases y with ⟨A,B,E,D⟩
  have e : Sextic.Matches 12 (Sextic.F 0 a b c d) (Sextic.F 0 A B E D) := by
    intro j hj hk
    exact congrFun h ⟨j,by omega⟩
  rcases Sextic.sharp_upper (fun u => IsAlgClosed.exists_pow_nat_eq u (by decide))
      (Sextic.sext_F ..) (Sextic.sext_F ..) e with he | he
  · obtain ⟨_,rfl,rfl,rfl,rfl⟩ := Sextic.unique_F he
    exact ⟨false,rfl⟩
  · rw [Sextic.flip] at he
    obtain ⟨_,rfl,rfl,rfl,rfl⟩ := Sextic.unique_F he
    exact ⟨true,mirror_involutive (a,B,c,D)⟩

theorem invariance (x y : Source) (s : Bool) :
    quotientDist x (act s y) = quotientDist x y ∧ timing x (act s y) = timing x y := by
  refine ⟨?_,by rw [timing,timing,act_sample]⟩
  cases s
  · rfl
  · change min (dist x (mirror y)) (dist x (mirror (mirror y))) = _
    rw [mirror_involutive, min_comm]
    rfl

def Uniform (S : Set (Source × Source)) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ p ∈ S, quotientDist p.1 p.2 ≤ K * timing p.1 p.2

theorem near_equal {p : Source × Source} (hn : p ≠ 0)
    (he : Rank.observe 13 p.1 = Rank.observe 13 p.2) :
    ∃ S ∈ 𝓝 p, Uniform S := by
  obtain ⟨s,hs⟩ := identify he
  have nz : p.1 ≠ 0 := by
    intro h
    apply hn
    refine Prod.ext h ?_
    rw [h] at hs
    cases s
    · exact hs
    · change mirror p.2 = 0 at hs
      rw [← mirror_involutive p.2,hs]
      simp [mirror]
  obtain ⟨δ,K,hδ,hK,h⟩ := punctured_timing p.1 nz
  have cont : Continuous (act s) := by
    cases s
    · exact continuous_id
    · exact smooth_mirror.continuous
  have h₁ := continuous_fst.continuousAt (x := p) (Metric.ball_mem_nhds p.1 hδ)
  have h₂ := (cont.comp continuous_snd).continuousAt (x := p)
    (Metric.ball_mem_nhds (act s p.2) hδ)
  rw [hs] at h₂
  refine ⟨_,inter_mem h₁ h₂,K,hK,?_⟩
  intro q hq
  have b := h q.1 hq.1 (act s q.2) hq.2
  rwa [(invariance _ _ _).1,(invariance _ _ _).2] at b

/-- Off the two diagonals a fixed coefficient gap suffices; no choice
of labels needs to be continuous. -/
theorem near_unequal {p : Source × Source}
    (he : Rank.observe 13 p.1 ≠ Rank.observe 13 p.2) :
    ∃ S ∈ 𝓝 p, Uniform S := by
  let g (q : Source × Source) := dist (Rank.observe 13 q.1) (Rank.observe 13 q.2)
  have h₀ : 0 < g p := dist_pos.mpr he
  have h₁ := (Rank.smooth_observe (m := 13) (by decide)).continuous
  have hc : Continuous g := (h₁.comp continuous_fst).dist (h₁.comp continuous_snd)
  let R := ‖p‖ + 1
  have hR : 0 < R := by unfold R; positivity
  obtain ⟨C,hC,h⟩ := Rank.coefficient_upper 13 R
  have u : {q : Source × Source | ‖q‖ < R} ∈ 𝓝 p :=
    continuous_norm.continuousAt (gt_mem_nhds (show ‖p‖ < R by unfold R; linarith))
  have v : {q | g p / 2 < g q} ∈ 𝓝 p :=
    hc.continuousAt (lt_mem_nhds (half_lt_self h₀))
  refine ⟨_,inter_mem u v, (2*R) * (C / (g p / 2)),by positivity,?_⟩
  rintro q ⟨hq,hg⟩
  change ‖q‖ < R at hq
  rw [Prod.norm_def] at hq
  obtain ⟨ha,hb⟩ := max_lt_iff.mp hq
  have b : quotientDist q.1 q.2 ≤ 2*R := by
    apply (min_le_left _ _).trans
    apply (dist_le_norm_add_norm ..).trans
    linarith
  apply b.trans
  rw [mul_assoc,div_mul_eq_mul_div]
  apply le_mul_of_one_le_right (by positivity)
  rw [le_div_iff₀ (half_pos h₀),one_mul]
  exact (show g p / 2 < g q from hg).le.trans (h _ _ ha.le hb.le)

theorem compact_uniform {S : Set (Source × Source)} (hc : IsCompact S) (hn : 0 ∉ S) :
    Uniform S := by
  apply hc.induction_on (p := Uniform)
  · exact ⟨0,le_rfl,by simp⟩
  · rintro _ _ h ⟨K,hK,b⟩
    exact ⟨K,hK,fun q hq => b q (h hq)⟩
  · rintro _ _ ⟨K,hK,b⟩ ⟨L,_,c⟩
    refine ⟨max K L,hK.trans (le_max_left ..),?_⟩
    rintro q (hq|hq)
    · exact (b q hq).trans (mul_le_mul_of_nonneg_right (le_max_left ..) (optimal_time ..).1)
    · exact (c q hq).trans (mul_le_mul_of_nonneg_right (le_max_right ..) (optimal_time ..).1)
  · intro p hp
    have h : ∃ U ∈ 𝓝 p, Uniform U := by
      by_cases he : Rank.observe 13 p.1 = Rank.observe 13 p.2
      · exact near_equal (fun e => hn (e ▸ hp)) he
      · exact near_unequal he
    obtain ⟨U,hU,b⟩ := h
    exact ⟨U,mem_nhdsWithin_of_mem_nhds hU,b⟩

theorem normalized :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ x y : Source, max ‖x‖ ‖y‖ = 1 →
      quotientDist x y ≤ K * timing x y := by
  obtain ⟨K,hK,b⟩ := compact_uniform
    (isCompact_sphere (0 : Source × Source) 1) (by simp)
  exact ⟨K,hK,fun x y h => b (x,y) (by simpa only [Metric.mem_sphere,dist_zero_right,
    Prod.norm_def] using h)⟩

end Global
end Timing
