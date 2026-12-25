import FullTiming
import Collapse

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Sharp
open Global Sextic
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

/-- A repeated entry cannot change the maximum when a record is relabelled. -/
theorem enum_norm_le {u v : Rank.Times} (h : entries u = entries v) : ‖u‖ ≤ ‖v‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have mem : u i ∈ entries v := h ▸ (show u i ∈ entries u from
    Multiset.mem_map_of_mem u (Finset.mem_univ i))
  obtain ⟨j,_,e⟩ := Multiset.mem_map.mp mem
  rw [← e]
  exact norm_le_pi_norm v j

theorem enum_norm {u v : Rank.Times} (h : entries u = entries v) : ‖u‖ = ‖v‖ :=
  le_antisymm (enum_norm_le h) (enum_norm_le h.symm)

theorem unshift {x : Source} {u : Rank.Times} (t : ℂ)
    (h : entries u = (sample x).roots) :
    entries (fun i => u i - t) = (record (polynomial (t,x))).roots := by
  apply entries_of_eval
  intro z
  have e := entries_eval (sample_shape x).1 h (z+t)
  rw [sample_eq] at e
  rw [polynomial,record_F,eval_comp,eval_add,eval_X,eval_C,e]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- A lower and upper bracket, for any two centred time lists at common heat. -/
theorem bracket (t : ℂ) {x y : Source} {u v : Rank.Times}
    (hu : entries u = (sample x).roots) (hv : entries v = (sample y).roots) :
    |‖u‖ - ‖v‖| ≤ timeDist (polynomial (t,x)) (polynomial (t,y)) ∧
    timeDist (polynomial (t,x)) (polynomial (t,y)) ≤ dist u v := by
  constructor
  · obtain ⟨ht,U,V,hU,hV,h⟩ := matched_lists (t,x) (t,y)
    let A : Rank.Times := fun i => U i + t
    let B : Rank.Times := fun i => V i + t
    have hA : entries A = entries u := (shifted hU).trans hu.symm
    have hB : entries B = entries v := (shifted hV).trans hv.symm
    rw [← enum_norm hA,← enum_norm hB]
    apply (abs_norm_sub_norm_le A B).trans
    rw [← dist_eq_norm]
    apply (dist_pi_le_iff ht).mpr
    intro i
    change dist (U i + t) (V i + t) ≤ _
    have e : dist (U i + t) (V i + t) = dist (U i) (V i) := by
      rw [dist_eq_norm,dist_eq_norm,add_sub_add_right_eq_sub]
    exact e.trans_le (h i)
  · rw [timeDist,bottleneck]
    apply csInf_le ⟨0,fun _ h => h.1⟩
    refine ⟨dist_nonneg,?_⟩
    rw [← unshift t hu,← unshift t hv]
    apply entries_match
    intro i
    have e : dist (u i - t) (v i - t) = dist (u i) (v i) := by
      rw [dist_eq_norm,dist_eq_norm,sub_sub_sub_cancel_right]
    exact e.trans_le ((dist_pi_le_iff dist_nonneg).mp (le_refl (dist u v)) i)

theorem radial_entries {r : ℝ} (hr : 0 ≤ r) {x : Source} {u : Rank.Times}
    (h : entries u = (sample x).roots) :
    entries ((r:ℂ)^2 • u) = (sample (dilate r x)).roots := by
  rcases hr.eq_or_lt with h0 | hpos
  · subst r
    apply entries_of_eval
    intro z
    have hzero : dilate 0 x = 0 := by simp [dilate]
    simp [hzero,collapsed_record]
  · exact scaled_entries hpos h

theorem ray_norm (r : ℝ) (u : Rank.Times) : ‖(r:ℂ)^2 • u‖ = r^2 * ‖u‖ := by
  rw [norm_smul,norm_pow,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem ray_dist (r s : ℝ) (u : Rank.Times) :
    dist ((r:ℂ)^2 • u) ((s:ℂ)^2 • u) = |r^2-s^2| * ‖u‖ := by
  rw [dist_eq_norm,← sub_smul,norm_smul,← Complex.ofReal_pow,← Complex.ofReal_pow,
    ← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs]

theorem ray_price {x : Source} {u : Rank.Times} (h : entries u = (sample x).roots)
    (t : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    timeDist (polynomial (t,dilate r x)) (polynomial (t,dilate s x)) =
      |r^2-s^2| * ‖u‖ := by
  obtain ⟨lo,hi⟩ := bracket t (radial_entries hr h) (radial_entries hs h)
  rw [ray_dist] at hi
  rw [ray_norm,ray_norm,← sub_mul,abs_mul,abs_of_nonneg (norm_nonneg _)] at lo
  exact le_antisymm hi lo

/-- The list obtained from a common dilation really is optimal, even if the
common heat is nonreal, entries coincide or one full record collapses. -/
theorem radial_timing (x : Source) (t : ℂ) {r s : ℝ} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    timeDist (polynomial (t,dilate r x)) (polynomial (t,dilate s x)) =
      |r^2-s^2| * timing x 0 := by
  obtain ⟨u,h⟩ := enumerate _ (cardinal x)
  have h₁ : dilate 1 x = x := by simp [dilate]
  have h₀ : dilate 0 x = 0 := by simp [dilate]
  have e := ray_price h 0 (r := 1) (s := 0) zero_le_one le_rfl
  rw [h₁,h₀,one_pow,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_one,one_mul] at e
  change timing x 0 = ‖u‖ at e
  rw [e]
  exact ray_price h t hr hs

end Sharp
end Timing
