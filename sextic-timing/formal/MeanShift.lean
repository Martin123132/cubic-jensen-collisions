import Symmetric

noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Global
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

open Sextic

abbrev Chart := ℂ × Source

def polynomial (u : Chart) : ℂ[X] :=
  F u.1 u.2.1 u.2.2.1 u.2.2.2.1 u.2.2.2.2

theorem valid (u : Chart) : Sext (polynomial u) := sext_F ..

def timeDist (P Q : ℂ[X]) : ℝ := bottleneck (record P).roots (record Q).roots

theorem time_card (u : Chart) : (record (polynomial u)).roots.card = 15 := by
  rw [(IsAlgClosed.splits _).natDegree_eq_card_roots.symm,(record_monic (valid u)).2]

theorem matched_lists (x y : Chart) :
    let t := timeDist (polynomial x) (polynomial y)
    0 ≤ t ∧ ∃ u v : Rank.Times, entries u = (record (polynomial x)).roots ∧
      entries v = (record (polynomial y)).roots ∧ ∀ i, dist (u i) (v i) ≤ t := by
  obtain ⟨h,m,hx,hy,hcost⟩ := optimal ((time_card x).trans (time_card y).symm)
  have hu : ∃ w : Fin 15 → Pair, Finset.univ.val.map w = m := by
    have hc : m.toList.length = 15 := by
      rw [Multiset.length_toList,← Multiset.card_map Prod.fst m,hx,time_card]
    rw [← hc]
    exact ⟨m.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩
  obtain ⟨w,rfl⟩ := hu
  rw [Multiset.map_map] at hx hy
  exact ⟨h,Prod.fst ∘ w,Prod.snd ∘ w,hx,hy,fun i =>
    hcost _ (Multiset.mem_map_of_mem w (Finset.mem_univ i))⟩

theorem time_sum {x : Chart} {u : Rank.Times}
    (h : entries u = (record (polynomial x)).roots) :
    ∑ i, u i = -(15*x.1) := by
  obtain ⟨hm,hd⟩ := record_monic (valid x)
  have e := (IsAlgClosed.splits _).nextCoeff_eq_neg_sum_roots_of_monic hm
  rw [nextCoeff_of_natDegree_pos (by omega),hd,← h] at e
  change (record (polynomial x)).coeff 14 = -(∑ i, u i) at e
  unfold polynomial at e
  rw [heat_first] at e
  exact neg_injective (by rw [neg_neg]; exact e.symm)

theorem shifted {x : Chart} {u : Rank.Times}
    (h : entries u = (record (polynomial x)).roots) :
    entries (fun i => u i + x.1) = (sample x.2).roots := by
  apply entries_of_eval
  intro z
  have e := entries_eval (record_monic (valid x)).1 h (z-x.1)
  unfold polynomial at e
  rw [record_F,eval_comp,eval_add,eval_X,eval_C,sub_add_cancel] at e
  rw [sample_eq,e]
  apply Finset.prod_congr rfl
  intro i _
  ring

/-- Remove heat from both records without changing the matching.
The first bound costs one copy of the error; the slice costs at most two. -/
theorem heat_restore (x y : Chart) :
    let t := timeDist (polynomial x) (polynomial y)
    0 ≤ t ∧ dist x.1 y.1 ≤ t ∧ timing x.2 y.2 ≤ 2*t := by
  let t := timeDist (polynomial x) (polynomial y)
  obtain ⟨ht,u,v,hu,hv,h⟩ := matched_lists x y
  have hm : dist x.1 y.1 ≤ t := by
    have b : ‖∑ i, (u i - v i)‖ ≤ 15*t := by
      apply (norm_sum_le _ _).trans
      calc
        _ ≤ ∑ _i : Fin 15, t := Finset.sum_le_sum fun i _ => by
          rw [← dist_eq_norm]; exact h i
        _ = _ := by simp
    rw [Finset.sum_sub_distrib,time_sum hu,time_sum hv,
      show -(15*x.1) - -(15*y.1) = -(15*(x.1-y.1)) by ring,norm_neg,norm_mul] at b
    rw [dist_eq_norm]
    norm_num at b
    linarith
  refine ⟨ht,hm,?_⟩
  rw [timing,bottleneck]
  apply csInf_le ⟨0,fun _ h => h.1⟩
  refine ⟨mul_nonneg (by norm_num) ht,?_⟩
  rw [← shifted hu,← shifted hv]
  apply entries_match
  intro i
  exact (dist_add_add_le _ _ _ _).trans ((add_le_add (h i) hm).trans_eq (two_mul t).symm)

end Global
end Timing
