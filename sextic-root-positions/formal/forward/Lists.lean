import Discs
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Analysis.Normed.Module.FiniteDimension

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

variable {n : ℕ}

def entries (u : Fin n → ℂ) : Multiset ℂ := Finset.univ.val.map u

theorem enumerate (S : Multiset ℂ) (h : S.card = n) : ∃ u : Fin n → ℂ, entries u = S := by
  have he : S.toList.length = n := by simpa using h
  rw [← he]
  exact ⟨S.toList.get,by rw [entries,Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩

theorem entries_match {u v : Fin n → ℂ} {e : ℝ} (h : ∀ i, dist (u i) (v i) ≤ e) :
    Matched e (entries u) (entries v) := by
  refine ⟨Finset.univ.val.map (fun i => (u i,v i)),?_,?_,?_⟩
  · rw [Multiset.map_map]; rfl
  · rw [Multiset.map_map]; rfl
  · intro z hz
    obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hz
    exact h i

theorem entries_eval {u : Fin n → ℂ} {p : ℂ[X]} (hm : p.Monic)
    (h : entries u = p.roots) (x : ℂ) :
    p.eval x = ∏ i, (x - u i) := by
  rw [(IsAlgClosed.splits p).eval_eq_prod_roots_of_monic hm,← h,entries,Multiset.map_map]
  rfl

theorem entries_of_eval {u : Fin n → ℂ} {p : ℂ[X]}
    (he : ∀ x : ℂ, p.eval x = ∏ i, (x - u i)) : entries u = p.roots := by
  have h : p = ∏ i, (X - C (u i)) := by
    apply Polynomial.funext
    intro x
    rw [he,eval_prod]
    simp
  rw [h,← roots_multiset_prod_X_sub_C (entries u)]
  congr 1
  rw [entries,Multiset.map_map]
  rfl

theorem tuple_bound {u : Fin n → ℂ} {p : ℂ[X]} (hm : p.Monic)
    (h : entries u = p.roots) :
    ‖u‖ ≤ (p.cauchyBound : ℝ) := by
  apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
  intro i
  have mem : u i ∈ p.roots := by
    rw [← h,entries]; exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)
  exact (NNReal.coe_lt_coe.mpr (IsRoot.norm_lt_cauchyBound hm.ne_zero
    ((mem_roots hm.ne_zero).mp mem))).le

end Timing
