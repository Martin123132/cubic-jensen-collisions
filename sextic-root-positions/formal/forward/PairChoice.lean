import MovingPath

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ}

def spatial (P Q : ℂ[X]) : ℝ := min (bottleneck P.roots Q.roots)
    (bottleneck P.roots (Q.roots.map Neg.neg))

def temporal (P Q : ℂ[X]) : ℝ := bottleneck (record P).roots (record Q).roots

def Bounded (P : ℂ[X]) (R : ℝ) := ∀ x ∈ P.roots, ‖x‖ ≤ R

theorem list_match (hn : 2 ≤ n) {A B : Multiset ℂ} (ha : A.card = n) {e : ℝ} (m : Matched e A B) :
    ∃ u v : Tuple n, entries u = A ∧ entries v = B ∧ dist u v ≤ e := by
  obtain ⟨W,rfl,rfl,h⟩ := m
  have eq : W.toList.length = n := by simpa using ha
  obtain ⟨w,hw⟩ : ∃ w : Fin n → ℂ × ℂ, Finset.univ.val.map w = W := by
    rw [← eq]
    exact ⟨W.toList.get,by rw [Fin.univ_val_map,List.ofFn_get,Multiset.coe_toList]⟩
  refine ⟨Prod.fst ∘ w,Prod.snd ∘ w,?_,?_,?_⟩
  · rw [← hw,Multiset.map_map]; rfl
  · rw [← hw,Multiset.map_map]; rfl
  have hi (i : Fin n) : dist (w i).1 (w i).2 ≤ e := h _ (by
    rw [← hw]; exact Multiset.mem_map_of_mem w (Finset.mem_univ i))
  have he : 0 ≤ e := dist_nonneg.trans (hi ⟨0,by omega⟩)
  rw [dist_eq_norm_sub,pi_norm_le_iff_of_nonneg he]
  intro i
  simpa only [dist_eq_norm_sub,Pi.sub_apply,Function.comp_apply] using hi i

theorem spec_neg (hn : 2 ≤ n) (u : Tuple n) : spec (-u) = spec u := by
  apply Polynomial.funext
  intro t
  have e := spec_scale (by omega : 0 < n) u (neg_ne_zero.mpr one_ne_zero) t
  rw [neg_one_smul,neg_one_sq,one_mul,(Nat.even_mul_pred_self n).neg_one_pow,one_mul] at e
  exact e

theorem list_inside {P : ℂ[X]} {R : ℝ} (hr : 0 ≤ R) (h : Bounded P R)
    {u : Tuple n} (e : entries u = P.roots) : ‖u‖ ≤ R := by
  rw [pi_norm_le_iff_of_nonneg hr]
  intro i
  apply h
  rw [← e,entries]
  exact Multiset.mem_map_of_mem _ (Finset.mem_univ i)

theorem reflected {Q : ℂ[X]} {v : Tuple n} (hv : entries v = Q.roots.map Neg.neg) :
    entries (-v) = Q.roots := by
  have h : entries (-v) = (entries v).map Neg.neg := by
    rw [entries,entries,Multiset.map_map]; rfl
  rw [h,hv,Multiset.map_map]
  simp

theorem oriented (hn : 2 ≤ n) {P Q : ℂ[X]} {R : ℝ} (hr : 0 ≤ R)
    (hp : P.Monic) (hq : Q.Monic) (dp : P.natDegree = n) (dq : Q.natDegree = n)
    (bp : Bounded P R) (bq : Bounded Q R) :
    ∃ u v : Tuple n, ‖u‖ ≤ R ∧ ‖v‖ ≤ R ∧ spec u = record P ∧ spec v = record Q ∧
      dist u v ≤ spatial P Q := by
  have cp := (splits_iff_card_roots.mp (IsAlgClosed.splits P)).trans dp
  have cq := (splits_iff_card_roots.mp (IsAlgClosed.splits Q)).trans dq
  unfold spatial
  rcases min_choice (bottleneck P.roots Q.roots) (bottleneck P.roots (Q.roots.map Neg.neg)) with e|e
  · obtain ⟨u,v,hu,hv,h⟩ := list_match hn cp (optimal (cp.trans cq.symm)).2
    exact ⟨u,v,list_inside hr bp hu,list_inside hr bq hv,
      congrArg record (recover hp hu),congrArg record (recover hq hv),h.trans_eq e.symm⟩
  · obtain ⟨u,v,hu,hv,h⟩ := list_match hn cp
      (optimal (T := Q.roots.map Neg.neg) (by rw [Multiset.card_map,cp,cq])).2
    have ev := reflected hv
    exact ⟨u,v,list_inside hr bp hu,by simpa using list_inside hr bq ev,
      congrArg record (recover hp hu),(spec_neg hn v).symm.trans (congrArg record (recover hq ev)),
      h.trans_eq e.symm⟩

end Forward
