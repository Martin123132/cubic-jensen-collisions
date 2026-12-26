import TopTime

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby
namespace Forward
set_option maxHeartbeats 2200000
set_option maxRecDepth 7000

variable {n : ℕ} {P : ℂ[X]}

/-- The time variable remains formal, even before taking the discriminant. -/
theorem coeff_symbolic (P : ℂ[X]) (j : ℕ) (t : ℂ) :
    ((symbolic P).coeff j).eval t = (heat t P).coeff j := by
  rw [← specialize,coeff_map]
  rfl

theorem symbolic_top (hm : P.Monic) (hp : 0 < P.natDegree) :
    (symbolic P).natDegree = P.natDegree ∧ (symbolic P).Monic := by
  have ht : (symbolic P).coeff P.natDegree = 1 := by
    apply Polynomial.funext
    intro t
    rw [coeff_symbolic,eval_one]
    have h := (heat_monic hp hm t).leadingCoeff
    rw [leadingCoeff,degree_heat t hp] at h
    exact h
  have hd : (symbolic P).natDegree = P.natDegree := by
    refine le_antisymm (natDegree_le_iff_coeff_eq_zero.mpr ?_)
      (le_natDegree_of_ne_zero (ht.trans_ne one_ne_zero))
    intro j hj
    apply Polynomial.funext
    intro t
    rw [coeff_symbolic,eval_zero]
    exact coeff_eq_zero_of_natDegree_lt (by rwa [degree_heat t hp])
  exact ⟨hd,by rw [Monic,leadingCoeff,hd,ht]⟩

theorem actual (hm : P.Monic) (hp : 0 < P.natDegree) :
    record P = (symbolic P).discr := by
  obtain ⟨d,m⟩ := symbolic_top hm hp
  have e := resultant_deriv (f := symbolic P) (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [d,m.leadingCoeff,mul_one] at e
  rw [record,e,map_pow,map_neg,map_one,count,← mul_assoc,← mul_pow,neg_mul_neg,one_mul,
      one_pow,one_mul]

def times (P : ℂ[X]) := (symbolic P).discr.roots

theorem actual_eval (hm : P.Monic) (hp : 0 < P.natDegree) (t : ℂ) :
    (symbolic P).discr.eval t = (heat t P).discr := by
  rw [← actual hm hp,rec_discr hm hp]

theorem time_degree (hn : 2 ≤ n) (hm : P.Monic) (hp : P.natDegree = n) :
    (symbolic P).discr.natDegree = n*(n-1)/2 ∧
    (symbolic P).discr.leadingCoeff = lead n ∧ (symbolic P).discr ≠ 0 := by
  obtain ⟨u,h⟩ := Timing.enumerate P.roots ((splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans hp)
  rw [← actual hm (by omega),← recover hm h]
  exact ⟨(top_time hn u).1,(top_time hn u).2,spec_ne hn u⟩

theorem time_card (hn : 2 ≤ n) (hm : P.Monic) (hp : P.natDegree = n) :
    (times P).card = n*(n-1)/2 :=
  (splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans (time_degree hn hm hp).1

end Forward
