import SharpModel

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000

variable {n : ℕ}

def clock (h : ℝ) (s : ℂ) := (h:ℂ)^2 * s + 1

theorem clock_inj {h : ℝ} (hh : 0 < h) : Function.Injective (clock h) := by
  intro s t he
  exact mul_left_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne'))
    (add_right_cancel he)

theorem shift_eval (hn : 2 ≤ n) (b c : ℂ) {h : ℝ} (hh : 0 < h) (s : ℂ) :
    (record (input n b c h)).eval (clock h s) =
      (h:ℂ)^(n*(n-1)) * (record (seed n b c)).eval s := by
  have hn' : 0 < n := by omega
  obtain ⟨m,d⟩ := seed_shape hn b c
  obtain ⟨u,hu⟩ := Timing.enumerate _ ((splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans d)
  have eu := recover m hu
  have sc := spec_scale hn' u (Complex.ofReal_ne_zero.mpr hh.ne') s
  rw [spec,spec,src_scale,eu] at sc
  rw [← sc,input_scale hn b c hh]
  let q := (seed n b c).scaleRoots (h:ℂ)
  have mq : q.Monic := (monic_scaleRoots_iff _).mpr m
  have pq : 0 < q.natDegree := by rwa [show q.natDegree = n by rw [natDegree_scaleRoots,d]]
  rw [rec_discr (heat_monic pq mq _) (by rw [degree_heat _ pq]; exact pq),rec_discr mq pq,
    heat_add _ _ pq,clock,add_neg_cancel_right]

theorem time_label {P : ℂ[X]} (hn : 2 ≤ n) (m : P.Monic) (d : P.natDegree = n) :
    (C (lead n)⁻¹ * record P).Monic ∧
      (C (lead n)⁻¹ * record P).roots = times P := by
  obtain ⟨u,hu⟩ := Timing.enumerate _ ((splits_iff_card_roots.mp (IsAlgClosed.splits _)).trans d)
  refine ⟨by rw [← recover m hu]; exact canonical_monic hn u,?_⟩
  rw [roots_C_mul _ (inv_ne_zero (lead_ne hn)),actual m (by omega)]
  rfl

/-- The clock is transported as an entire multiset, including repetitions. -/
theorem times_input (hn : 2 ≤ n) (b c : ℂ) {h : ℝ} (hh : 0 < h) :
    times (input n b c h) = (times (seed n b c)).map (clock h) := by
  obtain ⟨m,d⟩ := seed_shape hn b c
  obtain ⟨hm,he⟩ := time_label hn m d
  have sh : (input n b c h).Monic ∧ (input n b c h).natDegree = n := pert_shape hn _
  obtain ⟨-,hi⟩ := time_label hn sh.1 sh.2
  obtain ⟨u,hu⟩ := Timing.enumerate _ (time_card hn m d)
  rw [← hi,← hu,entries,Multiset.map_map]
  symm
  apply entries_of_eval (u := clock h ∘ u)
  intro x
  obtain ⟨s,rfl⟩ : ∃ s, x = clock h s := by
    refine ⟨(x-1)/(h:ℂ)^2,?_⟩
    rw [clock,mul_div_cancel₀ _ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hh.ne')),sub_add_cancel]
  have e := entries_eval hm (hu.trans he.symm) s
  rw [eval_mul,eval_C] at e
  rw [eval_mul,eval_C,shift_eval hn b c hh,mul_left_comm,e]
  simp only [Function.comp_apply,clock,add_sub_add_right_eq_sub,← mul_sub,
    Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,← pow_mul,
    Nat.two_mul_div_two_of_even (Nat.even_mul_pred_self n)]

end Sharp
