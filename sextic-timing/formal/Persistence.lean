import Lists
import Mathlib.Topology.Order.Lattice

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

variable {E : Type} [MetricSpace E] {n : ℕ} (p : E → ℂ[X])
    (hm : ∀ x, (p x).Monic) (hd : ∀ x, (p x).natDegree = n)
    (hc : ∀ i, Continuous (fun x => (p x).coeff i))

include hm hd hc in
theorem continuous_bound : Continuous (fun x => ((p x).cauchyBound : ℝ)) := by
  have cont : Continuous (fun x => (Finset.range n).sup (fun i => ‖(p x).coeff i‖₊)) :=
    Continuous.finset_sup_apply (f := fun i x => ‖(p x).coeff i‖₊)
      (fun i _ => (hc i).nnnorm)
  simp only [cauchyBound,hd,show ∀ x, (p x).leadingCoeff = 1 from hm,
    nnnorm_one,div_one]
  exact NNReal.continuous_coe.comp (cont.add (continuous_const (y := 1)))

include hd hc in
theorem continuous_eval (z : ℂ) : Continuous (fun x => (p x).eval z) := by
  simp_rw [eval_eq_sum_range, hd]
  exact continuous_finsetSum _ (fun i _ => (hc i).mul continuous_const)

/- No branch labels are needed. A bad sequence of root lists would have a
convergent subsequence, and its limit must factor the base polynomial. -/
include hm hd hc in
theorem root_matching (x : E) {e : ℝ} (he : 0 < e) :
    ∀ᶠ y in 𝓝 x, Matched e (p x).roots (p y).roots := by
  by_contra bad
  let R := ((p x).cauchyBound : ℝ) + 1
  have hb : ∀ᶠ y in 𝓝 x, ((p y).cauchyBound : ℝ) < R :=
    (continuous_bound p hm hd hc).continuousAt.eventually
      (gt_mem_nhds (lt_add_one _))
  have hf : ∃ᶠ y in 𝓝 x, ¬ Matched e (p x).roots (p y).roots := not_eventually.mp bad
  obtain ⟨y,hy,H⟩ := exists_seq_forall_of_frequently (hf.and_eventually hb)
  have card : ∀ k, (p (y k)).roots.card = n :=
    fun k => (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (hd _)
  choose u hu using fun k => enumerate _ (card k)
  have bound : ∀ k, u k ∈ Metric.closedBall (0 : Fin n → ℂ) R := by
    intro k
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (tuple_bound (hm _) (hu k)).trans (H k).2.le
  obtain ⟨v,_,φ,inc,hv⟩ := (isCompact_closedBall _ _).tendsto_subseq bound
  have ident : entries v = (p x).roots := by
    apply entries_of_eval
    intro z
    have heval := ((continuous_eval p hd hc z).tendsto x).comp (hy.comp inc.tendsto_atTop)
    have hp : Tendsto (fun k => ∏ i, (z - u (φ k) i)) atTop (𝓝 (∏ i, (z - v i))) :=
      tendsto_finsetProd _ fun i _ => tendsto_const_nhds.sub (tendsto_pi_nhds.mp hv i)
    exact tendsto_nhds_unique (heval.congr' (Eventually.of_forall fun k =>
      entries_eval (hm _) (hu (φ k)) z)) hp
  have hits : ∀ᶠ k in atTop, ∀ i, dist (v i) (u (φ k) i) ≤ e := by
    apply eventually_all.mpr
    intro i
    filter_upwards [(tendsto_pi_nhds.mp hv i).eventually (Metric.ball_mem_nhds _ he)] with k hk
    rw [dist_comm]
    exact (Metric.mem_ball.mp hk).le
  obtain ⟨k,hk⟩ := hits.exists
  apply (H (φ k)).1
  rw [← ident,← hu]
  exact entries_match hk

end Timing
