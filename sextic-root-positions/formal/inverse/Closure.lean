import Parity
noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology
variable {a : ℂ} {r : ℝ} {p q : Pair} {S : Multiset ℂ}

theorem covers (h : Secure a r S) (h1 : p.1 ∈ disc a r S) (h2 : p.2 ∈ disc a r S)
    (ne : p.1 ≠ p.2) : Fits a r S p := by
  obtain ⟨q,hq⟩ := h.labels
  unfold Fits at *
  rw [hq] at h1 h2 ⊢
  simp [bag] at h1 h2
  rcases h1 with h1|h1 <;> rcases h2 with h2|h2
  · exact (ne (h1.trans h2.symm)).elim
  · rw [bag,bag,h1,h2]
  · rw [bag,bag,h1,h2,Multiset.pair_comm]
  · exact (ne (h1.trans h2.symm)).elim

theorem known_sum (h : centre q = centre p) (h1 : p.1 ∈ bag q) : bag q = bag p := by
  simp [bag] at h1
  unfold centre at h
  rcases h1 with e|e
  · have eq : q.2 = p.2 := by linear_combination 2*h+e
    rw [bag,bag,e,eq]
  · have eq : q.1 = p.2 := by linear_combination 2*h+e
    rw [bag,bag,e,eq,Multiset.pair_comm]

/-- At an unsplit point one known entry and the sum suffice. The sum is
forced by arbitrarily close split points, with no labelling of other roots. -/
theorem close_pair {f : Source → Pair} {x : Source}
    (hc : ContinuousAt (fun y => centre (f y)) x)
    (mem : (f x).1 ∈ disc a r (sample x).roots)
    (hs : Secure a r (sample x).roots)
    (hf : ∃ᶠ y in 𝓝 x, Secure a r (sample y).roots ∧ Fits a r (sample y).roots (f y)) :
    Fits a r (sample x).roots (f x) := by
  obtain ⟨q,hq⟩ := hs.labels
  unfold Fits at hq ⊢
  rw [hq] at mem ⊢
  apply known_sum _ mem
  by_contra ne
  let δ := dist (centre q) (centre (f x))/3
  have pos : 0 < δ := div_pos (dist_pos.mpr ne) (by norm_num)
  have h := root_matching sample (fun y => (sample_shape y).1) (fun y => (sample_shape y).2)
    sample_cont x pos
  obtain ⟨y,⟨hy,fit⟩,m,cl⟩ := (hf.and_eventually
    (h.and (hc.eventually (Metric.ball_mem_nhds _ pos)))).exists
  have e := (matched_gap hs hy hq fit m).1
  have tri := dist_triangle (centre q) (centre (f y)) (centre (f x))
  change dist (centre (f y)) (centre (f x)) < δ at cl
  unfold δ at *
  linarith

end Timing
