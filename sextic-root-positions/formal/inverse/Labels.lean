import Differentials
import Bottleneck

noncomputable section
open Polynomial
namespace Timing
set_option maxHeartbeats 1600000
set_option maxRecDepth 5000

open Filter Topology

variable {b d : ℂ}

namespace Branch
variable {p : Probe b d} (g : Branch p)

theorem local_members {r : ℝ} (hr : 0 < r) :
    ∀ᶠ q in 𝓝 (Timing.base b d),
      (g.pair q).1 ∈ disc p.t r (sample q).roots ∧
      (g.pair q).2 ∈ disc p.t r (sample q).roots := by
  have h₁ := g.pair_smooth.continuousAt.fst.tendsto
  have h₂ := g.pair_smooth.continuousAt.snd.tendsto
  rw [g.pair_here] at h₁ h₂
  filter_upwards [g.pair_roots,h₁.eventually (Metric.ball_mem_nhds _ hr),
    h₂.eventually (Metric.ball_mem_nhds _ hr)] with q h h₁ h₂
  exact ⟨Multiset.mem_filter.mpr ⟨h.1,h₁⟩, Multiset.mem_filter.mpr ⟨h.2,h₂⟩⟩

theorem local_pair {r : ℝ} (hr : 0 < r)
    (hs : ∀ᶠ q in 𝓝 (Timing.base b d), Secure p.t r (sample q).roots) :
    ∀ᶠ q in 𝓝 (Timing.base b d), Fits p.t r (sample q).roots (g.pair q) := by
  have hb := hs.and (g.local_members hr)
  filter_upwards [hb,hb.eventually_nhds,g.frequent_separation,
    g.smoothMean.eventually (by simp)] with q h hq hsep hc
  apply close_pair hc.continuousAt h.2.1 h.1
  exact (hsep.and_eventually hq).mono fun y hy =>
    ⟨hy.2.1,covers hy.2.1 hy.2.2.1 hy.2.2.2 hy.1⟩

end Branch

theorem cardinal (q : Source) : (sample q).roots.card = 15 :=
  (IsAlgClosed.splits _).natDegree_eq_card_roots.symm.trans (sample_shape q).2

def timing (q w : Source) : ℝ := bottleneck (sample q).roots (sample w).roots

theorem optimal_time (q w : Source) :
    0 ≤ timing q w ∧ Matched (timing q w) (sample q).roots (sample w).roots :=
  optimal ((cardinal q).trans (cardinal w).symm)

namespace Frame

variable {f : Frame b d}
abbrev System (f : Frame b d) := ∀ i, Branch (f.point i)

theorem system_exists (f : Frame b d) : Nonempty f.System :=
  ⟨fun i => Classical.choice (branch_at (f.point i))⟩

def Stable (g : f.System) (q : Source) :=
  f.Safe (sample q).roots ∧ f.Labels (sample q).roots (fun i => (g i).pair q)

theorem stable_near (g : f.System) : ∀ᶠ q in 𝓝 (Timing.base b d), Stable g q := by
  have h : ∀ᶠ q in 𝓝 (Timing.base b d), f.Safe (sample q).roots :=
    (nearby b d (half_pos f.pos)).mono fun _ h => f.safe h
  apply h.and
  apply eventually_all.mpr
  intro i
  exact (g i).local_pair f.pos (h.mono fun _ hs => hs i)

theorem align (g : f.System) {q w : Source} (hq : Stable g q) (hw : Stable g w) :
    ∃ (s : Bool) (i j : Fin 3), i ≠ j ∧ (f.point i).L ≠ (f.point j).L ∧
      (∀ u, dist ((g u).mean q) ((g u).mean (act s w)) ≤ timing q w) ∧
      dist ((g i).split q) ((g i).split (act s w)) ≤ timing q w ∧
      dist ((g j).split q) ((g j).split (act s w)) ≤ timing q w := by
  obtain ⟨s,i,j,ne,hL,_,hm,hi,hj⟩ := f.consistent_reflection hq.1 hw.1 hq.2 hw.2
    (optimal_time q w).2
  refine ⟨s,i,j,ne,hL,?_⟩
  simp only [Branch.mean,Branch.split,Branch.swapped]
  exact ⟨hm,hi,hj⟩

end Frame
end Timing
