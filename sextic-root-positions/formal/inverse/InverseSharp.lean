import Restrictions
import PowerLaw

noncomputable section
open Polynomial Filter Topology
namespace Slice
open Sextic Positions Timing
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- The same explicit path eventually defeats every proposed stronger exponent,
    with strictly positive errors smaller than an arbitrary prescribed tolerance. -/
theorem pathwise {a : ℝ} (ha : 1/5 < a) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ),
      0 < h ∧ h < ε ∧ Admissible (source h) ∧ Admissible (source (-h)) ∧
      (∀ t ∈ events (lift (source h)), t ∉ events (lift (source (-h)))) ∧
      0 < D h ∧ D h < ε ∧ 0 < T h ∧ T h < ε ∧ C * T h ^ a < D h := by
  obtain ⟨f⟩ := five_real
  filter_upwards [self_mem_nhdsWithin,from_right.eventually (gt_mem_nhds he),
    both,ray f,small_space.eventually (gt_mem_nhds he),positive_time,
    small_time.eventually (gt_mem_nhds he),beats ha C] with h pos cap ok near d t u b
  exact ⟨pos,cap,ok.1,ok.2.1,ok.2.2,near.2,d,t,u,b⟩

/-- Witnesses on the fixed slice, with no reference to the construction
    or a supplied root labelling in the statement. -/
theorem inverse_sharp {a : ℝ} (ha : 1/5 < a) (C : ℝ) {ε : ℝ} (he : 0 < ε) :
    ∃ p q : ℝ[X], Admissible p ∧ Admissible q ∧
      (∀ t ∈ events (lift p), t ∉ events (lift q)) ∧
      0 < space (lift p) (lift q) ∧ space (lift p) (lift q) < ε ∧
      0 < time (lift p) (lift q) ∧ time (lift p) (lift q) < ε ∧
      C * (time (lift p) (lift q)) ^ a < space (lift p) (lift q) := by
  obtain ⟨h,_,_,w⟩ := (pathwise ha C he).exists
  exact ⟨source h,source (-h),w⟩

/-- Even an estimate limited to two arbitrarily small positive errors
    and disjoint simple spectra cannot have a larger exponent. -/
theorem exponent_ceiling {a C ε : ℝ} (he : 0 < ε)
    (bound : ∀ p q : ℝ[X], Admissible p → Admissible q →
      (∀ t ∈ events (lift p), t ∉ events (lift q)) →
      0 < space (lift p) (lift q) → space (lift p) (lift q) < ε →
      0 < time (lift p) (lift q) → time (lift p) (lift q) < ε →
      space (lift p) (lift q) ≤ C * (time (lift p) (lift q)) ^ a) :
    a ≤ 1/5 := by
  by_contra! ha
  obtain ⟨p,q,hp,hq,hx,dp,ds,tp,ts,b⟩ := inverse_sharp ha C he
  exact b.not_ge (bound p q hp hq hx dp ds tp ts)

end Slice
