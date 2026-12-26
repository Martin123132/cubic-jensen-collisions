import Endpoint
import FullTiming
import MatchingLaw

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Sextic Positions Timing Slice
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

/-- Only this bridge invokes the earlier coefficient inverse. -/
theorem on_sphere : ∃ K : ℝ, 0 ≤ K ∧ UnitRule K := by
  obtain ⟨C,c,m⟩ := Timing.Global.global_timing 20
  refine ⟨priceBound*C,mul_nonneg priceBound_pos.le c,?_⟩
  intro p q hp hq bp bq e
  apply (oriented_min hp hq bp bq e).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ priceBound_pos.le
  rw [time,event_eq,event_eq]
  exact m p q hp hq (vec_bound hp bp) (vec_bound hq bq)

/-- R1, inverse half. One absolute constant; R may be any common root bound.
    The two multisets may have repeated entries, and R may be zero. -/
theorem inverse_bound :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (p q : ℂ[X]) (R : ℝ), Sext p → Sext q →
      (∀ z ∈ p.roots, ‖z‖ ≤ R) → (∀ z ∈ q.roots, ‖z‖ ≤ R) →
      space p q ^ 5 ≤ K * R^3 * time p q := by
  obtain ⟨K,k,h⟩ := on_sphere
  exact ⟨K,k,unrestricted k h⟩

theorem bounded_inverse (R : ℝ) (hr : 0 ≤ R) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ p q : ℂ[X], Sext p → Sext q → Inside p R → Inside q R →
      space p q ≤ C * time p q ^ ((1:ℝ)/5) := by
  obtain ⟨K,k,h⟩ := inverse_bound
  exact ⟨(K*R^3)^((1:ℝ)/5),by positivity,fun _ _ => fifth_root h k hr⟩

/-- The same optimal exponent for all bounded complex pairs and even the
    R3 fixed-coefficient class with disjoint spectra at every tolerance. -/
theorem exact_exponent :
    IsGreatest ComplexPowers (1/5) ∧
    ∀ ε : ℝ, 0 < ε → IsGreatest (SlicePowers ε) (1/5) := by
  obtain ⟨K,k,h⟩ := inverse_bound
  exact endpoint k h

end Inverse
