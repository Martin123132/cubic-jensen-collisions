import Normalize
import InverseSharp

noncomputable section
open Polynomial Filter Topology
namespace Inverse
open Sextic Positions Timing Slice
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

theorem complexify {p : ℝ[X]} (hp : Sext p) : Sext (lift p) := by
  unfold lift
  exact ⟨hp.1.map _, (hp.1.natDegree_map _).trans hp.2.1,
    by rw [coeff_map,hp.2.2,map_zero]⟩

def SlicePowers (ε : ℝ) : Set ℝ := {a | ∃ C : ℝ, 0 ≤ C ∧
  ∀ p q : ℝ[X], Admissible p → Admissible q →
    (∀ t ∈ events (lift p), t ∉ events (lift q)) →
    0 < space (lift p) (lift q) → space (lift p) (lift q) < ε →
    0 < time (lift p) (lift q) → time (lift p) (lift q) < ε →
    space (lift p) (lift q) ≤ C * time (lift p) (lift q) ^ a}

def ComplexPowers : Set ℝ := {a | ∀ R : ℝ, 0 ≤ R → ∃ C : ℝ, 0 ≤ C ∧
  ∀ p q : ℂ[X], Sext p → Sext q → Inside p R → Inside q R →
    space p q ≤ C * time p q ^ a}

theorem all_to_slice {a ε : ℝ} (h : a ∈ ComplexPowers) : a ∈ SlicePowers ε := by
  obtain ⟨C,k,m⟩ := h 5 (by norm_num)
  refine ⟨C,k,?_⟩
  intro p q hp hq _ _ _ _ _
  exact m (lift p) (lift q) (complexify hp.centred_monic) (complexify hq.centred_monic)
    hp.radius hq.radius

theorem slice_ceiling {a ε : ℝ} (he : 0 < ε) (h : a ∈ SlicePowers ε) : a ≤ 1/5 := by
  obtain ⟨C,_,m⟩ := h
  exact exponent_ceiling he m

theorem endpoint {K : ℝ} (k : 0 ≤ K) (h : Rule K) :
    IsGreatest ComplexPowers (1/5) ∧
    ∀ ε : ℝ, 0 < ε → IsGreatest (SlicePowers ε) (1/5) := by
  have mem : (1/5:ℝ) ∈ ComplexPowers := by
    intro R hr
    exact ⟨(K*R^3)^((1:ℝ)/5),by positivity,fun _ _ => fifth_root h k hr⟩
  exact ⟨⟨mem,fun _ hx => slice_ceiling (by norm_num : (0:ℝ) < 1) (all_to_slice hx)⟩,
    fun _ he => ⟨all_to_slice mem,fun _ => slice_ceiling he⟩⟩

end Inverse
