import BoundArc
import OpenRoots
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K] {v w : Arc K} {P : K[X] → Prop} {k l m : ℕ} {α : ℝ}

/-- The same bounded paths disprove every larger exponent on any class containing
their positive tails. Both sides of the record comparison move. -/
theorem obstruction (hit : DivRecord v w k m) (sep : Separated v w)
    (hk : l ≤ k) (ha : 0 < α) (law : Stable l α P)
    (domain : ∀ᶠ t : ℝ in 𝓝[>] (0:ℝ), P (v.point (t:K)) ∧ P (w.point (t:K))) :
    (m:ℝ)*α ≤ 1 := by
  by_contra! h
  obtain ⟨M,_,hm⟩ := v.bdd
  obtain ⟨N,_,hn⟩ := w.bdd
  obtain ⟨C,hc,hb⟩ := law (max M N)
  obtain ⟨L,hl,he⟩ := hit.bdd
  have power : 0 < (m:ℝ)*α-1 := sub_pos.mpr h
  have cont : Continuous (fun t : ℝ => C * (t^((m:ℝ)*α-1)*L^α)) :=
    continuous_const.mul ((Real.continuous_rpow_const power.le).mul continuous_const)
  have small : ∀ᶠ t in 𝓝[>] (0:ℝ), C * (t^((m:ℝ)*α-1)*L^α) < 1 := by
    have e : Tendsto (fun t : ℝ => C * (t^((m:ℝ)*α-1)*L^α)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
      simpa [Real.zero_rpow power.ne'] using (cont.tendsto 0).mono_left
        (nhdsWithin_le_nhds : 𝓝[>] (0:ℝ) ≤ 𝓝 0)
    exact e.eventually (gt_mem_nhds zero_lt_one)
  have low : ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t := self_mem_nhdsWithin
  have high : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    (gt_mem_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds
  obtain ⟨t,⟨⟨⟨hv,hw⟩,hs⟩,ht⟩,hu⟩ := (((domain.and small).and low).and high).exists
  have ht' : ‖(t:K)‖ = t := by simp [abs_of_pos ht]
  have hu' : ‖(t:K)‖ ≤ 1 := ht'.le.trans hu.le
  have b := hb _ _ (sext_F ..) (sext_F ..) hv hw ((hm _ hu').trans (le_max_left ..))
    ((hn _ hu').trans (le_max_right ..))
  have en := (noiseMono _ _ hk).trans (he _ hu')
  rw [ht'] at en
  have r := (ht'.symm.le.trans (sep _)).trans (b.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (noiseNN ..) en ha.le) hc.le))
  rw [Real.mul_rpow (pow_nonneg ht.le _) hl.le, ← Real.rpow_natCast_mul ht.le] at r
  rw [Real.rpow_sub_one ht.ne',div_mul_eq_mul_div,← mul_div_assoc,div_lt_iff₀ ht,one_mul] at hs
  exact hs.not_ge r

lemma sharpNine (ha : 0 < α) {P : ℝ[X] → Prop} (p : ∀ f, Sext f → SixReal f → P f)
    (law : Stable 10 α P) : 9*α ≤ 1 := by
  have d : ∀ᶠ t in 𝓝[>] (0:ℝ),
      P ((test9L ℝ).point (↑t)) ∧ P ((test9R ℝ).point (↑t)) := by
    filter_upwards [realNineL,realNineR] with t u v
    simpa [Arc.point] using And.intro (p _ (sext_F ..) u) (p _ (sext_F ..) v)
  simpa using obstruction nineArc nineSeparated le_rfl ha law d

lemma sharpFiveReal (ha : 0 < α) {P : ℝ[X] → Prop} (p : ∀ f, Sext f → SixReal f → P f)
    (hk : k ≤ 15) (law : Stable k α P) : 5*α ≤ 1 := by
  have d : ∀ᶠ t in 𝓝[>] (0:ℝ),
      P ((test5L ℝ).point (↑t)) ∧ P ((test5R ℝ).point (↑t)) := by
    filter_upwards [realFiveL,realFiveR] with t u v
    simpa [Arc.point] using And.intro (p _ (sext_F ..) u) (p _ (sext_F ..) v)
  simpa using obstruction fiveArc fiveSeparated hk ha law d

lemma sharpFiveComplex (ha : 0 < α) (hk : k ≤ 15)
    (law : Stable k α (fun _ : ℂ[X] => True)) : 5*α ≤ 1 := by
  simpa using obstruction fiveArc fiveSeparated hk ha law (Eventually.of_forall fun _ => ⟨trivial,trivial⟩)
end S4
