import StableSix
import SharpSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial

/-- Full real stability spectrum. P may be all sextics, the simple real-rooted
ones, or any subclass containing every simple real-rooted sextic. -/
theorem realSpectrum {k : ℕ} {α : ℝ} (hk : k ≤ 15) (ha : 0 < α)
    (P : ℝ[X] → Prop) (hP : ∀ f, Sext f → SixReal f → P f) :
    Stable k α P ↔
      (k = 10 ∧ α ≤ 1/9) ∨ (11 ≤ k ∧ α ≤ 1/5) := by
  constructor
  · intro h
    have low := (real_sharp_on P hP k).mp (h.identifies ha)
    by_cases he : k = 10
    · subst k
      exact Or.inl ⟨rfl,by linarith [sharpNine ha hP h]⟩
    exact Or.inr ⟨by omega,by linarith [sharpFiveReal ha hP hk h]⟩
  rintro (⟨rfl,h⟩|⟨hl,h⟩)
  · exact (powerToStable realNine (by decide) le_rfl P).down ha (by norm_num; linarith)
  exact (powerToStable realFive (by decide) hl P).down ha (by norm_num; linarith)

/-- Full complex stability spectrum for all centred monic sextics. -/
theorem complexSpectrum {k : ℕ} {α : ℝ} (hk : k ≤ 15) (ha : 0 < α) :
    Stable k α (fun _ : ℂ[X] => True) ↔ 12 ≤ k ∧ α ≤ 1/5 := by
  constructor
  · intro h
    exact ⟨(thresholds k).1.mp (h.identifies ha),by linarith [sharpFiveComplex ha hk h]⟩
  rintro ⟨hl,h⟩
  exact (powerToStable complexFive (by decide) hl _).down ha (by norm_num; linarith)

theorem sharpJump {α : ℝ} (ha : 0 < α) :
    (Stable 10 α (fun _ : ℝ[X] => True) ↔ α ≤ 1/9) ∧
    (Stable 11 α (fun _ : ℝ[X] => True) ↔ α ≤ 1/5) ∧
    (Stable 10 α SixReal ↔ α ≤ 1/9) ∧
    (Stable 11 α SixReal ↔ α ≤ 1/5) := by
  have h (P : ℝ[X] → Prop) (hP : ∀ f, Sext f → SixReal f → P f) :
      (Stable 10 α P ↔ α ≤ 1/9) ∧ (Stable 11 α P ↔ α ≤ 1/5) := by
    rw [realSpectrum (by decide : 10 ≤ 15) ha P hP,realSpectrum (by decide : 11 ≤ 15) ha P hP]
    norm_num
  have q := h (fun _ => True) (fun _ _ _ => True.intro)
  exact ⟨q.1,q.2,h SixReal (fun _ _ g => g)⟩
end S4
