import Classes

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 350000
set_option maxRecDepth 7000


/-- On every bounded class, even allowing a radius-dependent constant
    and asking for the estimate only at small, positive errors. -/
def powers (n : ℕ) (G : ℂ[X] → Prop) : Set ℝ :=
  {α | 0 < α ∧ ∀ R : ℝ, 0 < R → ∃ C ε : ℝ, 0 < ε ∧ ∀ P Q,
    Fits n G R P → Fits n G R Q →
    0 < spatial P Q → spatial P Q < ε →
    0 < bottleneck (times P) (times Q) → bottleneck (times P) (times Q) < ε →
    bottleneck (times P) (times Q) ≤ C * spatial P Q ^ α}

theorem greatest {n : ℕ} {b : ℂ} {G : ℂ[X] → Prop} (hn : 2 ≤ n) (w : Witness n b G) :
    IsGreatest (powers n G) (2/(n:ℝ)) := by
  constructor
  · have npos : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    refine ⟨by positivity,?_⟩
    intro R hr
    obtain ⟨K,_,k⟩ := forward_bound n hn
    refine ⟨K*R^((2:ℝ)-2/n),1,one_pos,?_⟩
    rintro P Q ⟨p,dp,bp,_⟩ ⟨q,dq,bq,_⟩ _ _ _ _
    exact k P Q R p q dp dq hr.le bp bq
  intro α h
  by_contra! ha
  obtain ⟨R,hr,go⟩ := prescribe w
  obtain ⟨C,ε,he,u⟩ := h.2 R hr
  obtain ⟨δ,P,Q,⟨p,q,_,pd,de,pt,te,v⟩,_⟩ := (go α ha C ε he).exists
  exact v.not_ge (u P Q p q pd de pt te)

theorem sharp_forward (n : ℕ) (hn : 2 ≤ n) :
    IsGreatest (powers n (Centred n)) (2/(n:ℝ)) :=
  greatest hn (every_degree n hn)

theorem sharp_restricted : IsGreatest (powers 6 Restricted) (1/3) := by
  convert greatest (by decide) restricted_six using 1
  norm_num

end Sharp
