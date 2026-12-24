import D04Reject

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

/-- The heat-cubed weights at x=0. No modular division. -/
def tilted (t : ℕ) : ℕ → ℕ × ℕ × ℕ
  | 0 => (1,0,t)
  | i+1 =>
    let v := tilted t i
    (v.2.1,v.2.2,t*((i+2)*v.2.1+(i+2)*(i+1)*v.1))

def scaled {R : Type*} [CommRing R] (u : R) (i : ℕ) := u^i * model 0 u i

lemma tilted_eq {R : Type*} [CommRing R] (u : R) (t : ℕ) (e : u^3=t) (i : ℕ) :
    let a := tilted t i
    (a.1:R) = scaled u i ∧ (a.2.1:R) = scaled u (i+1) ∧
    (a.2.2:R) = scaled u (i+2) := by
  induction i with
  | zero =>
    simp [tilted,scaled,model,← e]
    ring
  | succ i ih =>
    refine ⟨ih.2.1,ih.2.2,?_⟩
    change ((↑(t*((i+2)*(tilted t i).2.1+(i+2)*(i+1)*(tilted t i).1))):R) = scaled u (i+3)
    push_cast
    rw [ih.2.1,ih.1,← e]
    unfold scaled
    rw [model.eq_4]
    ring

lemma tilted67 :
    67^2 ∣ (tilted 34 124).1 ∧ 67^2 ∣ (tilted 34 125).1 := by decide +kernel

end
end CubicHeat.Cert
