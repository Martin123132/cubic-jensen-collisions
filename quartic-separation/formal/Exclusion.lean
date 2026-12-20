import Limit
import Bridge

/- A4: multiple roots of the exponential-coefficient family at real heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell

/-- For a prescribed nonreal point there is one entire solution that
    works for every derivative order at this point, including order zero. -/
theorem entire_witness (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) :
    ∃ f : ℂ → ℂ, Solves q f ∧ ∀ j : ℕ, iteratedDeriv j f a ≠ 0 := by
  obtain ⟨u,v,hn⟩ := Edge.witness q ha
  obtain ⟨f,hf,hu,hv⟩ := entire_pair (q:ℂ) a u v
  refine ⟨f,hf,fun j => ?_⟩
  rw [hf.jet_eq,hu,hv]
  exact hn j

/-- No degree has a nonreal multiple zero when the heat is real. -/
theorem multiple_real (q : ℝ) (m : ℕ) (a : ℂ)
    (hz : cubic q m a = 0) (hd : deriv (cubic q m) a = 0) : a.im = 0 := by
  match m with
  | 0 => simp [cubic_as_eval,P] at hz
  | 1 => rw [cubic_deriv] at hd; simp [P] at hd
  | n+2 =>
    by_contra h
    obtain ⟨f,hf,hn⟩ := entire_witness q h
    exact hn (n+2) ((cubic_double_iff (q:ℂ) a n).mp ⟨hz,hd⟩ f hf)

/-- The coefficient function and both derivatives are taken over the complex numbers. -/
theorem real_and_double (q : ℝ) (n : ℕ) (a : ℂ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    a.im = 0 ∧ deriv (deriv (cubic q (n+2))) a ≠ 0 :=
  ⟨multiple_real q (n+2) a hz hd,cubic_second_ne hz hd⟩

#check entire_witness
#check multiple_real
#check real_and_double
#print axioms entire_witness
#print axioms multiple_real
#print axioms real_and_double
end CubicAppell
