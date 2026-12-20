import Endpoints

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def heats (m : ℕ) : Set ℝ := {q | (P (q:ℂ) m).discr = 0}

theorem small_heats {m : ℕ} (h : m < 2) : heats m = ∅ := by
  have hd : ∀ q : ℝ, (P (q:ℂ) m).discr = 1 := by
    intro q
    interval_cases m
    · simpa [P] using (discr_C (1:ℂ))
    · exact discr_of_degree_eq_one (by simp [P])
  ext x
  simp [heats,hd]

theorem finite_heats (m : ℕ) : (heats m).Finite := by
  match m with
  | 0 | 1 => rw [small_heats (by decide)]; exact Set.finite_empty
  | n+2 =>
    by_cases he : (heats (n+2)).Nonempty
    · obtain ⟨q,hq⟩ := he
      obtain ⟨a,hz,hd⟩ := (discr_contact _ n).mp hq
      have hn : Event.clock n ≠ 0 := by
        intro h
        have h' := Event.clock_simple q n a hz hd
        simp [h] at h'
      apply ((finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset
      intro t ht
      exact (Event.clock_zero _ n).mpr ((discr_contact _ n).mp ht)
    · exact Set.finite_empty.subset (by simpa using Set.not_nonempty_iff_eq_empty.mp he)

def events (m : ℕ) := (finite_heats m).toFinset

@[simp] theorem in_events (m : ℕ) (q : ℝ) : q ∈ events m ↔ (P (q:ℂ) m).discr = 0 := by
  rw [events,Set.Finite.mem_toFinset]
  rfl

theorem heat_zero (m : ℕ) (t x : ℝ) :
    cubic t m x = 0 ↔ val (2*t) 1 m x = 0 := by
  simp only [cubic_as_eval,val,W_heat,eval_real,Complex.ofReal_eq_zero]

theorem heat_deriv (n : ℕ) (t x : ℝ) :
    deriv (cubic t (n+2)) x = 0 ↔ (W (2*t) 1 (n+2)).derivative.eval x = 0 := by
  simp only [cubic_deriv,W_heat,eval_real_deriv t x (n+1),Complex.ofReal_eq_zero]

theorem real_criterion (n : ℕ) (q : ℝ) :
    q ∈ events (n+2) ↔ ∃ x : ℝ, val (2*q) 1 (n+2) x = 0 ∧
      (W (2*q) 1 (n+2)).derivative.eval x = 0 := by
  rw [in_events,discr_contact]
  constructor
  · rintro ⟨z,hz,hd⟩
    have he : (z.re:ℂ) = z := Complex.ext rfl (multiple_real q _ z hz hd).symm
    rw [← he] at hz hd
    exact ⟨z.re,(heat_zero _ _ _).mp hz,(heat_deriv _ _ _).mp hd⟩
  · rintro ⟨x,hx,hd⟩
    exact ⟨x,(heat_zero _ _ _).mpr hx,(heat_deriv _ _ _).mpr hd⟩

theorem origin_event (n : ℕ) : (0:ℝ) ∈ events (n+2) ↔ (n+2)%3 = 2 := by
  rw [real_criterion,mul_zero]
  have hc : ∀ x : ℝ, (W 0 1 (n+2)).derivative.eval x = 0 ↔ cold (n+1) x = 0 := by
    intro x
    rw [W_diff,eval_mul,eval_C,mul_eq_zero]
    have hv := congrFun (at_cold (n+1)) x
    have hne : ((n+1:ℕ):ℝ)+1 ≠ 0 := by positivity
    simp only [hne,false_or]
    rw [← hv]
  constructor
  · rintro ⟨x,hx,hd⟩
    rw [at_cold] at hx
    rw [hc] at hd
    rcases lt_trichotomy x 0 with h|rfl|h
    · have ht := cold_sturm n h hd
      simp [hx] at ht
    · have h1 : (n+2)%3 ≠ 0 := fun e => ((cold_origin _).1 e).ne' hx
      have h2 : (n+1)%3 ≠ 0 := fun e => ((cold_origin _).1 e).ne' hd
      omega
    · exact ((cold_pos _ h).ne' hx).elim
  · intro he
    refine ⟨0,?_,(hc _).mpr ((cold_origin _).2 (by omega))⟩
    rw [at_cold]
    exact (cold_origin _).2 (by omega)

#print axioms finite_heats
#print axioms real_criterion
#print axioms origin_event
end CubicAppell.Census
