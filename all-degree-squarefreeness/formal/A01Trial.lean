import A00Engine
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

namespace CubicHeat.Sieve


lemma kept {p : ℕ} (hp : p.Prime) (d : ℕ) : keep p d = true := by
  induction d with
  | zero => rfl
  | succ d ih =>
    rw [keep]
    split
    · rename_i e
      simp only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
      rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero e.2) with h|h <;> omega
    · exact ih

lemma member {p : ℕ} (hp : p.Prime) (h : p < 103601) : p ∈ divisors := by
  simp [divisors,kept hp,h,hp.two_le]

lemma validDivisor {p : ℕ} (h : p ∈ divisors) : 2 ≤ p := by
  simp only [divisors,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at h
  exact h.2.1

lemma strip_spec (p v : ℕ) (hp : 2 ≤ p) (hv : 1 < v) :
    1 < strip p v ∧ strip p v ∣ v ∧ (p ∣ strip p v → strip p v ≤ p) := by
  induction v using Nat.strong_induction_on with
  | h v ih =>
    rw [strip]
    split
    · rename_i e
      have a := Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero e.2.2)
      have b : 1 < v/p := by
        by_contra! h
        have : v/p = 0 ∨ v/p = 1 := Nat.le_one_iff_eq_zero_or_eq_one.mp h
        rcases this with z|z <;> rw [z] at a <;> simp at a <;> omega
      have r := ih _ (Nat.div_lt_self (by omega) hp) b
      exact ⟨r.1,dvd_trans r.2.1 ⟨p,a.symm⟩,r.2.2⟩
    · rename_i e
      exact ⟨hv,dvd_refl _,fun h => le_of_not_gt fun l => e ⟨hp,l,Nat.mod_eq_zero_of_dvd h⟩⟩

end CubicHeat.Sieve
