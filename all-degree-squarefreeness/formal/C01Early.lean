import A03Table

namespace CubicHeat.Sieve

lemma pick_prime {a : Array ℕ} (v : Valid a 2) (x : ℕ) : (pick a x).Prime := by
  rw [pick]
  split
  · exact (v _ _).1
  exact Nat.prime_two

lemma nearest_prime {a : Array ℕ} (v : Valid a 2) (x d : ℕ) :
    (nearest a x d).Prime := by
  induction d generalizing x with
  | zero => exact Nat.prime_two
  | succ d ih =>
    rw [nearest]
    split
    · exact pick_prime v _
    exact ih _

lemma lower_prime {a : Array ℕ} (v : Valid a 2) (x z d : ℕ) :
    (lower a x z d).Prime := by
  induction d generalizing x with
  | zero => exact Nat.prime_two
  | succ d ih =>
    rw [lower]
    split
    · exact pick_prime v _
    exact ih _

lemma front_sound {a : Array ℕ} {n : ℕ} (absent : n ∉ exceptions) (m f : ℕ)
    (v : front a m f = true) (l : m ≤ n) (r : n < m+f) : one a n = true := by
  induction f generalizing m with
  | zero => omega
  | succ f ih =>
    rw [front,Bool.and_eq_true] at v
    by_cases e : m=n
    · subst m
      simpa [absent] using v.1
    exact ih _ v.2 (by omega) (by omega)

lemma ready {a : Array ℕ} {n : ℕ} (v : Valid a 2) (h : one a n = true) :
    ∃ p : ℕ, p.Prime ∧ 41 ≤ p ∧ n/p=1 ∧ ¬p ∣ 12*(n%p)+1 ∧ trail a n (n%p) 120 = true := by
  simp only [one,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,bne_iff_ne] at h
  exact ⟨_,nearest_prime v n 120,h.1.1.1,h.1.1.2,
    fun e => h.1.2 (Nat.mod_eq_zero_of_dvd e),h.2⟩

end CubicHeat.Sieve
