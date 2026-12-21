import Pointwise

noncomputable section
namespace WildTrace.Explicit
variable {p t s n k : ℕ} [Fact p.Prime]

def AllWorks (ht : 0 < t) (a b c : ℤ_[p]ˣ) (k : ℕ) : Prop :=
  ∀ s, ∀ hs : Middle t s, Works ht hs.pos a b c k

def AllStrong (ht : 0 < t) (a b c : ℤ_[p]ˣ) (k : ℕ) : Prop :=
  ∀ s, Middle t s → Strong ht s a b c k

lemma top_middle (ht : 0 < t) : Middle t (2*t+1) := by unfold Middle; omega

/-- A single exponent k for all middle digits: exact congruence tests
when the two labels differ. -/
theorem uniform (hp : 3 < p) (ht : 0 < t) {a b c : ℤ_[p]ˣ} (hc : Admissible a b c)
    (k : ℕ) :
    Test (AllStrong ht a b c k) (p^(3*t)) k (label a ≠ label b) ∧
    Test (AllWorks ht a b c k) (p^(2*t)) k (label a ≠ label b) := by
  have strong (hk : 3*k ≡ 1 [MOD p^(3*t)]) : AllStrong ht a b c k := by
    intro s hs
    apply (pointwise hp ht hs hc k).1.1
    exact hk.of_dvd (pow_dvd_pow p (by have := hs.2; omega))
  have works (hk : 3*k ≡ 1 [MOD p^(2*t)]) : AllWorks ht a b c k := by
    intro s hs
    apply (pointwise hp ht hs hc k).2.1
    exact hk.of_dvd (pow_dvd_pow p (by have := hs.2; omega))
  obtain ⟨h₁,h₂⟩ := pointwise hp ht (top_middle ht) hc k
  rw [show 2*t+1+t-1 = 3*t by omega] at h₁
  rw [Nat.add_sub_cancel] at h₂
  exact ⟨⟨strong,fun hd => ⟨fun H => (h₁.2 hd).mp (H _ (top_middle ht)),strong⟩⟩,
    ⟨works,fun hd => ⟨fun H => (h₂.2 hd).mp (H _ (top_middle ht)),works⟩⟩⟩

theorem single_multiplier (hp : 3 < p) (ht : 0 < t) {a b c : ℤ_[p]ˣ}
    (hc : Admissible a b c) :
    let k := index p (2*t)
    let F := integralMap ht a b c k
    ∀ s, ∀ hs : Middle t s,
      (∀ z, reduce t s b (F z) = finiteMap ht hs.pos a b c k (reduce t s a z)) ∧
      Works ht hs.pos a b c k := by
  intro k F s hs
  exact ⟨compatible ht hs.pos a b c k,(uniform hp ht hc k).2.1 (index_spec hp _) s hs⟩

lemma least_of_test {P : ℕ → Prop} {d : Prop} (hp : 3 < p)
    (h : ∀ k, Test (P k) (p^n) k d) (hd : d) :
    IsLeast {k | P k} (index p n) :=
  ⟨(h _).1 (index_spec hp _),fun k hk => index_le hp (((h k).2 hd).mp hk)⟩

theorem least_both (hp : 3 < p) (ht : 0 < t) {a b c : ℤ_[p]ˣ}
    (hc : Admissible a b c) (hd : label a ≠ label b) :
    IsLeast {k | AllWorks ht a b c k} (index p (2*t)) ∧
    IsLeast {k | AllStrong ht a b c k} (index p (3*t)) :=
  ⟨least_of_test hp (fun k => (uniform hp ht hc k).2) hd,
   least_of_test hp (fun k => (uniform hp ht hc k).1) hd⟩

lemma not_next (hp : 3 < p) (n : ℕ) :
    ¬3 * index p n ≡ 1 [MOD p^(n+1)] := by
  have h₁ : index p n < p^n := ZMod.val_lt _
  have h₂ : 3 * index p n < p^(n+1) := by
    rw [pow_succ,mul_comm]
    exact (Nat.mul_lt_mul_of_pos_right h₁ (by decide : 0 < 3)).trans_le
      (Nat.mul_le_mul_left _ hp.le)
  intro h
  have H := h.eq_of_lt_of_lt h₂ (one_lt_pow₀ (Fact.out : p.Prime).one_lt (by omega))
  omega

/-- The least uniform trace exponent misses the stronger equation
at every single middle digit when the labels differ. -/
theorem strict_saving (hp : 3 < p) (ht : 0 < t) {a b c : ℤ_[p]ˣ}
    (hc : Admissible a b c) (hd : label a ≠ label b) (hs : Middle t s) :
    Works ht hs.pos a b c (index p (2*t)) ∧ ¬ Strong ht s a b c (index p (2*t)) := by
  refine ⟨(single_multiplier hp ht hc s hs).2, fun H => not_next hp (2*t) ?_⟩
  have hi := ((pointwise hp ht hs hc _).1.2 hd).mp H
  exact hi.of_dvd (pow_dvd_pow p (by have := hs.1; omega))

end WildTrace.Explicit
