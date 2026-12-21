import Uniform

namespace WildTrace.Explicit
variable {p n t : ℕ} [Fact p.Prime]

lemma prime_power_mod (hp : 3 < p) (n : ℕ) : p^n % 3 = 1 ∨ p^n % 3 = 2 := by
  have hn : ¬3 ∣ p^n := by
    intro h
    have H := Nat.prime_three.dvd_of_dvd_pow h
    have hc := (Nat.coprime_primes Nat.prime_three (Fact.out : p.Prime)).mpr (by omega)
    exact (Nat.prime_three.coprime_iff_not_dvd.mp hc) H
  omega

theorem closed_index (hp : 3 < p) (hn₀ : 0 < n) :
    index p n = if p^n % 3 = 1 then (2*p^n+1)/3 else (p^n+1)/3 := by
  have hn := prime_power_mod hp n
  have hbig := (Fact.out : p.Prime).one_lt.trans_le (Nat.le_self_pow hn₀.ne' p)
  split
  · have he : 3*((2*p^n+1)/3) ≡ 1 [MOD p^n] := by
      rw [show 3*((2*p^n+1)/3) = 2*p^n + 1 by omega]
      simp [Nat.ModEq,Nat.add_mod]
    have h := (criterion_index hp).mp he
    rwa [Nat.mod_eq_of_lt (by omega : (2*p^n+1)/3 < p^n),eq_comm] at h
  · have he : 3*((p^n+1)/3) ≡ 1 [MOD p^n] := by
      rw [show 3*((p^n+1)/3) = p^n + 1 by omega]
      simp [Nat.ModEq]
    have h := (criterion_index hp).mp he
    rwa [Nat.mod_eq_of_lt (by omega : (p^n+1)/3 < p^n),eq_comm] at h

lemma even_power (hp : 3 < p) (t : ℕ) : p^(2*t) % 3 = 1 := by
  rw [Nat.mul_comm,pow_mul,Nat.pow_mod]
  rcases prime_power_mod hp t with h|h <;> rw [h]

theorem trace_index (hp : 3 < p) (ht : 0 < t) : index p (2*t) = (2*p^(2*t)+1)/3 := by
  simp only [closed_index hp (show 0 < 2*t by omega), even_power hp, ↓reduceIte]

lemma trace_mul (hp : 3 < p) (ht : 0 < t) : 3 * index p (2*t) = 2*p^(2*t)+1 := by
  rw [trace_index hp ht]
  have := even_power hp t
  omega

end WildTrace.Explicit
