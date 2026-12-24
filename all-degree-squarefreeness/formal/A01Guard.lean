import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Data.Nat.Basic

namespace CubicHeat.Cert

/-- Digit j, little endian. -/
def lane (B n j : ℕ) := n / B^j % B

def Clean (B p n : ℕ) := ∀ j, p ∣ lane B n j

def mask (B c m : ℕ) := ((B^m-1)/(B-1))*c

lemma stripe {B c : ℕ} (b : 1 < B) (m : ℕ) :
    mask B c (m+1) = c + B * mask B c m := by
  have a : B^(m+1)-1 = (B-1)+B*(B^m-1) := by
    rw [pow_succ',Nat.mul_sub_left_distrib,mul_one]
    have t := Nat.mul_le_mul_left B (show 1 ≤ B^m by exact Nat.one_le_pow _ _ (by omega))
    omega
  have e (k : ℕ) : (B-1)*((B^k-1)/(B-1)) = B^k-1 :=
    Nat.mul_div_cancel' (by
      induction k with
      | zero => simp
      | succ k ih =>
        have g : B^(k+1)-1 = (B-1)+B*(B^k-1) := by
          rw [pow_succ',Nat.mul_sub_left_distrib,mul_one]
          have t := Nat.mul_le_mul_left B (show 1 ≤ B^k by exact Nat.one_le_pow _ _ (by omega))
          omega
        rw [g]
        exact dvd_add (dvd_refl _) (dvd_mul_of_dvd_right ih _))
  apply Nat.eq_of_mul_eq_mul_left (show 0 < B-1 by omega)
  unfold mask
  rw [← mul_assoc,e,a,mul_add,mul_left_comm (B-1) B,← mul_assoc (B-1),e]
  ring

lemma maskBound {B c : ℕ} (b : 1 < B) (hc : c < B) (m j : ℕ) :
    lane B (mask B c m) j ≤ c := by
  induction m generalizing j with
  | zero => simp [lane,mask]
  | succ m ih =>
    rw [stripe b]
    cases j with
    | zero => simp [lane,Nat.mod_eq_of_lt hc]
    | succ j =>
      unfold lane
      rw [pow_succ',← Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by omega),
        Nat.div_eq_of_lt hc,zero_add]
      exact ih j

lemma masked {p s c m n : ℕ} (b : 1 < 2^s) (hc : c < 2^s) (h : p*c < 2^s)
    (e : p * ((n/p) &&& mask (2^s) c m) = n) :
    Clean (2^s) p n := by
  let B := 2^s
  let d := ((n/p) &&& mask B c m)
  have small (j : ℕ) : p * (d / B^j % B) < B := by
    have a : d / B^j % B ≤ c := by
      apply le_trans _ (maskBound b hc m j)
      unfold d lane B
      rw [← pow_mul,Nat.and_div_two_pow,Nat.and_mod_two_pow]
      exact Nat.and_le_right
    exact (Nat.mul_le_mul_left p a).trans_lt h
  have eq (j : ℕ) : n / B^j = p * (d / B^j) := by
    induction j with
    | zero => rw [pow_zero,Nat.div_one,Nat.div_one];exact e.symm
    | succ j ih =>
      rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,ih]
      have a := small j
      have t : p*(d/B^j) = p*(d/B^j%B)+B*(p*(d/B^j/B)) := by
        rw [mul_left_comm B p,← mul_add,Nat.mod_add_div]
      rw [t,Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt a,zero_add]
  intro j
  change p ∣ n / B^j % B
  rw [eq,Nat.mod_eq_sub_mul_div]
  exact Nat.dvd_sub (dvd_mul_right _ _) (by
    have r := eq (j+1)
    rw [pow_succ,← Nat.div_div_eq_div_mul,← Nat.div_div_eq_div_mul,eq] at r
    rw [r];exact dvd_mul_of_dvd_right (dvd_mul_right _ _) _)

end CubicHeat.Cert
