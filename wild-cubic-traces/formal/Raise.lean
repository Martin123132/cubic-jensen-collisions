import Orders
import Exponent

namespace WildTrace.Explicit
variable {D : Type*} [CommRing D] {x y : D} {p t k : ℕ} [Fact p.Prime]
local notation "E" => (p^t)

lemma jump (h : x^k ∣ y-1) (pe : x^E ∣ (p:D)) :
    x^(min (k*p) (E+k)) ∣ y^p-1 := by
  obtain ⟨c,hc⟩ := binomial (Fact.out : p.Prime) (y-1)
  rw [add_comm (1:D),sub_add_cancel] at hc
  rw [hc]
  apply dvd_add
  · apply dvd_trans (pow_dvd_pow _ (min_le_left _ _))
    rw [pow_mul]
    exact pow_dvd_pow_of_dvd h p
  · apply dvd_trans (pow_dvd_pow _ (min_le_right _ _))
    rw [pow_add]
    exact dvd_mul_of_dvd_left (mul_dvd_mul pe h) _

lemma jump_exact (hp : 3 < p) (hn : IsNilpotent x)
    (h : At x k (y-1)) (pe : At x E (p:D)) :
    At x (min (k*p) (E+k)) (y^p-1) := by
  have hs := power_step Fact.out hp hn pe h
  rwa [add_comm (1:D),sub_add_cancel] at hs

lemma early_min {n : ℕ} (hn : n+1 ≤ t) :
    min (p^n*p) (E+p^n) = p^(n+1) := by
  rw [← pow_succ]
  exact min_eq_left ((Nat.pow_le_pow_right (Fact.out : p.Prime).pos hn).trans (Nat.le_add_right _ _))

lemma late_min (r : ℕ) :
    min (E*(r+1)*p) (E+E*(r+1)) = E*(r+1+1) := by
  have h : E ≤ E*(r+1) := Nat.le_mul_of_pos_right E (by omega)
  have h₂ := Nat.mul_le_mul_left (E*(r+1)) (Fact.out : p.Prime).two_le
  rw [Nat.mul_two] at h₂
  rw [min_eq_right ((Nat.add_le_add_right h _).trans h₂), Nat.mul_succ E (r+1), Nat.add_comm E]

lemma climb (pe : At x E (p:D)) (h : x ∣ y-1) (r : ℕ) :
    x^(E*(r+1)) ∣ y^(p^(t+r))-1 := by
  have go (n : ℕ) (hle : n ≤ t) : x^(p^n) ∣ y^(p^n)-1 := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hh := jump (ih (by omega)) pe.dvd
      rw [early_min hle, ← pow_mul, ← pow_succ] at hh
      exact hh
  induction r with
  | zero => simpa using go t le_rfl
  | succ r ih =>
    have hh := jump ih pe.dvd
    rw [late_min, ← pow_mul, ← pow_succ] at hh
    exact hh

lemma climb_exact (hp : 3 < p) (hn : IsNilpotent x)
    (pe : At x E (p:D)) (h : At x 1 (y-1)) (r : ℕ) :
    At x (E*(r+1)) (y^(p^(t+r))-1) := by
  have go (n : ℕ) (hle : n ≤ t) : At x (p^n) (y^(p^n)-1) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      have hh := jump_exact hp hn (ih (by omega)) pe
      rw [early_min hle, ← pow_mul, ← pow_succ] at hh
      exact hh
  induction r with
  | zero => simpa using go t le_rfl
  | succ r ih =>
    have hh := jump_exact hp hn ih pe
    rw [late_min, ← pow_mul, ← pow_succ] at hh
    exact hh

/-- The two successive p-layers that give a period and prove it is exact. -/
lemma power_bound {r : ℕ} (pe : At x E (p:D)) (h : x ∣ y-1)
    (hzero : (p:D)^(r+1) = 0) : y^(p^(t+r)) = 1 := by
  obtain ⟨v,hv,hv'⟩ := pe.pow (r+1)
  have hx := hv.mul_left_inj.mp (hv'.symm.trans (hzero.trans (zero_mul _).symm))
  have hd := climb pe h r
  rwa [hx,zero_dvd_iff,sub_eq_zero] at hd

lemma period {r : ℕ} {u : Dˣ} (hp : 3 < p) (hn : IsNilpotent x)
    (pe : At x E (p:D)) (h : At x 1 ((u:D)-1)) (hr : 0 < r)
    (hlive : (p:D)^r ≠ 0) (hzero : (p:D)^(r+1) = 0) : orderOf u = p^(t+r) := by
  refine exact_period (by omega) ?_ (power_bound pe (by simpa using h.dvd) hzero)
  intro he
  have h₀ := climb_exact hp hn pe h (r-1)
  rw [Nat.sub_add_cancel hr,show t+(r-1) = t+r-1 by omega,he,sub_self] at h₀
  apply h₀.nonzero _ rfl
  intro hx
  exact hlive (zero_dvd_iff.mp (hx ▸ (pe.pow r).dvd))

end WildTrace.Explicit
