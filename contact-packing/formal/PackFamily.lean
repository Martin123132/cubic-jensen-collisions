import PackBase
import PowerPoly

set_option autoImplicit false
noncomputable section
namespace Packing
open Polynomial
variable {F : Type*} [Field F]
open CubicAppell.Census

def poly (q : F) (n : ℕ) := Q q (1/4) n

theorem shape (q : F) (n : ℕ) :
    (poly q n).Monic ∧ (poly q n).natDegree = n := Q_shape q _ n

theorem bridge (q : ℂ) (n : ℕ) : poly q n = CubicAppell.P q n := at_quarter q n

theorem diff (q k : F) (n : ℕ) :
    (Q q k (n+1)).derivative = C ((n:F)+1)*Q q k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Q,pow_two,map_ofNat,derivative_mul] <;> ring
    | j+3 =>
      rw [Q.eq_4 q k (j+1)]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [Q.eq_4 q k j]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,map_ofNat]
      ring

theorem equation (q k : F) (n : ℕ) :
    C k*(Q q k n).derivative.derivative.derivative +
      2*C q*(Q q k n).derivative.derivative + X*(Q q k n).derivative =
        C (n:F)*Q q k n := by
  match n with
  | 0 | 1 | 2 => simp [Q, pow_two, derivative_mul, map_ofNat] <;> ring
  | j+3 =>
    simp only [diff,derivative_mul,derivative_C,zero_mul,zero_add]
    rw [Q.eq_4 q k j]
    simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,map_ofNat]
    ring

theorem consecutive (q k a : F) (hk : k ≠ 0) (n : ℕ) (hv : Valid F (n+2)) :
    (Q q k (n+1)).eval a = 0 → (Q q k (n+2)).eval a = 0 → (Q q k n).eval a ≠ 0 := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    intro h₁ h₂ h₀
    rw [Q.eq_4 q k n,eval_add,eval_add,eval_mul,eval_mul,eval_mul,h₀,h₁,eval_C] at h₂
    have hv' : Valid F (n+2) := by unfold Valid at *; omega
    have u : (n:F)+2 ≠ 0 := by simpa using hv.nz (k := n+2) (by omega) (by omega)
    have v : (n:F)+1 ≠ 0 := by simpa using hv.nz (k := n+1) (by omega) (by omega)
    have he := mul_ne_zero (mul_ne_zero (mul_ne_zero hk u) v) (ih hv' h₀ h₁)
    simp only [mul_zero,add_zero,zero_add,eval_C] at h₂
    exact he h₂

theorem double {n : ℕ} (hn : 4 ≤ n) (hv : Valid F n) (q a : F)
    (h : (poly q n).eval a = 0) (h' : (poly q n).derivative.eval a = 0) :
    (poly q n).derivative.derivative.eval a ≠ 0 := by
  have h4 : (4:F) ≠ 0 := by simpa using hv.nz (k:=4) (by decide) hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by omega)
  have hu : (j:F)+1 ≠ 0 := by simpa using hv.nz (k:=j+1) (by omega) (by omega)
  have hw : ((j+1:ℕ):F)+1 ≠ 0 := by simpa using hv.nz (k:=j+1+1) (by omega) (by omega)
  unfold poly at *
  rw [diff, eval_mul, eval_C] at h'
  have h0 := consecutive q (1/4) a (div_ne_zero one_ne_zero h4) j hv
    ((mul_eq_zero.mp h').resolve_left hw) h
  rw [diff, derivative_mul, derivative_C, zero_mul, zero_add, diff, eval_mul, eval_mul, eval_C, eval_C]
  exact mul_ne_zero hw (mul_ne_zero hu h0)

end Packing
