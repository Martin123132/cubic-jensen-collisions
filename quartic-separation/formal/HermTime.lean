import PowerScale

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem nonzero_adj {q : ℂ} (hq : q ≠ 0) (x : ℂ) (n : ℕ) :
    (Q q 0 (n+1)).eval x = 0 → (Q q 0 n).eval x ≠ 0 := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    intro hz hd
    have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hrec : (Q q 0 (n+2)).eval x = x*(Q q 0 (n+1)).eval x +
        2*q*(n+1)*(Q q 0 n).eval x := by
      cases n with
      | zero => simp [Q,pow_two]
      | succ j =>
        rw [Q.eq_4]
        simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
        ring
    rw [hrec,hd,mul_zero,zero_add] at hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq) hc) (ih hd) hz

theorem herm_discr {q : ℂ} (hq : q ≠ 0) (m : ℕ) : (Q q 0 m).discr ≠ 0 := by
  cases m with
  | zero =>
    have e := discr_C (1:ℂ)
    simp only [map_one] at e
    simp [Q,e]
  | succ n =>
    have hres := resultant_eq_zero_iff (f := Q q 0 (n+1)) (g := Q q 0 n)
    rw [(Q_shape q 0 (n+1)).2,(Q_shape q 0 n).2] at hres
    have hco : IsCoprime (Q q 0 (n+1)) (Q q 0 n) := by
      rw [Event.coprime_iff]
      intro x
      by_cases h : (Q q 0 (n+1)).eval x = 0
      · exact Or.inr (nonzero_adj hq x n h)
      · exact Or.inl h
    have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [res_Q]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ hc) (fun h => (hres.mp h).2 hco))

theorem zero_lambda {m : ℕ} (hm : 0 < m) {t : ℂ} (ht : t ≠ 0) :
    (power m 0 t).discr ≠ 0 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [power,mul_zero,zero_div]
  exact herm_discr (div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero (by norm_num) hn)) _

#print axioms herm_discr
#print axioms zero_lambda
end CubicAppell.Census
