import PowerPoly

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem Q_eval (q k b x : ℂ) (m : ℕ) :
    (Q (q*b^2) (k*b^3) m).eval (b*x) = b^m * (Q q k m).eval x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [Q] <;> ring
    | j+3 =>
      rw [Q.eq_4 _ _ j,Q.eq_4 q k j]
      simp only [eval_add,eval_mul,eval_X,eval_C,ih (j+2) (by omega),ih (j+1) (by omega),
        ih j (by omega),pow_add]
      ring

theorem Q_scale (q k b : ℂ) (hb : b ≠ 0) (m : ℕ) :
    Q (q*b^2) (k*b^3) m = (Q q k m).scaleRoots b := by
  apply Polynomial.funext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, y = b*x := ⟨y/b,(mul_div_cancel₀ _ hb).symm⟩
  rw [Q_eval]
  have h := scaleRoots_eval₂_mul (p := Q q k m) (RingHom.id ℂ) x b
  rw [(Q_shape q k m).2] at h
  exact h.symm

theorem res_Q (q k : ℂ) (n : ℕ) :
    (Q q k (n+1)).discr = ((-1:ℂ)^((n+1)*n/2))⁻¹ * (((n:ℂ)+1)^(n+1) *
      resultant (Q q k (n+1)) (Q q k n) (n+1) n) := by
  obtain ⟨hm,hdeg⟩ := Q_shape q k (n+1)
  have hp : 0 < (Q q k (n+1)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have he := resultant_deriv hp
  rw [hdeg,hm.leadingCoeff,mul_one,Nat.add_sub_cancel,Q_diff,resultant_C_mul_right] at he
  rw [he,inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))]

theorem disc_scale (q k b : ℂ) (hb : b ≠ 0) (m : ℕ) :
    (Q (q*b^2) (k*b^3) m).discr = b^(m*(m-1)) * (Q q k m).discr := by
  cases m with
  | zero =>
    have e := discr_C (1:ℂ)
    simp only [map_one] at e
    simp [Q,e]
  | succ n =>
    rw [res_Q,res_Q,Q_scale q k b hb,Q_scale q k b hb]
    have he := resultant_scaleRoots (Q q k (n+1)) (Q q k n) b
    rw [natDegree_scaleRoots,natDegree_scaleRoots,(Q_shape q k (n+1)).2,(Q_shape q k n).2] at he
    rw [he]
    simp only [Nat.add_sub_cancel]
    ring

def tick (m : ℕ) (l q : ℂ) : ℂ := -128*l^2/(m:ℂ)*q^3

theorem disc_clock (m : ℕ) (l q : ℂ) (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    (power m l (tick m l q)).discr =
      (8*l*q/m)^(m*(m-1)) * (P q m).discr := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*l*q/m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl) hq) hn
  rw [← at_quarter,← disc_scale _ _ _ hb,power,tick]
  congr 2 <;> field_simp <;> ring

#print axioms Q_scale
#print axioms res_Q
#print axioms disc_scale
#print axioms disc_clock
end CubicAppell.Census
