import FixedSource
open Finset InverseI3 InverseI4
open InverseI2 (Vec)
noncomputable section
namespace InverseI5

variable {n i j k r : ℕ} {b c : ℕ → ℂ}

open Polynomial
def gaussian (t : ℂ) (n : ℕ) := family n (cubic n t 0)
def variance (t : ℂ) : R := 1 + H^2 * hC t

theorem gaussian_shape (t : ℂ) (n : ℕ) :
    (gaussian t n).Monic ∧ (gaussian t n).natDegree = n := by
  cases n with
  | zero => simp [gaussian,family,wt,cubic_zero,heat]
  | succ n =>
    obtain ⟨m,d,_⟩ := family_shape (cubic_zero _ t 0) (Nat.succ_pos n)
    exact ⟨m,d⟩

theorem gaussian_deriv (t : ℂ) (n : ℕ) :
    derivative (gaussian t (n+1)) = C ((n:R)+1) * gaussian t n := by
  rw [gaussian,gaussian,family,family,sum_range_succ, Nat.sub_self,heat,
      derivative_add,derivative_C_mul,derivative_one,mul_zero,add_zero,
      derivative_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have le : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have e : ((n+1).descFactorial i:R) * ((n:R)-i+1) =
      ((n:R)+1) * (n.descFactorial i:R) := by
    have eq : (n+1).descFactorial i * (n+1-i) = (n+1)*n.descFactorial i := by
      rw [mul_comm,← Nat.descFactorial_succ,Nat.succ_descFactorial_succ]
    have cast := congrArg (Nat.cast (R:=R)) eq
    simp only [Nat.cast_mul,Nat.cast_sub (show i ≤ n+1 by omega), Nat.cast_succ] at cast
    rwa [show (n:R)-i+1=n+1-i by ring]
  rw [derivative_C_mul,show n+1-i=n-i+1 by omega,heat_deriv, Nat.cast_sub le]
  simp only [wt,cubic,_root_.map_mul,map_natCast,_root_.map_add,map_one,_root_.map_sub]
  have v := congrArg (C : R →+* R[X]) e
  simp only [_root_.map_mul,map_natCast,_root_.map_add,map_one,_root_.map_sub] at v
  linear_combination C (H^i) * C (hC (PowerSeries.coeff i (seed t 0))) * heat (n-i) * v

theorem gaussian_step (t : ℂ) (m : ℕ) :
    gaussian t (m+2) = gaussian t (m+1)*X + C (((m:R)+1)*variance t)*gaussian t m := by
  have h := spatial_ode (k:=logs t 0) (by simp [logs]) (by simp [logs]) (m+2)
  rw [from_cubic] at h
  change Equation (gaussian t (m+2)) _ _ at h
  unfold Equation at h
  rw [sum_eq_single_of_mem 2 (mem_Icc.mpr ⟨le_rfl,by omega⟩)] at h
  · have l : C (((m:R)+1)+1) ≠ (0:R[X]) := by
      rw [C_ne_zero]
      intro h0
      have h1 := congrArg (PowerSeries.constantCoeff (R:=ℂ)) h0
      simp only [map_add,map_one,map_natCast,map_zero] at h1
      exact (by exact_mod_cast Nat.succ_ne_zero (m+1) : (m:ℂ)+1+1 ≠ 0) h1
    change derivative (derivative (gaussian t (m+2))) + derivative (gaussian t (m+2))*X +
      C (wt (logs t 0) 2)*derivative (derivative (gaussian t (m+2))) = _ at h
    rw [gaussian_deriv,derivative_C_mul,gaussian_deriv,
        show wt (logs t 0) 2 = H^2*hC t by simp [wt,logs]] at h
    apply mul_left_cancel₀ l
    unfold variance
    simp only [Nat.cast_succ,_root_.map_mul,_root_.map_add,map_one] at h ⊢
    linear_combination -h
  · intro i _ he
    simp [wt,logs,he]

theorem gaussian_adjacent (t : ℂ) (m : ℕ) :
    resultant (gaussian t (m+1)) (gaussian t m) (m+1) m =
      variance t ^ ((m+1).choose 2) * ∏ i ∈ range m, ((i:R)+1)^(i+1) := by
  induction m with
  | zero =>
    rw [show gaussian t 0 = 1 by simp [gaussian,family,wt,cubic_zero,heat]]
    simp
  | succ m ih =>
    have sign : (-1:R)^((m+2)*(m+1)) = 1 := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self (m+1)).neg_one_pow
    have h : (gaussian t (m+1)).coeff (m+1) = 1 := by
      have e := (gaussian_shape t (m+1)).1.coeff_natDegree
      rwa [(gaussian_shape _ _).2] at e
    rw [resultant_comm,sign,one_mul,gaussian_step,add_comm (_*X),
        resultant_add_mul_right _ _ _ _ _ (by simp;omega) (gaussian_shape _ _).2.le,
        resultant_C_mul_right,resultant_add_right_deg _ _ _ m 2 (gaussian_shape _ _).2.le,
        h,one_pow,one_mul,ih,prod_range_succ,mul_pow,Nat.choose_succ_succ (m+1) 1,
        Nat.choose_one_right,pow_add]
    ring

theorem gaussian_discr (t : ℂ) (hn : 0 < n) :
    (gaussian t n).discr = variance t ^ (n.choose 2) * hC (top n) := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hm,hd⟩ := gaussian_shape t (m+1)
  have h := resultant_deriv (f:=gaussian t (m+1))
    (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hm.leadingCoeff,mul_one,hd,Nat.add_sub_cancel,gaussian_deriv,resultant_C_mul_right,
    gaussian_adjacent] at h
  rw [top,Nat.succ_sub_one,prod_range_succ]
  simp only [_root_.map_mul,_root_.map_prod,map_pow,map_neg,map_one,map_natCast,_root_.map_add]
  have sign : (-1:R)^( (m+1)*m/2 ) * (-1:R)^((m+1)*m/2) = 1 := by
    rw [← pow_add,← two_mul,pow_mul,neg_one_sq,one_pow]
  apply (isUnit_one.neg.pow ((m+1)*m/2)).mul_left_cancel
  rw [← h]
  linear_combination -variance t ^ ((m+1).choose 2) * ((m:R)+1)^(m+1) *
    (∏ i ∈ range m, ((i:R)+1)^(i+1)) * sign

theorem variance_coeff (t : ℂ) (M r : ℕ) (hr : r ≤ M) :
    PowerSeries.coeff (2*r) (variance t ^ M) = (M.choose r:ℂ) * t^r := by
  rw [variance,add_comm,add_pow,map_sum,sum_eq_single_of_mem r (mem_range.mpr (by omega))]
  · rw [mul_pow,← pow_mul,one_pow,mul_one,← map_pow,← map_natCast hC,
        mul_assoc,← map_mul,mul_comm (H^_),show hC = PowerSeries.C from rfl,
        show H = PowerSeries.X from rfl,PowerSeries.coeff_C_mul_X_pow,ite_eq_left rfl,mul_comm]
  · intro i _ ne
    rw [mul_pow,← pow_mul,one_pow,mul_one,← map_pow,← map_natCast hC,
        mul_assoc,← map_mul,mul_comm (H^_),show hC = PowerSeries.C from rfl,
        show H = PowerSeries.X from rfl,PowerSeries.coeff_C_mul_X_pow,ite_eq_right (by omega)]

theorem pure_row (t : ℂ) (hn : 0 < n) (hr : r ≤ n.choose 2) :
    measurement n (cubic n t 0) r = ((n.choose 2).choose r:ℂ) * t^r := by
  rw [← bridge (cubic_zero _ _ _) hn r (by rwa [← Nat.choose_two_right]),
      record,constant_term (cubic_zero _ _ _) hn,← gaussian,gaussian_discr _ hn,
      mul_comm (variance t ^ _),show hC = PowerSeries.C from rfl,PowerSeries.coeff_C_mul,
      variance_coeff _ _ _ hr,mul_div_cancel_left₀ _ (top_ne n)]

end InverseI5
