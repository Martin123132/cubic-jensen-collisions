import Marked
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open Polynomial
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))
variable {n i : ℕ}

theorem row_bound (hn : 3 ≤ n) : 2*n-3 ≤ n*(n-1)/2 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [show 3+d-1=2+d by omega,show (3+d)*(2+d)=6+4*d+d*(d+1) by ring]
  omega

def slopeAt (n : ℕ) (b : ℕ → ℂ) (r : ℕ) :=
  deriv (fun d => measurement n (move b n d) r) 0

theorem read_slope (b : ℕ → ℂ) (hb : b 0=1) (hn : 3 ≤ n)
    (r : ℕ) (hr : r ≤ 2*n-3) :
    slopeAt n b r = response (family n b) 1 n r := by
  have e : (fun d => measurement n (move b n d) r) = fun d => record n (move b n d) r := by
    funext d
    exact (bridge (by simp [move,show 0 ≠ n by omega,hb]) (by omega) r
      (hr.trans (row_bound hn))).symm
  rw [slopeAt,e,(response_is_derivative hb (by omega : 0<n) le_rfl r).deriv,Nat.sub_self,heat]

theorem spatial_ode {k : ℕ → ℂ} (h0 : k 0=0) (h1 : k 1=0) (n : ℕ) :
    Equation (family n (fromLog n k)) n k := by
  have e := family_equation (fl0 n k) (fl1 n h1) n
  unfold Equation at *
  rw [← e]
  refine congrArg (fun z : R[X] => J (family n (fromLog n k)) 2 +
    J (family n (fromLog n k)) 1 * X + z) ?_
  apply sum_congr rfl
  intro j hj
  unfold wt
  rw [log_right h0 (mem_Icc.mp hj).2]

theorem axis_smooth (t a : ℂ) (i j : ℕ) : ContDiff ℂ 1 (fun s => vary t a i s j) := by
  unfold vary move
  apply contDiff_const.add
  by_cases e : j=i
  · simp only [ite_eq_left e]; exact contDiff_id
  · simp only [ite_eq_right e]; exact contDiff_const

theorem marked_slope (t a : ℂ) (hi : 4 ≤ i) (hin : i ≤ n) (r : ℕ) (hr : r ≤ 2*n-i) :
    HasDerivAt (fun s => slopeAt n (fromLog n (vary t a i s)) r)
      (if r=2*n-i then InverseI2.mixed a i (n-i) else 0) 0 := by
  let b (s : ℂ) := fromLog n (vary t a i s)
  let p (s : ℂ) := family n (b s)
  have b0 (s : ℂ) : b s 0=1 := fl0 _ _
  have shapes (s) := family_shape (b0 s) (by omega : 0<n)
  have hm (s) : (p s).Monic := (shapes s).1
  have hd (s) : (p s).natDegree = n := (shapes s).2.1
  have ns (s) : Nonempty (Nodes (p s) n) := by
    apply exists_nodes (hm s) (hd s)
    unfold p
    rw [(shapes s).2.2]
    exact origin_simple _
  let x (s) := Classical.choice (ns s)
  have ode (s) : Equation (p s) n (vary t a i s) := spatial_ode
    (by simp [vary,move,logs,show 0 ≠ i by omega]) (by simp [vary,move,logs,show 1 ≠ i by omega]) n
  let F : Track n i t a := fun s => (x s).flux (hm s) (hd s) (by omega)
    le_rfl (monic_one : (1:R[X]).Monic) (by simp) (ode s)
  have sb : ∀ j, ContDiff ℂ 1 (fun s => b s j) :=
    fromLog_smooth _ (axis_smooth t a i) n
  obtain ⟨ha,hc⟩ := reg_family sb b0 (by omega : 0<n)
  have reg : ∀ q m l, DifferentiableAt ℂ (W F q m l) 0 :=
    flux_regular F (first_regular x hm hd (by omega) hc)
      (fun j => (axis_smooth t a i j).differentiable one_ne_zero _)
  have val (s : ℂ) : slopeAt n (b s) r =
      PowerSeries.coeff (2*r) (H^n * ((p s).discr * (-(F s).W 2 0))) / cc (p 0).discr := by
    have mul : (x s).mom (C (H^n)*1) 2 0 = H^n * (F s).W 2 0 := by
      change (x s).mom _ _ _ = _ * (x s).mom 1 _ _
      unfold Nodes.mom
      rw [mul_sum]
      apply sum_congr rfl
      intro l _
      rw [eval_mul,eval_C]
      ring
    have dt : (C (H^n)*(1:R[X])).natDegree < n := by simp;omega
    have den : cc (p s).discr = cc (p 0).discr := by
      unfold p
      rw [constant_term (b0 s) (by omega : 0<n),constant_term (b0 0) (by omega : 0<n)]
    rw [read_slope _ (b0 s) (by omega) _ (by omega)]
    change response (p s) _ _ _ = _
    rw [response,(x s).variation (hm s) (hd s) (by omega) dt,pair1,mul,
      ← mul_neg,mul_left_comm,den]
  change HasDerivAt (fun s => slopeAt n (b s) r) _ _
  simp_rw [val]
  exact mixed_read F hi hin reg (A:=fun s => (p s).discr) ha
    ((x 0).nonzero (hm _) (hd _) (by omega)) r hr

theorem equation_twelve (t a : ℂ) (hi : 4 ≤ i) (hin : i ≤ n) (r : ℕ) (hr : r ≤ 2*n-i) :
    HasDerivAt (fun s => deriv (fun d =>
      measurement n (move (fromLog n (vary t a i s)) n d) r) 0)
      (if r=2*n-i then (-1:ℂ)^(i-1)*((2*n-i-1).choose (n-i) : ℂ)*a^(n-i) else 0) 0 := by
  have e := marked_slope t a hi hin r hr
  rwa [InverseI2.mixed,InverseI2.marked_coeff,
    show 2*(n-i)+(i-1)=2*n-i-1 by omega] at e

end InverseI4
