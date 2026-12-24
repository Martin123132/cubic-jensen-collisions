import Variation
open Finset
noncomputable section
namespace InverseI3
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))

open Polynomial
variable {n j : ℕ}

def heat : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | m+2 => heat (m+1) * X + C ((m:R)+1) * heat m

theorem heat_next (m : ℕ) :
    heat (m+2) = heat (m+1) * X + C ((m:R)+1) * heat m := by rw [heat]

theorem heat_shape (n : ℕ) : (heat n).Monic ∧ (heat n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [heat]
  | one => simp [heat]
  | more m h0 h1 =>
    have high : (heat (m+1)*X).natDegree = m+2 := by rw [natDegree_mul_X h1.1.ne_zero,h1.2]
    have hl : (C ((m:R)+1)*heat m).natDegree < (heat (m+1)*X).natDegree :=
      lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [h0.2,high]; omega)
    rw [heat]
    exact ⟨(h1.1.mul monic_X).add_of_left (degree_lt_degree hl),
      (natDegree_add_eq_left_of_natDegree_lt hl).trans high⟩

theorem heat_deriv (n : ℕ) :
    derivative (heat (n+1)) = C ((n:R)+1) * heat n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [heat]
  | one => simp [heat,derivative_mul]; ring
  | more m h0 h1 =>
    rw [heat_next (m+1),map_add,derivative_C_mul,derivative_mul,h1,h0,derivative_X]
    rw [heat_next m]
    simp only [Nat.cast_succ, map_add,map_one]
    ring

theorem heat_j (n i : ℕ) :
    J (heat n) i = C (n.descFactorial i:R)*heat (n-i) := by
  induction i with
  | zero => simp [J]
  | succ i ih =>
    rw [← jNext, ih, derivative_C_mul, Nat.descFactorial_succ, Nat.cast_mul,
        map_mul, ← Nat.sub_sub]
    cases n-i with
    | zero => simp [heat]
    | succ r => rw [heat_deriv]; simp only [Nat.cast_succ, Nat.add_sub_cancel]; ring

theorem heat_ode (n : ℕ) :
    J (heat n) 2 + J (heat n) 1 * X = C (n:R)*heat n := by
  change derivative (derivative (heat n)) + derivative (heat n)*X = _
  match n with
  | 0 => simp [heat]
  | 1 => simp [heat]
  | n+2 =>
    rw [heat_deriv, derivative_C_mul,heat_deriv,heat_next n]
    simp only [Nat.cast_succ, map_add,map_one]
    ring

def origin (n : ℕ) := (heat n).map cc

theorem origin_simple (n : ℕ) (x : ℂ) (hx : (origin n).eval x = 0) :
    eval x (derivative (origin n)) ≠ 0 := by
  intro hd
  have aux (m : ℕ) : eval x (origin (m+1)) = 0 → eval x (origin m) = 0 → False := by
    induction m with
    | zero => simp [origin,heat]
    | succ m ih =>
      intro he e
      apply ih e
      have ht : origin (m+2) = origin (m+1)*X + C ((m:ℂ)+1)*origin m := by
        simp [origin,heat_next m]
      rw [ht,eval_add,eval_mul, e, zero_mul,zero_add,eval_mul,eval_C] at he
      exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast Nat.succ_ne_zero m)
  cases n with
  | zero => simp [origin,heat] at hx
  | succ n =>
    apply aux n hx
    have he : derivative (origin (n+1)) = C ((n:ℂ)+1) * origin n := by
      simp [origin,derivative_map,heat_deriv]
    rw [he,eval_mul,eval_C] at hd
    exact (mul_eq_zero.mp hd).resolve_left (by exact_mod_cast Nat.succ_ne_zero n)


def family (n : ℕ) (b : ℕ → ℂ) : R[X] :=
  ∑ t ∈ range (n+1), C (wt b t) * heat (n-t)

theorem family_shape {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n) :
    (family n b).Monic ∧ (family n b).natDegree = n ∧
    (family n b).map cc = origin n := by
  let U := fun t => C (wt b (t+1)) * heat (n-(t+1))
  have low : (∑ t ∈ range n, U t).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    apply (natDegree_C_mul_le _ _).trans
    rw [(heat_shape _).2]
    omega
  have hl : (∑ t ∈ range n, U t).natDegree < (heat n).natDegree := by
    rw [(heat_shape _).2]
    omega
  have w : wt b 0 = 1 := by simp [wt,b0]
  have eq : family n b = heat n + ∑ t ∈ range n, U t := by
    rw [family,sum_range_succ', w,C_1,one_mul,Nat.sub_zero,add_comm]
  rw [eq]
  refine ⟨(heat_shape _).1.add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans (heat_shape n).2,?_⟩
  rw [Polynomial.map_add,Polynomial.map_sum]
  have kill : ∀ t, (U t).map cc = 0 := by
    intro t
    simp [U,wt,H]
  simp only [kill,sum_const_zero,add_zero,origin]


def beta (n : ℕ) (b : ℕ → ℂ) (t : ℕ) := b t / (n.descFactorial t : ℂ)

section
open PowerSeries

def B (n : ℕ) (b : ℕ → ℂ) := PowerSeries.mk (beta n b)
def euler (n : ℕ) (b : ℕ → ℂ) := PowerSeries.mk (fun t => (t:ℂ) * beta n b t)
def logSeries (n : ℕ) (b : ℕ → ℂ) := euler n b * (B n b)⁻¹
def kappa (n : ℕ) (b : ℕ → ℂ) (i : ℕ) := PowerSeries.coeff i (logSeries n b)

variable {b : ℕ → ℂ}

theorem log_convolution (b0 : b 0 = 1) (n t : ℕ) :
    (∑ i ∈ range (t+1), kappa n b i * beta n b (t-i)) = (t:ℂ)*beta n b t := by
  have u : cc (B n b) ≠ 0 := by
    rw [← coeff_zero_eq_constantCoeff_apply,B,coeff_mk]
    simp [beta,b0]
  have eq : logSeries n b * B n b = euler n b := by
    rw [logSeries,mul_assoc, PowerSeries.inv_mul_cancel _ u,mul_one]
  have h := congrArg (PowerSeries.coeff t) eq
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => PowerSeries.coeff i (logSeries n b) * PowerSeries.coeff j (B n b))] at h
  simpa only [kappa,B,euler,coeff_mk] using h

theorem physical_convolution (b0 : b 0 = 1) (b1 : b 1 = 0) (t : ℕ) (ht : t ≤ n) :
    (∑ i ∈ Icc 2 t, kappa n b i * (b (t-i) * ((n-(t-i)).descFactorial i : ℂ))) =
    (t:ℂ) * b t := by
  have e0 : kappa n b 0 = 0 := by simpa [beta,b0] using log_convolution b0 n 0
  have e1 : kappa n b 1 = 0 := by
    simpa [Finset.sum_range_succ,beta,b0,b1,e0] using log_convolution b0 n 1
  have u (s : ℕ) (hs : s ≤ n) :
      beta n b s * (n.descFactorial s:ℂ) = b s := by
    have hh : n.descFactorial s ≠ 0 := (Nat.descFactorial_pos.mpr hs).ne'
    exact div_mul_cancel₀ _ (by exact_mod_cast hh)
  have e := log_convolution b0 n t
  rw [← u t ht,← mul_assoc,← e,sum_mul]
  refine Eq.trans ?_ (sum_subset (s₁ := Icc 2 t) (fun i hi => mem_range.mpr
    (by have := mem_Icc.mp hi; omega)) ?_)
  · apply sum_congr rfl
    intro i hi
    have hl := (mem_Icc.mp hi).2
    have he : (n-(t-i)).descFactorial i * n.descFactorial (t-i) = n.descFactorial t := by
      simpa only [show t-(t-i)=i by omega] using
        (Nat.descFactorial_mul_descFactorial (n:=n) (Nat.sub_le t i))
    rw [← he,Nat.cast_mul, ← u (t-i) (by omega)]
    ring
  · intro i hi ni
    rw [mem_range] at hi
    rw [mem_Icc] at ni
    rcases (show i=0 ∨ i=1 by omega) with rfl | rfl <;> simp [e0,e1]

end


theorem shift_sum (i : ℕ) (f : ℕ → R[X]) (hz : ∀ t, t ≤ n → n < t+i → f t = 0) :
    ∑ t ∈ range (n+1), f t =
    ∑ r ∈ range (n+1), if i ≤ r then f (r-i) else 0 := by
  rw [← sum_filter]
  let s := (range (n+1)).filter (fun t => t+i ≤ n)
  have e : ∑ t ∈ s, f t = ∑ t ∈ range (n+1), f t := by
    refine sum_subset (filter_subset _ _) ?_
    intro t h nh
    apply hz t (Nat.le_of_lt_succ (mem_range.mp h))
    by_contra! he
    exact nh (mem_filter.mpr ⟨h,he⟩)
  rw [← e]
  refine sum_bij (fun t _ => t+i) ?_ ?_ ?_ ?_
  · simp [s]
  · intro t _ u _ h
    omega
  · intro r hr
    simp only [mem_filter,mem_range] at hr
    exact ⟨r-i,by simp [s]; omega,by omega⟩
  · intro t _
    rw [Nat.add_sub_cancel]

def tile (n i t : ℕ) (b : ℕ → ℂ) : R[X] :=
  C (wt (kappa n b) i) *
  (C (wt b t) * (C (((n-t).descFactorial i):R) * heat (n-t-i)))

theorem tile_row (n i : ℕ) (b : ℕ → ℂ) :
    C (wt (kappa n b) i) * J (family n b) i =
    ∑ r ∈ range (n+1), if i ≤ r then tile n i (r-i) b else 0 := by
  rw [← shift_sum i (fun t => tile n i t b)]
  · unfold family J
    rw [iterate_derivative_sum, Finset.mul_sum]
    apply sum_congr rfl
    intro t _
    rw [iterate_derivative_C_mul, show derivative^[i] (heat _) = _ from heat_j (n-t) i]
    rfl
  · intro t ht h
    simp [tile, Nat.descFactorial_eq_zero_iff_lt.mpr (show n-t < i by omega)]

theorem tile_col {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1 = 0) (r : ℕ) (hr : r ≤ n) :
    (∑ i ∈ Icc 2 n, if i ≤ r then tile n i (r-i) b else 0) =
      C (wt b r) * (C (r:R) * heat (n-r)) := by
  rw [← sum_filter]
  have cut : (Icc 2 n).filter (fun i => i≤r) = Icc 2 r := by
    ext i
    simp only [mem_filter,mem_Icc]
    omega
  let f i := kappa n b i * (b (r-i) * ((n-(r-i)).descFactorial i : ℂ))
  have he : ∑ i ∈ Icc 2 r, f i = (r:ℂ)*b r := physical_convolution b0 b1 _ hr
  rw [cut]
  calc
    _ = C (H^r * hC (∑ i ∈ Icc 2 r, f i)) * heat (n-r) := by
      rw [_root_.map_sum,Finset.mul_sum,_root_.map_sum,Finset.sum_mul]
      apply sum_congr rfl
      intro i hi
      have h := (mem_Icc.mp hi).2
      have pw : H^r = H^i * H^(r-i) := by rw [← pow_add,Nat.add_sub_of_le h]
      unfold tile wt f
      rw [show n-(r-i)-i=n-r by omega,pw]
      simp only [_root_.map_mul,map_natCast]
      ring
    _ = _ := by rw [he]; unfold wt; simp only [_root_.map_mul,map_natCast]; ring


theorem family_equation {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1 = 0) (n : ℕ) :
    Equation (family n b) n (kappa n b) := by
  unfold Equation
  simp_rw [tile_row]
  rw [Finset.sum_comm (s:=Icc 2 n)]
  unfold family J
  rw [iterate_derivative_sum,iterate_derivative_sum,
    Finset.sum_mul,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  apply sum_congr rfl
  intro r hr
  have hn := Nat.le_of_lt_succ (mem_range.mp hr)
  rw [tile_col b0 b1 r hn, iterate_derivative_C_mul, iterate_derivative_C_mul]
  have e := heat_ode (n-r)
  unfold J at e
  rw [Nat.cast_sub hn, map_sub] at e
  linear_combination C (wt b r) * e


theorem heat_response {b : ℕ → ℂ} (b0 : b 0=1) (b1 : b 1=0)
    (hj : 3 ≤ j) (hn : j ≤ n) (r : ℕ) (hr : r ≤ j) :
    response (family n b) (heat (n-j)) j r =
      if r=j then (-1:ℂ)^(j-1)*kappa n b j else 0 := by
  obtain ⟨hm,hd,hs⟩ := family_shape b0 (by omega : 0<n)
  exact diagonal hm hd hj hn (heat_shape _).1 (heat_shape _).2
     (family_equation b0 b1 n) (by rw [hs]; exact origin_simple _) r hr

end InverseI3
