import Readout
open Finset
noncomputable section
namespace InverseI3
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))

open Polynomial
variable {n j : ℕ}

theorem even_step (n : ℕ) : 2 * (n*(n-1)/2) = n*(n-1) := by
  apply Nat.mul_div_cancel'
  cases n with
  | zero => simp
  | succ n =>
    rw [Nat.succ_sub_one, mul_comm]
    exact even_iff_two_dvd.mp (Nat.even_mul_succ_self n)

theorem scale_discr {K : Type} [Field K] [CharZero K] {f : K[X]}
    (hm : f.Monic) (hn : 0 < f.natDegree) (s : K) :
    (f.scaleRoots s).discr = s^(f.natDegree*(f.natDegree-1))*f.discr := by
  have de : derivative (f.scaleRoots s) = (derivative f).scaleRoots s := by
    ext i
    rw [coeff_derivative,coeff_scaleRoots,coeff_scaleRoots,coeff_derivative,
      natDegree_derivative, Nat.sub_sub, add_comm 1 i]
    ring
  have m := (monic_scaleRoots_iff s).mpr hm
  have a := resultant_deriv (f:=f) (natDegree_pos_iff_degree_pos.mp hn)
  have b := resultant_deriv (f:=f.scaleRoots s)
    (natDegree_pos_iff_degree_pos.mp (by rw [natDegree_scaleRoots]; exact hn))
  have eq := resultant_scaleRoots f (derivative f) s
  rw [natDegree_scaleRoots,natDegree_scaleRoots,natDegree_derivative,← de] at eq
  rw [hm.leadingCoeff,mul_one] at a
  rw [m.leadingCoeff,mul_one,natDegree_scaleRoots] at b
  rw [b,a,mul_left_comm] at eq
  exact (isUnit_one.neg.pow _).mul_left_cancel eq


abbrev U := Polynomial ℂ

def flow : ℕ → U[X]
  | 0 => 1
  | 1 => X
  | m+2 => flow (m+1)*X + C (((m:U)+1)*X)*flow m

theorem flow_shape (n : ℕ) : (flow n).Monic ∧ (flow n).natDegree = n := by
  induction n using Nat.twoStepInduction with
  | zero => simp [flow]
  | one => simp [flow]
  | more m h0 h1 =>
    have high : (flow (m+1)*X).natDegree = m+2 := by rw [natDegree_mul_X h1.1.ne_zero,h1.2]
    have hl : (C (((m:U)+1)*X)*flow m).natDegree < (flow (m+1)*X).natDegree :=
      lt_of_le_of_lt (natDegree_C_mul_le _ _) (by rw [h0.2,high]; omega)
    rw [flow]
    exact ⟨(h1.1.mul monic_X).add_of_left (degree_lt_degree hl),
      (natDegree_add_eq_left_of_natDegree_lt hl).trans high⟩

def time (n : ℕ) (b : ℕ → ℂ) : U[X] :=
  ∑ t ∈ range (n+1), C (C (b t)) * flow (n-t)

theorem time_shape {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n) :
    (time n b).Monic ∧ (time n b).natDegree = n := by
  let L := fun t => C (C (b (t+1))) * flow (n-(t+1))
  have low : (∑ t ∈ range n, L t).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    apply (natDegree_C_mul_le _ _).trans
    rw [(flow_shape _).2]
    omega
  have hl : (∑ t ∈ range n, L t).natDegree < (flow n).natDegree := by
    rw [(flow_shape _).2]
    omega
  have eq : time n b = flow n + ∑ t ∈ range n, L t := by
    rw [time,sum_range_succ',b0,C_1,C_1,one_mul,Nat.sub_zero,add_comm]
  rw [eq]
  exact ⟨(flow_shape _).1.add_of_left (degree_lt_degree hl),
    (natDegree_add_eq_left_of_natDegree_lt hl).trans (flow_shape n).2⟩


abbrev K := FractionRing R
abbrev inc : R →+* K := algebraMap R K
abbrev z : K := inc H
abbrev u : U →+* K := eval₂RingHom (inc.comp hC) (z^2)⁻¹
theorem z_ne : z ≠ 0 := by
  exact (map_ne_zero_iff _ (IsFractionRing.injective R K)).mpr PowerSeries.X_ne_zero

theorem characteristic : CharZero K := by
  constructor
  intro a b h
  apply Nat.cast_injective (R := ℂ)
  apply (inc.comp hC).injective
  simpa using h

attribute [local instance] characteristic

theorem heat_flow (x : K) (m : ℕ) :
    eval₂ inc (z*x) (heat m) = z^m * eval₂ u x (flow m) := by
  induction m using Nat.twoStepInduction with
  | zero => simp [heat,flow]
  | one => simp [heat,flow]
  | more i h0 h1 =>
    rw [heat,flow]
    have uX : u X = (z^2)⁻¹ := by simp [u]
    simp only [eval₂_add,eval₂_mul,eval₂_C,eval₂_X,h0,h1]
    simp only [map_add,map_mul,map_natCast,
      map_one,uX,pow_succ]
    have nz := z_ne
    field_simp

theorem family_scale {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n) :
    (family n b).map inc = ((time n b).map u).scaleRoots z := by
  obtain ⟨hm,hd⟩ := time_shape b0 hn
  apply Polynomial.funext
  intro x
  obtain ⟨y, rfl⟩ : ∃ y, x = z*y := ⟨x/z,(mul_div_cancel₀ x z_ne).symm⟩
  have ee := scaleRoots_eval₂_mul (p:=(time n b).map u) (RingHom.id K) y z
  simp only [RingHom.id_apply,eval₂_id,hm.natDegree_map,hd] at ee
  rw [ee,eval_map,eval_map]
  simp only [family,time,eval₂_finsetSum,eval₂_mul,eval₂_C,wt,map_mul,map_pow,
    Finset.mul_sum]
  apply sum_congr rfl
  intro i hi
  have e : i ≤ n := Nat.le_of_lt_succ (mem_range.mp hi)
  have bC : u (C (b i)) = inc (hC (b i)) := by simp [u]
  have hpow : z^n = z^i * z^(n-i) := by rw [← pow_add,Nat.add_sub_of_le e]
  rw [heat_flow,bC,hpow]
  rw [eval₂_pow,eval₂_C]
  change (z^i * _) * _ = _
  ring


def top (n : ℕ) : ℂ := (-1:ℂ)^(n*(n-1)/2) * ∏ i ∈ range n, ((i:ℂ)+1)^(i+1)

theorem adjacent (m : ℕ) :
    resultant (heat (m+1)) (heat m) (m+1) m =
    ∏ i ∈ range m, ((i:R)+1)^(i+1) := by
  induction m with
  | zero => simp [heat]
  | succ m ih =>
    have sign : (-1:R)^((m+2)*(m+1)) = 1 := by
      rw [mul_comm]
      exact (Nat.even_mul_succ_self (m+1)).neg_one_pow
    have h : (heat (m+1)).coeff (m+1) = 1 := by
      have e := (heat_shape (m+1)).1.coeff_natDegree
      rwa [(heat_shape _).2] at e
    rw [resultant_comm,sign,one_mul,heat_next,add_comm (_*X),
        resultant_add_mul_right _ _ _ _ _ (by simp;omega) (heat_shape _).2.le,
        resultant_C_mul_right,resultant_add_right_deg _ _ _ m 2 (heat_shape _).2.le,
        h,one_pow,one_mul,ih,prod_range_succ,mul_comm]

theorem heat_discr (m : ℕ) :
    (heat (m+1)).discr = (-1:R)^((m+1)*m/2) * ∏ i ∈ range (m+1), ((i:R)+1)^(i+1) := by
  obtain ⟨hm,hd⟩ := heat_shape (m+1)
  have h := resultant_deriv (f:=heat (m+1))
    (natDegree_pos_iff_degree_pos.mp (by omega))
  rw [hm.leadingCoeff,mul_one,hd,Nat.add_sub_cancel,heat_deriv,resultant_C_mul_right,
    adjacent] at h
  rw [prod_range_succ,mul_comm (∏ i ∈ range m, _),h,← mul_assoc,← pow_add,
      ← two_mul,pow_mul]
  simp

theorem constant_term {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n) :
    cc (family n b).discr = top n := by
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨hm,hd,hs⟩ := family_shape b0 hn
  rw [← map_disc _ hm (by omega),hs,origin,map_disc _ (heat_shape _).1
    (by rw [(heat_shape _).2]; omega),heat_discr,top,Nat.succ_sub_one]
  simp


theorem clear_inverse (A : R) (p : U) (m : ℕ) (he : inc A = z^(2*m) * u p) :
    H^(2*p.natDegree) * A = ∑ i ∈ range (p.natDegree+1),
        hC (p.coeff i) * H^(2*m + 2*(p.natDegree-i)) := by
  apply IsFractionRing.injective R K
  rw [map_mul,he,_root_.map_sum,map_pow]
  have eu : u p = ∑ i ∈ range (p.natDegree+1),
      inc (hC (p.coeff i)) * ((z^2)⁻¹)^i :=
    eval₂_eq_sum_range _ _
  rw [eu,mul_sum,mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi' : i ≤ p.natDegree := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [map_mul,map_pow,pow_add,inv_pow,← pow_mul]
  have hh : z^(2*p.natDegree) = z^(2*i) * z^(2*(p.natDegree-i)) := by
    rw [← pow_add,← mul_add,Nat.add_sub_of_le hi']
  change z^(2*p.natDegree) * _ = inc _ * (z^_ * z^_)
  rw [hh]
  have nz := z_ne
  field_simp

theorem extract (A : R) (p : U) (m : ℕ) (he : inc A = z^(2*m) * u p)
    (r : ℕ) (hr : r ≤ m) : PowerSeries.coeff (2*r) A = p.coeff (m-r) := by
  have h := congrArg (PowerSeries.coeff (2*p.natDegree + 2*r)) (clear_inverse A p m he)
  rw [PowerSeries.coeff_X_pow_mul',ite_eq_left (by omega),Nat.add_sub_cancel_left,
    _root_.map_sum] at h
  rw [h]
  simp only [H,hC,PowerSeries.coeff_C_mul_X_pow]
  rw [sum_eq_single (m-r)]
  · split
    · rfl
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  · intro i hi he
    rw [mem_range] at hi
    rw [ite_eq_right (by omega)]
  · intro h
    rw [mem_range] at h
    rw [ite_eq_right (by omega)]


def measurement (n : ℕ) (b : ℕ → ℂ) (r : ℕ) : ℂ :=
  ((time n b).discr.coeff (n*(n-1)/2-r)) / top n

theorem bridge {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n)
    (r : ℕ) (hr : r ≤ n*(n-1)/2) :
    record n b r = measurement n b r := by
  obtain ⟨hm,hd,_⟩ := family_shape b0 hn
  obtain ⟨tm,td⟩ := time_shape b0 hn
  have he : inc (family n b).discr = z^(2*(n*(n-1)/2))*u (time n b).discr := by
    rw [← map_disc _ hm (by omega),family_scale b0 hn,scale_discr (tm.map _)
      (by rw [tm.natDegree_map,td];exact hn),tm.natDegree_map,td,
      map_disc _ tm (by omega),even_step]
  rw [record,constant_term b0 hn,extract _ _ _ he r hr,measurement]


theorem equation_nine {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1 = 0)
    (hj : 3 ≤ j) (hn : j ≤ n) (r : ℕ) (hr : r ≤ j) :
    HasDerivAt (fun s => measurement n (move b j s) r)
      (if r=j then (-1:ℂ)^(j-1)*kappa n b j else 0) 0 := by
  have bound : r ≤ n*(n-1)/2 := by
    have h : n*2 ≤ n*(n-1) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : (fun s => measurement n (move b j s) r) =
      fun s => record n (move b j s) r := by
    funext s
    exact (bridge (by simp [move,show 0 ≠ j by omega,b0]) (by omega) r bound).symm
  rw [e]
  exact scaled_diagonal b0 b1 hj hn r hr

end InverseI3
