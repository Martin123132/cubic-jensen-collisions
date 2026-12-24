import Family
open Finset
noncomputable section
namespace InverseI3
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))

open Polynomial
variable {n j : ℕ}
theorem map_disc {A D : Type} [CommRing A] [CommRing D] [Nontrivial A] [Nontrivial D]
    (φ : A →+* D) {f : A[X]} (hm : f.Monic) (hn : 0 < f.natDegree) :
    (f.map φ).discr = φ f.discr := by
  have h₁ := resultant_deriv (f:=f) (natDegree_pos_iff_degree_pos.mp hn)
  have h₂ := resultant_deriv (f:=f.map φ)
    (natDegree_pos_iff_degree_pos.mp (by rw [hm.natDegree_map]; exact hn))
  rw [hm.leadingCoeff,mul_one] at h₁
  rw [hm.natDegree_map,(hm.map _).leadingCoeff,mul_one,derivative_map,
    resultant_map_map,h₁,map_mul,map_pow,map_neg,map_one] at h₂
  exact (isUnit_one.neg.pow _).mul_left_cancel h₂.symm

def pencil (F T : R[X]) : (R[X])[X] := F.map C + C X * T.map C

theorem pencil_shape {F T : R[X]} (hm : F.Monic) (ht : T.natDegree < F.natDegree) :
    (pencil F T).Monic ∧ (pencil F T).natDegree = F.natDegree := by
  have l : (C X*T.map (C : R →+* R[X])).natDegree < (F.map C).natDegree := by
    rw [hm.natDegree_map]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_map_le) ht
  exact ⟨(hm.map _).add_of_left (degree_lt_degree l),
    (natDegree_add_eq_left_of_natDegree_lt l).trans (hm.natDegree_map _)⟩

theorem specialize {D : Type} [CommRing D] [Nontrivial D] (φ : R →+* D) (z : D)
    {F T : R[X]} (hm : F.Monic) (ht : T.natDegree < F.natDegree) :
    eval₂ φ z (pencil F T).discr = (F.map φ + C z * T.map φ).discr := by
  obtain ⟨m,d⟩ := pencil_shape hm ht
  have h : (eval₂RingHom φ z).comp C = φ := by ext a; simp
  change eval₂RingHom φ z _ = _
  rw [← map_disc _ m (by rw [d]; omega), pencil, Polynomial.map_add,
    Polynomial.map_mul,Polynomial.map_map,Polynomial.map_map,h,Polynomial.map_C]
  simp

theorem linear_discr {F T : R[X]} (hm : F.Monic) (ht : T.natDegree < F.natDegree) :
    (pencil F T).discr.coeff 1 = (push F T).discr.snd := by
  rw [push,← specialize _ _ hm ht,← eval_map]
  have u := congrArg TrivSqZeroExt.snd (eval_push (pencil F T).discr 0 0 1)
  simpa [push,← coeff_zero_eq_eval_zero,coeff_derivative] using u.symm


def readAt (D : R[X]) (q : ℕ) : ℂ[X] :=
  ∑ i ∈ range (D.natDegree+2), C (PowerSeries.coeff q (D.coeff i))*X^i

theorem readAt_linear (D : R[X]) (q : ℕ) :
    eval 0 (derivative (readAt D q)) = PowerSeries.coeff q (D.coeff 1) := by
  rw [← coeff_zero_eq_eval_zero, coeff_derivative, readAt,finsetSum_coeff,
      sum_eq_single_of_mem 1 (mem_range.mpr (by omega))]
  · simp
  · intro i _ hi
    simp [coeff_C_mul,coeff_X_pow,Ne.symm hi]

theorem readAt_eval (D : R[X]) (q : ℕ) (s : ℂ) :
    eval s (readAt D q) = PowerSeries.coeff q (eval (hC s) D) := by
  rw [readAt,eval_finsetSum,eval_eq_sum_range' (by omega : D.natDegree < D.natDegree+2),
    _root_.map_sum]
  apply sum_congr rfl
  intro i _
  rw [eval_mul,eval_C,eval_pow,eval_X,← map_pow,PowerSeries.coeff_mul_C]


def move (b : ℕ → ℂ) (j : ℕ) (s : ℂ) (i : ℕ) := b i + if i=j then s else 0

theorem family_move (b : ℕ → ℂ) (hn : j ≤ n) (s : ℂ) :
    family n (move b j s) = family n b + C (hC s) * (C (H^j) * heat (n-j)) := by
  simp only [family,wt,move,map_add,mul_add,add_mul,sum_add_distrib]
  congr 1
  rw [sum_eq_single_of_mem j (mem_range.mpr (by omega))]
  · rw [ite_eq_left rfl,map_mul]
    ring
  · intro i _ hi
    simp [hi]


def record (n : ℕ) (b : ℕ → ℂ) (r : ℕ) :=
  PowerSeries.coeff (2*r) (family n b).discr / cc (family n b).discr

theorem denominator {b : ℕ → ℂ} (b0 : b 0 = 1) (hn : 0 < n) :
    cc (family n b).discr = (origin n).discr := by
  obtain ⟨hm,hd,hs⟩ := family_shape b0 hn
  rw [← map_disc _ hm (by omega),hs]

theorem response_is_derivative {b : ℕ → ℂ} (b0 : b 0 = 1) (hj : 0 < j)
    (hn : j ≤ n) (r : ℕ) :
    HasDerivAt (fun s => record n (move b j s) r)
      (response (family n b) (heat (n-j)) j r) 0 := by
  let F := family n b
  let T := C (H^j)*heat (n-j)
  obtain ⟨hm,hd,_⟩ := family_shape b0 (by omega : 0<n)
  have ht : T.natDegree < F.natDegree := by
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by
      unfold F
      rw [(heat_shape _).2,hd]; omega)
  let D := (pencil F T).discr
  have rep : (fun s => record n (move b j s) r) =
      fun s => eval s (readAt D (2*r)) / cc F.discr := by
    funext s
    have h0 : move b j s 0 = 1 := by simp [move,Ne.symm (ne_of_gt hj),b0]
    have eq := specialize (RingHom.id R) (hC s) hm ht
    rw [eval₂_id,Polynomial.map_id,Polynomial.map_id] at eq
    unfold D F record
    rw [denominator h0 (by omega : 0<n),denominator b0 (by omega : 0<n),
      family_move b hn,readAt_eval,eq]
  rw [rep]
  have h := ((readAt D (2*r)).hasDerivAt 0).div_const (cc F.discr)
  rw [readAt_linear,show D.coeff 1 = (push F T).discr.snd from linear_discr hm ht] at h
  exact h


theorem scaled_diagonal {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1 = 0)
    (hj : 3 ≤ j) (hn : j ≤ n) (r : ℕ) (hr : r ≤ j) :
    HasDerivAt (fun s => record n (move b j s) r)
      (if r=j then (-1:ℂ)^(j-1)*kappa n b j else 0) 0 := by
  rw [← heat_response b0 b1 hj hn r hr]
  exact response_is_derivative b0 (by omega) hn r

end InverseI3
