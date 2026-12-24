/- I3 | The discriminant variation on a formal ODE.
   Martin Ollett, with mathematical and Lean contributions by OpenAI Codex.
   R = C[[h]]; the dual coordinate is the source perturbation, not h. -/
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PowerSeries.Trunc
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness
import Mathlib.RingTheory.DualNumber
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Positivity
open Finset
noncomputable section
namespace InverseI3
abbrev R := PowerSeries ℂ
abbrev H : R := PowerSeries.X
abbrev hC : ℂ →+* R := PowerSeries.C
section

open PowerSeries
def wt (k : ℕ → ℂ) (i : ℕ) : R := H^i * hC (k i)

/-- Weighted root sums. The inner region is closed under the jet recurrence. -/
structure Flux (n j : ℕ) (k : ℕ → ℂ) where
  W : ℕ → ℕ → R
  base : ∀ l, W 0 l = 0
  first : ∀ l, 1+l ≤ j → W 1 l = if 1+l=j then 1 else 0
  step : ∀ m l, W (m+2) l =
    hC ((n:ℂ) - m) * W m l - W (m+1) (l+1) -
    ∑ i ∈ Icc 2 n, wt k i * W (m+i) l

variable {n j : ℕ} {k : ℕ → ℂ}

theorem coeff_wt (i q : ℕ) (y : R) :
    coeff q (wt k i * y) = if i ≤ q then k i * coeff (q-i) y else 0 := by
  simp only [wt, H, hC, mul_assoc, coeff_X_pow_mul', coeff_C_mul]

theorem Flux.inner (F : Flux n j k) (q m l : ℕ) (h : m+l+q ≤ j) :
    coeff q (F.W m l) =
    if q=0 ∧ m+l=j ∧ m≠0 then (-1 : ℂ)^(m-1) else 0 := by
  induction q using Nat.strong_induction_on generalizing m l with
  | h q ih =>
    induction m using Nat.strong_induction_on generalizing l with
    | h m im =>
      match m with
      | 0 => simp [F.base]
      | 1 =>
        rw [F.first l (by omega)]
        by_cases hj : 1+l=j <;> simp [hj, coeff_one]
      | m+2 =>
        have hz : coeff q (∑ i ∈ Icc 2 n, wt k i * F.W (m+i) l) = 0 := by
          rw [map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          have hi2 := (Finset.mem_Icc.mp hi).1
          rw [coeff_wt]
          split
          · rw [ih (q-i) (by omega) (m+i) l (by omega), ite_eq_right (by omega), mul_zero]
          · rfl
        rw [F.step, map_sub, map_sub, hz, sub_zero, show hC = PowerSeries.C from rfl,
          coeff_C_mul, im m (by omega) l (by omega), ite_eq_right (by omega),
          mul_zero, zero_sub, im (m+1) (by omega) (l+1) (by omega)]
        rw [show m+1+(l+1)=m+2+l by omega, show m+1-1=m by omega,
          show m+2-1=m+1 by omega, pow_succ]
        simp only [Nat.succ_ne_zero, ne_eq, not_false_eq_true, and_true]
        split <;> ring

theorem Flux.outer (F : Flux n j k) (hj : 3 ≤ j) (hn : j ≤ n)
    (q : ℕ) (hq : q ≤ j) :
    coeff q (-F.W 2 0) = if q=j then (-1:ℂ)^(j-1)*k j else 0 := by
  have h1 : F.W 1 1 = 0 := by rw [F.first _ (by omega), ite_eq_right (by omega)]
  rw [F.step 0, F.base, h1, mul_zero, sub_zero, zero_sub, neg_neg, map_sum]
  simp only [Nat.zero_add]
  rw [Finset.sum_eq_single_of_mem j (Finset.mem_Icc.mpr ⟨by omega,hn⟩), coeff_wt]
  · split
    · have e : q = j := by omega
      subst q
      rw [ite_eq_left rfl, F.inner _ _ _ (by omega), ite_eq_left (by omega), mul_comm]
    · rw [ite_eq_right (by omega)]
  · intro i hi hij
    rw [coeff_wt]
    split
    · rw [F.inner _ _ _ (by omega), ite_eq_right (by omega), mul_zero]
    · rfl

end


open Polynomial
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))

/-- Formal roots with invertible spatial derivatives and distinct specializations. -/
structure Nodes (F : R[X]) (n : ℕ) where
  a : Fin n → R
  inv : Fin n → R
  root : ∀ i, F.IsRoot (a i)
  slope : ∀ i, inv i * eval (a i) (derivative F) = 1
  distinct : Function.Injective (fun i => cc (a i))

variable {F T : R[X]} {n : ℕ}

theorem liftSimple (hF : F.Monic) (z : ℂ)
    (hz : (F.map cc).eval z = 0) (hd : eval z (derivative (F.map cc)) ≠ 0) :
    ∃ x : R, F.IsRoot x ∧ cc x = z := by
  let I : Ideal R := Ideal.span {H}
  have h : eval (hC z) F ∈ I := by
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, ← eval_map_apply]
    simpa [hC] using hz
  have hg : IsUnit (eval (hC z) (derivative F)) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← eval_map_apply, ← derivative_map]
    simpa [hC, isUnit_iff_ne_zero] using hd
  obtain ⟨x,hx,hc⟩ := HenselianRing.is_henselian (I := I) F hF (hC z) h
    (hg.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, map_sub, sub_eq_zero] at hc
  exact ⟨x,hx,by simpa [hC] using hc⟩

theorem exists_nodes (hF : F.Monic) (hn : F.natDegree = n)
    (simple : ∀ z, (F.map cc).eval z = 0 → eval z (derivative (F.map cc)) ≠ 0) :
    Nonempty (Nodes F n) := by
  let P := F.map cc
  have sep : P.Separable := by
    rw [separable_def, isCoprime_iff_aeval_ne_zero_of_isAlgClosed ℂ ℂ]
    intro z
    simp only [coe_aeval_eq_eval]
    exact or_iff_not_imp_left.mpr fun h => simple z (not_ne_iff.mp h)
  have card : Fintype.card (↥P.roots.toFinset) = n := by
    rw [Fintype.card_coe, Multiset.toFinset_card_of_nodup (nodup_roots sep),
      ← (IsAlgClosed.splits P).natDegree_eq_card_roots, hF.natDegree_map, hn]
  let e := (Fintype.equivFinOfCardEq card).symm
  let z : Fin n → ℂ := fun i => (e i).val
  have hz (i) : P.eval (z i) = 0 :=
    (mem_roots (hF.map cc).ne_zero).mp (Multiset.mem_toFinset.mp (e i).property)
  choose a ha hc using (fun i => liftSimple hF (z i) (hz i) (simple _ (hz i)))
  refine ⟨⟨a,fun i => (eval (a i) (derivative F))⁻¹,ha,?_,?_⟩⟩
  · intro i
    apply PowerSeries.inv_mul_cancel
    rw [← eval_map_apply, ← derivative_map, hc]
    exact simple _ (hz i)
  · intro i j h
    apply e.injective
    apply Subtype.ext
    change z i = z j
    exact (hc i).symm.trans (h.trans (hc j))


theorem small_degree {A : Type} [CommRing A] {p : A[X]}
    (h : p.natDegree < n) : p.degree < n :=
  lt_of_le_of_lt degree_le_natDegree (WithBot.coe_lt_coe.mpr h)

theorem Nodes.lagrange (a : Nodes F n) (hm : F.Monic) (hf : F.natDegree = n)
    (hn : 1 < n) (ht : T.natDegree < n) :
    ∑ i, T.eval (a.a i) * a.inv i = T.coeff (n-1) := by
  let q (i : Fin n) := F /ₘ (X-C (a.a i))
  have eq (i) : (X-C (a.a i)) * q i = F :=
    mul_divByMonic_eq_iff_isRoot.mpr (a.root i)
  have deg (i) : (q i).natDegree = n-1 := by
    unfold q
    rw [natDegree_divByMonic _ (monic_X_sub_C _), hf, natDegree_X_sub_C]
  have lead (i) : (q i).coeff (n-1) = 1 := by
    rw [← deg i, ← leadingCoeff]
    exact (leadingCoeff_divByMonic_of_monic (monic_X_sub_C _)
      (degree_lt_degree (by rw [natDegree_X_sub_C, hf]; exact hn)).le).trans hm
  have he (i) : (q i).eval (a.a i) = eval (a.a i) (derivative F) := by
    have e := congrArg (fun p : R[X] => eval (a.a i) (derivative p)) (eq i)
    simpa [derivative_mul] using e
  have hi : Function.Injective a.a :=
    fun i j h => a.distinct (congrArg cc h)
  have van (i k) (h : i ≠ k) : (q i).eval (a.a k) = 0 := by
    have e := congrArg (eval (a.a k)) (eq i)
    rw [eval_mul,eval_sub,eval_X,eval_C,show eval (a.a k) F = 0 from a.root k] at e
    exact (mul_eq_zero.mp e).resolve_left (sub_ne_zero.mpr (hi.ne h.symm))
  let v (i : Fin n) := T.eval (a.a i) * a.inv i
  have interp : ∑ i, C (v i) * q i = T := by
    apply eq_of_degrees_lt_of_eval_index_eq (univ : Finset (Fin n)) hi.injOn
    · rw [card_univ,Fintype.card_fin]
      apply small_degree
      apply lt_of_le_of_lt (b:=n-1) _ (by omega)
      apply natDegree_sum_le_of_forall_le
      intro i _
      exact (natDegree_C_mul_le _ _).trans (deg i).le
    · rw [card_univ,Fintype.card_fin]
      exact small_degree ht
    · intro i _
      rw [eval_finsetSum,Finset.sum_eq_single i]
      · rw [eval_mul,eval_C,he]
        dsimp [v]
        rw [mul_assoc,a.slope,mul_one]
      · intro k _ hk
        rw [eval_mul,van k i hk,mul_zero]
      · simp
  have h := congrArg (fun p : R[X] => p.coeff (n-1)) interp
  simpa only [finsetSum_coeff,coeff_C_mul,lead,mul_one,v] using h


variable {k : ℕ → ℂ} {j : ℕ}

abbrev J (f : R[X]) (i : ℕ) := derivative^[i] f

def Equation (F : R[X]) (n : ℕ) (k : ℕ → ℂ) :=
  J F 2 + J F 1 * X + ∑ i ∈ Icc 2 n, C (wt k i) * J F i = C (n:R) * F

theorem jNext (F : R[X]) (i : ℕ) : derivative (J F i) = J F (i+1) :=
  (Function.iterate_succ_apply' _ _ _).symm

theorem jet_step (h : Equation F n k) (m : ℕ) :
    J F (m+2) + J F (m+1) * X + ∑ i ∈ Icc 2 n, C (wt k i) * J F (m+i) =
      C ((n:R) - m) * J F m := by
  induction m with
  | zero => simpa [Equation,J] using h
  | succ m ih =>
    have hd := congrArg derivative ih
    simp only [map_add, derivative_mul, derivative_X, mul_one, derivative_C,
      zero_mul,zero_add, map_sum, jNext] at hd
    simp only [Nat.succ_add]
    change J F (m+2+1) + J F (m+1+1)*X + _ = _

    rw [Nat.cast_succ,map_sub,map_add,map_one]
    rw [map_sub] at hd
    linear_combination hd


open Polynomial
abbrev E := DualNumber R
def zeroJet : R →+* E := TrivSqZeroExt.inlHom R R
def pair (x y : R) : E := (x,y)
@[simp] theorem pair0 (a b : R) : (pair a b).fst = a := rfl
@[simp] theorem pair1 (a b : R) : (pair a b).snd = b := rfl

def push (f t : R[X]) : E[X] :=
  f.map zeroJet + C (pair 0 1) * t.map zeroJet

theorem eval_push (f t : R[X]) (x d : R) :
    eval (pair x d) (push f t) =
       pair (eval x f) (eval x t + eval x (derivative f) * d) := by
  have hd : pair 0 d ^ 2 = 0 := by
    rw [sq]
    apply TrivSqZeroExt.ext <;> simp
  have he : pair x d = zeroJet x + pair 0 d := by
    apply TrivSqZeroExt.ext <;> simp [zeroJet]
  rw [he,eval_add_of_sq_eq_zero _ _ _ hd]
  simp only [push, map_add, derivative_C_mul, derivative_map,
    eval_add, eval_mul, eval_C, eval_map_apply]
  apply TrivSqZeroExt.ext <;>
    simp [zeroJet,add_comm]

theorem prod_shape {A : Type} [CommRing A] [Nontrivial A] {n : ℕ}
    (a : Fin n → A) {p : A[X]} (hm : p.Monic) (hp : p.natDegree = n)
    (root : ∀ i, p.IsRoot (a i)) (unit : ∀ i j, i ≠ j → IsUnit (a i-a j)) :
    p = ∏ i, (X-C (a i)) := by
  apply eq_of_monic_of_dvd_of_natDegree_le (monic_prod_X_sub_C _ _) hm
  · exact Finset.prod_dvd_of_coprime
      (fun i _ j _ h => isCoprime_X_sub_C_of_isUnit_sub (unit i j h))
      (fun i _ => dvd_iff_isRoot.mpr (root i))
  · rw [natDegree_prod_of_monic _ _ (fun i _ => monic_X_sub_C _)]
    simp [hp]

theorem push_shape {f t : R[X]} {n : ℕ} (hm : f.Monic) (hf : f.natDegree = n)
    (ht : t.natDegree < n) : (push f t).Monic ∧ (push f t).natDegree = n := by
  have l : (C (pair 0 1)*t.map zeroJet).natDegree < (f.map zeroJet).natDegree := by
    rw [hm.natDegree_map, hf]
    exact lt_of_le_of_lt ((natDegree_C_mul_le _ _).trans natDegree_map_le) ht
  exact ⟨(hm.map _).add_of_left (degree_lt_degree l),
    (natDegree_add_eq_left_of_natDegree_lt l).trans ((hm.natDegree_map _).trans hf)⟩

theorem sign_disc {A : Type} [CommRing A] [Nontrivial A] {n : ℕ}
    (a : Fin n → A) {p : A[X]} (hm : p.Monic) (hp : p.natDegree = n)
    (hn : 0 < n) (root : ∀ i, p.IsRoot (a i))
    (unit : ∀ i j, i ≠ j → IsUnit (a i-a j)) :
    p.discr = (-1:A)^(n*(n-1)/2) * ∏ i, eval (a i) (derivative p) := by
  have e := resultant_deriv (f:=p) (natDegree_pos_iff_degree_pos.mp (hp.symm ▸ hn))
  rw [hm.leadingCoeff, mul_one] at e
  have hd : (derivative p).natDegree ≤ n-1 := hp ▸ natDegree_derivative_le _
  have hprod := resultant_prod_left univ (fun i => X-C (a i)) (derivative p) (n-1)
    (by simp) hd
  rw [← prod_shape a hm hp root unit] at hprod
  simp only [natDegree_X_sub_C, resultant_X_sub_C_left _ _ _ hd] at hprod
  rw [← hprod,← hp,e,← mul_assoc,← pow_add,← two_mul,pow_mul]
  simp

theorem pair_prod {ι : Type} (s : Finset ι) (b v : ι → R) :
    (∏ i ∈ s, pair (b i) (b i * v i)) =
    pair (∏ i ∈ s, b i) ((∏ i ∈ s, b i)*(∑ i ∈ s, v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => apply TrivSqZeroExt.ext <;> simp
  | insert i s h ih =>
    rw [prod_insert h, prod_insert h, sum_insert h, ih]
    apply TrivSqZeroExt.ext
    · rfl
    · rw [DualNumber.snd_mul]
      simp only [pair0,pair1]
      ring


theorem Nodes.sep (a : Nodes F n) (i j : Fin n) (h : i ≠ j) : IsUnit (a.a i - a.a j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff,map_sub,isUnit_iff_ne_zero]
  exact sub_ne_zero.mpr (a.distinct.ne h)

def Nodes.mom (a : Nodes F n) (T : R[X]) (m l : ℕ) : R :=
  ∑ i, eval (a.a i) (J F m) * a.a i ^ l * eval (a.a i) T * a.inv i ^ 2

/-- Evaluate the actual polynomial discriminant over dual numbers at lifted roots. -/
theorem Nodes.variation (a : Nodes F n) (hm : F.Monic) (hf : F.natDegree = n)
    (hn : 1 < n) (ht : T.natDegree < n) :
    (push F T).discr = pair F.discr (F.discr * (-a.mom T 2 0)) := by
  let b i := eval (a.a i) (derivative F)
  let d i := -(eval (a.a i) T * a.inv i)
  let w i := pair (a.a i) (d i)
  let G i := eval (a.a i) (derivative T) * a.inv i -
    eval (a.a i) (J F 2) * eval (a.a i) T * a.inv i ^ 2
  obtain ⟨p1,p2⟩ := push_shape hm hf ht
  have h1 (i) : a.inv i * b i = 1 := a.slope i
  have root (i) : (push F T).IsRoot (w i) := by
    rw [IsRoot.def,show w i = pair (a.a i) (d i) from rfl,eval_push]
    apply TrivSqZeroExt.ext
    · exact a.root i
    · change eval (a.a i) T + b i * -(eval (a.a i) T * a.inv i) = 0
      linear_combination -(eval (a.a i) T) * h1 i
  have sep (i j) (h : i ≠ j) : IsUnit (w i - w j) :=
    TrivSqZeroExt.isUnit_iff_isUnit_fst.mpr (a.sep i j h)
  have val (i) : eval (w i) (derivative (push F T)) = pair (b i) (b i * G i) := by
    have dp : derivative (push F T) = push (derivative F) (derivative T) := by
      simp only [push,map_add,derivative_map,derivative_C_mul]
    rw [dp,show w i = pair (a.a i) (d i) from rfl,eval_push]
    apply TrivSqZeroExt.ext
    · rfl
    · simp only [pair1,G,d]
      change _ + eval _ (J F 2) * _ = _
      linear_combination
        (eval (a.a i) (J F 2) * eval (a.a i) T * a.inv i -
         eval (a.a i) (derivative T)) * h1 i
  have can : (∑ i, eval (a.a i) (derivative T) * a.inv i) = 0 := by
    have low : T.derivative.natDegree < n-1 :=
      lt_of_le_of_lt (natDegree_derivative_le _) (by omega)
    rw [a.lagrange hm hf hn (lt_of_lt_of_le low (Nat.sub_le _ _)),
      coeff_eq_zero_of_natDegree_lt low]
  have gsum : ∑ i, G i = -a.mom T 2 0 := by
    simp only [G, sum_sub_distrib,can,zero_sub,Nodes.mom,pow_zero,mul_one]
  rw [sign_disc w p1 p2 (by omega) root sep]
  simp_rw [val]
  rw [pair_prod,gsum,sign_disc a.a hm hf (by omega) a.root a.sep]
  have sg : (-1:E)^(n*(n-1)/2) = zeroJet ((-1:R)^(n*(n-1)/2)) := by simp
  rw [sg]
  apply TrivSqZeroExt.ext
  · rfl
  · rw [DualNumber.snd_mul]
    simp [zeroJet,b,mul_assoc]


theorem Nodes.mom_step (a : Nodes F n) (T : R[X]) (hk : Equation F n k) (m l : ℕ) :
    a.mom T (m+2) l =
    hC ((n:ℂ)-m) * a.mom T m l - a.mom T (m+1) (l+1) -
    ∑ i ∈ Icc 2 n, wt k i * a.mom T (m+i) l := by
  simp only [mom, Finset.mul_sum, ← sum_sub_distrib]
  rw [Finset.sum_comm (s:=Icc 2 n), ← sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  have e := congrArg (eval (a.a i)) (jet_step hk m)
  simp only [eval_add,eval_mul,eval_C,eval_X,eval_finsetSum] at e
  have eq : hC ((n:ℂ)-m) = (n:R)-m := by simp
  rw [eq]
  let t := a.a i ^ l * eval (a.a i) T * a.inv i ^ 2
  have step := congrArg (fun z => z * t) e
  simp only [add_mul,Finset.sum_mul] at step
  have sw :
    ∑ r ∈ Icc 2 n, wt k r * (eval (a.a i) (J F (m+r)) * a.a i ^ l *
        eval (a.a i) T * a.inv i ^ 2) =
    ∑ r ∈ Icc 2 n, wt k r * eval (a.a i) (J F (m+r)) * t := by
      apply Finset.sum_congr rfl
      intro r _
      dsimp [t]
      ring
  rw [sw]
  dsimp [t] at step ⊢
  rw [pow_succ (a.a i) l]
  linear_combination step

theorem Nodes.mom_first (a : Nodes F n) (hm : F.Monic) (hf : F.natDegree = n)
    (hn : 1 < n) (hj : j ≤ n) (tm : T.Monic) (ht : T.natDegree = n-j)
    (l : ℕ) (hl : 1+l ≤ j) :
    a.mom T 1 l = if 1+l=j then 1 else 0 := by
  have hdeg : (X^l*T).natDegree = n-j+l := by
    rw [natDegree_X_pow_mul _ tm.ne_zero,ht]
  have e : a.mom T 1 l = (X^l*T).coeff (n-1) := by
    rw [← a.lagrange hm hf hn (by omega : (X^l*T).natDegree < n)]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_pow,eval_X]
    change eval _ (derivative F) * _ * _ * _ = _
    linear_combination (a.a i ^ l * eval (a.a i) T * a.inv i) * a.slope i
  rw [e]
  split
  · rw [show n-1=(X^l*T).natDegree by omega]
    exact ((monic_X_pow _).mul tm).coeff_natDegree
  · exact coeff_eq_zero_of_natDegree_lt (by omega)


def Nodes.flux (a : Nodes F n) (hm : F.Monic) (hf : F.natDegree = n)
    (hn : 1 < n) (hj : j ≤ n) (tm : T.Monic) (ht : T.natDegree = n-j)
    (hk : Equation F n k) : Flux n j k where
  W := a.mom T
  base l := by
    refine sum_eq_zero (fun i _ => ?_)
    have hi : eval (a.a i) (J F 0) = 0 := a.root i
    rw [hi,zero_mul,zero_mul,zero_mul]
  first := a.mom_first hm hf hn hj tm ht
  step := a.mom_step T hk

theorem Nodes.nonzero (a : Nodes F n) (hm : F.Monic) (hf : F.natDegree = n)
    (hn : 0 < n) : cc F.discr ≠ 0 := by
  rw [sign_disc a.a hm hf hn a.root a.sep,map_mul,map_pow,map_neg,map_one,map_prod]
  apply mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero))
  apply prod_ne_zero_iff.mpr
  intro i _ hi
  have eq := congrArg cc (a.slope i)
  rw [map_mul,hi,mul_zero,map_one] at eq
  exact zero_ne_one eq

theorem scaled_entry (A B : R) (hn : cc A ≠ 0) (v : ℂ)
    (h : ∀ q, q ≤ j → PowerSeries.coeff q B = if q=j then v else 0)
    (r : ℕ) (hr : r ≤ j) :
    PowerSeries.coeff (2*r) (H^j * (A*B)) / cc A = if r=j then v else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases e : r=j
  · subst r
    rw [ite_eq_left (by omega),show 2*j-j=j by omega, PowerSeries.coeff_mul,
      sum_eq_single_of_mem (0,j) (by simp), h j le_rfl,ite_eq_left rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · exact (mul_div_cancel_left₀ v hn)
    · rintro ⟨x,y⟩ hxy hne
      rw [mem_antidiagonal] at hxy
      have hne2 : ¬(x=0 ∧ y=j) := fun ⟨h₁,h₂⟩ => hne (Prod.ext h₁ h₂)
      dsimp only at hxy ⊢
      rw [h y (by omega),ite_eq_right (by omega),mul_zero]
  · rw [ite_eq_right e, div_eq_zero_iff]
    left
    split
    · rw [PowerSeries.coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [h p.2 (by omega),ite_eq_right (by omega),mul_zero]
    · rfl

/-- Coefficient c_r differentiated in the h^j T direction, at fixed leading normalization. -/
def response (F T : R[X]) (j r : ℕ) : ℂ :=
  PowerSeries.coeff (2*r) (push F (C (H^j) * T)).discr.snd / cc F.discr

theorem diagonal (hm : F.Monic) (hf : F.natDegree = n) (hj : 3 ≤ j) (hn : j ≤ n)
    (tm : T.Monic) (ht : T.natDegree = n-j) (hk : Equation F n k)
    (simple : ∀ z, (F.map cc).eval z = 0 → eval z (derivative (F.map cc)) ≠ 0)
    (r : ℕ) (hr : r ≤ j) :
    response F T j r = if r=j then (-1:ℂ)^(j-1)*k j else 0 := by
  obtain ⟨a⟩ := exists_nodes hm hf simple
  let B := a.flux hm hf (by omega) hn tm ht hk
  have he : a.mom (C (H^j)*T) 2 0 = H^j * B.W 2 0 := by
    change a.mom _ _ _ = _ * a.mom T _ _
    unfold Nodes.mom
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C]
    ring
  have hd : (C (H^j)*T).natDegree < n := by
    exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
  unfold response
  rw [a.variation hm hf (by omega) hd,pair1,he,← mul_neg, mul_left_comm]
  exact scaled_entry _ _ (a.nonzero hm hf (by omega)) _ (B.outer hj hn) r hr

end InverseI3
