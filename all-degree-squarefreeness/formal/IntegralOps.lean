import Mathlib.Analysis.Normed.Field.Ultra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.Polynomial.Norm
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.Data.Int.GCD
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.NumberTheory.Wilson
import Mathlib.Tactic.LinearCombination

section

/-! First variation of the two-point Frobenius relation, in a
nonarchimedean field of arbitrary ramification. -/

namespace CubicHeat.Lift
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma addBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x + y‖ ≤ r :=
  (IsUltrametricDist.norm_add_le_max x y).trans (max_le hx hy)

lemma subBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖x - y‖ ≤ r := by
  rw [sub_eq_add_neg]
  exact addBound hx (by rwa [norm_neg])

omit [IsUltrametricDist K] in
lemma leftBound {x y : K} {r : ℝ} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ r) :
    ‖x * y‖ ≤ r := by
  rw [norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg y) hx).trans hy

omit [IsUltrametricDist K] in
lemma powBound {x : K} (hx : ‖x‖ ≤ 1) (m : ℕ) : ‖x ^ m‖ ≤ 1 := by
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg x) hx

lemma sumBound {ι : Type*} (s : Finset ι) (f : ι → K) (h : ∀ i, ‖f i‖ ≤ 1) :
    ‖∑ i ∈ s, f i‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addBound (h i) ih

lemma mixedTerms {p : ℕ} (hp : p.Prime) {x y : K} (hx : ‖x‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) : ‖(x+y)^p - (x^p+y^p)‖ ≤ ‖(p : K)‖ := by
  rw [add_pow_prime_eq' hp x y, add_sub_cancel_left, norm_mul]
  apply mul_le_of_le_one_right (norm_nonneg _)
  apply sumBound
  intro i
  exact leftBound (leftBound (powBound hx _) (powBound hy _))
    (IsUltrametricDist.norm_natCast_le_one K _)

/-- Raise an approximate bilinear relation to the p-th power.
The same bound covers a ramified error and the binomial coefficients. -/
theorem frobeniusRelation {p : ℕ} (hp : p.Prime) {a b L : K}
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (hL : ‖L‖ ≤ 1)
    {τ : ℝ} (hτ : τ ≤ 1) (hchar : ‖(p : K)‖ ≤ τ^p)
    (h : ‖a+b-L*a*b‖ ≤ τ) :
    ‖a^p+b^p-L^p*a^p*b^p‖ ≤ τ^p := by
  let w := L*a*b
  let e := a+b-w
  have hw : ‖w‖ ≤ 1 := leftBound (leftBound hL ha) hb
  have he : ‖e‖ ≤ τ := h
  have he' : ‖e^p‖ ≤ τ^p := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) he _
  have h₁ := (mixedTerms hp ha hb).trans hchar
  have h₂ := (mixedTerms hp hw (he.trans hτ)).trans hchar
  rw [show w + e = a+b from by dsimp [e]; ring] at h₂
  have h₃ := addBound (subBound h₂ h₁) he'
  convert h₃ using 2
  dsimp only [w]
  simp only [mul_pow]
  ring

/-- Passing from (7) to the linear combination in (8), before division.
Here d and e already include the common scale. The subfield U need
only have a gap at norm one; no discreteness is assumed in K. -/
theorem firstVariation {p : ℕ} (hp : p.Prime) (U : Subfield K)
    (gap : ∀ x : K, x ∈ U → ‖x‖ < 1 → ‖x‖ ≤ ‖(p : K)‖)
    {L X Y : K} (memL : L ∈ U) (memX : X ∈ U) (memY : Y ∈ U)
    (hL : ‖L‖ ≤ 1)
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {τ δ : ℝ} (hτ : τ ≤ 1) (hchar : ‖(p : K)‖ ≤ τ^p)
    (hδ : δ < 1) (hprec : τ^p ≤ δ^2)
    (h : ‖a+b-L*a*b‖ ≤ τ)
    {d e : K} (hd : ‖d‖ ≤ δ) (he : ‖e‖ ≤ δ)
    (hx : ‖a^p-(X-d)‖ ≤ δ^2) (hy : ‖b^p-(Y-e)‖ ≤ δ^2) :
    ‖X+Y-L^p*X*Y‖ ≤ ‖(p : K)‖ ∧
    ‖(1-L^p*Y)*d+(1-L^p*X)*e‖ ≤ δ^2 := by
  have δ0 : 0 ≤ δ := (norm_nonneg _).trans hd
  have δ2 : δ^2 ≤ δ := by
    rw [sq]
    exact mul_le_of_le_one_left δ0 hδ.le
  have hP := powBound hL p
  have hb' := powBound hb p
  have hF := (frobeniusRelation hp ha hb hL hτ hchar h).trans hprec
  have hA : ‖a^p-X‖ ≤ δ := by
    convert subBound (hx.trans δ2) hd using 2
    ring
  have hB : ‖b^p-Y‖ ≤ δ := by
    convert subBound (hy.trans δ2) he using 2
    ring
  have hX : ‖X‖ ≤ 1 := by
    convert subBound (powBound ha p) (hA.trans hδ.le) using 2
    ring
  have Ax := subBound hX (hd.trans hδ.le)
  have h0 : ‖X+Y-L^p*X*Y‖ ≤ δ := by
    convert subBound (hF.trans δ2)
      (subBound (addBound hA hB)
        (leftBound hP (addBound (leftBound hb' hA) (leftBound hX hB)))) using 2
    ring
  have hU := gap _ (U.sub_mem (U.add_mem memX memY)
    (U.mul_mem (U.mul_mem (U.pow_mem memL p) memX) memY)) (h0.trans_lt hδ)
  refine ⟨hU, ?_⟩
  have h1 : ‖(X-d)+(Y-e)-L^p*(X-d)*(Y-e)‖ ≤ δ^2 := by
    convert subBound hF
      (subBound (addBound hx hy)
        (leftBound hP (addBound (leftBound hb' hx) (leftBound Ax hy)))) using 2
    ring
  have cross : ‖d*e‖ ≤ δ^2 := by
    rw [norm_mul, sq]
    exact mul_le_mul hd he (norm_nonneg _) δ0
  convert subBound (subBound (hU.trans (hchar.trans hprec)) h1)
    (leftBound hP cross) using 2
  ring

/-- With q a norm step for the order 3p v, this is the p-10
precision of equation (8). Choose scale = pi / Vstar^2. -/
theorem scaledVariation {p : ℕ} (hp : p.Prime) (hp10 : 10 ≤ p) (U : Subfield K)
    (gap : ∀ x : K, x ∈ U → ‖x‖ < 1 → ‖x‖ ≤ ‖(p : K)‖)
    {L X Y : K} (memL : L ∈ U) (memX : X ∈ U) (memY : Y ∈ U)
    (hL : ‖L‖ ≤ 1)
    {a b : K} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1)
    {q : ℝ} (hq : 0 < q) (hu : q < 1) (hchar : ‖(p : K)‖ = q^(3*p))
    {scale A B : K} (hs : ‖scale‖ = q^p)
    (h : ‖a+b-L*a*b‖ ≤ q^3)
    (hd : ‖scale*A‖ ≤ q^(p-5)) (he : ‖scale*B‖ ≤ q^(p-5))
    (hx : ‖a^p-(X-scale*A)‖ ≤ q^(2*p-10))
    (hy : ‖b^p-(Y-scale*B)‖ ≤ q^(2*p-10)) :
    ‖X+Y-L^p*X*Y‖ ≤ q^(3*p) ∧
    ‖(1-L^p*Y)*A+(1-L^p*X)*B‖ ≤ q^(p-10) := by
  have t : (q^3)^p = q^(3*p) := (pow_mul q 3 p).symm
  have s : (q^(p-5))^2 = q^(2*p-10) := by
    rw [← pow_mul, show (p-5)*2 = 2*p-10 by omega]
  have hprec : (q^3)^p ≤ (q^(p-5))^2 := by
    rw [t, s]
    exact pow_le_pow_of_le_one hq.le hu.le (by omega)
  obtain ⟨hc, hv⟩ := firstVariation hp U gap memL memX memY hL ha hb
    (pow_le_one₀ hq.le hu.le) (le_of_eq (hchar.trans t.symm))
    (pow_lt_one₀ hq.le hu (by omega : p-5 ≠ 0)) hprec h hd he
    (hx.trans_eq s.symm) (hy.trans_eq s.symm)
  refine ⟨hc.trans_eq hchar, ?_⟩
  rw [s, show 2*p-10 = p+(p-10) by omega, pow_add] at hv
  apply le_of_mul_le_mul_left _ (pow_pos hq p)
  have heq : scale * ((1-L^p*Y)*A+(1-L^p*X)*B) =
      (1-L^p*Y)*(scale*A)+(1-L^p*X)*(scale*B) := by ring
  rw [← heq, norm_mul, hs] at hv
  exact hv

end CubicHeat.Lift

#print axioms CubicHeat.Lift.addBound
#print axioms CubicHeat.Lift.subBound
#print axioms CubicHeat.Lift.leftBound
#print axioms CubicHeat.Lift.powBound
#print axioms CubicHeat.Lift.sumBound
#print axioms CubicHeat.Lift.mixedTerms
#print axioms CubicHeat.Lift.frobeniusRelation
#print axioms CubicHeat.Lift.firstVariation
#print axioms CubicHeat.Lift.scaledVariation
end
section

/-! Local data at the beginning of Section 9. The ambient norm may
have dense value group. Only the coefficient subfield has a gap. -/
namespace CubicHeat.Poles
open CubicHeat.Lift

variable {K : Type*} [NormedField K] [IsUltrametricDist K]

lemma closeNorm {x y : K} (h : ‖x-y‖ < ‖y‖) : ‖x‖ = ‖y‖ := by
  have e : ‖x-y+y‖ = max ‖x-y‖ ‖y‖ :=
    IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm h.ne
  rwa [sub_add_cancel, max_eq_right h.le] at e

lemma closeUnit {x y : K} {r : ℝ} (hy : ‖y‖ = 1) (hr : r < 1)
    (h : ‖x-y‖ ≤ r) : ‖x‖ = 1 :=
  (closeNorm (h.trans_lt (hr.trans_eq hy.symm))).trans hy

lemma closeChain {x y z : K} {r : ℝ} (h : ‖x-y‖ ≤ r) (g : ‖y-z‖ ≤ r) :
    ‖x-z‖ ≤ r := by
  convert addBound h g using 2
  ring

omit [IsUltrametricDist K] in
lemma unitNe {x : K} (h : ‖x‖ = 1) : x ≠ 0 := by
  intro hx
  simp [hx] at h

omit [IsUltrametricDist K] in
lemma unitStrip {x y : K} (hx : ‖x‖ = 1) : ‖x*y‖ = ‖y‖ := by
  rw [norm_mul, hx, one_mul]

structure Chart (K : Type*) [NormedField K] where
  p : ℕ
  prime : p.Prime
  large : 41 ≤ p
  q : ℝ
  pos : 0 < q
  lt : q < 1
  charNorm : ‖(p : K)‖ = q^(3*p)
  U : Subfield K
  gap : ∀ x : K, x ∈ U → ‖x‖ < 1 → ‖x‖ ≤ ‖(p : K)‖
  u : K
  uNorm : ‖u‖ = q
  scale : K
  scaleNorm : ‖scale‖ = q^p
  α : K
  β : K
  memα : α ∈ U
  memβ : β ∈ U
  normα : ‖α‖ = 1
  normβ : ‖β‖ = 1

namespace Chart
variable (c : Chart K)

omit [IsUltrametricDist K] in
lemma drop {i j : ℕ} (h : i ≤ j) : c.q^j ≤ c.q^i :=
  pow_le_pow_of_le_one c.pos.le c.lt.le h

omit [IsUltrametricDist K] in
lemma small {i : ℕ} (h : 0 < i) : c.q^i < 1 :=
  pow_lt_one₀ c.pos.le c.lt h.ne'

omit [IsUltrametricDist K] in
lemma une : c.u ≠ 0 := norm_pos_iff.mp (c.uNorm.trans_gt c.pos)

omit [IsUltrametricDist K] in
lemma scaleBound {r : K} (hr : c.q^5 * ‖r‖ ≤ 1) :
    ‖c.scale*r‖ ≤ c.q^(c.p-5) := by
  have h := c.large
  have ep := pow_add c.q (c.p-5) 5
  rw [show c.p-5+5 = c.p by omega] at ep
  rw [norm_mul, c.scaleNorm, ep, mul_assoc]
  exact mul_le_of_le_one_right (pow_nonneg c.pos.le _) hr

include c in
lemma two : ‖(2 : K)‖ = 1 := by
  have h := c.large
  obtain ⟨j, hj⟩ := c.prime.odd_of_ne_two (by omega)
  have e : (2 : K) * (j : K) = (c.p : K) - 1 := by
    rw [hj]
    push_cast
    ring
  have v : ‖(c.p : K) - 1‖ = 1 := by
    rw [norm_sub_rev]
    apply closeUnit (y := (1 : K)) (r := c.q^(3*c.p)) (norm_one) (c.small (by omega))
    rw [sub_right_comm, sub_self, zero_sub, norm_neg, c.charNorm]
  rw [← e, norm_mul] at v
  have b := IsUltrametricDist.norm_natCast_le_one K j
  have a := IsUltrametricDist.norm_natCast_le_one K 2
  rw [Nat.cast_ofNat] at a
  exact le_antisymm a (v.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) b))

end Chart

structure Site (c : Chart K) where
  z : K
  H : K
  X : K
  floor : c.q^3 < ‖z‖
  integral : ‖z‖ ≤ 1
  near : ‖H - (-(1 : K)/2)‖ ≤ c.q^3
  memX : X ∈ c.U

variable {c : Chart K}

namespace Site
variable (a : Site c)

omit [IsUltrametricDist K] in
lemma nz : a.z ≠ 0 := norm_pos_iff.mp ((pow_pos c.pos 3).trans a.floor)

lemma normH : ‖a.H‖ = 1 := by
  apply closeUnit _ (c.small (by decide : 0 < 3)) a.near
  rw [norm_div, norm_neg, norm_one, c.two, div_one]

def fits (R : K) : Prop :=
  ‖a.z^c.p - (a.X-c.scale*R)‖ ≤ c.q^(2*c.p-10)

noncomputable def R₁ : K := c.β / (c.u^2*a.z)
noncomputable def R₂ : K := c.β * a.H / (c.u*a.z)
noncomputable def Ψ₁ : K := 2*c.α*a.H/(c.u*a.z) - a.R₁^2
noncomputable def Ψ₂ : K := 2*c.α/(c.u^2*a.z) - a.R₂^2

omit [IsUltrametricDist K] in
lemma bound₁ : ‖c.scale*a.R₁‖ ≤ c.q^(c.p-5) := by
  apply c.scaleBound
  rw [R₁, norm_div, c.normβ, norm_mul, norm_pow, c.uNorm, ← mul_div_assoc, mul_one]
  have hz := (pow_pos c.pos 3).trans a.floor
  apply (div_le_one (mul_pos (pow_pos c.pos 2) hz)).mpr
  rw [show c.q^5 = c.q^2*c.q^3 from pow_add c.q 2 3]
  exact mul_le_mul_of_nonneg_left a.floor.le (pow_nonneg c.pos.le _)

lemma normR₂ : ‖a.R₂‖ = 1 / (c.q*‖a.z‖) := by
  rw [R₂, norm_div, norm_mul, norm_mul, c.uNorm, c.normβ, a.normH, one_mul]

lemma bound₂ : ‖c.scale*a.R₂‖ ≤ c.q^(c.p-5) := by
  apply c.scaleBound
  rw [a.normR₂, ← mul_div_assoc, mul_one]
  have hz := (pow_pos c.pos 3).trans a.floor
  apply (div_le_one (mul_pos c.pos hz)).mpr
  refine (c.drop (by decide : 4 ≤ 5)).trans ?_
  rw [show c.q^4 = c.q*c.q^3 from pow_succ' c.q 3]
  exact mul_le_mul_of_nonneg_left a.floor.le c.pos.le

end Site

structure Pair (a b : Site c) : Prop where
  sep : c.q^2 < ‖a.z-b.z‖
  slope : ‖(a.H-b.H)/(a.z-b.z)‖ ≤ c.q^3

end CubicHeat.Poles
end
section

/-! Lifting a residue class without changing the value group. -/
namespace CubicHeat.Place
open Polynomial CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {z : K}

lemma boundEval (hz : ‖z‖ ≤ 1) (f : K[X]) : ‖f.eval z‖ ≤ f.supNorm := by
  rw [eval_eq_sum_range]
  suffices ∀ s : Finset ℕ, ‖∑ i ∈ s, f.coeff i * z^i‖ ≤ f.supNorm from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simpa using f.supNorm_nonneg
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply addBound _ ih
    rw [mul_comm]
    exact leftBound (powBound hz i) (f.le_supNorm i)

lemma farFactors (hz : ‖z‖ ≤ 1) (c : K) (s : Multiset K)
    (far : ∀ a ∈ s, 1 ≤ ‖a-z‖) (j : ℕ) :
    let f := C c * (s.map (fun a => X - C a)).prod
    ‖f.coeff j‖ ≤ ‖f.eval z‖ := by
  induction s using Multiset.induction_on generalizing j with
  | empty =>
    simp only [Multiset.map_zero,Multiset.prod_zero,mul_one,eval_C]
    simpa using (C c).le_supNorm j
  | @cons a s ih =>
    have ha := far a (Multiset.mem_cons_self _ _)
    rw [norm_sub_rev] at ha
    have small : ‖a‖ ≤ ‖z-a‖ := by
      simpa using subBound (hz.trans ha) (le_refl ‖z-a‖)
    let f := C c * (s.map (fun b => X - C b)).prod
    have old (i : ℕ) : ‖f.coeff i‖ ≤ ‖f.eval z‖ :=
      ih (fun b h => far b (Multiset.mem_cons_of_mem h)) i
    change ‖(C c * _).coeff j‖ ≤ ‖eval z (C c * _)‖
    rw [Multiset.map_cons,Multiset.prod_cons,mul_left_comm]
    change ‖((X-C a)*f).coeff j‖ ≤ ‖eval z ((X-C a)*f)‖
    rw [eval_mul,eval_sub,eval_X,eval_C,norm_mul,sub_mul,coeff_sub,coeff_C_mul]
    refine subBound ?_ ?_
    · cases j with
      | zero => rw [coeff_X_mul_zero,norm_zero]; positivity
      | succ j =>
        rw [coeff_X_mul]
        exact (old j).trans (le_mul_of_one_le_left (norm_nonneg _) ha)
    · rw [norm_mul]
      exact mul_le_mul small (old _) (norm_nonneg _) (norm_nonneg _)

/-- If no root has this residue, evaluation attains the coefficient maximum. -/
lemma noNearby [IsAlgClosed K] (U : Subfield K) (hz : ‖z‖ ≤ 1) (f : U[X])
    (far : ∀ a : K, aeval a f = 0 → 1 ≤ ‖a-z‖) :
    ∃ b ∈ U, ‖aeval z f‖ = ‖b‖ := by
  let F := f.map (algebraMap U K)
  obtain ⟨i,hi⟩ := F.exists_eq_supNorm
  refine ⟨f.coeff i,(f.coeff i).property,?_⟩
  rw [← eval_map_algebraMap]
  have cf : F.coeff i = (f.coeff i : K) := by unfold F; rw [coeff_map]; rfl
  rw [← cf]
  refine le_antisymm ((boundEval hz F).trans hi.le) ?_
  have h (a : K) (m : a ∈ F.roots) : 1 ≤ ‖a-z‖ := by
    apply far
    rw [← eval_map_algebraMap]
    exact (mem_roots (ne_zero_of_mem_roots m)).mp m
  have t := farFactors hz F.leadingCoeff F.roots h i
  dsimp only at t
  rwa [← (IsAlgClosed.splits F).eq_prod_roots] at t

/-- Choose the least degree with a root in the residue ball. Division
by this polynomial makes every remaining numerator lower degree. -/
theorem chooseRoot [IsAlgClosed K] (U : Subfield K) (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ z : K, ‖z-x‖ < 1 ∧ ∀ f : U[X], ∃ b ∈ U, ‖aeval z f‖ = ‖b‖ := by
  classical
  let R (n : ℕ) := ∃ f : U[X], f ≠ 0 ∧ f.natDegree = n ∧
    ∃ y : K, ‖y-x‖ < 1 ∧ aeval y f = 0
  by_cases H : ∃ n, R n
  · obtain ⟨g,ng,d,z,hz,zg⟩ := Nat.find_spec H
    have nz : g.natDegree ≠ 0 := by
      intro e
      obtain ⟨a,rfl⟩ := natDegree_eq_zero.mp e
      rw [aeval_C] at zg
      exact ng (by rw [(map_eq_zero_iff _ (algebraMap U K).injective).mp zg,map_zero])
    refine ⟨z,hz,fun f => ?_⟩
    have hz' : ‖z‖ ≤ 1 := by simpa using addBound hz.le hx
    let r := f % g
    have er : aeval z f = aeval z r := by
      have e := congrArg (aeval z : U[X] →ₐ[U] K) (EuclideanDomain.mod_add_div f g)
      rw [map_add,map_mul,zg,zero_mul,add_zero] at e
      exact e.symm
    rw [er]
    by_cases nr : r = 0
    · exact ⟨0,U.zero_mem,by rw [nr,map_zero]⟩
    apply noNearby U hz' r
    intro a ha
    by_contra! e
    have close : ‖a-x‖ < 1 := by
      simpa using (IsUltrametricDist.norm_add_le_max (a-z) (z-x)).trans_lt (max_lt e hz)
    exact Nat.find_min H ((natDegree_mod_lt f nz).trans_eq d) ⟨r,nr,rfl,a,close,ha⟩
  · refine ⟨x,by simp,fun f => ?_⟩
    by_cases nf : f = 0
    · exact ⟨0,U.zero_mem,by rw [nf,map_zero]⟩
    exact noNearby U hx f fun a ha => le_of_not_gt fun e => H ⟨_,f,nf,rfl,a,e,ha⟩

def Spaced (p : ℕ) (U : Subfield K) : Prop :=
  ∀ a ∈ U, ‖a‖ < 1 → ‖a‖ ≤ ‖(p:K)‖

def Covers (U : Subfield K) : Prop :=
  ∀ x : K, ‖x‖ ≤ 1 → ∃ z ∈ U, ‖z-x‖ < 1

theorem extendOne [IsAlgClosed K] {U : Subfield K} {p : ℕ} (gap : Spaced p U)
    (x : K) (hx : ‖x‖ ≤ 1) :
    ∃ V : Subfield K, U ≤ V ∧ Spaced p V ∧ ∃ z ∈ V, ‖z-x‖ < 1 := by
  obtain ⟨z,hz,evals⟩ := chooseRoot U x hx
  let V := IntermediateField.adjoin U ({z} : Set K)
  refine ⟨V.toSubfield,fun a ha => V.algebraMap_mem ⟨a,ha⟩,?_,z,
    IntermediateField.subset_adjoin U _ (Set.mem_singleton z),hz⟩
  intro y hy
  obtain ⟨f,g,e⟩ := (IntermediateField.mem_adjoin_simple_iff U y).mp hy
  obtain ⟨a,ma,ea⟩ := evals f
  obtain ⟨b,mb,eb⟩ := evals g
  have t : ‖y‖ = ‖a/b‖ := by rw [e,norm_div,norm_div,ea,eb]
  rw [t]
  exact gap _ (U.div_mem ma mb)

theorem coverOfGap [IsAlgClosed K] {U : Subfield K} {p : ℕ} (gap : Spaced p U) :
    ∃ V : Subfield K, U ≤ V ∧ Spaced p V ∧ Covers V := by
  let S : Set (Subfield K) := {F | Spaced p F}
  have chain (C : Set (Subfield K)) (sub : C ⊆ S) (ord : IsChain (· ≤ ·) C)
      (y : Subfield K) (hy : y ∈ C) : ∃ F ∈ S, ∀ T ∈ C, T ≤ F := by
    let _ : Nonempty C := ⟨⟨y,hy⟩⟩
    refine ⟨⨆ t : C, t.val,?_,fun t ht => le_iSup (fun a : C => a.val) ⟨t,ht⟩⟩
    intro a ha
    obtain ⟨t,mt⟩ := (Subfield.mem_iSup_of_directed ord.directedOn.directed_val).mp ha
    exact (show Spaced p t.val from sub t.property) a mt
  obtain ⟨V,uv,m⟩ := zorn_le_nonempty₀ S chain U gap
  refine ⟨V,uv,m.prop,fun x hx => ?_⟩
  obtain ⟨W,vw,g,t⟩ := extendOne (show Spaced p V from m.prop) x hx
  rwa [m.eq_of_le g vw]

end CubicHeat.Place

namespace CubicHeat.Place
open CubicHeat.Poles
variable (p : ℕ) [hp : Fact p.Prime]

lemma baseNorm : ‖(p : PadicAlgCl p)‖ = (p : ℝ)⁻¹ := by
  rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)),PadicAlgCl.norm_extends,Padic.norm_p]

lemma baseGap : Spaced p (algebraMap ℚ_[p] (PadicAlgCl p)).fieldRange := by
  intro a ha
  obtain ⟨b,rfl⟩ := RingHom.mem_fieldRange.mp ha
  rw [baseNorm,PadicAlgCl.norm_extends]
  simpa using (Padic.norm_lt_pow_iff_norm_le_pow_sub_one b 0).mp

/-- One and the same coefficient field for every pair at this prime.
No actual heat is used as the calibration. -/
theorem localField (large : 41 ≤ p) :
    ∃ c : Chart (PadicAlgCl p), c.p = p ∧ Covers c.U ∧ c.scale^3 = (p : PadicAlgCl p) := by
  obtain ⟨U,_,g,r⟩ := coverOfGap (baseGap p)
  obtain ⟨z,e⟩ := IsAlgClosed.exists_pow_nat_eq (p:PadicAlgCl p)
    (by omega : 0 < 3*p)
  have N : ‖(p:PadicAlgCl p)‖ = ‖z‖^(3*p) := by rw [← norm_pow,e]
  have b : (1:ℝ) < (p:ℝ) := by exact_mod_cast hp.out.one_lt
  have pos : 0 < ‖z‖ := by
    apply norm_pos_iff.mpr
    intro h
    rw [h,zero_pow (by omega : 3*p ≠ 0)] at e
    exact hp.out.ne_zero (Nat.cast_eq_zero.mp e.symm)
  have lt : ‖z‖ < 1 := by
    by_contra! h
    have a : 1 ≤ ‖z‖^(3*p) := one_le_pow₀ h
    rw [← N,baseNorm] at a
    exact (inv_lt_one_of_one_lt₀ b).not_ge a
  refine ⟨⟨p,hp.out,large,‖z‖,pos,lt,N,U,g,z,rfl,z^p,norm_pow z p,
    1,1,U.one_mem,U.one_mem,norm_one,norm_one⟩,rfl,r,?_⟩
  change (z^p)^3 = (p:PadicAlgCl p)
  rw [← pow_mul,Nat.mul_comm,e]

end CubicHeat.Place
end
section

namespace CubicHeat.Poles
open CubicHeat.Lift
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {c : Chart K} {a b : Site c}

noncomputable def reciprocals (a b : Site c) : K := a.z⁻¹ + b.z⁻¹

namespace Pair

omit [IsUltrametricDist K] in
lemma apart (d : Pair a b) : a.z - b.z ≠ 0 :=
  norm_pos_iff.mp ((pow_pos c.pos 2).trans d.sep)

omit [IsUltrametricDist K] in
lemma swap (d : Pair a b) : Pair b a where
  sep := by rw [norm_sub_rev]; exact d.sep
  slope := by
    rw [norm_div, norm_sub_rev, norm_sub_rev b.z a.z, ← norm_div]
    exact d.slope

omit [IsUltrametricDist K] in
/-- The heat difference still has at least five steps after the
divided difference, without using any integrality of the value group. -/
lemma heat (d : Pair a b) {x : K} (hx : ‖x‖ ≤ c.q^(c.p-15))
    (m : ℕ) : ‖c.u^m*a.z*b.z*(x/(a.z-b.z))‖ ≤ c.q^5 := by
  have hu : ‖c.u^m‖ ≤ 1 := powBound (c.uNorm.trans_le c.lt.le) m
  apply leftBound (leftBound (leftBound hu a.integral) b.integral)
  rw [norm_div]
  apply (div_le_iff₀ ((pow_pos c.pos 2).trans d.sep)).mpr
  have h := c.large
  refine hx.trans ((c.drop (by omega : 7 ≤ c.p-15)).trans ?_)
  rw [show c.q^7 = c.q^5*c.q^2 from pow_add c.q 5 2]
  exact mul_le_mul_of_nonneg_left d.sep.le (pow_nonneg c.pos.le 5)

omit [IsUltrametricDist K] in
/-- The first cleared identity after cancelling one factor of z_a z_b. -/
lemma firstIdentity (d : Pair a b) :
    c.u^4*a.z*b.z*((a.Ψ₁-b.Ψ₁)/(a.z-b.z)) =
      2*c.α*c.u^3*((a.H-b.H)/(a.z-b.z)*b.z-b.H) +
      c.β^2 * reciprocals a b := by
  have hu := c.une
  have ha := a.nz
  have hb := b.nz
  have hab := d.apart
  unfold Site.Ψ₁ Site.R₁ reciprocals
  field_simp
  ring

omit [IsUltrametricDist K] in
/-- The second cleared identity, with the ratio oriented b/a. -/
lemma secondIdentity (d : Pair a b) :
    c.u^2*a.z*b.z*((a.Ψ₂-b.Ψ₂)/(a.z-b.z)) =
      -2*c.α + c.β^2*b.H^2*reciprocals a b -
      c.β^2*(b.z/a.z)*((a.H-b.H)/(a.z-b.z)*(a.H+b.H)) := by
  have hu := c.une
  have ha := a.nz
  have hb := b.nz
  have hab := d.apart
  unfold Site.Ψ₂ Site.R₂ reciprocals
  field_simp
  ring

omit [IsUltrametricDist K] in
lemma relation {L : K} (e : ‖reciprocals a b - L‖ ≤ c.q^3) :
    ‖a.z+b.z-L*a.z*b.z‖ ≤ c.q^3 := by
  have ha := a.nz
  have hb := b.nz
  convert leftBound (leftBound a.integral b.integral) e using 2
  unfold reciprocals
  field_simp
  ring

lemma exactSum (d : Pair a b) (hψ : ‖a.Ψ₁-b.Ψ₁‖ ≤ c.q^(c.p-15)) :
    ‖reciprocals a b‖ = c.q^3 := by
  have small := d.heat hψ 4
  rw [d.firstIdentity] at small
  let t := (a.H-b.H)/(a.z-b.z)*b.z-b.H
  have ht : ‖t‖ = 1 := by
    apply closeUnit (y := -b.H) (r := c.q^3) (by rw [norm_neg, b.normH])
      (c.small (by decide))
    convert leftBound b.integral d.slope using 2
    dsimp only [t]
    ring
  have mag : ‖-(2*c.α*c.u^3*t)‖ = c.q^3 := by
    rw [norm_neg, norm_mul, ht, mul_one, norm_mul, norm_mul, c.two, c.normα,
      one_mul, one_mul, norm_pow, c.uNorm]
  have lt : c.q^5 < c.q^3 := by
    rw [show c.q^5 = c.q^3*c.q^2 from pow_add c.q 3 2]
    exact mul_lt_of_lt_one_right (pow_pos c.pos _) (c.small (by decide))
  have E : ‖c.β^2*reciprocals a b - -(2*c.α*c.u^3*t)‖ ≤ c.q^5 := by
    rw [sub_neg_eq_add, add_comm]
    exact small
  have e := (closeNorm (E.trans_lt (lt.trans_eq mag.symm))).trans mag
  rwa [norm_mul, norm_pow, c.normβ, one_pow, one_mul] at e

theorem firstImpossible (d : Pair a b) (fa : a.fits a.R₁) (fb : b.fits b.R₁)
    (hψ : ‖a.Ψ₁-b.Ψ₁‖ ≤ c.q^(c.p-15)) : False := by
  have e := d.exactSum hψ
  have hz : ‖reciprocals a b - 0‖ ≤ c.q^3 := by rw [sub_zero, e]
  have hp := c.large
  have H := (scaledVariation c.prime (by omega) c.U c.gap c.U.zero_mem
    a.memX b.memX (by simp) a.integral b.integral c.pos c.lt c.charNorm
    c.scaleNorm (relation hz) a.bound₁ b.bound₁ fa fb).2
  have id : a.R₁+b.R₁ = c.β/c.u^2 * reciprocals a b := by
    unfold Site.R₁ reciprocals
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [zero_pow c.prime.ne_zero, zero_mul, zero_mul, sub_zero, one_mul, one_mul,
    id, norm_mul, norm_div, c.normβ, norm_pow, c.uNorm, e] at H
  have hq := c.pos
  have rate : 1/c.q^2*c.q^3 = c.q := by
    field_simp
  rw [rate] at H
  have tiny : c.q^(c.p-10) < c.q := by
    refine (c.drop (by omega : 2 ≤ c.p-10)).trans_lt ?_
    rw [sq]
    exact mul_lt_of_lt_one_right c.pos c.lt
  exact (not_lt_of_ge H) tiny

end Pair
end CubicHeat.Poles
end
section

namespace CubicHeat.Poles
open CubicHeat.Lift

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

namespace Site
variable (a : Site c)

lemma centerNear {R : K} (h : a.fits R) (hr : ‖c.scale*R‖ ≤ c.q^(c.p-5)) :
    ‖a.z^c.p - a.X‖ ≤ c.q^(c.p-5) := by
  have hp := c.large
  unfold fits at h
  convert subBound (h.trans (c.drop (by omega : c.p-5 ≤ 2*c.p-10))) hr using 2
  ring

lemma centerIntegral {R : K} (h : a.fits R) (hr : ‖c.scale*R‖ ≤ c.q^(c.p-5)) :
    ‖a.X‖ ≤ 1 := by
  have hp := c.large
  have nearX := (a.centerNear h hr).trans (c.small (by omega)).le
  convert subBound (powBound a.integral c.p) nearX using 2
  ring

/-- If a location has a subfield approximation to order three, its
p-th power has one to order 3p. No unit assumption on either point. -/
lemma powerNear {w : K} (e : ‖a.z-w‖ ≤ c.q^3) :
    ‖a.z^c.p - w^c.p‖ ≤ c.q^(3*c.p) := by
  have h₁ := e.trans (c.small (by decide)).le
  have hw : ‖w‖ ≤ 1 := by
    convert subBound a.integral h₁ using 2
    ring
  have h₂ : ‖(a.z-w)^c.p‖ ≤ c.q^(3*c.p) := by
    rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) e _
  have h₃ := mixedTerms c.prime h₁ hw
  rw [c.charNorm, sub_add_cancel] at h₃
  convert addBound h₃ h₂ using 2
  ring

/-- The variation term is too large to come from a subfield point.
The sole extra lower bound needed is that its unscaled norm is >= 1. -/
theorem noApproximation {R : K} (h : a.fits R) (hr : ‖c.scale*R‖ ≤ c.q^(c.p-5))
    (big : 1 ≤ ‖R‖) {w : K} (hw : w ∈ c.U) (e : ‖a.z-w‖ ≤ c.q^3) :
    False := by
  have hp := c.large
  have lift := a.powerNear e
  have nearX := a.centerNear h hr
  have δ : ‖w^c.p - a.X‖ ≤ c.q^(c.p-5) := by
    convert subBound nearX (lift.trans (c.drop (by omega : c.p-5 ≤ 3*c.p))) using 2
    ring
  have small := c.gap _ (c.U.sub_mem (c.U.pow_mem hw c.p) a.memX)
    (δ.trans_lt (c.small (by omega)))
  rw [c.charNorm] at small
  have top := closeChain lift small
  have cost : ‖c.scale*R‖ ≤ c.q^(2*c.p-10) := by
    unfold fits at h
    convert subBound h (top.trans (c.drop (by omega : 2*c.p-10 ≤ 3*c.p))) using 2
    ring
  have lt : c.q^(2*c.p-10) < c.q^c.p := by
    refine (c.drop (by omega : c.p+1 ≤ 2*c.p-10)).trans_lt ?_
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos c.pos _) c.lt
  rw [norm_mul, c.scaleNorm] at cost
  exact (not_lt_of_ge (le_mul_of_one_le_right (pow_nonneg c.pos.le _) big))
    (cost.trans_lt lt)

lemma largeCorrection : 1 ≤ ‖a.R₂‖ := by
  rw [a.normR₂, le_div_iff₀ (mul_pos c.pos (norm_pos_iff.mpr a.nz)), one_mul]
  exact (mul_le_of_le_one_right c.pos.le a.integral).trans c.lt.le

end Site

/-- The constant relation gives a product of pivots congruent to one.
This does not require distinct, or even nonzero, residues of X and Y. -/
lemma pivotUnit {X Y P : K} {r : ℝ} (hr : r < 1)
    (hx : ‖X‖ ≤ 1) (hy : ‖Y‖ ≤ 1) (hP : ‖P‖ ≤ 1)
    (hF : ‖X+Y-P*X*Y‖ ≤ r) :
    ‖1-P*Y‖ = 1 ∧ ‖1-P*X‖ = 1 := by
  have hA := subBound (le_of_eq (norm_one : ‖(1:K)‖ = 1)) (leftBound hP hy)
  have hB := subBound (le_of_eq (norm_one : ‖(1:K)‖ = 1)) (leftBound hP hx)
  have h : ‖(1-P*Y)*(1-P*X)‖ = 1 := by
    apply closeUnit (y := (1 : K)) norm_one hr
    convert leftBound (x := -P) (by rwa [norm_neg]) hF using 2
    ring
  rw [norm_mul] at h
  exact ⟨le_antisymm hA (h.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) hB)),
    le_antisymm hB (h.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) hA))⟩

end CubicHeat.Poles
end
section

namespace CubicHeat.Poles
open CubicHeat.Lift
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

namespace Chart
variable (c : Chart K)

noncomputable def L : K := 8*c.α/c.β^2

omit [IsUltrametricDist K] in
lemma memL : c.L ∈ c.U := by
  exact c.U.div_mem (c.U.mul_mem (ofNat_mem c.U 8) c.memα)
    (c.U.pow_mem c.memβ 2)

lemma normL : ‖c.L‖ = 1 := by
  have eight : (8 : K) = 2^3 := by ring
  rw [L, norm_div, norm_mul, eight, norm_pow, c.two, norm_pow, c.normβ, c.normα,
    one_pow, one_pow, one_mul, div_one]

lemma calibrate : c.β^2 * (-(1 : K)/2)^2 * c.L = 2*c.α := by
  have hβ := unitNe c.normβ
  have h₂ := unitNe c.two
  unfold L
  field_simp
  ring

end Chart

variable {c : Chart K} {a b : Site c}

lemma halfNorm (c : Chart K) : ‖(-(1 : K)/2)‖ = 1 := by
  rw [norm_div, norm_neg, norm_one, c.two, div_one]

omit [IsUltrametricDist K] in
lemma ratioBound (o : ‖b.z‖ ≤ ‖a.z‖) : ‖b.z/a.z‖ ≤ 1 := by
  rw [norm_div]
  exact (div_le_one (norm_pos_iff.mpr a.nz)).mpr o

namespace Pair

/-- Derive the reciprocal sum, rather than assuming it as an input.
The smaller norm goes in the numerator of the correction ratio. -/
theorem reciprocalLaw (d : Pair a b) (o : ‖b.z‖ ≤ ‖a.z‖)
    (hψ : ‖a.Ψ₂-b.Ψ₂‖ ≤ c.q^(c.p-15)) :
    ‖reciprocals a b - c.L‖ ≤ c.q^3 := by
  have heatBound := (d.heat hψ 2).trans (c.drop (by decide : 3 ≤ 5))
  rw [d.secondIdentity] at heatBound
  have hβ : ‖c.β^2‖ = 1 := by rw [norm_pow, c.normβ, one_pow]
  have dH : ‖(a.H-b.H)/(a.z-b.z)*(a.H+b.H)‖ ≤ c.q^3 := by
    rw [mul_comm]
    exact leftBound (addBound a.normH.le b.normH.le) d.slope
  have err := leftBound (leftBound hβ.le (ratioBound o)) dH
  have main : ‖c.β^2*b.H^2*reciprocals a b - 2*c.α‖ ≤ c.q^3 := by
    convert addBound heatBound err using 2
    ring
  have diff : ‖b.H^2 - (-(1:K)/2)^2‖ ≤ c.q^3 := by
    rw [sq_sub_sq]
    exact leftBound (addBound b.normH.le (halfNorm c).le) b.near
  have adj : ‖c.β^2*b.H^2*c.L - 2*c.α‖ ≤ c.q^3 := by
    rw [← c.calibrate]
    convert leftBound c.normL.le (leftBound hβ.le diff) using 2
    ring
  have hu : ‖c.β^2*b.H^2‖ = 1 := by
    rw [norm_mul, hβ, norm_pow, b.normH, one_pow, mul_one]
  rw [← unitStrip (y := reciprocals a b - c.L) hu]
  convert subBound main adj using 2
  ring

end Pair

/-- Multiply the two equations by b.z before eliminating b.z/a.z.
In particular the O_3 errors need never be divided by a nonunit. -/
theorem eliminate {E F : K} (o : ‖b.z‖ ≤ ‖a.z‖)
    (hE : ‖E‖ = 1) (hF : ‖F‖ = 1)
    (recip : ‖reciprocals a b - c.L‖ ≤ c.q^3)
    (var : ‖E*a.R₂ + F*b.R₂‖ ≤ c.q^(c.p-10)) :
    ‖b.z - (E-F)/(E*c.L)‖ ≤ c.q^3 := by
  have hp := c.large
  have ha := a.nz
  have hb := b.nz
  have hu := c.une
  have hβ := unitNe c.normβ
  have ratio := ratioBound o
  have ratioEq : ‖b.z/a.z + 1 - c.L*b.z‖ ≤ c.q^3 := by
    convert leftBound b.integral recip using 2
    unfold reciprocals
    field_simp
  have coeff : ‖c.u*b.z/c.β‖ ≤ 1 := by
    rw [norm_div, c.normβ, div_one]
    exact leftBound (c.uNorm.trans_le c.lt.le) b.integral
  have wt : ‖E*(b.z/a.z)*a.H + F*b.H‖ ≤ c.q^3 := by
    convert leftBound coeff (var.trans (c.drop (by omega : 3 ≤ c.p-10))) using 2
    unfold Site.R₂
    field_simp
  have wt' : ‖E*(b.z/a.z) + F‖ ≤ c.q^3 := by
    rw [← unitStrip (y := E*(b.z/a.z) + F) (halfNorm c)]
    convert subBound wt
      (addBound (leftBound (leftBound hE.le ratio) a.near) (leftBound hF.le b.near)) using 2
    ring
  have H : ‖E*c.L‖ = 1 := by rw [norm_mul, hE, c.normL, one_mul]
  rw [← unitStrip (y := b.z - (E-F)/(E*c.L)) H, mul_sub,
    mul_div_cancel₀ _ (unitNe H)]
  convert subBound wt' (leftBound hE.le ratioEq) using 2
  ring

end CubicHeat.Poles
end
section

/-! The two Section 9 contradictions, using L1 on the actual R and Psi
expressions. The pair is arbitrary: the ordering is chosen internally. -/

namespace CubicHeat.Poles
open CubicHeat.Lift
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {c : Chart K} {a b : Site c}

namespace Pair

theorem secondOrdered (d : Pair a b) (o : ‖b.z‖ ≤ ‖a.z‖)
    (fa : a.fits a.R₂) (fb : b.fits b.R₂)
    (hψ : ‖a.Ψ₂-b.Ψ₂‖ ≤ c.q^(c.p-15)) : False := by
  have hp := c.large
  have law := d.reciprocalLaw o hψ
  obtain ⟨hconst, hvar⟩ := scaledVariation c.prime (by omega) c.U c.gap
    c.memL a.memX b.memX c.normL.le a.integral b.integral c.pos c.lt
    c.charNorm c.scaleNorm (relation law) a.bound₂ b.bound₂ fa fb
  have pivots := pivotUnit (c.small (by omega : 0 < 3*c.p))
    (a.centerIntegral fa a.bound₂) (b.centerIntegral fb b.bound₂)
    (powBound c.normL.le c.p) hconst
  have near := eliminate o pivots.1 pivots.2 law hvar
  have left := c.U.sub_mem c.U.one_mem (c.U.mul_mem (c.U.pow_mem c.memL c.p) b.memX)
  have right := c.U.sub_mem c.U.one_mem (c.U.mul_mem (c.U.pow_mem c.memL c.p) a.memX)
  exact b.noApproximation fb b.bound₂ b.largeCorrection
    (c.U.div_mem (c.U.sub_mem left right) (c.U.mul_mem left c.memL)) near

theorem secondImpossible (d : Pair a b) (fa : a.fits a.R₂) (fb : b.fits b.R₂)
    (hψ : ‖a.Ψ₂-b.Ψ₂‖ ≤ c.q^(c.p-15)) : False := by
  rcases le_total ‖b.z‖ ‖a.z‖ with h | h
  · exact d.secondOrdered h fa fb hψ
  · exact d.swap.secondOrdered h fb fa (by rwa [norm_sub_rev])

/-- No pair with the Section 8 data can satisfy either row. Neither
the reciprocal law nor the first variation appears as a hypothesis. -/
theorem noPoleRows (d : Pair a b) :
    ¬ ((a.fits a.R₁ ∧ b.fits b.R₁ ∧ ‖a.Ψ₁-b.Ψ₁‖ ≤ c.q^(c.p-15)) ∨
       (a.fits a.R₂ ∧ b.fits b.R₂ ∧ ‖a.Ψ₂-b.Ψ₂‖ ≤ c.q^(c.p-15))) := by
  rintro (⟨fa, fb, hψ⟩ | ⟨fa, fb, hψ⟩)
  · exact d.firstImpossible fa fb hψ
  · exact d.secondImpossible fa fb hψ

end Pair
end CubicHeat.Poles
end
section

/-! The scaled coordinates before any pole is excluded. In this file no
expression divides by Q. The norm step q corresponds to order 3p v. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

omit [IsUltrametricDist K] in
lemma decrease (c : Chart K) {i j : ℕ} (h : i < j) : c.q^j < c.q^i := by
  refine (c.drop (show i+1 ≤ j from h)).trans_lt ?_
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos c.pos i) c.lt

/-- pi is used only through its norm. The initial c.scale will be
replaced by pi / Vstar^2, after selection of the reference center. -/
structure Frame (c : Chart K) where
  pi : K
  piNorm : ‖pi‖ = c.q^c.p
  C : K
  Cmem : C ∈ c.U
  Cint : ‖C‖ ≤ 1

namespace Frame
variable (f : Frame c)
noncomputable def V : K := -(c.u^c.p) / f.pi

omit [IsUltrametricDist K] in
lemma piNe : f.pi ≠ 0 := norm_pos_iff.mp (f.piNorm.trans_gt (pow_pos c.pos _))

omit [IsUltrametricDist K] in
lemma normV : ‖f.V‖ = 1 := by
  rw [V, norm_div, norm_neg, norm_pow, c.uNorm, f.piNorm,
    div_self (pow_pos c.pos c.p).ne']

end Frame

structure Point {c : Chart K} (f : Frame c) where
  x : K
  P : K
  Q : K
  small : ‖x‖ ≤ c.q^2
  Pjet : ‖P - (-(1:K)/2)*c.u‖ ≤ c.q^4
  Qjet : ‖Q - (f.C*c.u^2 - x)‖ ≤ c.q^5

variable {f : Frame c}

namespace Point
variable (a : Point f)
noncomputable def Y : K := a.x^c.p / f.pi^2
noncomputable def z : K := a.Q / c.u^2
noncomputable def H : K := a.P / c.u
noncomputable def t : K := a.x / c.u^2

omit [IsUltrametricDist K] in
lemma tInt : ‖a.t‖ ≤ 1 := by
  rw [t, norm_div, norm_pow, c.uNorm]
  exact (div_le_one (pow_pos c.pos _)).mpr a.small

omit [IsUltrametricDist K] in
lemma Hnear : ‖a.H-(-(1:K)/2)‖ ≤ c.q^3 := by
  have hu := c.une
  have e : a.H-(-(1:K)/2) = (a.P-(-(1:K)/2)*c.u)/c.u := by
    unfold H
    field_simp
  rw [e, norm_div, c.uNorm, div_le_iff₀ c.pos, ← pow_succ]
  exact a.Pjet

lemma Hunit : ‖a.H‖ = 1 :=
  closeUnit (halfNorm c) (c.small (by decide)) a.Hnear

lemma Pnorm : ‖a.P‖ = c.q := by
  have h := a.Hunit
  rw [H, norm_div, c.uNorm, div_eq_iff c.pos.ne', one_mul] at h
  exact h

omit [IsUltrametricDist K] in
lemma znear : ‖a.z+a.t-f.C‖ ≤ c.q^3 := by
  have hu := c.une
  have e : a.z+a.t-f.C = (a.Q-(f.C*c.u^2-a.x))/c.u^2 := by
    unfold z t
    field_simp
    ring
  rw [e, norm_div, norm_pow, c.uNorm, div_le_iff₀ (pow_pos c.pos _),
    ← pow_add]
  exact a.Qjet

lemma zInt : ‖a.z‖ ≤ 1 := by
  convert addBound (a.znear.trans (c.small (by decide)).le)
    (subBound f.Cint a.tInt) using 2
  ring

lemma Qint : ‖a.Q‖ ≤ c.q^2 := by
  have h := a.zInt
  rwa [z, norm_div, norm_pow, c.uNorm, div_le_one (pow_pos c.pos _)] at h

omit [IsUltrametricDist K] in
lemma Yratio : a.t^c.p = a.Y/f.V^2 := by
  have hu := c.une
  have hπ := f.piNe
  unfold t Y Frame.V
  rw [div_pow, div_pow, neg_sq, ← pow_mul, Nat.mul_comm 2 c.p, pow_mul]
  field_simp

omit [IsUltrametricDist K] in
lemma Yint : ‖a.Y‖ ≤ 1 := by
  have h := powBound a.tInt c.p
  rwa [a.Yratio, norm_div, norm_pow, f.normV, one_pow, div_one] at h

/-- The first equality in (7), including the O_(3p) precision. -/
theorem frobeniusCoordinate :
    ‖a.z^c.p - (f.C^c.p - a.Y/f.V^2)‖ ≤ c.q^(3*c.p) := by
  let e := a.z+a.t-f.C
  have he : ‖e‖ ≤ c.q^3 := a.znear
  have power : ‖e^c.p‖ ≤ c.q^(3*c.p) := by
    rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) he _
  have one := mixedTerms c.prime a.zInt a.tInt
  have two := mixedTerms c.prime (he.trans (c.small (by decide)).le) f.Cint
  rw [c.charNorm] at one two
  rw [show e+f.C = a.z+a.t from sub_add_cancel _ _] at two
  rw [← a.Yratio]
  convert addBound (subBound two one) power using 2
  ring

/-- A deep Q forces the location to match C^p V^2 without division by Q. -/
theorem deepCoordinate (deep : ‖a.Q‖ ≤ c.q^5) :
    ‖a.Y-f.C^c.p*f.V^2‖ ≤ c.q^(3*c.p) := by
  have hz : ‖a.z‖ ≤ c.q^3 := by
    rw [z, norm_div, norm_pow, c.uNorm, div_le_iff₀ (pow_pos c.pos _), ← pow_add]
    exact deep
  have hpow : ‖a.z^c.p‖ ≤ c.q^(3*c.p) := by
    rw [norm_pow, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hz _
  have h := subBound a.frobeniusCoordinate hpow
  have hV := unitNe f.normV
  convert leftBound (powBound f.normV.le 2) h using 2
  field_simp
  ring

end Point

lemma sqChange {v w : K} {r : ℝ} (hv : ‖v‖ = 1) (hw : ‖w‖ = 1)
    (h : ‖v-w‖ ≤ r) : ‖v^2-w^2‖ ≤ r := by
  rw [sq_sub_sq]
  exact leftBound (addBound hv.le hw.le) h

end CubicHeat.LiftBridge
end
section

/-! The quotient polynomial and its Appell slope at nearby points.
All estimates are on the closed unit bidisk. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

structure Stable (c : Chart K) (F : K → K → K) : Prop where
  maps : ∀ {x y}, x ∈ c.U → y ∈ c.U → F x y ∈ c.U
  integral : ∀ {x y}, ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖F x y‖ ≤ 1
  near : ∀ {x y X Y : K} {r : ℝ}, 0 ≤ r →
    ‖x‖ ≤ 1 → ‖y‖ ≤ 1 → ‖X‖ ≤ 1 → ‖Y‖ ≤ 1 →
    ‖x-X‖ ≤ r → ‖y-Y‖ ≤ r → ‖F x y - F X Y‖ ≤ r

namespace Stable
variable {F G : K → K → K}

lemma nat (c : Chart K) (n : ℕ) : Stable c (fun _ _ => (n:K)) where
  maps _ _ := natCast_mem c.U n
  integral _ _ := IsUltrametricDist.norm_natCast_le_one K n
  near hr _ _ _ _ _ _ := by simpa using hr

omit [IsUltrametricDist K] in
lemma fst (c : Chart K) : Stable c (fun x _ => x) where
  maps h _ := h
  integral h _ := h
  near _ _ _ _ _ h _ := h

omit [IsUltrametricDist K] in
lemma snd (c : Chart K) : Stable c (fun _ y => y) where
  maps _ h := h
  integral _ h := h
  near _ _ _ _ _ _ h := h

lemma add (hf : Stable c F) (hg : Stable c G) :
    Stable c (fun x y => F x y+G x y) where
  maps hx hy := c.U.add_mem (hf.maps hx hy) (hg.maps hx hy)
  integral hx hy := addBound (hf.integral hx hy) (hg.integral hx hy)
  near hr hx hy hX hY e d := by
    convert addBound (hf.near hr hx hy hX hY e d) (hg.near hr hx hy hX hY e d) using 2
    ring

lemma mul (hf : Stable c F) (hg : Stable c G) :
    Stable c (fun x y => F x y*G x y) where
  maps hx hy := c.U.mul_mem (hf.maps hx hy) (hg.maps hx hy)
  integral hx hy := leftBound (hf.integral hx hy) (hg.integral hx hy)
  near hr hx hy hX hY e d := by
    convert addBound (leftBound (hf.integral hx hy) (hg.near hr hx hy hX hY e d))
      (leftBound (hg.integral hX hY) (hf.near hr hx hy hX hY e d)) using 2
    ring

/-- Compare with a subfield evaluation, without assuming it is a contact. -/
theorem dichotomy (hf : Stable c F) {x y X Y : K}
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hX : ‖X‖ ≤ 1) (hY : ‖Y‖ ≤ 1)
    (mx : X ∈ c.U) (my : Y ∈ c.U)
    {R : ℝ} (floor : c.q^(3*c.p) ≤ R) (small : R < 1)
    (ex : ‖x-X‖ ≤ R) (ey : ‖y-Y‖ ≤ R) :
    ‖F x y‖ = 1 ∨ ‖F x y‖ ≤ R := by
  have e := hf.near ((norm_nonneg _).trans ex) hx hy hX hY ex ey
  rcases (hf.integral hX hY).eq_or_lt with h | h
  · exact Or.inl (closeUnit h small e)
  have g := c.gap _ (hf.maps mx my) h
  rw [c.charNorm] at g
  right
  convert addBound e (g.trans floor) using 2
  ring

end Stable

noncomputable def appell (x y : K) : ℕ → K
  | 0 => 1
  | 1 => x
  | 2 => x*x+y
  | j+3 => x*appell x y (j+2) + ((j+2:ℕ):K)*y*appell x y (j+1) +
      ((j+2:ℕ):K)*((j+1:ℕ):K)*appell x y j

noncomputable def value (k : ℕ) (x y : K) := appell x y k
noncomputable def slope (k : ℕ) (x y : K) := (k:K)*appell x y (k-1)

lemma valueStable (c : Chart K) (k : ℕ) : Stable c (value k) := by
  change Stable c (fun x y => appell x y k)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    have A := Stable.fst c
    have B := Stable.snd c
    match k with
    | 0 => simpa only [appell, Nat.cast_one] using Stable.nat c 1
    | 1 => simpa only [appell] using A
    | 2 => simpa only [appell] using (A.mul A).add B
    | j+3 =>
      have T := (A.mul (ih (j+2) (by omega))).add
        (((Stable.nat c (j+2)).mul B).mul (ih (j+1) (by omega)))
      have S := ((Stable.nat c (j+2)).mul (Stable.nat c (j+1))).mul (ih j (by omega))
      simpa only [appell] using T.add S

lemma slopeStable (c : Chart K) (k : ℕ) : Stable c (slope k) :=
  (Stable.nat c k).mul (valueStable c (k-1))

end CubicHeat.LiftBridge
end
section

/-! Section 7, without ever dividing the second location by Q. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {c : Chart K} {f : Frame c}

inductive Row where
  | first
  | second

namespace Point
variable (a : Point f)

noncomputable def I : Row → K
  | .first => a.P
  | .second => 1

noncomputable def B : Row → K
  | .first => 1
  | .second => a.P

lemma iBounds (r : Row) : c.q ≤ ‖c.α*a.I r‖ ∧ ‖c.α*a.I r‖ ≤ 1 := by
  rw [unitStrip c.normα]
  cases r with
  | first => rw [I, a.Pnorm]; exact ⟨le_rfl, c.lt.le⟩
  | second => rw [I, norm_one]; exact ⟨c.lt.le, le_rfl⟩

lemma bBounds (r : Row) : c.q ≤ ‖c.β*a.B r‖ ∧ ‖c.β*a.B r‖ ≤ 1 := by
  rw [unitStrip c.normβ]
  cases r with
  | first => rw [B, norm_one]; exact ⟨c.lt.le, le_rfl⟩
  | second => rw [B, a.Pnorm]; exact ⟨le_rfl, c.lt.le⟩

/-- First two rows of (3), with the order ceiling already obtained
there. The common scalar is the manuscript lambda divided by l_2. -/
def kernel (r : Row) (k : ℕ) : Prop :=
  ∃ m : K, c.q^(2*c.p) ≤ ‖m‖ ∧
    ‖value k a.Y f.V - m*(c.α*a.I r)‖ ≤ c.q^(3*c.p) ∧
    ‖f.pi*slope k a.Y f.V - m*(c.β*a.B r)‖ ≤ c.q^(3*c.p)

lemma compareDeep (v : K) (mv : v ∈ c.U) (uv : ‖v‖ = 1)
    (heat : ‖f.V-v‖ < c.q^(c.p+1)) (deep : ‖a.Q‖ ≤ c.q^5)
    {F : K → K → K} (stable : Stable c F) :
    ‖F a.Y f.V‖ = 1 ∨ ‖F a.Y f.V‖ < c.q^(c.p+1) := by
  have hp := c.large
  let R := max (c.q^(3*c.p)) ‖f.V-v‖
  have low : c.q^(3*c.p) ≤ R := le_max_left _ _
  have near : ‖f.V-v‖ ≤ R := le_max_right _ _
  have high : R < c.q^(c.p+1) := max_lt (decrease c (by omega)) heat
  have loc : ‖a.Y-f.C^c.p*v^2‖ ≤ R := by
    apply closeChain ((a.deepCoordinate deep).trans low)
    rw [← mul_sub]
    exact leftBound (powBound f.Cint c.p) (sqChange f.normV uv near)
  have result := stable.dichotomy a.Yint f.normV.le (leftBound (powBound f.Cint c.p)
    (powBound uv.le 2)) uv.le (c.U.mul_mem (c.U.pow_mem f.Cmem _) (c.U.pow_mem mv 2))
    mv low (high.trans (c.small (by omega))) loc near
  exact result.imp_right (fun h => h.trans_lt high)

end Point

lemma pivotSize (c : Chart K) {m t x : K} (hm : c.q^(2*c.p) ≤ ‖m‖)
    (ht : c.q ≤ ‖t‖ ∧ ‖t‖ ≤ 1) (e : ‖x-m*t‖ ≤ c.q^(3*c.p)) :
    ‖m‖*c.q ≤ ‖x‖ ∧ ‖x‖ ≤ ‖m‖ := by
  have hp := c.large
  have lo := mul_le_mul_of_nonneg_left ht.1 (norm_nonneg m)
  have strict : c.q^(3*c.p) < ‖m*t‖ := by
    rw [norm_mul]
    refine (decrease c (by omega : 2*c.p+1 < 3*c.p)).trans_le ?_
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right hm c.pos.le).trans lo
  rw [closeNorm (e.trans_lt strict), norm_mul]
  exact ⟨lo, mul_le_of_le_one_right (norm_nonneg m) ht.2⟩

/-- Section 7. The unramified heat comes from the OTHER site. The
only data about this site's quotient jets are undivided data. -/
theorem noDeepPole {a : Point f} {r : Row} {k : ℕ} (h : a.kernel r k)
    {v : K} (mv : v ∈ c.U) (uv : ‖v‖ = 1)
    (heat : ‖f.V-v‖ < c.q^(c.p+1)) :
    c.q^5 < ‖a.Q‖ := by
  by_contra! deep
  obtain ⟨m, hm, e, d⟩ := h
  have hp := c.large
  have ve := pivotSize c hm (a.iBounds r) e
  have sd := pivotSize c hm (a.bBounds r) d
  rw [norm_mul, f.piNorm] at sd
  have sunit : ‖slope k a.Y f.V‖ = 1 := by
    rcases a.compareDeep v mv uv heat deep (slopeStable c k) with unit | tiny
    · exact unit
    have lower := (mul_le_mul_of_nonneg_right hm c.pos.le).trans sd.1
    have upper := mul_lt_mul_of_pos_left tiny (pow_pos c.pos c.p)
    have wrong := lower.trans_lt upper
    rw [← pow_succ, ← pow_add] at wrong
    rw [show 2*c.p+1 = c.p+(c.p+1) by omega] at wrong
    exact False.elim ((lt_irrefl _) wrong)
  rw [sunit, mul_one] at sd
  have mid : c.q^(c.p+1) ≤ ‖value k a.Y f.V‖ := by
    rw [pow_succ]
    exact (mul_le_mul_of_nonneg_right sd.2 c.pos.le).trans ve.1
  have upper : ‖value k a.Y f.V‖ < 1 := by
    apply lt_of_mul_lt_mul_right _ c.pos.le
    rw [one_mul]
    refine (mul_le_mul_of_nonneg_right ve.2 c.pos.le).trans_lt (sd.1.trans_lt ?_)
    simpa only [pow_one] using decrease c (by omega : 1 < c.p)
  rcases a.compareDeep v mv uv heat deep (valueStable c k) with unit | tiny
  · exact upper.ne unit
  · exact tiny.not_ge mid

omit [IsUltrametricDist K] in
lemma poleNonzero {a : Point f} (bound : c.q^5 < ‖a.Q‖) : a.Q ≠ 0 :=
  norm_pos_iff.mp ((pow_pos c.pos 5).trans bound)

end CubicHeat.LiftBridge
end
section

/-! Transferring the two corrections in (5) to the common reference
in (7). No equality of the two unramified heats is required. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {c : Chart K} {f : Frame c} {a b : Point f} {r : Row}

namespace Point
variable (a : Point f)
noncomputable def R (r : Row) : K := c.β*a.B r / a.Q
noncomputable def psi (r : Row) : K := 2*c.α*a.I r / a.Q - (a.R r)^2

/-- The uniform consequences of (5) at a controlled point. The weak
bounds suffice even for the anchor, where Q has order less than four. -/
structure Expansion (r : Row) (y v : K) : Prop where
  my : y ∈ c.U
  mv : v ∈ c.U
  loc : ‖a.Y - (y + f.pi*a.R r)‖ ≤ c.q^(2*c.p-10)
  heat : ‖f.V - (v + f.pi^2*a.psi r)‖ ≤ c.q^(3*c.p-15)

/-- In particular, no conclusion is assumed at Q=0. -/
def controlled (r : Row) : Prop :=
  c.q^5 < ‖a.Q‖ → ∃ y v, a.Expansion r y v

lemma psiSize (r : Row) (ne : a.Q ≠ 0) :
    ‖a.Q‖^2 * ‖a.psi r‖ ≤ 1 := by
  have id : a.Q^2*a.psi r = 2*(c.α*a.I r)*a.Q - (c.β*a.B r)^2 := by
    unfold psi R
    field_simp
  rw [← norm_pow, ← norm_mul, id]
  exact subBound (leftBound (leftBound c.two.le (a.iBounds r).2)
      (a.Qint.trans (c.small (by decide)).le))
    (powBound (a.bBounds r).2 2)

end Point

namespace Point.Expansion
variable {y v : K}

/-- At m=4 this supplies the unramified heat for the other point's
undivided test; at m=5 it permits comparison of the two centers. -/
lemma heatNear (e : a.Expansion r y v) {m : ℕ} (hm : m ≤ 5)
    (bound : c.q^m < ‖a.Q‖) :
    ‖f.V-v‖ ≤ c.q^(2*c.p-2*m) := by
  have hp := c.large
  have ne := poleNonzero ((c.drop hm).trans_lt bound)
  have h₁ : c.q^(2*m) * ‖a.psi r‖ ≤ 1 := by
    rw [Nat.mul_comm 2 m, pow_mul]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_nonneg c.pos.le _) bound.le 2)
      (norm_nonneg _)).trans (a.psiSize r ne)
  have h₂ : ‖f.pi^2*a.psi r‖ ≤ c.q^(2*c.p-2*m) := by
    rw [norm_mul, norm_pow, f.piNorm, ← pow_mul]
    have ep := pow_add c.q (2*c.p-2*m) (2*m)
    rw [show 2*c.p-2*m+2*m = c.p*2 by omega] at ep
    rw [ep, mul_assoc]
    exact mul_le_of_le_one_right (pow_nonneg c.pos.le _) h₁
  convert addBound (e.heat.trans (c.drop (by omega : 2*c.p-2*m ≤ 3*c.p-15))) h₂ using 2
  ring

lemma unit (e : a.Expansion r y v) (h : c.q^5 < ‖a.Q‖) : ‖v‖ = 1 := by
  have hp := c.large
  apply closeUnit f.normV (c.small (by omega : 0 < 2*c.p-2*5))
  rw [norm_sub_rev]
  exact e.heatNear le_rfl h

/-- Compare the heat corrections in (5) with their actual centers.
Distinct lifts above equal residues are permitted. -/
theorem psiNear {Y V : K} (e : a.Expansion r y v) (d : b.Expansion r Y V)
    (ha : c.q^5 < ‖a.Q‖) (hb : c.q^5 < ‖b.Q‖) :
    ‖a.psi r-b.psi r‖ ≤ c.q^(c.p-15) := by
  have hp := c.large
  have h : ‖v-V‖ ≤ c.q^(2*c.p-2*5) := by
    convert subBound (d.heatNear le_rfl hb) (e.heatNear le_rfl ha) using 2
    ring
  have g := c.gap _ (c.U.sub_mem e.mv d.mv) (h.trans_lt (c.small (by omega)))
  rw [c.charNorm] at g
  have H : ‖f.pi^2*(a.psi r-b.psi r)‖ ≤ c.q^(3*c.p-15) := by
    convert subBound (subBound d.heat e.heat)
      (g.trans (c.drop (by omega : 3*c.p-15 ≤ 3*c.p))) using 2
    ring
  rw [norm_mul, norm_pow, f.piNorm, ← pow_mul,
    show 3*c.p-15 = c.p*2+(c.p-15) by omega, pow_add] at H
  exact le_of_mul_le_mul_left H (pow_pos c.pos _)

end Point.Expansion

noncomputable def xi (f : Frame c) (y v : K) : K := f.C^c.p - y/v^2

omit [IsUltrametricDist K] in
lemma xiMem {v y : K} (my : y ∈ c.U) (mv : v ∈ c.U) :
    xi f y v ∈ c.U :=
  c.U.sub_mem (c.U.pow_mem f.Cmem c.p) (c.U.div_mem my (c.U.pow_mem mv 2))

/-- Equation (7) with any common unit anchor satisfying the heat estimate,
not necessarily this location's own heat center. -/
theorem equationSeven {v y w : K} (e : a.Expansion r y w)
    (unit : ‖v‖ = 1) (anchor : ‖f.V-v‖ ≤ c.q^(2*c.p-10)) :
    ‖a.z^c.p - (xi f y v - f.pi/v^2 * a.R r)‖ ≤ c.q^(2*c.p-10) := by
  have hp := c.large
  have hv := unitNe unit
  have hV := unitNe f.normV
  have diff : ‖a.Y/f.V^2-a.Y/v^2‖ ≤ c.q^(2*c.p-10) := by
    have h : ‖v^2-f.V^2‖ ≤ c.q^(2*c.p-10) := by
      rw [norm_sub_rev]
      exact sqChange f.normV unit anchor
    have id : a.Y/f.V^2-a.Y/v^2 = a.Y*(v^2-f.V^2)/(f.V^2*v^2) := by
      field_simp
    rw [id, norm_div, norm_mul (f.V^2), norm_pow, f.normV, norm_pow, unit,
      one_pow, one_mul, div_one]
    exact leftBound a.Yint h
  have corr : ‖a.Y/v^2 - (y/v^2 + f.pi/v^2*a.R r)‖ ≤ c.q^(2*c.p-10) := by
    rw [show a.Y/v^2 - (y/v^2 + f.pi/v^2*a.R r) =
        (a.Y-(y+f.pi*a.R r))/v^2 by field_simp, norm_div, norm_pow, unit,
        one_pow, div_one]
    exact e.loc
  have base := a.frobeniusCoordinate.trans (c.drop (by omega : 2*c.p-10 ≤ 3*c.p))
  convert subBound base (closeChain diff corr) using 2
  unfold xi
  ring

end CubicHeat.LiftBridge
end
section

/-! Choose the anchor only after finding a controlled site. All of
L2's small-denominator and variation hypotheses are derived here. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {c : Chart K} {f : Frame c} {a b : Point f} {r : Row} {k : ℕ}

/-- Raw spatial separation, DQ a unit, and DP = O_2. -/
structure Separated (a b : Point f) : Prop where
  sep : c.q^4 < ‖a.x-b.x‖
  same : ‖a.Q-b.Q‖ = ‖a.x-b.x‖
  dp : ‖a.P-b.P‖ ≤ c.q^2 * ‖a.x-b.x‖

namespace Separated

omit [IsUltrametricDist K] in
lemma swap (s : Separated a b) : Separated b a where
  sep := by rw [norm_sub_rev]; exact s.sep
  same := by rw [norm_sub_rev, s.same, norm_sub_rev]
  dp := by rw [norm_sub_rev, norm_sub_rev b.x a.x]; exact s.dp

/-- Only b has to offer the conditional expansion to certify a.
When a is potentially deep, b is automatically a valid anchor. -/
theorem floor (s : Separated a b) (ka : a.kernel r k) (cb : b.controlled r) :
    c.q^5 < ‖a.Q‖ := by
  by_cases good : c.q^4 < ‖a.Q‖
  · exact (c.drop (by decide : 4 ≤ 5)).trans_lt good
  have strong : c.q^4 < ‖b.Q‖ := by
    by_contra! low
    have bad := subBound (not_lt.mp good) low
    rw [s.same] at bad
    exact s.sep.not_ge bad
  have hb := (c.drop (by decide : 4 ≤ 5)).trans_lt strong
  obtain ⟨y,v,e⟩ := cb hb
  have hp := c.large
  exact noDeepPole ka e.mv (e.unit hb) ((e.heatNear (by decide : 4 ≤ 5) strong).trans_lt
    (decrease c (by omega : c.p+1 < 2*c.p-2*4)))

theorem both (s : Separated a b) (ka : a.kernel r k) (kb : b.kernel r k)
    (ca : a.controlled r) (cb : b.controlled r) :
    (c.q^5 < ‖a.Q‖ ∧ a.Q ≠ 0) ∧ (c.q^5 < ‖b.Q‖ ∧ b.Q ≠ 0) := by
  have ha := s.floor ka cb
  have hb := s.swap.floor kb ca
  exact ⟨⟨ha, poleNonzero ha⟩, ⟨hb, poleNonzero hb⟩⟩

omit [IsUltrametricDist K] in
lemma zGap (s : Separated a b) : c.q^2 < ‖a.z-b.z‖ := by
  rw [Point.z, Point.z, ← sub_div, norm_div, norm_pow, c.uNorm, s.same,
    lt_div_iff₀ (pow_pos c.pos _), ← pow_add]
  exact s.sep

omit [IsUltrametricDist K] in
lemma slope (s : Separated a b) :
    ‖(a.H-b.H)/(a.z-b.z)‖ ≤ c.q^3 := by
  have hu := c.une
  have hx := (pow_pos c.pos _).trans s.sep
  have e : (a.H-b.H)/(a.z-b.z) = c.u*(a.P-b.P)/(a.Q-b.Q) := by
    unfold Point.H Point.z
    rw [← sub_div, ← sub_div, div_div_div_comm]
    rw [show c.u/c.u^2 = c.u⁻¹ by field_simp]
    simp only [div_eq_mul_inv, inv_inv]
    ring
  rw [e, norm_div, norm_mul, c.uNorm, s.same, div_le_iff₀ hx,
    show c.q^3 = c.q*c.q^2 from pow_succ' c.q 2, mul_assoc]
  exact mul_le_mul_of_nonneg_left s.dp c.pos.le

end Separated

/-- The common scale is formed here, not assumed to be correct in
the initial chart. -/
noncomputable def rebase (f : Frame c) (v : K) (hv : ‖v‖ = 1) : Chart K :=
  { c with scale := f.pi/v^2
           scaleNorm := by rw [norm_div, norm_pow, hv, one_pow, div_one, f.piNorm] }

noncomputable def build (a : Point f) (ok : c.q^5 < ‖a.Q‖)
    {y v : K} (my : y ∈ c.U) (mv : v ∈ c.U) (hv : ‖v‖ = 1) :
    Site (rebase f v hv) where
  z := a.z
  H := a.H
  X := xi f y v
  floor := by
    change c.q^3 < ‖a.Q/c.u^2‖
    rw [norm_div, norm_pow, c.uNorm, lt_div_iff₀ (pow_pos c.pos _), ← pow_add]
    exact ok
  integral := a.zInt
  near := a.Hnear
  memX := xiMem my mv

/-- Connect the actual Q denominator to the expressions used in L2. -/
lemma substitutions (a : Point f) (ok : c.q^5 < ‖a.Q‖)
    {y v : K} (my : y ∈ c.U) (mv : v ∈ c.U) (hv : ‖v‖ = 1) :
    let A := build a ok my mv hv
    (A.R₁ = a.R .first ∧ A.Ψ₁ = a.psi .first) ∧
    (A.R₂ = a.R .second ∧ A.Ψ₂ = a.psi .second) := by
  let A := build a ok my mv hv
  have hu := c.une
  have hQ := poleNonzero ok
  have h₁ : A.R₁ = a.R .first := by
    change c.β/(c.u^2*(a.Q/c.u^2)) = c.β*1/a.Q
    field_simp
  have h₂ : A.R₂ = a.R .second := by
    change c.β*(a.P/c.u)/(c.u*(a.Q/c.u^2)) = c.β*a.P/a.Q
    field_simp
  refine ⟨⟨h₁, ?_⟩, ⟨h₂, ?_⟩⟩
  · change 2*c.α*(a.P/c.u)/(c.u*(a.Q/c.u^2))-A.R₁^2 =
      2*c.α*a.P/a.Q-(a.R .first)^2
    rw [h₁]
    field_simp
  · change 2*c.α/(c.u^2*(a.Q/c.u^2))-A.R₂^2 =
      2*c.α*1/a.Q-(a.R .second)^2
    rw [h₂]
    field_simp

/-- Sections 7-9. The two undivided inputs at (3) and the two
conditional expansions from (5) do not coexist for either pole row. -/
theorem noSingularPair (s : Separated a b) (ka : a.kernel r k) (kb : b.kernel r k)
    (ca : a.controlled r) (cb : b.controlled r) : False := by
  obtain ⟨⟨ha,_⟩, ⟨hb,_⟩⟩ := s.both ka kb ca cb
  obtain ⟨ya,v,ea⟩ := ca ha
  obtain ⟨yb,w,eb⟩ := cb hb
  have hv := ea.unit ha
  have anchor := ea.heatNear le_rfl ha
  have ax := equationSeven ea hv anchor
  have bx := equationSeven eb hv anchor
  have heat := ea.psiNear eb ha hb
  let A := build a ha ea.my ea.mv hv
  let B := build b hb eb.my ea.mv hv
  have ab : Pair A B := ⟨s.zGap, s.slope⟩
  have sa := substitutions a ha ea.my ea.mv hv
  have sb := substitutions b hb eb.my ea.mv hv
  have fitA : A.fits (a.R r) := ax
  have fitB : B.fits (b.R r) := bx
  cases r with
  | first =>
    apply ab.firstImpossible
    · rw [show A.R₁ = a.R .first from sa.1.1]; exact fitA
    · rw [show B.R₁ = b.R .first from sb.1.1]; exact fitB
    · rw [show A.Ψ₁ = a.psi .first from sa.1.2, show B.Ψ₁ = b.psi .first from sb.1.2]
      exact heat
  | second =>
    apply ab.secondImpossible
    · rw [show A.R₂ = a.R .second from sa.2.1]; exact fitA
    · rw [show B.R₂ = b.R .second from sb.2.1]; exact fitB
    · rw [show A.Ψ₂ = a.psi .second from sa.2.2, show B.Ψ₂ = b.psi .second from sb.2.2]
      exact heat

end CubicHeat.LiftBridge

/-! A conditional endpoint witness for the isolated two-row lemma.
The existence of the indicated p-adic parameters is explained in
the proof map. No claim about a third row or a second contact. -/
namespace CubicHeat.LiftBridge
open CubicHeat.Lift CubicHeat.Poles
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

theorem endpoint (f : Frame c) (hC : f.C = 1) (ha : c.α = 1) (hb : c.β = 1)
    (six : ‖(6:K)‖ = 1) (link : 6*(f.V+1) = 2*(f.pi*c.u)) :
    ‖f.V-(-1)‖ = c.q^(c.p+1) ∧
    ∃ a : Point f, a.Q = 0 ∧ a.kernel .first 2 := by
  have hp := c.large
  have off : ‖f.V+1‖ = c.q^(c.p+1) := by
    rw [← unitStrip (y := f.V+1) six, link, unitStrip c.two,
      norm_mul, f.piNorm, c.uNorm, pow_succ]
  refine ⟨by rw [sub_neg_eq_add, off], ?_⟩
  let P := c.u * (f.V^2-f.V+1) / (6*f.V)
  have n6 := unitNe six
  have n2 := unitNe c.two
  have nv := unitNe f.normV
  have near : ‖P - (-(1:K)/2)*c.u‖ ≤ c.q^4 := by
    have e : P - (-(1:K)/2)*c.u = c.u*(f.V+1)^2/(6*f.V) := by
      unfold P
      field_simp
      ring
    rw [e, norm_div, norm_mul, norm_pow, off, norm_mul, six, f.normV,
      one_mul, div_one, c.uNorm, ← pow_mul, ← pow_succ']
    exact c.drop (by omega)
  let a : Point f := {
    x := c.u^2, P := P, Q := 0
    small := by rw [norm_pow, c.uNorm]
    Pjet := near
    Qjet := by simp only [hC, one_mul, sub_self, norm_zero]; exact pow_nonneg c.pos.le _
  }
  have y : a.Y = f.V^2 := by
    change (c.u^2)^c.p/f.pi^2 = (-(c.u^c.p)/f.pi)^2
    rw [div_pow, neg_sq, ← pow_mul, Nat.mul_comm 2 c.p, pow_mul]
  have id : 2*f.pi*f.V^2*P = f.V^2*f.V^2 + f.V := by
    calc
      _ = (2*(f.pi*c.u))*f.V^2*(f.V^2-f.V+1)/(6*f.V) := by
        unfold P
        ring
      _ = _ := by
        rw [← link]
        field_simp
        ring
  refine ⟨a, rfl, 2*f.pi*f.V^2, ?_, ?_, ?_⟩
  · rw [norm_mul, norm_mul, norm_pow, f.normV, c.two, f.piNorm,
      one_mul, one_pow, mul_one]
    exact c.drop (by omega)
  · rw [y, ha, one_mul]
    change ‖f.V^2*f.V^2 + f.V - 2*f.pi*f.V^2*P‖ ≤ _
    rw [id, sub_self, norm_zero]
    exact pow_nonneg c.pos.le _
  · rw [y, hb, one_mul]
    have eq : f.pi*slope 2 (f.V^2) f.V = 2*f.pi*f.V^2*a.B .first := by
      simp only [slope, appell, Point.B, Nat.cast_ofNat, Nat.reduceSub]
      ring
    rw [eq, sub_self, norm_zero]
    exact pow_nonneg c.pos.le _

end CubicHeat.LiftBridge
end
section

/-! The primitive quotient jet. No assumption that the second derivative is a unit. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

noncomputable def curvature (k : ℕ) (x y : K) := (k:K)*slope (k-1) x y

lemma curvatureStable (c : Chart K) (k : ℕ) : Stable c (curvature k) :=
  (Stable.nat c k).mul (slopeStable c (k-1))

lemma natUnit {i : ℕ} (hi : 0 < i) (hp : i < c.p) : ‖(i : K)‖ = 1 := by
  have nd : ¬ c.p ∣ i := fun h => hp.not_ge (Nat.le_of_dvd hi h)
  have e := Nat.gcd_eq_gcd_ab c.p i
  rw [(c.prime.coprime_iff_not_dvd.mpr nd).gcd_eq_one] at e
  have eqK := congrArg (fun z : ℤ => (z : K)) e
  dsimp at eqK
  push_cast at eqK
  have small : ‖(c.p : K)‖ < 1 := c.charNorm.trans_lt (c.small (by omega))
  have hx := IsUltrametricDist.norm_intCast_le_one K (Nat.gcdA c.p i)
  have hy := IsUltrametricDist.norm_intCast_le_one K (Nat.gcdB c.p i)
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one K _) ?_
  have h := IsUltrametricDist.norm_add_le_max ((c.p : K)*(Nat.gcdA c.p i : K))
    ((i : K)*(Nat.gcdB c.p i : K))
  rw [← eqK, norm_one, norm_mul, norm_mul] at h
  exact (le_max_iff.mp h).resolve_left
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt small).not_ge |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)

lemma backwards {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {R : ℝ}
    (n : ℕ) (hn : n+2 < c.p)
    (h₀ : ‖appell x y n‖ ≤ R) (h₁ : ‖appell x y (n+1)‖ ≤ R)
    (h₂ : ‖appell x y (n+2)‖ ≤ R) : 1 ≤ R := by
  induction n with
  | zero => simpa only [appell, norm_one] using h₀
  | succ n ih =>
    have hA := natUnit (by omega : 0 < n+2) (by omega : n+2 < c.p)
    have hB := natUnit (by omega : 0 < n+1) (by omega : n+1 < c.p)
    have low := subBound h₂ (addBound (leftBound hx h₁) (leftBound (leftBound hA.le hy) h₀))
    change ‖appell x y (n+3) - _‖ ≤ R at low
    rw [appell, add_sub_cancel_left, norm_mul, norm_mul, hA, hB, one_mul, one_mul] at low
    exact ih (by omega) low h₀ h₁

theorem unitJet {x y : K} (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    {k : ℕ} (two : 2 ≤ k) (hp : k < c.p) :
    ‖value k x y‖ = 1 ∨ ‖slope k x y‖ = 1 ∨ ‖curvature k x y‖ = 1 := by
  have hc := (valueStable c k).integral hx hy
  have hs := (slopeStable c k).integral hx hy
  have hj := (curvatureStable c k).integral hx hy
  by_contra! bad
  let R := max ‖value k x y‖ (max ‖slope k x y‖ ‖curvature k x y‖)
  have top : R < 1 := max_lt (hc.lt_of_ne bad.1)
    (max_lt (hs.lt_of_ne bad.2.1) (hj.lt_of_ne bad.2.2))
  have A : ‖value k x y‖ ≤ R := le_max_left _ _
  have B : ‖slope k x y‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
  have D : ‖curvature k x y‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
  have hA := natUnit (by omega) hp
  have hB := natUnit (by omega : 0 < k-1) (by omega : k-1 < c.p)
  rw [slope, unitStrip hA] at B
  rw [curvature, unitStrip hA, slope, unitStrip hB] at D
  apply top.not_ge
  apply backwards (c := c) hx hy (k-2) (by omega)
  · exact D
  · rwa [show k-2+1 = k-1 by omega]
  · rw [Nat.sub_add_cancel two]
    exact A

end CubicHeat.Contact
end
section

/-! Weighted Taylor estimates from the recurrence. Keep twice the
value error so no division is needed. The heat and squared spatial
increments have the same coefficient. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

omit [IsUltrametricDist K] in
lemma valueStep (j : ℕ) (x y : K) :
    value (j+1) x y = x*value j x y + y*slope j x y + curvature j x y := by
  match j with
  | 0 | 1 | n+2 =>
    simp only [value, slope, curvature, Nat.reduceSub, appell]
    push_cast
    ring

omit [IsUltrametricDist K] in
lemma valueRec (j : ℕ) (x y : K) :
    value (j+3) x y = x*value (j+2) x y +
      ((j:K)+2)*y*value (j+1) x y + ((j:K)+2)*(j+1)*value j x y := by
  simp only [value, appell]
  push_cast
  ring

omit [IsUltrametricDist K] in
lemma slopeRec (j : ℕ) (x y : K) :
    slope (j+3) x y = value (j+2) x y + x*slope (j+2) x y +
      ((j:K)+2)*y*slope (j+1) x y + ((j:K)+2)*(j+1)*slope j x y := by
  have aux : value (j+2) x y = x*value (j+1) x y +
      ((j:K)+1)*y*value j x y + ((j:K)+1)*slope j x y := by
    rw [valueStep (j+1)]
    simp only [slope, curvature, Nat.add_sub_cancel, value]
    push_cast
    ring
  change (((j+3:ℕ):K))*value (j+2) x y = _
  rw [aux]
  simp only [value, slope, Nat.add_sub_cancel]
  push_cast
  ring

omit [IsUltrametricDist K] in
lemma curvatureRec (j : ℕ) (x y : K) :
    curvature (j+3) x y = 2*slope (j+2) x y + x*curvature (j+2) x y +
      ((j:K)+2)*y*curvature (j+1) x y + ((j:K)+2)*(j+1)*curvature j x y := by
  have a : slope (j+2) x y = ((j:K)+2)*value (j+1) x y := by
    simp only [slope, value]
    push_cast
    rfl
  rw [curvature, show j+3-1 = j+2 by rfl, a, valueStep j]
  rw [show curvature (j+2) x y = ((j+2:ℕ):K)*slope (j+1) x y by rfl,
    show curvature (j+1) x y = ((j+1:ℕ):K)*slope j x y by rfl]
  have b : slope (j+1) x y = ((j:K)+1)*value j x y := by
    simp only [slope, value, Nat.add_sub_cancel]
    push_cast
    rfl
  rw [b]
  push_cast
  ring

noncomputable def rem2 (k : ℕ) (x y h l : K) :=
    2*(value k (x+h) (y+l) - value k x y) -
      2*slope k x y*h - curvature k x y*(h^2+l)

omit [IsUltrametricDist K] in
lemma errorRec (j : ℕ) (x y h l : K) :
    rem2 (j+3) x y h l =
      x*rem2 (j+2) x y h l + ((j:K)+2)*y*rem2 (j+1) x y h l +
      ((j:K)+2)*(j+1)*rem2 j x y h l +
      h*(2*(value (j+2) (x+h) (y+l) - value (j+2) x y - slope (j+2) x y*h)) +
      ((j:K)+2)*2*(l*(value (j+1) (x+h) (y+l) - value (j+1) x y)) := by
  unfold rem2
  have a : slope (j+2) x y = ((j:K)+2)*value (j+1) x y := by
    simp only [slope, value]
    push_cast
    rfl
  rw [valueRec, valueRec j x y, slopeRec, curvatureRec, a]
  ring

omit [IsUltrametricDist K] in
lemma times {a b : K} {R S : ℝ} (ha : ‖a‖ ≤ R) (hb : ‖b‖ ≤ S) :
    ‖a*b‖ ≤ R*S := by
  rw [norm_mul]
  exact mul_le_mul ha hb (norm_nonneg b) ((norm_nonneg _).trans ha)

structure Increment (x y h l : K) (R S : ℝ) : Prop where
  ix : ‖x‖ ≤ 1
  iy : ‖y‖ ≤ 1
  dx : ‖h‖ ≤ R
  dy : ‖l‖ ≤ R
  wt : ‖l‖ ≤ S
  quad : R^2 ≤ S
  small : R ≤ 1

namespace Increment
variable {x y h l : K} {R S : ℝ} (i : Increment x y h l R S)

include i c in
lemma linear (k : ℕ) (e : ‖rem2 k x y h l‖ ≤ R*S) :
    ‖value k (x+h) (y+l) - value k x y - slope k x y*h‖ ≤ S := by
  rw [← unitStrip c.two]
  have q : ‖h^2‖ ≤ S := by
    rw [norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) i.dx 2).trans i.quad
  convert addBound (e.trans (mul_le_of_le_one_left ((norm_nonneg _).trans i.wt) i.small))
    (leftBound ((curvatureStable c k).integral i.ix i.iy) (addBound q i.wt)) using 2
  unfold rem2
  ring

include i c in
theorem taylor (k : ℕ) : ‖rem2 k x y h l‖ ≤ R*S := by
  have nn := mul_nonneg ((norm_nonneg _).trans i.dx) ((norm_nonneg _).trans i.wt)
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 =>
      apply le_trans _ nn
      rw [norm_le_zero_iff]
      simp only [rem2, value, slope, curvature, Nat.reduceSub, appell]
      push_cast
      ring
    | j+3 =>
      have n1 := IsUltrametricDist.norm_natCast_le_one K (j+1)
      have n2 := IsUltrametricDist.norm_natCast_le_one K (j+2)
      push_cast at n1 n2
      have a := ih (j+2) (by omega)
      have b := ih (j+1) (by omega)
      have d := ih j (by omega)
      have lin := i.linear (c:=c) (j+2) a
      have lip := (valueStable c (j+1)).near ((norm_nonneg _).trans i.dx)
        (addBound i.ix (i.dx.trans i.small)) (addBound i.iy (i.dy.trans i.small))
        i.ix i.iy (by simpa using i.dx) (by simpa using i.dy)
      have le := times i.wt lip
      rw [mul_comm S R] at le
      rw [errorRec]
      exact addBound (addBound (addBound (addBound (leftBound i.ix a)
        (leftBound (leftBound n2 i.iy) b)) (leftBound (leftBound n2 n1) d))
        (times i.dx (leftBound c.two.le lin))) (leftBound (leftBound n2 c.two.le) le)

include i c in
theorem slopeTaylor (k : ℕ) :
    ‖slope k (x+h) (y+l) - slope k x y - curvature k x y*h‖ ≤ S := by
  have e := i.linear (c:=c) (k-1) (i.taylor (c:=c) (k-1))
  convert leftBound (IsUltrametricDist.norm_natCast_le_one K k) e using 2
  unfold curvature slope value
  ring

end Increment
end CubicHeat.Contact
end
section

/-! Work backwards from the quotient point (x,y), where the ratios
are known. The displacement (h,l) goes TO the unramified point. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {k : ℕ} {x y h l u t : K} {δ : ℝ}

structure SmallJet (k : ℕ) (x y : K) (δ : ℝ) : Prop where
  ix : ‖x‖ ≤ 1
  iy : ‖y‖ ≤ 1
  unit : ‖curvature k x y‖ = 1
  val : ‖value k x y‖ ≤ δ^2
  sl : ‖slope k x y‖ ≤ δ
  lt : δ < 1

omit [IsUltrametricDist K] in
lemma sqLe {r : ℝ} (p : 0 ≤ r) (s : r ≤ 1) : r^2 ≤ r := by
  rw [sq]
  exact mul_le_of_le_one_left p s

namespace SmallJet
variable (a : SmallJet k x y δ)

include a c in
lemma heatStep {N : ℝ} (hn : N ≤ 1) (lo : δ ≤ N)
    (hx : ‖h‖ ≤ N) (hy : ‖l‖ ≤ N) (v : ‖value k (x+h) (y+l)‖ ≤ δ^2) :
    ‖l‖ ≤ N^2 := by
  have n := (norm_nonneg _).trans hx
  have d := (norm_nonneg _).trans a.sl
  have i : Increment x y h l N N := ⟨a.ix,a.iy,hx,hy,hy,sqLe n hn,hn⟩
  have e := i.taylor (c:=c) k
  rw [← sq] at e
  have e₁ := (subBound v a.val).trans (pow_le_pow_left₀ d lo 2)
  have e₂ := times (a.sl.trans lo) hx
  rw [← sq] at e₂
  have e₃ : ‖h^2‖ ≤ N^2 := by
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  rw [← unitStrip a.unit]
  convert subBound (subBound (subBound (leftBound c.two.le e₁) (leftBound c.two.le e₂))
    (leftBound a.unit.le e₃)) e using 2
  unfold rem2
  ring

include a c in
theorem localize (hx : ‖h‖ < 1) (hy : ‖l‖ < 1)
    (v : ‖value k (x+h) (y+l)‖ ≤ δ^2) (s : ‖slope k (x+h) (y+l)‖ ≤ δ) :
    ‖h‖ ≤ δ ∧ ‖l‖ ≤ δ^2 := by
  let N := max δ (max ‖h‖ ‖l‖)
  have lo : δ ≤ N := le_max_left _ _
  have xN : ‖h‖ ≤ N := (le_max_left _ _).trans (le_max_right _ _)
  have yN : ‖l‖ ≤ N := (le_max_right _ _).trans (le_max_right _ _)
  have hn : N < 1 := max_lt a.lt (max_lt hx hy)
  have heat := a.heatStep (c:=c) hn.le lo xN yN v
  have i : Increment x y h l N (N^2) := ⟨a.ix,a.iy,xN,yN,heat,le_rfl,hn.le⟩
  have loc : ‖h‖ ≤ max δ (N^2) := by
    rw [← unitStrip a.unit]
    convert subBound ((subBound s a.sl).trans (le_max_left δ (N^2)))
      ((i.slopeTaylor (c:=c) k).trans (le_max_right δ (N^2))) using 2
    ring
  have bound : N ≤ max δ (N^2) :=
    max_le (le_max_left _ _) (max_le loc (heat.trans (le_max_right _ _)))
  have top : N ≤ δ := by
    by_contra! tooBig
    have pos := ((norm_nonneg _).trans a.sl).trans_lt tooBig
    have strict : N^2 < N := by rw [sq]; exact mul_lt_of_lt_one_right pos hn
    exact bound.not_gt (max_lt tooBig strict)
  exact ⟨xN.trans top, heat.trans (pow_le_pow_left₀ ((norm_nonneg _).trans xN) top 2)⟩

/- The two cancellations with their actual radii. The centre may
be approximate to the indicated orders; exact zeros are not needed. -/
include a c in
theorem refineAt (hx : ‖h‖ < 1) (hy : ‖l‖ < 1)
    (v : ‖value k (x+h) (y+l)‖ ≤ δ^3) (s : ‖slope k (x+h) (y+l)‖ ≤ δ^2)
    (ev : ‖value k x y - t*curvature k x y‖ ≤ δ^3)
    (es : ‖slope k x y - u*curvature k x y‖ ≤ δ^2) :
    ‖h+u‖ ≤ δ^2 ∧ ‖l+(2*t-u^2)‖ ≤ δ^3 := by
  have d := (norm_nonneg _).trans a.sl
  have d₂ := sqLe d a.lt.le
  have d₃ : δ^3 ≤ δ^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) a.lt.le
  obtain ⟨lh, ll⟩ := a.localize (c:=c) hx hy (v.trans d₃) (s.trans d₂)
  have i : Increment x y h l δ (δ^2) := ⟨a.ix,a.iy,lh,ll.trans d₂,ll,le_rfl,a.lt.le⟩
  have loc : ‖h+u‖ ≤ δ^2 := by
    rw [← unitStrip a.unit]
    convert subBound (subBound s es) (i.slopeTaylor (c:=c) k) using 2
    ring
  refine ⟨loc, ?_⟩
  have err := i.taylor (c:=c) k
  rw [← pow_succ'] at err
  have prod := times es lh
  rw [← pow_succ] at prod
  have sqe : ‖(h+u)^2‖ ≤ δ^3 := by
    rw [norm_pow]
    refine (pow_le_pow_left₀ (norm_nonneg _) loc 2).trans ?_
    rw [← pow_mul]
    exact pow_le_pow_of_le_one d a.lt.le (by decide)
  rw [← unitStrip a.unit]
  convert subBound (subBound (subBound (leftBound c.two.le (subBound v ev)) err)
    (leftBound c.two.le prod)) (leftBound a.unit.le sqe) using 2
  unfold rem2
  ring

end SmallJet
end CubicHeat.Contact
end
section

/-! Lift the ordered residue contact, not just its heat. Correct
the value by a heat move, then the slope by a spatial move. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

open Filter Topology
variable {k : ℕ} {x y : K} {δ : ℝ}

structure Seed (c : Chart K) (k : ℕ) (δ : ℝ) (x y : K) : Prop where
  mx : x ∈ c.U
  my : y ∈ c.U
  ix : ‖x‖ ≤ 1
  iy : ‖y‖ ≤ 1
  unit : ‖curvature k x y‖ = 1
  val : ‖value k x y‖ ≤ δ
  sl : ‖slope k x y‖ ≤ δ

namespace Seed

theorem improve (s : Seed c k δ x y) (lt : δ < 1) :
    ∃ X Y, Seed c k (δ^2) X Y ∧ ‖X-x‖ ≤ δ ∧ ‖Y-y‖ ≤ δ := by
  have d := (norm_nonneg _).trans s.val
  have d₂ := sqLe d lt.le
  let l := -(2*value k x y) / curvature k x y
  let Y := y+l
  have yl : ‖l‖ ≤ δ := by
    unfold l
    rw [norm_div, norm_neg, unitStrip c.two, s.unit, div_one]
    exact s.val
  have eq : ‖Y-y‖ ≤ δ := by simpa only [Y,add_sub_cancel_left] using yl
  have iy : ‖Y‖ ≤ 1 := addBound s.iy (yl.trans lt.le)
  have my : Y ∈ c.U := c.U.add_mem s.my (c.U.div_mem (c.U.neg_mem (c.U.mul_mem
    (by simp) ((valueStable c k).maps s.mx s.my)))
    ((curvatureStable c k).maps s.mx s.my))
  have z : ‖x-x‖ ≤ δ := by simpa using d
  have jy := closeUnit s.unit lt ((curvatureStable c k).near d s.ix iy s.ix s.iy z eq)
  have sy : ‖slope k x Y‖ ≤ δ := by
    convert addBound ((slopeStable c k).near d s.ix iy s.ix s.iy z eq) s.sl using 2
    ring
  have v : ‖value k x Y‖ ≤ δ^2 := by
    have i : Increment x y 0 l δ δ :=
      ⟨s.ix,s.iy,by simpa using d,yl,yl,d₂,lt.le⟩
    have err := i.taylor (c:=c) k
    rw [← sq] at err
    rw [← unitStrip c.two]
    convert err using 2
    have ne := unitNe s.unit
    unfold rem2 Y l
    rw [add_zero]
    field_simp
    ring
  let h := -slope k x Y / curvature k x Y
  let X := x+h
  have xh : ‖h‖ ≤ δ := by
    unfold h
    rw [norm_div, norm_neg, jy, div_one]
    exact sy
  have ex : ‖X-x‖ ≤ δ := by simpa only [X,add_sub_cancel_left] using xh
  have ix := addBound s.ix (xh.trans lt.le)
  have mx : X ∈ c.U := c.U.add_mem s.mx (c.U.div_mem
    (c.U.neg_mem ((slopeStable c k).maps s.mx my)) ((curvatureStable c k).maps s.mx my))
  have jx := closeUnit s.unit lt ((curvatureStable c k).near d ix iy s.ix s.iy ex eq)
  have i : Increment x Y h 0 δ (δ^2) :=
    ⟨s.ix,iy,xh,by simpa using d,by simpa using sq_nonneg δ,le_rfl,lt.le⟩
  refine ⟨X,Y,⟨mx,my,ix,iy,jx,?_,?_⟩,ex,eq⟩
  · have lin := i.linear (c:=c) k (i.taylor (c:=c) k)
    rw [add_zero] at lin
    have prod := times sy xh
    rw [← sq] at prod
    convert addBound (addBound lin prod) v using 2
    unfold X
    ring
  · have err := i.slopeTaylor (c:=c) k
    rw [add_zero] at err
    convert err using 2
    have ne := unitNe jy
    unfold X h
    field_simp
    ring


abbrev Level (c : Chart K) (k : ℕ) (δ : ℝ) (n : ℕ) :=
  {z : K × K // Seed c k (δ^(n+1)) z.1 z.2}

lemma advance (d : 0 ≤ δ) (lt : δ < 1) (n : ℕ) (z : Level c k δ n) :
    ∃ w : Level c k δ (n+1), ‖w.val.1-z.val.1‖ ≤ δ^(n+1) ∧
      ‖w.val.2-z.val.2‖ ≤ δ^(n+1) := by
  obtain ⟨X,Y,h,e,g⟩ := z.property.improve (pow_lt_one₀ d lt (by omega))
  have b : (δ^(n+1))^2 ≤ δ^(n+1+1) := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one d lt.le (by omega)
  exact ⟨⟨(X,Y),{ h with val := h.val.trans b, sl := h.sl.trans b }⟩,e,g⟩

lemma path (s : Seed c k δ x y) (lt : δ < 1) :
    ∃ z : ℕ → K × K, z 0 = (x,y) ∧ ∀ n : ℕ,
      Seed c k (δ^(n+1)) (z n).1 (z n).2 ∧
      ‖(z (n+1)).1-(z n).1‖ ≤ δ^(n+1) ∧ ‖(z (n+1)).2-(z n).2‖ ≤ δ^(n+1) := by
  have d := (norm_nonneg _).trans s.val
  let z₀ : Level c k δ 0 := ⟨(x,y),by simpa using s⟩
  let p : ∀ n, Level c k δ n := Nat.rec z₀ (fun n z => (advance d lt n z).choose)
  exact ⟨fun n => (p n).val, rfl, fun n =>
    ⟨(p n).property, (advance d lt n (p n)).choose_spec⟩⟩

lemma limitIn (comp : IsComplete (c.U : Set K)) (d : 0 ≤ δ) (lt : δ < 1)
    (z : ℕ → K) (mz : ∀ n, z n ∈ c.U) (step : ∀ n, ‖z (n+1)-z n‖ ≤ δ^(n+1)) :
    ∃ t ∈ c.U, Tendsto z atTop (𝓝 t) ∧ ‖t-z 0‖ ≤ δ := by
  have cs : CauchySeq z := by
    apply cauchySeq_of_le_geometric δ δ lt
    intro n
    rw [dist_comm, dist_eq_norm, ← pow_succ']
    exact step n
  have mem : (c.U : Set K) ∈ Filter.map z atTop := by
    change ∀ᶠ n in atTop, z n ∈ c.U
    exact Eventually.of_forall mz
  obtain ⟨t,m,h⟩ := comp _ cs (le_principal_iff.mpr mem)
  have ht : Tendsto z atTop (𝓝 t) := h
  refine ⟨t,m,ht,le_of_tendsto (ht.sub tendsto_const_nhds).norm (Eventually.of_forall ?_)⟩
  intro n
  change ‖z n-z 0‖ ≤ δ
  induction n with
  | zero => simpa using d
  | succ n ih =>
    exact closeChain ((step n).trans (by
      rw [pow_succ]
      exact mul_le_of_le_one_left d (pow_le_one₀ d lt.le))) ih

lemma vanish {X Y : ℕ → K} (d : 0 ≤ δ) (lt : δ < 1)
    (hx : Tendsto X atTop (𝓝 x)) (hy : Tendsto Y atTop (𝓝 y))
    (ix : ∀ n, ‖X n‖ ≤ 1) (iy : ∀ n, ‖Y n‖ ≤ 1)
    {F : K → K → K} (stable : Stable c F)
    (small : ∀ n, ‖F (X n) (Y n)‖ ≤ δ^(n+1)) : F x y = 0 := by
  have a := le_of_tendsto hx.norm (Eventually.of_forall ix)
  have b := le_of_tendsto hy.norm (Eventually.of_forall iy)
  by_contra ne
  have pos := norm_pos_iff.mpr ne
  have ps := tendsto_pow_atTop_nhds_zero_of_lt_one d lt
  obtain ⟨n,h₁,h₂,h₃⟩ := ((Metric.tendsto_nhds.mp hx _ pos).and
    ((Metric.tendsto_nhds.mp hy _ pos).and (ps.eventually (gt_mem_nhds pos)))).exists
  rw [dist_comm,dist_eq_norm] at h₁ h₂
  have e := stable.near ((norm_nonneg (x-X n)).trans (le_max_left _ ‖y-Y n‖))
    a b (ix n) (iy n) (le_max_left _ _) (le_max_right _ _)
  have f : ‖F (X n) (Y n)‖ < ‖F x y‖ := (small n).trans_lt (by
    rw [pow_succ]
    exact (mul_le_of_le_one_right (pow_nonneg d _) lt.le).trans_lt h₃)
  have bad := IsUltrametricDist.norm_add_le_max (F x y-F (X n) (Y n)) (F (X n) (Y n))
  rw [sub_add_cancel] at bad
  exact bad.not_gt (max_lt (e.trans_lt (max_lt h₁ h₂)) f)

theorem lift (comp : IsComplete (c.U : Set K)) (s : Seed c k δ x y) (lt : δ < 1) :
    ∃ X Y, Seed c k 0 X Y ∧ ‖X-x‖ ≤ δ ∧ ‖Y-y‖ ≤ δ := by
  obtain ⟨z,init,good⟩ := s.path lt
  have d := (norm_nonneg _).trans s.val
  obtain ⟨X,mx,hx,ax⟩ := limitIn comp d lt (fun n => (z n).1)
    (fun n => (good n).1.mx) (fun n => (good n).2.1)
  obtain ⟨Y,my,hy,ay⟩ := limitIn comp d lt (fun n => (z n).2)
    (fun n => (good n).1.my) (fun n => (good n).2.2)
  simp only [init] at ax ay
  have ix := fun n => (good n).1.ix
  have iy := fun n => (good n).1.iy
  have A := le_of_tendsto hx.norm (Eventually.of_forall ix)
  have B := le_of_tendsto hy.norm (Eventually.of_forall iy)
  have j := closeUnit s.unit lt ((curvatureStable c k).near d A B s.ix s.iy ax ay)
  have v := vanish d lt hx hy ix iy (valueStable c k) (fun n => (good n).1.val)
  have r := vanish d lt hx hy ix iy (slopeStable c k) (fun n => (good n).1.sl)
  exact ⟨X,Y,⟨mx,my,A,B,j,by simp [v],by simp [r]⟩,ax,ay⟩

end Seed
end CubicHeat.Contact
end
section

/-! Equation (3) at any permutation. A = alpha I, B = beta B in
the manuscript; m absorbs 1/l_2. Do not divide before control. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {k : ℕ} {x y π A B W m : K}

structure Rows (k : ℕ) (x y π A B W m : K) : Prop where
  ix : ‖x‖ ≤ 1
  iy : ‖y‖ ≤ 1
  pos : 0 < ‖π‖
  small : ‖π‖ < 1
  ia : ‖A‖ ≤ 1
  ib : ‖B‖ ≤ 1
  iw : ‖W‖ ≤ 1
  eq₀ : ‖value k x y - m*A‖ ≤ ‖π‖^3
  eq₁ : ‖π*slope k x y - m*B‖ ≤ ‖π‖^3
  eq₂ : ‖π^2*curvature k x y - m*W‖ ≤ ‖π‖^3

namespace Rows
variable (a : Rows k x y π A B W m)

include a in
lemma ceiling {X Z : K} (z : ‖Z‖ ≤ 1) (b : ‖π‖^2 ≤ ‖X‖) (e : ‖X-m*Z‖ ≤ ‖π‖^3) :
    ‖π‖^2 ≤ ‖m‖ := by
  have h : ‖π‖^3 < ‖π‖^2 := by
    rw [pow_succ]
    exact mul_lt_of_lt_one_right (pow_pos a.pos _) a.small
  rw [norm_sub_rev] at e
  have t := closeNorm (e.trans_lt (h.trans_le b))
  rw [← t, norm_mul] at b
  exact b.trans (mul_le_of_le_one_right (norm_nonneg _) z)

include a in
theorem multiplier (lo : 2 ≤ k) (hi : k < c.p) : ‖π‖^2 ≤ ‖m‖ := by
  rcases unitJet a.ix a.iy lo hi with h | h | h
  · apply a.ceiling a.ia _ a.eq₀
    rw [h]
    exact pow_le_one₀ a.pos.le a.small.le
  · apply a.ceiling a.ib _ a.eq₁
    rw [norm_mul, h, mul_one]
    exact sqLe a.pos.le a.small.le
  · apply a.ceiling a.iw _ a.eq₂
    rw [norm_mul,norm_pow,h,mul_one]

noncomputable def rad (π W : K) := ‖π‖ / ‖W‖

omit [IsUltrametricDist K] in
lemma radius (a : Rows k x y π A B W m) (ok : ‖π‖ < ‖W‖) :
    0 < rad π W ∧ rad π W < 1 ∧ ‖π‖ ≤ rad π W := by
  have w := a.pos.trans ok
  exact ⟨div_pos a.pos w, (div_lt_one w).mpr ok,
    (le_div_iff₀ w).mpr (mul_le_of_le_one_right a.pos.le a.iw)⟩

include a in
lemma eliminate {X Z : K} (z : ‖Z‖ ≤ 1) (e : ‖X-m*Z‖ ≤ ‖π‖^3)
    (ok : ‖π‖ < ‖W‖) :
    ‖X - π^2*(Z/W)*curvature k x y‖ ≤ ‖π‖^2 * rad π W := by
  have w := a.pos.trans ok
  have nz := norm_pos_iff.mp w
  apply le_of_mul_le_mul_left _ w
  have scale : ‖W‖ * (‖π‖^2 * rad π W) = ‖π‖^3 := by
    unfold rad
    have hw := w.ne'
    field_simp
  rw [← norm_mul, scale]
  have eq : W * (X - π^2*(Z/W)*curvature k x y) =
      W*(X-m*Z) - Z*(π^2*curvature k x y-m*W) := by
    field_simp
    ring
  rw [eq]
  exact subBound (leftBound a.iw e) (leftBound z a.eq₂)

include a in
theorem divide (ok : ‖π‖ < ‖W‖) :
    ‖value k x y - π^2*(A/W)*curvature k x y‖ ≤ ‖π‖^2 * rad π W ∧
    ‖slope k x y - π*(B/W)*curvature k x y‖ ≤ ‖π‖ * rad π W := by
  refine ⟨a.eliminate a.ia a.eq₀ ok,?_⟩
  apply le_of_mul_le_mul_left _ a.pos
  rw [← norm_mul, ← mul_assoc ‖π‖ ‖π‖, ← sq ‖π‖]
  rw [show π*(slope k x y - π*(B/W)*curvature k x y) =
    π*slope k x y - π^2*(B/W)*curvature k x y by ring]
  exact a.eliminate a.ib a.eq₁ ok

include a in
lemma ratios (ok : ‖π‖ < ‖W‖) :
    ‖value k x y - π^2*(A/W)*curvature k x y‖ ≤ (rad π W)^3 ∧
    ‖slope k x y - π*(B/W)*curvature k x y‖ ≤ (rad π W)^2 := by
  obtain ⟨e,g⟩ := a.divide ok
  obtain ⟨d,_,b⟩ := a.radius ok
  rw [pow_succ (rad π W) 2]
  exact ⟨e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ a.pos.le b 2) d.le),
    g.trans (by rw [sq]; exact mul_le_mul_of_nonneg_right b d.le)⟩

include a in
theorem reduce (lo : 2 ≤ k) (hi : k < c.p) (ok : ‖π‖ < ‖W‖) :
    SmallJet k x y (rad π W) := by
  have w := a.pos.trans ok
  obtain ⟨d,lt,b⟩ := a.radius ok
  have j := (curvatureStable c k).integral a.ix a.iy
  obtain ⟨e,g⟩ := a.ratios ok
  have iB : ‖π*(B/W)‖ ≤ rad π W := by
    rw [norm_mul,norm_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right a.pos.le a.ib) w.le
  have iA : ‖π^2*(A/W)‖ ≤ (rad π W)^2 := by
    rw [norm_mul,norm_pow,norm_div,sq ‖π‖,mul_assoc]
    rw [sq]
    apply mul_le_mul b _ (by positivity) d.le
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (mul_le_of_le_one_right a.pos.le a.ia) w.le
  have v : ‖value k x y‖ ≤ (rad π W)^2 := by
    have le : (rad π W)^3 ≤ (rad π W)^2 := by
      rw [pow_succ]
      exact mul_le_of_le_one_right (sq_nonneg _) lt.le
    convert addBound (e.trans le) (leftBound j iA) using 2
    ring
  have s : ‖slope k x y‖ ≤ rad π W := by
    convert addBound (g.trans (sqLe d.le lt.le)) (leftBound j iB) using 2
    ring
  refine ⟨a.ix,a.iy,?_,v,s,lt⟩
  rcases unitJet a.ix a.iy lo hi with h | h | h
  · exact False.elim ((v.trans_lt ((sqLe d.le lt.le).trans_lt lt)).ne h)
  · exact False.elim ((s.trans_lt lt).ne h)
  · exact h

end Rows
end CubicHeat.Contact
end
section

/-! Section 5 and the connection to Sections 7-9. The exact
radius is norm(pi)/norm(W), with no rounding of the order of W. -/
namespace CubicHeat.Contact
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {k : ℕ} {x y x₀ y₀ π A B W m : K} {δ : ℝ}

/-- Only the two residue representatives; no vanishing requirements. -/
structure Reps (c : Chart K) (x y x₀ y₀ : K) : Prop where
  mx : x₀ ∈ c.U
  my : y₀ ∈ c.U
  hx : ‖x₀-x‖ < 1
  hy : ‖y₀-y‖ < 1

/-- Simultaneous vanishing at the ordered lift. -/
def Ordered (c : Chart K) (k : ℕ) (x y : K) (z : K × K) : Prop :=
  Reps c x y z.1 z.2 ∧ value k z.1 z.2 = 0 ∧ slope k z.1 z.2 = 0

/-- Equation (5): alpha I = A and beta times the middle component = B. -/
structure Five (x y π A B W x₀ y₀ : K) : Prop where
  loc : ‖x - (x₀ + π*(B/W))‖ ≤ (Rows.rad π W)^2
  heat : ‖y - (y₀ + π^2*(2*A/W - (B/W)^2))‖ ≤ (Rows.rad π W)^3

theorem seedAt (j : SmallJet k x y δ) (r : Reps c x y x₀ y₀) :
    Seed c k ‖(c.p:K)‖ x₀ y₀ := by
  have ix : ‖x₀‖ ≤ 1 := by
    convert addBound r.hx.le j.ix using 2
    ring
  have iy : ‖y₀‖ ≤ 1 := by
    convert addBound r.hy.le j.iy using 2
    ring
  have near : ∀ {F : K → K → K}, Stable c F → ‖F x₀ y₀ - F x y‖ < 1 :=
    fun s => (s.near ((norm_nonneg _).trans (le_max_left _ ‖y₀-y‖))
      ix iy j.ix j.iy (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt r.hx r.hy)
  have tiny : ∀ {F : K → K → K}, Stable c F → ‖F x y‖ < 1 → ‖F x₀ y₀‖ ≤ ‖(c.p:K)‖ := by
    intro F s h
    apply c.gap _ (s.maps r.mx r.my)
    have u := (IsUltrametricDist.norm_add_le_max (F x₀ y₀-F x y) (F x y)).trans_lt
      (max_lt (near s) h)
    rwa [sub_add_cancel] at u
  have d := (norm_nonneg _).trans j.sl
  exact ⟨r.mx,r.my,ix,iy,closeUnit j.unit (near (curvatureStable c k)) le_rfl,
    tiny (valueStable c k) (j.val.trans_lt ((sqLe d j.lt.le).trans_lt j.lt)),
    tiny (slopeStable c k) (j.sl.trans_lt j.lt)⟩

/-- Uniqueness already holds in the open residue bidisk over the ambient field. -/
theorem uniqueNear (s : Seed c k 0 x y) (hx : ‖x₀-x‖ < 1) (hy : ‖y₀-y‖ < 1)
    (v : value k x₀ y₀ = 0) (b : slope k x₀ y₀ = 0) : x₀ = x ∧ y₀ = y := by
  have j : SmallJet k x y 0 :=
    ⟨s.ix,s.iy,s.unit,by simpa using s.val,s.sl,zero_lt_one⟩
  have h := j.localize (c:=c) hx hy (by simp [v]) (by simp [b])
  simpa [sub_eq_zero] using h

theorem liftOrdered (j : SmallJet k x y δ) (r : Reps c x y x₀ y₀)
    (comp : IsComplete (c.U : Set K)) : ∃! z, Ordered c k x y z := by
  have hp := c.large
  have lt : ‖(c.p:K)‖ < 1 := c.charNorm.trans_lt (c.small (by omega))
  obtain ⟨X,Y,s,u,v⟩ := (seedAt j r).lift comp lt
  have close : ∀ {a b d : K}, ‖a-b‖ < 1 → ‖b-d‖ < 1 → ‖a-d‖ < 1 :=
    fun h g => (closeChain (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt h g)
  have a := close (u.trans_lt lt) r.hx
  have b := close (v.trans_lt lt) r.hy
  refine ⟨(X,Y),⟨⟨s.mx,s.my,a,b⟩,norm_le_zero_iff.mp s.val,norm_le_zero_iff.mp s.sl⟩,?_⟩
  rintro ⟨t,w⟩ ⟨hr,hv,hs⟩
  rw [norm_sub_rev] at a b
  obtain ⟨e,g⟩ := uniqueNear s (close hr.hx a) (close hr.hy b) hv hs
  exact Prod.ext e g

/-- The full precision result for every representative of the residue pair.
The scale hypothesis is equality in the intended chart. -/
theorem fiveForReps (a : Rows k x y π A B W m) (lo : 2 ≤ k) (hi : k < c.p)
    (scale : ‖(c.p:K)‖ ≤ ‖π‖^3) (ok : ‖π‖ < ‖W‖) (r : Reps c x y x₀ y₀) :
    Five x y π A B W x₀ y₀ := by
  have j := a.reduce lo hi ok
  have seed := seedAt j r
  obtain ⟨_,lt,b⟩ := a.radius ok
  have e := scale.trans (pow_le_pow_left₀ a.pos.le b 3)
  have g : ‖(c.p:K)‖ ≤ (Rows.rad π W)^2 := e.trans (by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) lt.le)
  have ve : ‖value k (x+(x₀-x)) (y+(y₀-y))‖ ≤ (Rows.rad π W)^3 := by
    simpa using seed.val.trans e
  have sl : ‖slope k (x+(x₀-x)) (y+(y₀-y))‖ ≤ (Rows.rad π W)^2 := by
    simpa using seed.sl.trans g
  obtain ⟨v,s⟩ := a.ratios ok
  obtain ⟨u,t⟩ := j.refineAt (c:=c) r.hx r.hy ve sl v s
  constructor
  · rw [norm_sub_rev, show x₀ + π*(B/W) - x = x₀-x + π*(B/W) by ring]
    exact u
  · rw [norm_sub_rev, show y₀ + π^2*(2*A/W - (B/W)^2) - y =
      y₀-y + (2*(π^2*(A/W))-(π*(B/W))^2) by ring]
    exact t

/-- The ordered quotient lift exists, is unique and satisfies (5).
No assumption on any other heat or contact of this polynomial. -/
theorem equationFive (a : Rows k x y π A B W m) (lo : 2 ≤ k) (hi : k < c.p)
    (scale : ‖(c.p:K)‖ ≤ ‖π‖^3) (ok : ‖π‖ < ‖W‖) (r : Reps c x y x₀ y₀)
    (comp : IsComplete (c.U : Set K)) :
    ∃ z, Ordered c k x y z ∧ (∀ z', Ordered c k x y z' → z' = z) ∧
      Five x y π A B W z.1 z.2 := by
  obtain ⟨z,hz,uniq⟩ := liftOrdered (a.reduce lo hi ok) r comp
  exact ⟨z,hz,uniq,fiveForReps a lo hi scale ok hz.1⟩

variable {f : Frame c} {a b : Point f} {r : Row}

/-- The three undivided estimates of (3), not including any order
bound on m. Here the denominator is Q in both orders of I and B. -/
def Raw (a : Point f) (r : Row) (k : ℕ) : Prop :=
  ∃ m : K, ‖value k a.Y f.V - m*(c.α*a.I r)‖ ≤ c.q^(3*c.p) ∧
    ‖f.pi*slope k a.Y f.V - m*(c.β*a.B r)‖ ≤ c.q^(3*c.p) ∧
    ‖f.pi^2*curvature k a.Y f.V - m*a.Q‖ ≤ c.q^(3*c.p)

omit [IsUltrametricDist K] in
lemma cubeNorm (f : Frame c) : ‖f.pi‖^3 = c.q^(3*c.p) := by
  rw [f.piNorm, ← pow_mul, Nat.mul_comm]

lemma fromRaw (h : Raw a r k) :
    ∃ m, Rows k a.Y f.V f.pi (c.α*a.I r) (c.β*a.B r) a.Q m := by
  obtain ⟨m,e,g,b⟩ := h
  rw [← cubeNorm f] at e g b
  have hp := c.large
  exact ⟨m,a.Yint,f.normV.le,norm_pos_iff.mpr f.piNe,
    f.piNorm.trans_lt (c.small (by omega)), (a.iBounds r).2, (a.bBounds r).2,
    a.Qint.trans (c.small (by decide)).le,e,g,b⟩

theorem kernelFromRaw (lo : 2 ≤ k) (hi : k < c.p) (h : Raw a r k) :
    a.kernel r k := by
  obtain ⟨m,g⟩ := fromRaw h
  have lower := g.multiplier lo hi
  rw [f.piNorm, ← pow_mul, Nat.mul_comm] at lower
  rw [Point.kernel, ← cubeNorm f]
  exact ⟨m,lower,g.eq₀,g.eq₁⟩

/-- No completeness assumption for the finite precision used by L3. -/
theorem controlledFromRaw (lo : 2 ≤ k) (hi : k < c.p) (h : Raw a r k)
    (rep : ∃ X Y, Reps c a.Y f.V X Y) : a.controlled r := by
  intro ok
  obtain ⟨m,g⟩ := fromRaw h
  obtain ⟨X,Y,d⟩ := rep
  have hp := c.large
  have w : ‖f.pi‖ < ‖a.Q‖ := by
    rw [f.piNorm]
    exact (c.drop (by omega : 5 ≤ c.p)).trans_lt ok
  have scale : ‖(c.p : K)‖ ≤ ‖f.pi‖^3 := by rw [c.charNorm, cubeNorm]
  have result := fiveForReps g lo hi scale w d
  have radius : Rows.rad f.pi a.Q ≤ c.q^(c.p-5) := by
    rw [Rows.rad, f.piNorm, div_le_iff₀ ((pow_pos c.pos _).trans ok)]
    have b := mul_le_mul_of_nonneg_left ok.le (pow_nonneg c.pos.le (c.p-5))
    rwa [← pow_add, Nat.sub_add_cancel (by omega : 5 ≤ c.p)] at b
  have pos := (g.radius w).1.le
  have loc := result.loc.trans (pow_le_pow_left₀ pos radius 2)
  have heat := result.heat.trans (pow_le_pow_left₀ pos radius 3)
  rw [← pow_mul, show (c.p-5)*2 = 2*c.p-10 by omega] at loc
  rw [← pow_mul, show (c.p-5)*3 = 3*c.p-15 by omega, ← mul_assoc (2:K) c.α] at heat
  exact ⟨X,Y,d.mx,d.my,loc,heat⟩

/-- Two Q rows are impossible on the earlier data. Unlike L3 this
does not take a controlled expansion or multiplier bound as input. -/
theorem noRawPair (lo : 2 ≤ k) (hi : k < c.p) (s : Separated a b)
    (ha : Raw a r k) (hb : Raw b r k)
    (ra : ∃ X Y, Reps c a.Y f.V X Y) (rb : ∃ X Y, Reps c b.Y f.V X Y) : False :=
  noSingularPair s (kernelFromRaw lo hi ha) (kernelFromRaw lo hi hb)
    (controlledFromRaw lo hi ha ra) (controlledFromRaw lo hi hb rb)

end CubicHeat.Contact
end
section

/-! The origin of the Appell jet, derived without division. -/
namespace CubicHeat.Pivot
open CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K]

noncomputable def fac (K : Type*) [NormedField K] (n : ℕ) := (n.factorial : K)
noncomputable def den (K : Type*) [NormedField K] (d : ℕ) := (3:K)^d * fac K d

lemma facStep (n : ℕ) : fac K (n+1) = ((n:K)+1)*fac K n := by
  simp [fac, Nat.factorial_succ]

lemma denStep (d : ℕ) : den K (d+1) = (3*(d:K)+3)*den K d := by
  unfold den
  rw [facStep, pow_succ]
  ring

lemma originRec (j : ℕ) :
    value (j+3) (0:K) 0 = ((j:K)+2)*(j+1)*value j 0 0 := by
  rw [valueRec]
  ring

lemma originValue (n : ℕ) : den K (n/3)*value n 0 0 =
    if n%3 = 0 then fac K n else 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [value, appell, den, fac]
    | j+3 =>
      rw [show (j+3)/3=j/3+1 by omega, show (j+3)%3=j%3 by omega,
        originRec, denStep]
      have e := ih j (by omega)
      rw [show (3*((j/3:ℕ):K)+3)*den K (j/3)*(((j:K)+2)*(j+1)*value j 0 0) =
        (3*((j/3:ℕ):K)+3)*((j:K)+2)*(j+1)*(den K (j/3)*value j 0 0) by ring, e]
      split
      · rename_i h
        have t : (3:K)*((j/3:ℕ):K) = (j:K) := by
          simpa using congrArg (fun n : ℕ => (n:K)) (show 3*(j/3)=j by omega)
        rw [t,facStep (j+2),facStep (j+1),facStep j]
        push_cast
        ring
      · ring

lemma offValue (n : ℕ) (h : n%3 ≠ 0) : value n (0:K) 0 = 0 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact False.elim (h rfl)
    | 1 | 2 => simp [value,appell]
    | j+3 => rw [originRec, ih j (by omega) (by omega), mul_zero]

lemma offSlope (n : ℕ) (h : n%3 ≠ 1) : slope n (0:K) 0 = 0 := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    change ((n+1:ℕ):K)*value n 0 0 = 0
    rw [offValue n (by omega), mul_zero]

lemma originSlope (n : ℕ) : den K (n/3)*slope n 0 0 =
    if n%3 = 1 then fac K n else 0 := by
  cases n with
  | zero => simp [slope]
  | succ n =>
    have e : slope (n+1) (0:K) 0 = ((n:K)+1)*value n 0 0 := by
      simp [slope, value]
    rw [e,facStep]
    by_cases h : n%3 = 0
    · rw [ite_eq_left (by omega : (n+1)%3=1), show (n+1)/3=n/3 by omega,
        mul_left_comm,originValue,ite_eq_left h]
    · rw [ite_eq_right (by omega : (n+1)%3≠1), offValue n h, mul_zero, mul_zero]

lemma originCurvature (n : ℕ) : den K (n/3)*curvature n 0 0 =
    if n%3 = 2 then fac K n else 0 := by
  cases n with
  | zero => simp [curvature]
  | succ n =>
    rw [curvature, Nat.add_sub_cancel, facStep]
    push_cast
    by_cases h : n%3 = 1
    · rw [ite_eq_left (by omega : (n+1)%3=2), show (n+1)/3=n/3 by omega,
        mul_left_comm,originSlope,ite_eq_left h]
    · rw [ite_eq_right (by omega : (n+1)%3≠2), offSlope n h, mul_zero, mul_zero]

end CubicHeat.Pivot
end
section

/-! Exact factorial norms and the arithmetic of the column labels. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

lemma factBlock (c : Chart K) (i h : ℕ) (hh : h < c.p) :
    ‖fac K (h+i*c.p)‖ = ‖fac K (i*c.p)‖ := by
  induction h with
  | zero => rw [zero_add]
  | succ h ih =>
    have off : ‖((h+1:ℕ):K) + (i:K)*(c.p:K)‖ = 1 := by
      apply closeUnit (natUnit (by omega) hh) (c.small (by omega : 0 < 3*c.p))
      rw [add_sub_cancel_left, ← c.charNorm]
      exact leftBound (IsUltrametricDist.norm_natCast_le_one K i) le_rfl
    rw [Nat.succ_add,facStep]
    push_cast at off ⊢
    rw [show (h:K) + i*c.p + 1 = h+1+i*c.p by ring, unitStrip off]
    exact ih (by omega)

lemma factNorm (c : Chart K) (i h : ℕ) (hi : i < c.p) (hh : h < c.p) :
    ‖fac K (h+i*c.p)‖ = ‖(c.p:K)‖^i := by
  rw [factBlock c i h hh]
  clear hh h
  have pos := c.large
  induction i with
  | zero => simp [fac]
  | succ i ih =>
    have a : (c.p-1+i*c.p)+1 = (i+1)*c.p := by rw [Nat.succ_mul]; omega
    rw [← a,facStep,norm_mul,factBlock c i (c.p-1) (by omega),ih (by omega)]
    have b : ((c.p-1+i*c.p:ℕ):K)+1 = ((i+1:ℕ):K)*(c.p:K) := by
      simpa using congrArg (fun n : ℕ => (n:K)) a
    rw [b,unitStrip (natUnit (by omega) hi),pow_succ']

lemma factSmall (c : Chart K) {n : ℕ} (h : n < c.p) : ‖fac K n‖ = 1 := by
  have hp := c.large
  simpa using factNorm c 0 n (by omega) h

noncomputable def ell (c : Chart K) (h i : ℕ) : K :=
  fac K (h+i*c.p) / ((c.p:K)^i * fac K i * den K ((h+i*c.p)/3))

omit [IsUltrametricDist K] in
lemma low (c : Chart K) {h i : ℕ} (hh : h < c.p) (hi : i < 3) :
    (h+i*c.p)/3 < c.p := by
  have e := Nat.mul_le_mul_right c.p (show i ≤ 2 by omega)
  omega

lemma denUnit (c : Chart K) {h i : ℕ} (hh : h < c.p) (hi : i < 3) :
    ‖den K ((h+i*c.p)/3)‖ = 1 := by
  have hp := c.large
  have h3 := natUnit (by decide : 0 < 3) (by omega : 3 < c.p)
  rw [Nat.cast_ofNat] at h3
  rw [den,norm_mul,norm_pow,h3,one_pow,one_mul,factSmall c (low c hh hi)]

lemma ellUnit (c : Chart K) {h i : ℕ} (hh : h < c.p) (hi : i < 3) :
    ‖ell c h i‖ = 1 := by
  have hp := c.large
  rw [ell,norm_div,factNorm c i h (by omega) hh,norm_mul,denUnit c hh hi,mul_one,
    norm_mul,norm_pow,factSmall c (by omega : i < c.p),mul_one,c.charNorm]
  exact div_self (pow_pos (pow_pos c.pos _) _).ne'

omit [IsUltrametricDist K] in
lemma ellMem (c : Chart K) (h i : ℕ) : ell c h i ∈ c.U := by
  unfold ell den fac
  exact c.U.div_mem (natCast_mem _ _) (c.U.mul_mem
    (c.U.mul_mem (c.U.pow_mem (natCast_mem _ _) _) (natCast_mem _ _))
    (c.U.mul_mem (c.U.pow_mem (by simp) _) (natCast_mem _ _)))

def slot (p h : ℕ) (i : Fin 3) : Fin 3 :=
  ⟨(h+i.val*p)%3, Nat.mod_lt _ (by decide)⟩

omit [IsUltrametricDist K] in
lemma different (c : Chart K) (h : ℕ) : Function.Injective (slot c.p h) := by
  have hp := c.large
  have ne : c.p%3 ≠ 0 := by
    intro e
    have t := (Nat.dvd_prime c.prime).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  intro i j e
  have t := congrArg Fin.val e
  fin_cases i <;> fin_cases j <;> simp [slot] at t ⊢ <;> omega

noncomputable def order (c : Chart K) (h : ℕ) : Equiv.Perm (Fin 3) :=
  Equiv.ofBijective (slot c.p h) (Finite.injective_iff_bijective.mp (different c h))

end CubicHeat.Pivot
end
section

/-! The unit pivot on the two vanishing rows, in residue order.
We prove the estimate in both directions at every tolerance. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

abbrev Col (K : Type*) := K × K
abbrev Family (K : Type*) := Fin 3 → Col K

noncomputable def mix (F : Family K) (z : Fin 3 → K) : Col K :=
  (∑ i, z i * (F i).1, ∑ i, z i * (F i).2)

def Tiny (v : Col K) (R : ℝ) : Prop := ‖v.1‖ ≤ R ∧ ‖v.2‖ ≤ R
def Reduces (F : Family K) : Prop := ∀ i : Fin 3,
  ‖(F i).1 - (if i = 0 then 1 else 0)‖ < 1 ∧
  ‖(F i).2 - (if i = 1 then 1 else 0)‖ < 1

noncomputable def wedge (a b : Col K) : K := a.1*b.2 - a.2*b.1
noncomputable def det (F : Family K) := wedge (F 0) (F 1)
noncomputable def P (F : Family K) := wedge (F 1) (F 2) / det F
noncomputable def Q (F : Family K) := wedge (F 2) (F 0) / det F
noncomputable def D (F : Family K) (i : Fin 3) :=
  if i = 0 then P F else if i = 1 then Q F else (1:K)

variable {F : Family K} {R : ℝ}

lemma wedgeBound {a b : Col K} (ha : Tiny a R) (hb : Tiny b 1) :
    ‖wedge a b‖ ≤ R := by
  rw [wedge, mul_comm a.1, mul_comm a.2]
  exact subBound (leftBound hb.2 ha.1) (leftBound hb.1 ha.2)

lemma wedgeRev {a b : Col K} (ha : Tiny a 1) (hb : Tiny b R) :
    ‖wedge a b‖ ≤ R :=
  subBound (leftBound ha.1 hb.2) (leftBound ha.2 hb.1)

namespace Reduces

lemma diag (h : Reduces F) : ‖(F 0).1‖ = 1 ∧ ‖(F 1).2‖ = 1 := by
  have x : ‖(F 0).1-1‖ < 1 := by simpa using (h 0).1
  have y : ‖(F 1).2-1‖ < 1 := by simpa using (h 1).2
  exact ⟨closeUnit norm_one x le_rfl, closeUnit norm_one y le_rfl⟩

omit [IsUltrametricDist K] in
lemma off (h : Reduces F) :
    ‖(F 0).2‖ < 1 ∧ ‖(F 1).1‖ < 1 ∧ ‖(F 2).1‖ < 1 ∧ ‖(F 2).2‖ < 1 := by
  exact ⟨by simpa using (h 0).2, by simpa using (h 1).1,
    by simpa using (h 2).1, by simpa using (h 2).2⟩

lemma integral (h : Reduces F) (i : Fin 3) : Tiny (F i) 1 := by
  fin_cases i
  · exact ⟨h.diag.1.le,h.off.1.le⟩
  · exact ⟨h.off.2.1.le,h.diag.2.le⟩
  · exact ⟨h.off.2.2.1.le,h.off.2.2.2.le⟩

theorem unit (h : Reduces F) : ‖det F‖ = 1 := by
  have e : ‖(F 0).1*(F 1).2‖ = 1 := by rw [unitStrip h.diag.1,h.diag.2]
  have o := (leftBound h.off.1.le le_rfl).trans_lt h.off.2.1
  apply closeUnit e o
  rw [det,wedge,sub_right_comm,sub_self,zero_sub,norm_neg]

theorem small (h : Reduces F) : ‖P F‖ < 1 ∧ ‖Q F‖ < 1 := by
  let r := max ‖(F 2).1‖ ‖(F 2).2‖
  have t : Tiny (F 2) r := ⟨le_max_left _ _,le_max_right _ _⟩
  have l : r < 1 := max_lt h.off.2.2.1 h.off.2.2.2
  rw [P,Q,norm_div,norm_div,h.unit,div_one,div_one]
  exact ⟨(wedgeRev (h.integral 1) t).trans_lt l, (wedgeBound t (h.integral 0)).trans_lt l⟩

lemma dBound (h : Reduces F) (i : Fin 3) : ‖D F i‖ ≤ 1 := by
  fin_cases i
  · exact h.small.1.le
  · exact h.small.2.le
  · exact norm_one.le

/-- The signed minors give the unique kernel vector normalised at 2. -/
theorem kernel (h : Reduces F) : mix F (D F) = 0 := by
  have ne := unitNe h.unit
  apply Prod.ext <;>
    simp [mix, Fin.sum_univ_three, D, P, Q] <;> field_simp <;> unfold det wedge <;> ring

theorem forward (h : Reduces F) (z : Fin 3 → K) (e : Tiny (mix F z) R) :
    ∀ i, ‖z i-z 2*D F i‖ ≤ R := by
  have ne := unitNe h.unit
  intro i
  fin_cases i
  · change ‖z 0-z 2*P F‖ ≤ R
    have t : det F*(z 0-z 2*P F) = wedge (mix F z) (F 1) := by
      unfold P
      field_simp
      simp only [wedge,det,mix,Fin.sum_univ_three]
      ring
    rw [← unitStrip h.unit,t]
    exact wedgeBound e (h.integral 1)
  · change ‖z 1-z 2*Q F‖ ≤ R
    have t : det F*(z 1-z 2*Q F) = wedge (F 0) (mix F z) := by
      unfold Q
      field_simp
      simp only [wedge,det,mix,Fin.sum_univ_three]
      ring
    rw [← unitStrip h.unit,t]
    exact wedgeRev (h.integral 0) e
  · change ‖z 2-z 2*1‖ ≤ R
    rw [mul_one,sub_self,norm_zero]
    exact (norm_nonneg _).trans e.1

theorem backward (h : Reduces F) (z : Fin 3 → K) (t : K)
    (e : ∀ i, ‖z i-t*D F i‖ ≤ R) : Tiny (mix F z) R := by
  have bound (u : Fin 3 → K) (b : ∀ i, ‖u i‖ ≤ 1) (zero : ∑ i, D F i*u i = 0) :
      ‖∑ i, z i*u i‖ ≤ R := by
    have a := fun i => leftBound (b i) (e i)
    rw [Fin.sum_univ_three] at zero ⊢
    rw [← sub_zero (z 0*u 0+z 1*u 1+z 2*u 2), ← mul_zero t, ← zero]
    convert addBound (addBound (a 0) (a 1)) (a 2) using 2
    ring
  exact ⟨bound (fun i => (F i).1) (fun i => (h.integral i).1) (congrArg Prod.fst h.kernel),
    bound (fun i => (F i).2) (fun i => (h.integral i).2) (congrArg Prod.snd h.kernel)⟩

theorem unique (h : Reduces F) (z : Fin 3 → K) (one : z 2 = 1)
    (e : mix F z = 0) : z = D F := by
  have t : Tiny (mix F z) 0 := by simp [e,Tiny]
  funext i
  simpa [one, sub_eq_zero] using h.forward z t i

end Reduces
end CubicHeat.Pivot
end
section

/-! Change of order and column normalisation are isometries.
All estimates below refer to the original column order. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {σ : Equiv.Perm (Fin 3)} {L z : Fin 3 → K} {M : Family K} {R : ℝ}

noncomputable def normal (σ : Equiv.Perm (Fin 3)) (L : Fin 3 → K) (M : Family K)
    (j : Fin 3) : Col K :=
  ((M (σ.symm j)).1 / L (σ.symm j), (M (σ.symm j)).2 / L (σ.symm j))

noncomputable def weight (σ : Equiv.Perm (Fin 3)) (L z : Fin 3 → K)
    (j : Fin 3) : K := L (σ.symm j) * z (σ.symm j)

omit [IsUltrametricDist K] in
lemma transport (u : ∀ i, ‖L i‖ = 1) (σ : Equiv.Perm (Fin 3)) (M : Family K)
    (z : Fin 3 → K) : mix (normal σ L M) (weight σ L z) = mix M z := by
  have t (a : Fin 3 → K) :
      ∑ j, weight σ L z j*(a (σ.symm j)/L (σ.symm j)) = ∑ i, z i*a i := by
    rw [← Equiv.sum_comp σ]
    apply Finset.sum_congr rfl
    intro i _
    simp only [weight, Equiv.symm_apply_apply]
    have nz := unitNe (u i)
    field_simp
  exact Prod.ext (t (fun i => (M i).1)) (t (fun i => (M i).2))

omit [IsUltrametricDist K] in
lemma coord (u : ∀ i, ‖L i‖ = 1) (σ : Equiv.Perm (Fin 3)) (M : Family K)
    (z : Fin 3 → K) (t : K) (i : Fin 3) :
    ‖z i-t*(D (normal σ L M) (σ i)/L i)‖ =
    ‖weight σ L z (σ i)-t*D (normal σ L M) (σ i)‖ := by
  simp only [weight, Equiv.symm_apply_apply]
  rw [← unitStrip (u i)]
  have nz := unitNe (u i)
  congr 1
  field_simp

/-- The chosen multiplier is exact in one coordinate. The supremum
of the other errors equals the supremum of the two input errors. -/
theorem project (u : ∀ i, ‖L i‖ = 1) (r : Reduces (normal σ L M)) (z : Fin 3 → K) :
    Tiny (mix M z) R ↔ ∀ i,
      ‖z i-weight σ L z 2 * (D (normal σ L M) (σ i)/L i)‖ ≤ R := by
  rw [← transport u σ]
  constructor
  · intro e i
    rw [coord u]
    exact r.forward _ e _
  · intro h
    apply r.backward _ (weight σ L z 2)
    intro j
    have a := h (σ.symm j)
    rw [coord u, Equiv.apply_symm_apply] at a
    exact a

theorem kernelLine (u : ∀ i, ‖L i‖ = 1) (r : Reduces (normal σ L M)) (z : Fin 3 → K) :
    mix M z = 0 ↔ ∃ t : K, ∀ i, z i = t * (D (normal σ L M) (σ i)/L i) := by
  constructor
  · intro e
    have h : Tiny (mix M z) 0 := by simp [Tiny,e]
    exact ⟨weight σ L z 2, fun i => sub_eq_zero.mp (norm_le_zero_iff.mp
      ((project u r z).mp h i))⟩
  · rintro ⟨t,h⟩
    rw [← transport u σ]
    have g : Tiny (mix (normal σ L M) (weight σ L z)) 0 := by
      apply r.backward _ t
      intro j
      obtain ⟨i,rfl⟩ := σ.surjective j
      rw [← coord u,h i,sub_self,norm_zero]
    exact Prod.ext (norm_le_zero_iff.mp g.1) (norm_le_zero_iff.mp g.2)

end CubicHeat.Pivot
end
section

/-! Section 2 columns applied to already formed jets. The polynomial
integrality input from Section 2 is separate from the contact expansion. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

abbrev Jet (K : Type*) := ℕ → K → K → K

noncomputable def entry (c : Chart K) (h : ℕ) (J : Jet K) (i : Fin 3)
    (x u : K) : K :=
  if i = 0 then J h x u else if i = 1 then
    (J (h+c.p) x u - x^c.p * J h x u) / (c.p:K)
  else
    (J (h+2*c.p) x u - 2*x^c.p * J (h+c.p) x u +
      (x^(2*c.p)+(c.p:K)*u^c.p)*J h x u)/(2*(c.p:K)^2)

noncomputable def columns (c : Chart K) (h : ℕ) (x u : K) (i : Fin 3) : Col K :=
  (entry c h value i x u, entry c h slope i x u)

noncomputable def units (c : Chart K) (h : ℕ) (i : Fin 3) := ell c h i.val
noncomputable def basis (c : Chart K) (h : ℕ) (x u : K) : Family K :=
  normal (order c h) (units c h) (columns c h x u)

/-- A finite polynomial expression with integral coefficients in U. -/
inductive Integral (c : Chart K) : (K → K → K) → Prop where
  | const {a : K} : a ∈ c.U → ‖a‖ ≤ 1 → Integral c (fun _ _ => a)
  | x : Integral c (fun x _ => x)
  | u : Integral c (fun _ u => u)
  | add {A B} : Integral c A → Integral c B → Integral c (fun x u => A x u + B x u)
  | mul {A B} : Integral c A → Integral c B → Integral c (fun x u => A x u * B x u)

lemma Integral.stable {F : K → K → K} (e : Integral c F) : Stable c F := by
  induction e with
  | const mem b =>
    exact ⟨fun _ _ => mem, fun _ _ => b, fun hr _ _ _ _ _ _ => by simpa using hr⟩
  | x => exact Stable.fst c
  | u => exact Stable.snd c
  | add _ _ a b => exact a.add b
  | mul _ _ a b => exact a.mul b

/-- Only polynomial integrality of the divided columns is needed here.
We derive the same estimates on column zero from the Appell recurrence. -/
def Divided (c : Chart K) (h : ℕ) : Prop :=
  ∀ i : Fin 3, i ≠ 0 → Integral c (entry c h value i) ∧ Integral c (entry c h slope i)

variable {h : ℕ} {x u : K}

lemma Divided.stable (a : Divided c h) (i : Fin 3) :
    Stable c (entry c h value i) ∧ Stable c (entry c h slope i) := by
  by_cases e : i=0
  · subst i
    exact ⟨valueStable c h, slopeStable c h⟩
  exact ⟨(a i e).1.stable,(a i e).2.stable⟩

lemma unitNorm (hh : h < c.p) (i : Fin 3) : ‖units c h i‖ = 1 :=
  ellUnit c hh i.isLt

omit [IsUltrametricDist K] in
lemma entryZero (c : Chart K) (h : ℕ) (J : Jet K) (i : Fin 3) :
    entry c h J i 0 0 = J (h+i.val*c.p) 0 0 / ((c.p:K)^i.val * fac K i.val) := by
  have hp := c.large
  have a : c.p ≠ 0 := by omega
  have b : 2*c.p ≠ 0 := by omega
  fin_cases i <;> norm_num [entry,zero_pow a,zero_pow b,fac,Nat.factorial]
  rw [mul_comm (2:K)]

/-- Full origin formula, including the curvature slot. -/
lemma originEntry (hh : h < c.p) (J : Jet K) (r : Fin 3)
    (formula : ∀ n : ℕ, den K (n/3)*J n 0 0 = if n%3=r.val then fac K n else 0)
    (i : Fin 3) :
    entry c h J i 0 0 = if order c h i = r then units c h i else 0 := by
  have de := unitNe (denUnit c hh i.isLt)
  have hJ := formula (h+i.val*c.p)
  rw [entryZero]
  simp only [Fin.ext_iff]
  change _ = if (h+i.val*c.p)%3 = r.val then _ else _
  rw [show J (h+i.val*c.p) 0 0 =
      (if (h+i.val*c.p)%3 = r.val then fac K (h+i.val*c.p) else 0) /
        den K ((h+i.val*c.p)/3) from (eq_div_iff de).mpr ((mul_comm _ _).trans hJ)]
  split
  · unfold units ell
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  · simp

theorem originColumns (hh : h < c.p) (i : Fin 3) :
    entry c h value i 0 0 = (if order c h i = 0 then units c h i else 0) ∧
    entry c h slope i 0 0 = (if order c h i = 1 then units c h i else 0) ∧
    entry c h curvature i 0 0 = (if order c h i = 2 then units c h i else 0) :=
  ⟨originEntry hh value 0 originValue i, originEntry hh slope 1 originSlope i,
    originEntry hh curvature 2 originCurvature i⟩

omit [IsUltrametricDist K] in
lemma reducedEntry {F : K → K → K} {a : K} (s : Stable c F)
    (ha : ‖a‖ = 1) (hx : ‖x‖ < 1) (hu : ‖u‖ < 1)
    (t : Prop) [Decidable t] (e : F 0 0 = if t then a else 0) :
    ‖F x u / a - (if t then 1 else 0)‖ < 1 := by
  have ne := unitNe ha
  have h : (if t then (1:K) else 0) = F 0 0 / a := by
    rw [e]
    split <;> simp [ne]
  rw [h, ← sub_div, norm_div, ha, div_one]
  have b : ‖(0:K)‖ ≤ 1 := by simp
  apply lt_of_le_of_lt _ (max_lt hx hu)
  exact s.near ((norm_nonneg _).trans (le_max_left _ _)) hx.le hu.le b b
    (by simp) (by simp)

theorem unitPivot (hh : h < c.p) (a : Divided c h) (hx : ‖x‖ < 1) (hu : ‖u‖ < 1) :
    Reduces (basis c h x u) := by
  intro j
  obtain ⟨i,rfl⟩ := (order c h).surjective j
  simp only [basis,normal,Equiv.symm_apply_apply,columns]
  have g := originColumns hh i
  exact ⟨reducedEntry (a.stable i).1 (unitNorm hh i) hx hu _ g.1,
    reducedEntry (a.stable i).2 (unitNorm hh i) hx hu _ g.2.1⟩

end CubicHeat.Pivot
end
section

/-! From the first two rows of (2) at a contact to (3), in original
order. There is no condition on the third spatial row of c_n. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {k h : ℕ} {x u π : K}

noncomputable def loc (c : Chart K) (x π : K) := x^c.p / π^2
noncomputable def heat (c : Chart K) (u π : K) := -(u^c.p) / π

noncomputable def coeff (c : Chart K) (k : ℕ) (x u π : K) (i : Fin 3) :=
  let X := loc c x π
  let V := heat c u π
  if i = 0 then value k X V
  else if i = 1 then π*slope k X V
  else π^2*curvature k X V

noncomputable def slotD (c : Chart K) (h : ℕ) (x u : K) (i : Fin 3) :=
  D (basis c h x u) (order c h i)

noncomputable def lambda0 (c : Chart K) (h k : ℕ) (x u π : K) :=
  weight (order c h) (units c h) (coeff c k x u π) 2

noncomputable def ratio (c : Chart K) (h : ℕ) (i : Fin 3) :=
  units c h 2 / units c h i

/-- The two vanishing rows of the original jet, at the given heat. -/
def ContactAt (c : Chart K) (h k : ℕ) (x u : K) : Prop :=
  value (k*c.p+h) x u = 0 ∧ slope (k*c.p+h) x u = 0

/-- The first two assertions of (2), before using the contact. -/
def EquationTwo (c : Chart K) (h k : ℕ) (x u π : K) : Prop :=
  let v := mix (columns c h x u) (coeff c k x u π)
  ‖value (k*c.p+h) x u / π^(2*k) - v.1‖ ≤ c.q^(3*c.p) ∧
  ‖slope (k*c.p+h) x u / π^(2*k) - v.2‖ ≤ c.q^(3*c.p)

/-- The three estimates and the size bound in (3), using the
canonical multiplier from the column labelled 2. -/
structure EquationThree (c : Chart K) (h k : ℕ) (x u π : K) : Prop where
  lower : c.q^(2*c.p) ≤ ‖lambda0 c h k x u π‖
  errors : ∀ i, ‖coeff c k x u π i -
    lambda0 c h k x u π * (slotD c h x u i / units c h i)‖ ≤ c.q^(3*c.p)

/-- Scale and smallness data, without imposing the critical heat chart. -/
structure Window (c : Chart K) (h k : ℕ) (x u π : K) : Prop where
  rem : h < c.p
  lo : 2 ≤ k
  hi : k < c.p
  xs : ‖x‖ ≤ c.q^2
  us : ‖u‖ ≤ c.q
  scale : ‖π‖ = c.q^c.p

omit [IsUltrametricDist K] in
lemma contactResidual (e : ContactAt c h k x u) :
    EquationTwo c h k x u π ↔
    Tiny (mix (columns c h x u) (coeff c k x u π)) (c.q^(3*c.p)) := by
  simp only [EquationTwo, Tiny, e.1, e.2, zero_div, zero_sub, norm_neg]

lemma ratioUnit (hh : h < c.p) (i : Fin 3) : ‖ratio c h i‖ = 1 := by
  rw [ratio, norm_div,unitNorm hh,unitNorm hh,div_one]

omit [IsUltrametricDist K] in
lemma ratioMem (c : Chart K) (h : ℕ) (i : Fin 3) : ratio c h i ∈ c.U :=
  c.U.div_mem (ellMem c h _) (ellMem c h _)

namespace Window
variable (w : Window c h k x u π)

include w in
lemma pivot (a : Divided c h) : Reduces (basis c h x u) :=
  unitPivot w.rem a (w.xs.trans_lt (c.small (by decide))) (w.us.trans_lt c.lt)

include w in
theorem kernel (a : Divided c h) (z : Fin 3 → K) :
    mix (columns c h x u) z = 0 ↔ ∃ t : K, ∀ i, z i = t*(slotD c h x u i/units c h i) :=
  kernelLine (σ:=order c h) (unitNorm w.rem) (w.pivot a) z

include w in
theorem exactError (a : Divided c h) (R : ℝ) :
    Tiny (mix (columns c h x u) (coeff c k x u π)) R ↔ ∀ i,
      ‖coeff c k x u π i - lambda0 c h k x u π * (slotD c h x u i / units c h i)‖ ≤ R :=
  project (σ:=order c h) (unitNorm w.rem) (w.pivot a) _

include w in
lemma projected (a : Divided c h) (e : ContactAt c h k x u) (t : EquationTwo c h k x u π) :
    ∀ i, ‖coeff c k x u π i -
      lambda0 c h k x u π * (slotD c h x u i / units c h i)‖ ≤ c.q^(3*c.p) :=
  (w.exactError a _).mp ((contactResidual e).mp t)

include w in
lemma scaled (a : Divided c h) (e : ContactAt c h k x u) (t : EquationTwo c h k x u π)
    (i : Fin 3) :
    ‖coeff c k x u π i - (lambda0 c h k x u π / units c h 2) *
      (ratio c h i * slotD c h x u i)‖ ≤ c.q^(3*c.p) := by
  have nz := unitNe (unitNorm w.rem 2)
  rw [show (lambda0 c h k x u π / units c h 2) * (ratio c h i * slotD c h x u i) =
    lambda0 c h k x u π * (slotD c h x u i / units c h i) by
      unfold ratio
      have ni := unitNe (unitNorm w.rem i)
      field_simp]
  exact w.projected a e t i

omit [IsUltrametricDist K] in
include w in
lemma xBound : ‖loc c x π‖ ≤ 1 := by
  rw [loc,norm_div,norm_pow,norm_pow,w.scale,div_le_one (pow_pos (pow_pos c.pos _) _)]
  rw [← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg _) w.xs _

omit [IsUltrametricDist K] in
include w in
lemma uBound : ‖heat c u π‖ ≤ 1 := by
  rw [heat,norm_div,norm_neg,norm_pow,w.scale,div_le_one (pow_pos c.pos _)]
  exact pow_le_pow_left₀ (norm_nonneg _) w.us _

include w in
theorem rows (a : Divided c h) (e : ContactAt c h k x u) (t : EquationTwo c h k x u π) :
    Rows k (loc c x π) (heat c u π) π (ratio c h 0 * slotD c h x u 0)
      (ratio c h 1 * slotD c h x u 1) (slotD c h x u 2)
      (lambda0 c h k x u π / units c h 2) := by
  have hp := c.large
  have d : ∀ i, ‖slotD c h x u i‖ ≤ 1 := fun i => (w.pivot a).dBound (order c h i)
  have g := w.scaled a e t
  have b : ‖π‖^3 = c.q^(3*c.p) := by rw [w.scale, ← pow_mul,Nat.mul_comm]
  have g₂ := g 2
  rw [ratio, div_self (unitNe (unitNorm w.rem 2)), one_mul] at g₂
  exact ⟨w.xBound,w.uBound,w.scale.trans_gt (pow_pos c.pos _),
    w.scale.trans_lt (c.small (by omega)),leftBound (ratioUnit w.rem 0).le (d 0),
    leftBound (ratioUnit w.rem 1).le (d 1),d 2,
    (g 0).trans_eq b.symm,(g 1).trans_eq b.symm,g₂.trans_eq b.symm⟩

end Window

theorem equationThree (w : Window c h k x u π) (a : Divided c h)
    (e : ContactAt c h k x u) (t : EquationTwo c h k x u π) :
    EquationThree c h k x u π := by
  have lower := (w.rows a e t).multiplier w.lo w.hi
  rw [w.scale,← pow_mul,Nat.mul_comm,norm_div,unitNorm w.rem,div_one] at lower
  exact ⟨lower,w.projected a e t⟩

end CubicHeat.Pivot
end
section

/-! Specialise the one-column choice, not the heat or location.
The two sites use the same residue order and hence the same Row. -/
namespace CubicHeat.Pivot
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact
variable {K : Type*} [NormedField K] [IsUltrametricDist K] {c : Chart K}

variable {h k : ℕ} {x u π : K}

theorem twoToFive (w : Window c h k x u π) (a : Divided c h)
    (e : ContactAt c h k x u) (t : EquationTwo c h k x u π)
    (ok : ‖π‖ < ‖slotD c h x u 2‖)
    {X V : K} (rep : Reps c (loc c x π) (heat c u π) X V) (comp : IsComplete (c.U : Set K)) :
    ∃ z, Ordered c k (loc c x π) (heat c u π) z ∧
      (∀ z', Ordered c k (loc c x π) (heat c u π) z' → z' = z) ∧
      Five (loc c x π) (heat c u π) π (ratio c h 0 * slotD c h x u 0)
        (ratio c h 1 * slotD c h x u 1) (slotD c h x u 2) z.1 z.2 := by
  have scale : ‖(c.p:K)‖ ≤ ‖π‖^3 := by
    rw [c.charNorm,w.scale,← pow_mul,Nat.mul_comm]
  exact equationFive (w.rows a e t) w.lo w.hi scale ok rep comp

variable {f : Frame c} {a b : Point f}

/-- Identifications with the chart of L2-L4, not approximations. -/
structure Matches (h : ℕ) (a : Point f) : Prop where
  alpha : c.α = ratio c h 0
  beta : c.β = ratio c h 1
  first : a.P = P (basis c h a.x c.u)
  second : a.Q = Q (basis c h a.x c.u)

def side (p : ℕ) : Row := if p%3 = 1 then .second else .first

omit [IsUltrametricDist K] in
lemma qOrder (c : Chart K) (h : ℕ) (q : (h+2*c.p)%3 = 1) :
    order c h 2 = 1 ∧
    ((c.p%3 = 1 ∧ order c h 0 = 2 ∧ order c h 1 = 0) ∨
     (c.p%3 ≠ 1 ∧ order c h 0 = 0 ∧ order c h 1 = 2)) := by
  have hp := c.large
  have ne : c.p%3 ≠ 0 := by
    intro e
    have v := (Nat.dvd_prime c.prime).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  change slot c.p h 2 = 1 ∧
    ((c.p%3 = 1 ∧ slot c.p h 0 = 2 ∧ slot c.p h 1 = 0) ∨
     (c.p%3 ≠ 1 ∧ slot c.p h 0 = 0 ∧ slot c.p h 1 = 2))
  refine ⟨Fin.ext q, ?_⟩
  by_cases one : c.p%3=1
  · left
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=2
      omega
    · change (h+1*c.p)%3=0
      omega
  · right
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=0
      omega
    · change (h+1*c.p)%3=2
      omega

omit [IsUltrametricDist K] in
lemma slots (matchData : Matches h a) (q : (h+2*c.p)%3 = 1) :
    slotD c h a.x c.u 0 = a.I (side c.p) ∧
    slotD c h a.x c.u 1 = a.B (side c.p) ∧ slotD c h a.x c.u 2 = a.Q := by
  obtain ⟨e,z⟩ := qOrder c h q
  unfold slotD
  rcases z with ⟨t,i,j⟩ | ⟨t,i,j⟩
  · rw [i,j,e,side,ite_eq_left t]
    exact ⟨rfl,matchData.first.symm,matchData.second.symm⟩
  · rw [i,j,e,side,ite_eq_right t]
    exact ⟨matchData.first.symm,rfl,matchData.second.symm⟩

theorem raw (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p) (d : Divided c h)
    (q : (h+2*c.p)%3 = 1) (matchData : Matches h a)
    (e : ContactAt c h k a.x c.u) (t : EquationTwo c h k a.x c.u f.pi) :
    Raw a (side c.p) k := by
  have w : Window c h k a.x c.u f.pi := ⟨hh,lo,hi,a.small,c.uNorm.le,f.piNorm⟩
  have r := w.rows d e t
  obtain ⟨i,j,g⟩ := slots matchData q
  rw [i,j,g,← matchData.alpha,← matchData.beta] at r
  exact ⟨lambda0 c h k a.x c.u f.pi / units c h 2,r.eq₀.trans_eq (cubeNorm f),
    r.eq₁.trans_eq (cubeNorm f),r.eq₂.trans_eq (cubeNorm f)⟩

/-- The two potentially singular Q rows from the contact expansion.
No denominator inequality is needed at either point. -/
theorem noPairFromTwo (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (d : Divided c h) (q : (h+2*c.p)%3 = 1) (s : Separated a b)
    (ma : Matches h a) (mb : Matches h b)
    (ea : ContactAt c h k a.x c.u) (eb : ContactAt c h k b.x c.u)
    (ta : EquationTwo c h k a.x c.u f.pi) (tb : EquationTwo c h k b.x c.u f.pi)
    (ra : ∃ X Y, Reps c a.Y f.V X Y) (rb : ∃ X Y, Reps c b.Y f.V X Y) : False :=
  noRawPair lo hi s (raw hh lo hi d q ma ea ta) (raw hh lo hi d q mb eb tb) ra rb

end CubicHeat.Pivot
end
section

/-! A finite coefficient formula for the same recurrence as L3. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]

abbrev Ix := ℕ × ℕ × ℕ
def wt (z : Ix) := z.1 + 2*z.2.1 + 3*z.2.2
def atoms (n d : ℕ) : Finset Ix :=
  ((Finset.range (n+1)) ×ˢ (Finset.range (n+1)) ×ˢ (Finset.range (n+1))).filter
    (fun z => wt z + d = n)

lemma memAtoms {z : Ix} {n d : ℕ} : z ∈ atoms n d ↔ wt z + d = n := by
  unfold atoms
  rw [Finset.mem_filter]
  simp only [Finset.mem_product,Finset.mem_range,wt]
  omega

noncomputable def bot (K : Type*) [NormedField K] (z : Ix) :=
  fac K z.1 * (2^z.2.1 * fac K z.2.1) * (3^z.2.2 * fac K z.2.2)
noncomputable def mon (x u : K) (z : Ix) := x^z.1*u^z.2.1
noncomputable def term (x u : K) (z : Ix) := mon x u z / bot K z
noncomputable def H (x u : K) (n : ℕ) := ∑ z ∈ atoms n 0, term x u z

variable [CharZero K]

lemma facNe (n : ℕ) : fac K n ≠ 0 := by
  unfold fac
  exact_mod_cast Nat.factorial_ne_zero n

lemma botNe (z : Ix) : bot K z ≠ 0 := by
  unfold bot
  exact mul_ne_zero (mul_ne_zero (facNe _) (mul_ne_zero (pow_ne_zero _ (by norm_num))
    (facNe _))) (mul_ne_zero (pow_ne_zero _ (by norm_num)) (facNe _))

omit [CharZero K] in
/-- Reindex a sum, discarding the face where the summand is zero. -/
lemma move (n b : ℕ) (f : Ix → Ix) (a g : Ix → K)
    (inj : Function.Injective f) (w : ∀ z, wt (f z) = wt z + b)
    (off : ∀ z, a z ≠ 0 → ∃ y, f y = z)
    (on : ∀ z, a (f z) = g z) :
    ∑ z ∈ atoms (n+b) 0, a z = ∑ z ∈ atoms n 0, g z := by
  have sub : (atoms n 0).image f ⊆ atoms (n+b) 0 := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    rw [memAtoms,w]
    rw [memAtoms] at hy
    omega
  rw [← Finset.sum_subset sub, Finset.sum_image inj.injOn]
  · exact Finset.sum_congr rfl fun z _ => on z
  · intro z hz nz
    by_contra e
    obtain ⟨y,rfl⟩ := off z e
    apply nz
    apply Finset.mem_image.mpr
    rw [memAtoms,w] at hz
    exact ⟨y,memAtoms.mpr (by omega),rfl⟩

lemma shiftX (x u : K) (n : ℕ) :
    ∑ z ∈ atoms (n+1) 0, (z.1:K)*term x u z = x*H x u n := by
  rw [H, Finset.mul_sum]
  apply move n 1 (fun z => (z.1+1,z.2))
  · rintro ⟨a,b⟩ ⟨d,e⟩
    simp
  · intro z; unfold wt; dsimp; omega
  · rintro ⟨i,j⟩ ne
    cases i with
    | zero => simp at ne
    | succ i => exact ⟨(i,j),rfl⟩
  · rintro ⟨i,j,r⟩
    simp only [term,mon,bot,pow_succ,facStep,Nat.cast_add,Nat.cast_one]
    have ni : (i:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
    field_simp

lemma shiftU (x u : K) (n : ℕ) :
    ∑ z ∈ atoms (n+2) 0, 2*(z.2.1:K)*term x u z = u*H x u n := by
  rw [H, Finset.mul_sum]
  apply move n 2 (fun z => (z.1,z.2.1+1,z.2.2))
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp
  · intro z; unfold wt; dsimp; omega
  · rintro ⟨i,j,r⟩ ne
    cases j with
    | zero => simp at ne
    | succ j => exact ⟨(i,j,r),rfl⟩
  · rintro ⟨i,j,r⟩
    simp only [term,mon,bot,pow_succ,facStep,Nat.cast_add,Nat.cast_one]
    have nj : (j:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero j
    field_simp

lemma shiftR (x u : K) (n : ℕ) :
    ∑ z ∈ atoms (n+3) 0, 3*(z.2.2:K)*term x u z = H x u n := by
  apply move n 3 (fun z => (z.1,z.2.1,z.2.2+1))
  · rintro ⟨a,b,c⟩ ⟨d,e,f⟩
    simp
  · intro z; unfold wt; dsimp; omega
  · rintro ⟨i,j,r⟩ ne
    cases r with
    | zero => simp at ne
    | succ r => exact ⟨(i,j,r),rfl⟩
  · rintro ⟨i,j,r⟩
    simp only [term,mon,bot,pow_succ,facStep,Nat.cast_add,Nat.cast_one]
    have nr : (r:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
    field_simp


lemma hstep (x u : K) (n : ℕ) :
    ((n:K)+3)*H x u (n+3) = x*H x u (n+2)+u*H x u (n+1)+H x u n := by
  rw [← shiftX,← shiftU,← shiftR x u n, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
    H,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro z hz
  have t : z.1 + 2*z.2.1 + 3*z.2.2 = n+3 := by simpa [memAtoms,wt] using hz
  have a := congrArg (fun i : ℕ => (i:K)) t
  push_cast at a
  rw [← a]
  ring

lemma atom0 : atoms 0 0 = {(0,0,0)} := by
  ext ⟨a,b,d⟩
  simp [memAtoms,wt]
  omega

lemma atom1 : atoms 1 0 = {(1,0,0)} := by
  ext ⟨a,b,d⟩
  simp [memAtoms,wt]
  omega

lemma atom2 : atoms 2 0 = {(2,0,0),(0,1,0)} := by
  ext ⟨a,b,d⟩
  simp [memAtoms,wt]
  omega

theorem formula (x u : K) (n : ℕ) : value n x u = fac K n * H x u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 =>
      norm_num [value,appell,H,atom0,atom1,atom2,term,mon,bot,fac,Nat.factorial]
      <;> ring
    | j+3 =>
      rw [valueRec, ih (j+2) (by omega), ih (j+1) (by omega), ih j (by omega),
        facStep (j+2), facStep (j+1), facStep j]
      push_cast
      linear_combination -((j:K)+2)*(j+1)*fac K j * hstep x u j

noncomputable def extract (n d : ℕ) (x u : K) :=
  ∑ z ∈ atoms n d, fac K n * term x u z

lemma extract0 (n : ℕ) (x u : K) : extract n 0 x u = value n x u := by
  rw [formula,H,Finset.mul_sum,extract]

omit [CharZero K] in
lemma extractStep (n d : ℕ) (x u : K) :
    extract (n+1) (d+1) x u = ((n:K)+1)*extract n d x u := by
  have a : atoms (n+1) (d+1) = atoms n d := by ext; simp [memAtoms]; omega
  rw [extract,extract,a,facStep,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _

lemma extract1 (n : ℕ) (x u : K) : extract n 1 x u = slope n x u := by
  cases n with
  | zero =>
    have a : atoms 0 1 = ∅ := by ext; simp [memAtoms]
    simp [extract,a,slope]
  | succ n =>
    rw [extractStep n 0,extract0]
    simp [slope,value]

lemma extract2 (n : ℕ) (x u : K) : extract n 2 x u = curvature n x u := by
  cases n with
  | zero =>
    have a : atoms 0 2 = ∅ := by ext; simp [memAtoms]
    simp [extract,a,curvature]
  | succ n =>
    rw [extractStep n 1,extract1]
    simp [curvature]

end CubicHeat.Block
end
