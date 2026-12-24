import Z29Exclusion
import G06Bridge
import Mathlib.RingTheory.Norm.Transitivity
import Mathlib.NumberTheory.Padics.Complex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.FieldTheory.PrimitiveElement
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.RingTheory.Jacobson.Ring

section

namespace CubicHeat.Global
noncomputable section
open Finset Real

variable (F E : Type*) [Field F] [CharZero F] [FiniteDimensional ℚ F]
    [NormedField E] [CharZero E] [IsAlgClosed E]

abbrev Index := Fin (Module.finrank ℚ F)

def number : Index F ≃ (F →ₐ[ℚ] E) :=
  (Fintype.equivFinOfCardEq (AlgHom.card ℚ F E)).symm

variable {F}

theorem normProduct (z : F) :
    ∏ i : Index F, number F E i z = (Algebra.norm ℚ z : E) := by
  have h := Algebra.norm_eq_prod_embeddings ℚ E z
  have e : algebraMap ℚ E (Algebra.norm ℚ z) = (Algebra.norm ℚ z : E) := by
    simpa only [Rat.cast_id] using map_ratCast (algebraMap ℚ E) (Algebra.norm ℚ z)
  rw [e] at h
  rw [h]
  exact Fintype.prod_equiv (number F E) _ _ (fun i => rfl)

lemma nonzero {z : F} (h : z ≠ 0) (i : Index F) : number F E i z ≠ 0 :=
  fun t => h ((number F E i).injective (t.trans (map_zero _).symm))

theorem normSum {z : F} (h : z ≠ 0) :
    ∑ i : Index F, log ‖number F E i z‖ = log ‖(Algebra.norm ℚ z : E)‖ := by
  rw [← normProduct, norm_prod, log_prod]
  exact fun i _ => (norm_pos_iff.mpr (nonzero E h i)).ne'

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real

variable (p : ℕ) [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p

lemma primeUnit {n : ℕ} (h : ¬ p ∣ n) : ‖(n:Cp)‖ = 1 := by
  have l := Nat.gcd_eq_gcd_ab p n
  rw [(hp.out.coprime_iff_not_dvd.mpr h).gcd_eq_one] at l
  have e := congrArg (fun z : ℤ => (z:Cp)) l
  push_cast at e
  have lt : ‖(p:Cp)‖ < 1 := by
    rw [Place.baseNorm]
    exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
  have hx := IsUltrametricDist.norm_intCast_le_one Cp (Nat.gcdA p n)
  have hy := IsUltrametricDist.norm_intCast_le_one Cp (Nat.gcdB p n)
  refine le_antisymm (IsUltrametricDist.norm_natCast_le_one Cp _) ?_
  have w := IsUltrametricDist.norm_add_le_max ((p : Cp)*(Nat.gcdA p n : Cp))
    ((n : Cp)*(Nat.gcdB p n : Cp))
  rw [← e, norm_one, norm_mul, norm_mul] at w
  exact (le_max_iff.mp w).resolve_left
    ((mul_le_of_le_one_right (norm_nonneg _) hx).trans_lt lt).not_ge |>.trans
    (mul_le_of_le_one_right (norm_nonneg _) hy)

lemma natCharge {n : ℕ} (hn : n ≠ 0) :
    -log ‖(n:Cp)‖ = (n.factorization p:ℝ) * log p := by
  have e := congrArg (fun i : ℕ => (i:Cp)) (Nat.ordProj_mul_ordCompl_eq_self n p)
  change (((p ^ n.factorization p * ordCompl[p] n : ℕ)):Cp) = (n:Cp) at e
  rw [← e,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,primeUnit p
    (Nat.not_dvd_ordCompl hp.out hn),mul_one,Place.baseNorm,log_pow,log_inv]
  ring

lemma intNorm {K : Type*} [NormedField K] (z : ℤ) :
    ‖(z:K)‖ = ‖(z.natAbs:K)‖ := by
  cases z <;> simp
  rw [← neg_add,norm_neg,add_comm]

def charge (q : ℚ) (l : ℕ) :=
  ((q.num.natAbs.factorization l:ℝ) - q.den.factorization l) * log l

lemma ratCharge {q : ℚ} (hq : q ≠ 0) :
    -log ‖(q:Cp)‖ = charge q p := by
  have a := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr hq)
  have b := q.den_ne_zero
  rw [Rat.cast_def,norm_div,intNorm,log_div
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr a))
    (norm_ne_zero_iff.mpr (Nat.cast_ne_zero.mpr b)),charge,sub_mul,
    ← natCharge p a,← natCharge p b]
  ring

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Budget

lemma logNat {m b : ℕ} (hm : m ≠ 0) (le : m ≤ b) :
    log (m:ℝ) = ∑ p ∈ primes b, (m.factorization p:ℝ) * log p := by
  have t : m.primeFactors ⊆ primes b := by
    intro p e
    exact pmem.mpr ⟨Nat.prime_of_mem_primeFactors e,
      (Nat.le_of_dvd (Nat.pos_of_ne_zero hm) (Nat.dvd_of_mem_primeFactors e)).trans le⟩
  have e := Nat.prod_factorization_pow_eq_self hm
  change (∏ p ∈ m.primeFactors, p^(m.factorization p)) = m at e
  have u : (∏ p ∈ primes b, p^(m.factorization p)) = m := by
    apply Eq.trans _ e
    exact Eq.symm (prod_subset t (by
      intro p _ hp
      have z : m.factorization p = 0 := by
        by_contra v
        exact hp (Finsupp.mem_support_iff.mpr v)
      simp [z]))
  have l : (∏ p ∈ primes b, (p:ℝ)^m.factorization p) = m := by
    exact_mod_cast u
  rw [← l,log_prod]
  · simp only [log_pow]
  · intro p h
    have s : (0:ℝ) < p := by exact_mod_cast (pmem.mp h).1.pos
    positivity

theorem rationalFormula {q : ℚ} (h : q ≠ 0) (n : ℕ)
    (away : ∀ p : ℕ, p.Prime → n < p → 0 ≤ charge q p) :
    ∑ p ∈ primes n, charge q p ≤ log ‖(q:ℂ)‖ := by
  let m := max n (max q.num.natAbs q.den)
  have a := Int.natAbs_ne_zero.mpr (Rat.num_ne_zero.mpr h)
  have b := q.den_ne_zero
  have an : 0 < (q.num.natAbs:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero a
  have bn : 0 < (q.den:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero b
  have e : log ‖(q:ℂ)‖ = ∑ p ∈ primes m, charge q p := by
    rw [Rat.cast_def,norm_div,intNorm,Complex.norm_natCast,Complex.norm_natCast,
      log_div an.ne' bn.ne',logNat a (b:=m) (by unfold m; omega),
      logNat b (b:=m) (by unfold m; omega),← sum_sub_distrib]
    exact sum_congr rfl (fun _ _ => (sub_mul _ _ _).symm)
  rw [e]
  apply sum_le_sum_of_subset_of_nonneg (incl (le_max_left _ _))
  intro p h1 h2
  exact away p (pmem.mp h1).1 (lt_of_not_ge (fun le => h2 (pmem.mpr ⟨(pmem.mp h1).1,le⟩)))

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Budget

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]

abbrev infinite (F : Type*) [Field F] [CharZero F] [FiniteDimensional ℚ F] :=
  number F ℂ

abbrev finiteAt (F : Type*) [Field F] [CharZero F] [FiniteDimensional ℚ F]
    (p : ℕ) [Fact p.Prime] := number F (PadicAlgCl p)

lemma finiteSum {z : F} (h : z ≠ 0) (p : ℕ) [Fact p.Prime] :
    ∑ i : Index F, -log ‖finiteAt F p i z‖ = charge (Algebra.norm ℚ z) p := by
  rw [sum_neg_distrib,normSum _ h,ratCharge p (Algebra.norm_ne_zero_iff.mpr h)]

/-- A different enumeration of all embeddings may be used at each p.
The tail assumption is on the original element, not on its rational norm. -/
theorem productBound {z : F} (h : z ≠ 0) (n : ℕ) (w : Index F → ℕ → ℝ)
    (onPrimes : ∀ (p : ℕ) [Fact p.Prime], p ≤ n → ∀ i,
      w i p = -log ‖finiteAt F p i z‖)
    (away : ∀ (p : ℕ) [Fact p.Prime], n < p → ∀ i, ‖finiteAt F p i z‖ ≤ 1) :
    ∑ i, ∑ p ∈ primes n, w i p ≤ ∑ i, log ‖infinite F i z‖ := by
  rw [sum_comm,normSum ℂ h]
  refine le_trans (le_of_eq ?_) (rationalFormula (Algebra.norm_ne_zero_iff.mpr h) n ?_)
  · apply sum_congr rfl
    intro p a
    let _ := Fact.mk (pmem.mp a).1
    rw [← finiteSum h p]
    exact sum_congr rfl (fun i _ => onPrimes p (pmem.mp a).2 i)
  · intro p pr high
    let _ := Fact.mk pr
    rw [← finiteSum h p]
    exact sum_nonneg (fun i _ => neg_nonneg.mpr
      (log_nonpos (norm_nonneg _) (away p high i)))

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {n : ℕ} {x u : ℂ} {s : ℝ}

/-- The two negative coefficient indices are explicit zeros. -/
def seq (x u : ℂ) (s : ℝ) : ℕ → ℂ
  | 0 | 1 => 0
  | j+2 => H x u j * (s:ℂ)^j

lemma stencil (x u : ℂ) (s : ℝ) (i : ℕ) :
    ((i:ℂ)+1)*seq x u s (i+3) = x*s*seq x u s (i+2) +
      u*(s:ℂ)^2*seq x u s (i+1) + (s:ℂ)^3*seq x u s i := by
  match i with
  | 0 => simp [seq,hZero,hOne]
  | 1 =>
    simp only [seq]
    linear_combination (s:ℂ)^2 * hTwo x u
  | j+2 =>
    simp only [seq]
    rw [hBack x u j]
    push_cast
    ring

lemma peak (a : Hit (n+2) x u) (s : ℝ) :
    ∃ j, j ≤ n ∧ 0 < ‖seq x u s (j+2)‖ ∧
      ∀ i ≤ n+4, ‖seq x u s i‖ ≤ ‖seq x u s (j+2)‖ := by
  obtain ⟨i,hi,m⟩ := exists_max_image (range (n+5)) (fun j => ‖seq x u s j‖)
    ⟨2,mem_range.mpr (by omega)⟩
  have t : 0 < ‖seq x u s i‖ := lt_of_lt_of_le (by simp [seq,hZero])
    (m 2 (mem_range.mpr (by omega)))
  obtain ⟨j,rfl⟩ : ∃ j, i=j+2 := by
    match i with
    | 0 | 1 => simp [seq] at t
    | k+2 => exact ⟨k,rfl⟩
  refine ⟨j,?_,t,fun l h => m l (mem_range.mpr (by omega))⟩
  have := mem_range.mp hi
  obtain ⟨b,d⟩ := ends a
  by_contra! h
  rcases (by omega : j=n+1 ∨ j=n+2) with e|e <;> simp [e,seq,b,d] at t

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

lemma maxStep {A B C Y Z V : ℂ} {m N : ℕ} (l : m ≤ N)
    (e : ((m:ℕ):ℂ)*Y = A+B+C)
    (p : 0 < ‖V‖) (h : ‖Y‖ ≤ ‖V‖) {D E : ℝ}
    (b : ‖B‖ ≤ D*‖V‖) (c : ‖C‖ ≤ E*‖V‖)
    (a : ‖A‖ = ‖Z‖ * ‖V‖) :
    ‖Z‖ ≤ (N:ℝ) + D + E := by
  have t := norm_sub_le ((m:ℂ)*Y) C
  have g := norm_sub_le (A+B) B
  rw [e,add_sub_cancel_right,← e,norm_mul,Complex.norm_natCast] at t
  rw [add_sub_cancel_right] at g
  have r := mul_le_mul (show (m:ℝ) ≤ N by exact_mod_cast l) h (norm_nonneg _) (by positivity)
  apply (mul_le_mul_iff_left₀ p).mp
  linarith only [a,t,g,r,b,c]

variable {n : ℕ} {x u : ℂ} {s : ℝ}

theorem scales (a : Hit (n+2) x u) (ps : 0 < s) :
    ‖x‖*s ≤ (↑(n+2:ℕ):ℝ) + ‖u‖*s^2 + s^3 ∧
    ‖u‖*s^2 ≤ (↑(n+2:ℕ):ℝ) + ‖x‖*s + s^3 := by
  obtain ⟨j,l,pos,m⟩ := peak a s
  have f (i : ℕ) (h : i ≤ n+4) (z : ℂ) :
      ‖z * seq x u s i‖ ≤ ‖z‖ * ‖seq x u s (j+2)‖ := by
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (m i h) (norm_nonneg _)
  have t := stencil x u s j
  rw [← Nat.cast_succ] at t
  have e := stencil x u s (j+1)
  rw [← Nat.cast_succ,add_comm (x * _ * _)] at e
  have b := maxStep (N:=n+2) (by omega : j+1 ≤ n+2) t pos (m _ (by omega))
    (f _ (by omega) _) (f _ (by omega) _) (Z:=x*s) (norm_mul _ _)
  have d := maxStep (N:=n+2) (by omega : j+2 ≤ n+2) e pos (m _ (by omega))
    (f _ (by omega) _) (f _ (by omega) _) (Z:=u*(s:ℂ)^2) (norm_mul _ _)
  simpa only [norm_mul,norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos ps] using And.intro b d

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {n : ℕ} {x u : ℂ} {s : ℝ}

lemma heightCalc {X U r : ℝ} (pr : 0 < r)
    (a : ∀ s : ℝ, 0 < s → X*s ≤ r^3 + U*s^2 + s^3 ∧
      U*s^2 ≤ r^3 + X*s + s^3) :
    X < 9/2*r^2 ∧ U < 9/2*r := by
  have c := (a (r/2) (by positivity)).1
  have e : X ≤ (9/4)*r^2 + U*r/2 := by
    apply (mul_le_mul_iff_left₀ pr).mp
    linarith only [c]
  have d : U < 9/2*r := by
    by_contra! high
    have pos : 0 < U := by linarith
    have v : X ≤ U*r := by linarith only [e,mul_le_mul_of_nonneg_right high pr.le]
    have b := (a (U/2) (by positivity)).2
    have l := mul_le_mul_of_nonneg_right high (sq_nonneg U)
    have j := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) high 2) pr.le
    linarith only [mul_le_mul_of_nonneg_right v pos.le,b,l,j,pow_pos pr 3]
  exact ⟨by linarith only [e,mul_lt_mul_of_pos_right d pr],d⟩

theorem heights {r : ℝ} (pr : 0 < r) (cube : r^3 = (n:ℝ))
    (hn : 2 ≤ n) (a : Hit n x u) :
    ‖x‖ < 9/2*r^2 ∧ ‖u‖ < 9/2*r := by
  obtain ⟨l,rfl⟩ : ∃ l, n=l+2 := ⟨n-2, by omega⟩
  apply heightCalc pr
  intro s t
  rw [cube]
  exact scales a t

lemma radius (hn : 8 ≤ n) : ∃ r : ℝ, 2 ≤ r ∧ r^3 = (n:ℝ) := by
  have e : ((n:ℝ) ^ (3:ℝ)⁻¹)^3 = n := by
    simpa using Real.rpow_inv_natCast_pow (Nat.cast_nonneg (α:=ℝ) n) (by decide : 3 ≠ 0)
  refine ⟨_,?_,e⟩
  by_contra! g
  have v := pow_lt_pow_left₀ g (by positivity) (by decide : 3 ≠ 0)
  have t : (8:ℝ) ≤ n := by exact_mod_cast hn
  linarith

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

/-- The upper bound on the valuation needs no chart, even at 2 and 3. -/
theorem jetLower (hn : 2 ≤ n) (a : Hit n x u) :
    ‖(n.factorial:PadicAlgCl p)‖ ≤ ‖curvature n x u‖ := by
  obtain ⟨m,rfl⟩ : ∃ m, n=m+2 := ⟨n-2,by omega⟩
  obtain ⟨l,r⟩ := integralHit (n:=m) (x:=x) (u:=u) a
  have d := hMax a l r 0 (by omega)
  rw [hZero,norm_one] at d
  rw [jFactor,norm_mul]
  exact le_mul_of_one_le_right (norm_nonneg _) d

theorem jetNe (hn : 2 ≤ n) (a : Hit n x u) : curvature n x u ≠ 0 :=
  norm_pos_iff.mp ((norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))).trans_le (jetLower hn a))

def ord (p : ℕ) [Fact p.Prime] (z : PadicAlgCl p) :=
  log ‖z‖ / log ((p:ℝ)⁻¹)

lemma logBase (p : ℕ) [h : Fact p.Prime] : log ((p:ℝ)⁻¹) < 0 :=
  log_neg (by have := h.out.pos; positivity)
    (inv_lt_one_of_one_lt₀ (by exact_mod_cast h.out.one_lt))

lemma cancelLog (x : PadicAlgCl p) : ord p x * log p = -log ‖x‖ := by
  have l := (logBase p).ne
  rw [log_inv] at l
  rw [ord,log_inv,div_neg,neg_mul,div_mul_cancel₀ _ (neg_ne_zero.mp l)]

lemma orderNonneg (hx : ‖x‖ ≤ 1) : 0 ≤ ord p x :=
  div_nonneg_of_nonpos (log_nonpos (norm_nonneg _) hx) (logBase p).le

lemma orderOne (hx : ‖x‖ ≤ ‖(p:PadicAlgCl p)‖) (nz : x ≠ 0) : 1 ≤ ord p x := by
  rw [ord,le_div_iff_of_neg (logBase p),one_mul,← baseNorm p]
  exact log_le_log (norm_pos_iff.mpr nz) hx

lemma orderPos (hx : 0 < ord p x) : ‖x‖ < 1 := by
  by_contra! h
  exact hx.not_ge (div_nonpos_of_nonneg_of_nonpos (log_nonneg h) (logBase p).le)

lemma orderUnit (hx : ‖x‖ ≤ 1) (nz : x ≠ 0) (h : ord p x = 0) : ‖x‖ = 1 :=
  hx.eq_or_lt.resolve_right (fun g => h.symm.not_lt
    (div_pos_of_neg_of_neg (log_neg (norm_pos_iff.mpr nz) g) (logBase p)))

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x y u : PadicAlgCl p}

lemma jetOrd (hn : 2 ≤ n) (a : Hit n x u) :
    ord p (curvature n x u) ≤ Budget.val n p := by
  apply le_of_mul_le_mul_right _ (log_pos (by exact_mod_cast hp.out.one_lt : 1 < (p:ℝ)))
  rw [cancelLog,Budget.val,← natCharge p (Nat.factorial_ne_zero n)]
  exact neg_le_neg (log_le_log (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr
    (Nat.factorial_ne_zero n))) (jetLower hn a))

def ratio {F : Type*} [Field F] (n : ℕ) (u j k : F) : F :=
  (n.factorial:F)^8 * u^(12*n) / (j*k)^9

theorem noTail (lt : n < p) (hn : 2 ≤ n) (a : Hit n x u) (b : Hit n y u) :
    ‖ratio n u (curvature n x u) (curvature n y u)‖ ≤ 1 := by
  have e := primeUnit p ((hp.out.dvd_factorial).not.mpr (not_le.mpr lt))
  have v := jetLower hn a
  have w := jetLower hn b
  rw [e] at v w
  have j := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel hn])).2
  rw [ratio,norm_div,norm_mul,norm_pow,norm_pow,norm_pow,norm_mul,e,one_pow,one_mul]
  exact (div_le_one (by positivity)).mpr ((pow_le_one₀ (norm_nonneg _) j).trans
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le v w)))

theorem ratioLog {j k : PadicAlgCl p} (uz : u ≠ 0) (jz : j ≠ 0) (kz : k ≠ 0) :
    9*(Budget.share n p (ord p u) (ord p j + ord p k)*log p) =
      -log ‖ratio n u j k‖ := by
  have l : ‖(n.factorial:PadicAlgCl p)‖ ≠ 0 := norm_ne_zero_iff.mpr
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n))
  rw [ratio,norm_div,norm_mul,norm_pow,norm_pow,norm_pow,norm_mul,
    log_div (by positivity) (by positivity),log_mul (by positivity) (by positivity),
    log_pow,log_pow,log_pow,log_mul (norm_ne_zero_iff.mpr jz) (norm_ne_zero_iff.mpr kz)]
  push_cast
  unfold Budget.share Budget.val
  linear_combination 8 * (natCharge p (Nat.factorial_ne_zero n)).symm +
    (12*(n:ℝ)) * cancelLog u - 9 * cancelLog j - 9 * cancelLog k

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

lemma nlt {a : ℕ} (h : a < p) : ‖(a.factorial:PadicAlgCl p)‖ = 1 :=
  primeUnit p (hp.out.dvd_factorial.not.mpr (not_le.mpr h))

lemma normP (p : ℕ) [hp : Fact p.Prime] : ‖(p:PadicAlgCl p)‖ < 1 := by
  rw [baseNorm]
  exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)

lemma atPrime (big : 5 ≤ p) (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) :
    ‖value p x u‖ = 1 := by
  have e : (p,0,0) ∈ atoms p 0 := by simp [memAtoms,wt]
  have f : term x u (p,0,0) = x^p / fac (PadicAlgCl p) p := by simp [term,mon,bot,fac]
  have two : ‖(2:PadicAlgCl p)‖ = 1 := by
    simpa using primeUnit p (n:=2) (fun d => (show 2 < p by omega).not_ge
      (Nat.le_of_dvd (by decide) d))
  have three : ‖(3:PadicAlgCl p)‖ = 1 := by
    simpa using primeUnit p (n:=3) (fun d => (show 3 < p by omega).not_ge
      (Nat.le_of_dvd (by decide) d))
  have le : ‖H x u p - x^p / fac (PadicAlgCl p) p‖ ≤ 1 := by
    rw [H,← f,← sum_erase_eq_sub e]
    suffices ∀ s : Finset Ix, (∀ i ∈ s, ‖term x u i‖ ≤ 1) → ‖∑ i ∈ s, term x u i‖ ≤ 1 by
      apply this
      rintro ⟨a,b,d⟩ h
      simp only [mem_erase,memAtoms,wt,ne_eq,Prod.mk.injEq] at h
      simp only [term,mon,bot,fac,norm_div,norm_mul,norm_pow,two,three,hx,
        nlt (p:=p) (a:=a) (by omega),nlt (p:=p) (a:=b) (by omega),
        nlt (p:=p) (a:=d) (by omega),one_pow,mul_one,div_one,one_mul]
      exact pow_le_one₀ (norm_nonneg _) hu
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert i s hi ih =>
      intro t
      rw [sum_insert hi]
      exact addBound (t i (mem_insert_self _ _)) (ih fun j h => t j (mem_insert_of_mem h))
  have t : ‖fac (PadicAlgCl p) p‖ < 1 := by
    obtain ⟨z,hz⟩ := Nat.dvd_factorial hp.out.pos (le_refl p)
    rw [fac,hz,Nat.cast_mul,norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _)
      (IsUltrametricDist.norm_natCast_le_one _ _)).trans_lt (normP p)
  have g : ‖x^p / fac (PadicAlgCl p) p‖ = ‖fac (PadicAlgCl p) p‖⁻¹ := by
    rw [norm_div,norm_pow,hx,one_pow,one_div]
  have pos := norm_pos_iff.mpr (facNe (K:=PadicAlgCl p) p)
  have z : 1 < ‖x^p / fac (PadicAlgCl p) p‖ := by rw [g]; exact (one_lt_inv₀ pos).mpr t
  rw [formula,norm_mul,closeNorm (le.trans_lt z),g,mul_inv_cancel₀ pos.ne']

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

lemma slopeStep (j : ℕ) : LiftBridge.slope (j+1) x u = ((j+1:ℕ):PadicAlgCl p)*value j x u := rfl
lemma curvStep (j : ℕ) : curvature (j+1) x u = ((j+1:ℕ):PadicAlgCl p)*LiftBridge.slope j x u := rfl

def whole (n : ℕ) (x u : PadicAlgCl p) := ‖value n x u‖ ≤ 1 ∧
  ‖LiftBridge.slope n x u‖ ≤ 1 ∧ ‖curvature n x u‖ ≤ 1

lemma wholeAt (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (n : ℕ) : whole n x u := by
  induction n with
  | zero => simp [whole,curvature,LiftBridge.slope,value,appell]
  | succ j ih =>
    obtain ⟨a,b,d⟩ := ih
    rw [whole,valueStep,slopeStep,curvStep]
    have t := IsUltrametricDist.norm_natCast_le_one (PadicAlgCl p) (j+1)
    exact ⟨addBound (addBound (leftBound hx a) (leftBound hu b)) d,leftBound t a,leftBound t b⟩

lemma shiftAux {A B T : PadicAlgCl p} (n : ℕ) (h : ‖A‖ ≤ 1)
    (e : ‖A-T*B‖ ≤ ‖(p:PadicAlgCl p)‖) :
    ‖((p+n:ℕ):PadicAlgCl p)*A - T*((n:PadicAlgCl p)*B)‖ ≤ ‖(p:PadicAlgCl p)‖ := by
  rw [Nat.cast_add,show ((p:PadicAlgCl p)+n)*A - T*(n*B) = A*p+n*(A-T*B) by ring]
  exact addBound (leftBound h le_rfl) (leftBound (IsUltrametricDist.norm_natCast_le_one _ _) e)

/-- Reduction commutes with shifting a whole block, on all three entries. -/
lemma shiftJet (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (j : ℕ) :
    ‖value (p+j) x u-value p x u*value j x u‖ ≤ ‖(p:PadicAlgCl p)‖ ∧
    ‖LiftBridge.slope (p+j) x u-value p x u*LiftBridge.slope j x u‖ ≤ ‖(p:PadicAlgCl p)‖ ∧
    ‖curvature (p+j) x u-value p x u*curvature j x u‖ ≤ ‖(p:PadicAlgCl p)‖ := by
  induction j with
  | zero =>
    have t : ‖LiftBridge.slope p x u‖ ≤ ‖(p:PadicAlgCl p)‖ := by
      change ‖(p:PadicAlgCl p)*value (p-1) x u‖ ≤ _
      rw [mul_comm]
      exact leftBound (wholeAt hx hu _).1 le_rfl
    have v : ‖curvature p x u‖ ≤ ‖(p:PadicAlgCl p)‖ := by
      rw [curvature,mul_comm]
      exact leftBound (wholeAt hx hu _).2.1 le_rfl
    simpa [value,LiftBridge.slope,curvature,appell] using And.intro t v
  | succ j ih =>
    have b := wholeAt hx hu (p+j)
    rw [← Nat.add_assoc,valueStep,valueStep j,slopeStep,curvStep,slopeStep j,curvStep j]
    refine ⟨?_,shiftAux (j+1) b.1 ih.1,shiftAux (j+1) b.2.1 ih.2.1⟩
    convert addBound (addBound (leftBound hx ih.1) (leftBound hu ih.2.1)) ih.2.2 using 2
    ring

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

lemma shrink {A B T : PadicAlgCl p} (hu : ‖T‖ = 1) (t : ‖A‖ < 1)
    (e : ‖A-T*B‖ ≤ ‖(p:PadicAlgCl p)‖) : ‖B‖ < 1 := by
  rw [norm_sub_rev] at e
  have z := lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max (T*B-A) A)
    (max_lt (e.trans_lt (normP p)) t)
  rwa [sub_add_cancel,norm_mul,hu,one_mul] at z

theorem primitive (big : 5 ≤ p) (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) (n : ℕ)
    (v : ‖value n x u‖ < 1) (s : ‖LiftBridge.slope n x u‖ < 1)
    (b : ‖curvature n x u‖ < 1) : False := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ≤ n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      have w := atPrime big hx hu
      obtain ⟨a,d,g⟩ := shiftJet hx.le hu j
      exact ih j (by omega) (shrink w v a) (shrink w s d) (shrink w b g)
    cases n with
    | zero => simp [value,appell] at v
    | succ j =>
      have e := primeUnit p (n:=j+1) (fun r => h (Nat.le_of_dvd (by omega) r))
      rw [slopeStep,norm_mul,e,one_mul] at s
      rw [curvStep,norm_mul,e,one_mul] at b
      refine ih j (by omega) s b ?_
      have d : ‖x*value j x u + u*LiftBridge.slope j x u‖ < 1 := by
        apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        rw [norm_mul,norm_mul,hx,one_mul]
        exact max_lt s ((mul_le_of_le_one_left (norm_nonneg _) hu).trans_lt b)
      rw [valueStep] at v
      have z := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt v
        (show ‖-(x*value j x u + u*LiftBridge.slope j x u)‖ < 1 by rwa [norm_neg]))
      rwa [add_comm _ (curvature _ _ _),add_neg_cancel_right] at z

theorem unitContact (big : 5 ≤ p) (hn : 2 ≤ n) (a : Hit n x u) (hx : ‖x‖ = 1) :
    ‖curvature n x u‖ = 1 := by
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel hn])).2
  exact (wholeAt hx.le hu n).2.2.eq_or_lt.resolve_right (primitive big hx hu n
    (by rw [a.1,norm_zero]; exact zero_lt_one) (by rw [a.2,norm_zero]; exact zero_lt_one))

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime]

abbrev Action (p : ℕ) [Fact p.Prime] :=
  PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p

lemma iso (σ : Action p) (z : PadicAlgCl p) : ‖σ z‖ = ‖z‖ :=
  (spectralNorm_eq_of_equiv σ z).symm

def Inert (σ : Action p) := ∀ z, ‖z‖ ≤ 1 → ‖σ z-z‖ < 1

theorem inertiaStep (z : PadicAlgCl p) (sm : ‖z‖ < 1)
    (fix : ∀ σ : Action p, Inert σ → σ z = z) :
    ‖z‖ ≤ ‖(p:PadicAlgCl p)‖ := by
  obtain ⟨U,sub,gap,cov⟩ := coverOfGap (baseGap p)
  let M : IntermediateField ℚ_[p] (PadicAlgCl p) :=
    { U with algebraMap_mem' := fun a => sub (RingHom.mem_fieldRange.mpr ⟨a,rfl⟩) }
  apply gap z _ sm
  change z ∈ M
  rw [← InfiniteGalois.fixedField_fixingSubgroup M,IntermediateField.mem_fixedField_iff]
  intro σ h
  apply fix σ
  intro y hy
  obtain ⟨w,m,l⟩ := cov y hy
  have f : σ w = w := (IntermediateField.mem_fixingSubgroup_iff M σ).mp h w m
  have a : ‖σ y-w‖ < 1 := by
    rw [← f,← map_sub,iso,norm_sub_rev]
    exact l
  have d := (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a l)
  rwa [sub_add_sub_cancel] at d

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {K : Type*} [NormedField K] [IsUltrametricDist K]
variable {x u h l : K} {n : ℕ}

theorem unitUnique (c : Chart K) (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (j : ‖curvature n x u‖ = 1) (a : Hit n x u)
    (b : Hit n (x+h) (u+l)) (dh : ‖h‖ < 1) (dl : ‖l‖ < 1) : h=0 ∧ l=0 := by
  let R := max ‖h‖ ‖l‖
  have hr : ‖h‖ ≤ R := le_max_left _ _
  have lr : ‖l‖ ≤ R := le_max_right _ _
  have sm : R < 1 := max_lt dh dl
  have nn : 0 ≤ R := (norm_nonneg _).trans hr
  have f : Increment x u h l R R :=
    ⟨hx,hu,hr,lr,lr,by rw [sq]; exact mul_le_of_le_one_left nn sm.le,sm.le⟩
  have v := f.taylor (c:=c) n
  rw [rem2,b.1,a.1,a.2] at v
  simp only [sub_zero,mul_zero,zero_mul,zero_sub,norm_neg,norm_mul,j,one_mul] at v
  have e : ‖l‖ ≤ R^2 := by
    have d := subBound (show ‖h^2+l‖ ≤ R^2 by rwa [sq R])
      (show ‖h^2‖ ≤ R^2 by rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hr _)
    rwa [add_sub_cancel_left] at d
  have g : Increment x u h l R (R^2) := ⟨hx,hu,hr,lr,e,le_rfl,sm.le⟩
  have z := g.slopeTaylor (c:=c) n
  rw [b.2,a.2,sub_zero,zero_sub,norm_neg,norm_mul,j,one_mul] at z
  have t : R ≤ R^2 := max_le z e
  have r : R ≤ 0 := le_of_not_gt fun pos =>
    t.not_gt (by rw [sq]; exact mul_lt_of_lt_one_right pos sm)
  exact ⟨norm_le_zero_iff.mp (hr.trans r),norm_le_zero_iff.mp (lr.trans r)⟩

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

lemma moveJet (σ : Action p) (j : ℕ) :
    σ (value j x u) = value j (σ x) (σ u) ∧
    σ (LiftBridge.slope j x u) = LiftBridge.slope j (σ x) (σ u) ∧
    σ (curvature j x u) = curvature j (σ x) (σ u) := by
  induction j with
  | zero => simp [curvature,LiftBridge.slope,value,appell]
  | succ j ih =>
    rw [valueStep,slopeStep,curvStep,valueStep,slopeStep,curvStep]
    simp only [map_add,map_mul,map_natCast,ih.1,ih.2.1,ih.2.2,and_self]

lemma moveHit (a : Hit n x u) (σ : Action p) : Hit n (σ x) (σ u) := by
  obtain ⟨l,r,_⟩ := moveJet (x:=x) (u:=u) σ n
  exact ⟨by rw [← l,a.1,map_zero],by rw [← r,a.2,map_zero]⟩

theorem fixedHeat (large : 41 ≤ p) (hn : 2 ≤ n) (a : Hit n x u) (hx : ‖x‖ = 1)
    (σ : Action p) (si : Inert σ) : σ u = u := by
  obtain ⟨c,_⟩ := localField p large
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel hn])).2
  have l := si x hx.le
  have k := si u hu
  have b : Hit n (x+(σ x-x)) (u+(σ u-u)) := by
    rw [add_sub_cancel,add_sub_cancel]
    exact moveHit a σ
  exact sub_eq_zero.mp (unitUnique c hx.le hu (unitContact (by omega) hn a hx) a b l k).2

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x y u : PadicAlgCl p}

theorem mixedDepth (large : 41 ≤ p) (hn : 2 ≤ n) (lo : 1 ≤ n/p) (hi : n/p < p)
    (a : Hit n x u) (b : Hit n y u) (hx : ‖x‖ = 1) (hy : ‖y‖ < 1)
    (ny : y ≠ 0) (nu : u ≠ 0) : 1 ≤ ord p u ∨ 1 ≤ ord p y := by
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel hn])).2
  have fixed := fixedHeat large hn a hx
  rcases hu.eq_or_lt with e|t
  · right
    refine orderOne (inertiaStep y hy ?_) ny
    intro σ s
    have moved := moveHit b σ
    rw [fixed σ s] at moved
    obtain ⟨c,l,cov,f⟩ := localField p large
    by_contra ne
    exact Hermite.noUnit c cov (by rwa [l]) (by rwa [l]) (by rwa [l])
      moved b ne (by rwa [iso]) hy e
  exact Or.inl (orderOne (inertiaStep u t fixed) nu)

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
variable {n : ℕ} {x y u : F}

/-- Ordinary polynomial derivative, over the original field of definition. -/
def secondAt (n : ℕ) (x u : F) :=
  (Polynomial.derivative (Polynomial.derivative (poly u n))).eval x

def omegaAt (n : ℕ) (x y u : F) := ratio n u (secondAt n x u) (secondAt n y u)

structure PairData (n : ℕ) (x y u : F) : Prop where
  a : Place.Contact n x u
  b : Place.Contact n y u
  ne : x ≠ y
  nx : x ≠ 0
  ny : y ≠ 0
  nu : u ≠ 0

omit [CharZero F] [FiniteDimensional ℚ F] in
lemma omegaMap {K : Type*} [NormedField K] (f : F →+* K) :
    f (omegaAt n x y u) = ratio n (f u) (curvature n (f x) (f u)) (curvature n (f y) (f u)) := by
  simp only [omegaAt,ratio,secondAt,map_div₀,map_mul,map_pow,map_natCast,mappedSecond]

theorem omegaNe (hn : 2 ≤ n) (a : PairData n x y u) : omegaAt n x y u ≠ 0 := by
  let f := (Classical.choice (placeExists F 2)).toRingHom
  apply (map_ne_zero_iff f f.injective).mp
  rw [omegaMap,ratio]
  exact div_ne_zero (mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)))
    (pow_ne_zero _ ((map_ne_zero_iff f f.injective).mpr a.nu)))
    (pow_ne_zero _ (mul_ne_zero (jetNe hn ((transport f).mp a.a))
      (jetNe hn ((transport f).mp a.b))))

theorem noTailPair (hn : 2 ≤ n) (a : PairData n x y u) {p : ℕ} [Fact p.Prime]
    (i : Index F) (gt : n < p) :
    ‖finiteAt F p i (omegaAt n x y u)‖ ≤ 1 := by
  let f := (finiteAt F p i).toRingHom
  change ‖f _‖ ≤ 1
  rw [omegaMap]
  exact noTail gt hn ((transport f).mp a.a) ((transport f).mp a.b)

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

lemma dataCoeff (x u : ℂ) : Budget.Coeff x u (H x u) := by
  refine ⟨hZero x u,hTwo x u,?_⟩
  intro j
  linear_combination -(hBack x u j)

lemma htEnds {n : ℕ} {x u : ℂ} (hn : 2 ≤ n) (a : Hit n x u) :
    H x u n = 0 ∧ H x u (n-1) = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  exact (ends a).symm

lemma entryTwo {n : ℕ} {x u : ℂ} (hn : 2 ≤ n) :
    Budget.appRow n (H x u) 2 = curvature n x u := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  rw [Budget.appRow,ite_eq_left hn,Nat.add_sub_cancel,jFactor]
  rfl

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
variable {n : ℕ} {x y u : F}

def arch (hn : 8 ≤ n) (a : PairData n x y u) (i : Index F) : Budget.Arch n := by
  let f := (infinite F i).toRingHom
  have aa := (transport f).mp a.a
  have ab := (transport f).mp a.b
  have two : 2 ≤ n := by omega
  let r := Classical.choose (radius hn)
  have l : 2 ≤ r := (Classical.choose_spec (radius hn)).1
  have c : r^3 = (n:ℝ) := (Classical.choose_spec (radius hn)).2
  have pr : 0 < r := by linarith
  have h := heights pr c two aa
  have k := heights pr c two ab
  exact Budget.archOfCoeff two (dataCoeff _ _) (dataCoeff _ _)
    (htEnds two aa).1 (htEnds two aa).2 (htEnds two ab).1 (htEnds two ab).2
    l c h.1.le k.1.le h.2.le ((map_ne_zero_iff f f.injective).mpr a.nu)
    (mul_ne_zero ((map_ne_zero_iff f f.injective).mpr a.nx)
      ((map_ne_zero_iff f f.injective).mpr a.ny))

lemma spaceArch (hn : 8 ≤ n) (a : PairData n x y u) (i : Index F) :
    (arch hn a i).space = log ‖infinite F i (x*y)‖ := by
  rw [map_mul]
  rfl

lemma paidArch (hn : 8 ≤ n) (a : PairData n x y u) (i : Index F) :
    (arch hn a i).paid = log ‖infinite F i (omegaAt n x y u)‖ / 9 := by
  let f := (infinite F i).toRingHom
  change log ‖Budget.omegaArch n (f u) (Budget.appRow n (H (f x) (f u)) 2)
    (Budget.appRow n (H (f y) (f u)) 2)‖ / 9 = log ‖f _‖ / 9
  rw [omegaMap,entryTwo (show 2 ≤ n by omega),entryTwo (show 2 ≤ n by omega)]
  rfl

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

/-- A local witness for the lower budget. The actual share can be larger. -/
structure Row (n p : ℕ) [Fact p.Prime] (x y u : PadicAlgCl p) where
  t : ℝ
  j : ℝ
  k : ℝ
  ok : Budget.Local n p t j k (ord p x + ord p y)
  safe : Budget.share n p t (j+k) ≤
    Budget.share n p (ord p u) (ord p (curvature n x u) + ord p (curvature n y u))

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x y u : PadicAlgCl p}

theorem covered (hn : 10726905041 ≤ n) (hi : n.sqrt < p)
    (one : n/p=1) (a : Hit n x u) (b : Hit n y u)
    (nt : (3:ℝ)/2 ≤ n*ord p u) : Nonempty (Row n p x y u) := by
  have two : 2 ≤ n := by omega
  have hx := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  have hy := (integralHit (n:=n-2) (x:=y) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  refine ⟨0,0,0,?_,?_⟩
  · rw [Budget.Local,ite_eq_right (not_le.mpr hi)]
    exact ⟨le_rfl,add_nonneg (orderNonneg hx) (orderNonneg hy),.inl (by norm_num)⟩
  · have u1 := jetOrd two a
    have u2 := jetOrd two b
    rw [Budget.highVal hp.out hi,one,Nat.cast_one] at u1 u2
    unfold Budget.share
    linarith only [nt,u1,u2]

lemma standard (hn : 10726905041 ≤ n) (le : p ≤ n)
    (v : Budget.Valuations n p (ord p x) (ord p y) (ord p u)
      (ord p (curvature n x u)) (ord p (curvature n y u))) :
    Nonempty (Row n p x y u) := by
  exact ⟨_,_,_,Budget.ofValuations hn hp.out le v,le_rfl⟩

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
variable {n : ℕ} {x y u : F}

def Rows (n : ℕ) (x y u : F) :=
  ∀ (p : ℕ) [Fact p.Prime], p ≤ n → ∀ i : Index F,
    Nonempty (Row n p (finiteAt F p i x) (finiteAt F p i y) (finiteAt F p i u))

structure Match (n : ℕ) (x y u : F) (i : Index F) (P : Budget.Places n) : Prop where
  space : ∀ (p : ℕ) [Fact p.Prime], p ≤ n →
    P.m p * log p = -log ‖finiteAt F p i (x*y)‖
  paid : ∀ (p : ℕ) [Fact p.Prime], p ≤ n →
    9*(Budget.share n p (P.t p) (P.j p + P.k p)*log p) ≤
      -log ‖finiteAt F p i (omegaAt n x y u)‖

theorem pick (hn : 2 ≤ n) (a : PairData n x y u) (data : Rows n x y u) (i : Index F) :
    ∃ P, Match n x y u i P := by
  classical
  let f (p : ℕ) (h : p ∈ Budget.primes n) :=
    (@finiteAt F _ _ _ p ⟨(Budget.pmem.mp h).1⟩) i
  let r (p : ℕ) (h : p ∈ Budget.primes n) :=
    Classical.choice (@data p ⟨(Budget.pmem.mp h).1⟩ (Budget.pmem.mp h).2 i)
  let m (p : ℕ) (h : p ∈ Budget.primes n) :=
    let _ := Fact.mk (Budget.pmem.mp h).1
    ord p (f p h x) + ord p (f p h y)
  let P : Budget.Places n := {
    t := fun p => if h : p ∈ Budget.primes n then let _ := Fact.mk (Budget.pmem.mp h).1; (r p h).t else 0
    j := fun p => if h : p ∈ Budget.primes n then let _ := Fact.mk (Budget.pmem.mp h).1; (r p h).j else 0
    k := fun p => if h : p ∈ Budget.primes n then let _ := Fact.mk (Budget.pmem.mp h).1; (r p h).k else 0
    m := fun p => if h : p ∈ Budget.primes n then m p h else 0
    data := by
      intro p h
      simp only [dite_eq_left h]
      let _ := Fact.mk (Budget.pmem.mp h).1
      exact (r p h).ok }
  refine ⟨P,?_,?_⟩
  · intro p pr le
    have h := Budget.pmem.mpr ⟨pr.out,le⟩
    have nz := nonzero (PadicAlgCl p) a.nx i
    have ny := nonzero (PadicAlgCl p) a.ny i
    simp only [P,dite_eq_left h,m,f,add_mul,cancelLog,map_mul,norm_mul]
    rw [log_mul (norm_ne_zero_iff.mpr nz) (norm_ne_zero_iff.mpr ny),neg_add]
  · intro p pr le
    have h := Budget.pmem.mpr ⟨pr.out,le⟩
    have t := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (r p h).safe (Budget.primeLog pr.out)) (by norm_num : (0:ℝ) ≤ 9)
    simp only [P,dite_eq_left h]
    apply t.trans
    let g := (finiteAt F p i).toRingHom
    change _ ≤ -log ‖g _‖
    rw [omegaMap]
    exact (ratioLog (n:=n) (nonzero (PadicAlgCl p) a.nu i)
      (jetNe hn ((transport g).mp a.a)) (jetNe hn ((transport g).mp a.b))).le

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {F : Type*} [Field F] [CharZero F] [FiniteDimensional ℚ F]
variable {n : ℕ} {x y u : F}

theorem closeRows (hn : 10726905041 ≤ n) (a : PairData n x y u) (data : Rows n x y u) :
    False := by
  have two : 2 ≤ n := by omega
  have eight : 8 ≤ n := by omega
  choose P eq using pick two a data
  have pos := Module.finrank_pos (R:=ℚ) (M:=F)
  have hi : (univ : Finset (Index F)).Nonempty := ⟨⟨0,pos⟩,mem_univ _⟩
  apply Budget.incompatible hn univ hi (arch eight a) P
  · simp only [Budget.Places.mass,spaceArch]
    apply productBound (mul_ne_zero a.nx a.ny) n (fun i p => (P i).m p * log p)
    · exact fun p _ le i => (eq i).space p le
    intro p pr _ i
    let g := (finiteAt F p i).toRingHom
    have l := (transport g).mp a.a
    have r := (transport g).mp a.b
    have t := (integralHit (n:=n-2) (x:=g x) (u:=g u) (by rwa [Nat.sub_add_cancel two])).1
    have v := (integralHit (n:=n-2) (x:=g y) (u:=g u) (by rwa [Nat.sub_add_cancel two])).1
    rw [map_mul,norm_mul]
    exact mul_le_one₀ t (norm_nonneg _) v
  · simp only [paidArch,← sum_div]
    apply (le_div_iff₀ (by norm_num : (0:ℝ) < 9)).mpr
    rw [mul_comm]
    have h := productBound (omegaNe two a) n
      (fun i p => if pr : p.Prime then
        -log ‖(@finiteAt F _ _ _ p ⟨pr⟩) i (omegaAt n x y u)‖ else 0)
      (by intro p pr _ i; simp only [dite_eq_left pr.out])
      (fun p _ gt i => noTailPair two a i gt)
    apply le_trans _ h
    simp only [Budget.Places.finite,Finset.mul_sum]
    refine sum_le_sum fun i _ => sum_le_sum fun p hp => ?_
    let pr := Fact.mk (Budget.pmem.mp hp).1
    rw [dite_eq_left pr.out]
    exact (eq i).paid p (Budget.pmem.mp hp).2

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}

omit [CharZero K] [IsUltrametricDist K] in
theorem coldZoom (cube : rootP^3 = (c.p:K)) (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q) :
    Zoom c rootP x u 1 := by
  have pr : 0 < ‖rootP‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  refine ⟨cube,hx.trans (c.drop (by decide : 0 ≤ 2) |>.trans_eq (pow_zero _)),hu.trans c.lt.le,
    (norm_one (α:=K)).le,?_,?_⟩
  · rw [one_mul,loc,norm_div,norm_pow,norm_pow,div_le_one (pow_pos pr _),scaleOfCube cube,
      ← pow_mul, Nat.mul_comm c.p, pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) hx _
  · rw [one_pow,one_mul,heat,norm_div,norm_neg,norm_pow,div_le_one pr,scaleOfCube cube]
    exact pow_le_pow_left₀ (norm_nonneg _) hu _

/-- At quotient one there are exactly two bands. No unit hypothesis on heat. -/
lemma coldRows (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q) (hit : Hit (1*c.p+h) x u) (d : ℕ) (l : d ≤ 1) :
    ‖loc c x rootP * tile c h 0 d x u + (-rootP) * tile c h 1 d x u‖ ≤ ‖rootP‖^2 := by
  have w := coldZoom cube hx hu
  have hp := c.large
  have e : extract (1*c.p+h) d x u = 0 := by
    interval_cases d
    · rw [extract0]; exact hit.1
    · rw [extract1]; exact hit.2
  have b : ‖(c.p:K)‖ ≤ ‖rootP‖^2 := by
    rw [← cube,norm_pow,scaleOfCube cube,← pow_mul,← pow_mul]
    exact c.drop (by omega)
  have f := w.truncate hh (by omega) d e (by decide : 2 ≤ 3) (by omega) b (by rw [one_mul])
  simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mainBand,
    show (0:ℕ) < 3 by decide,show (1:ℕ) < 3 by decide,ite_true,
    splitSeed,pow_zero,one_mul,pow_one,extract0,extract1,value,appell,LiftBridge.slope,
    Nat.cast_one, Nat.reduceSub,mul_one,mul_comm (tile c h 0 d x u)] using f

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}

lemma coldMinor (sc : Scale c s) (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q) (hit : Hit (1*c.p+h) x u) :
    ‖Hermite.wedge (first sc (fixedZero c) hh) (second sc (fixedZero c) hh) x u‖ ≤ ‖rootP‖ := by
  have w := coldZoom cube hx hu
  have pr : 0 < ‖rootP‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  have g := coldRows cube hh hx hu hit
  have t := eliminateBands hh w.ix w.iu (a:=loc c x rootP) (b:=-rootP)
    (.inr (norm_neg rootP).ge) pr (g 0 (by decide)) (g 1 le_rfl)
  have et (i d : ℕ) (e : i ≤ 1) :
      tile c h i d x u = fac K h * (low sc (fixedZero c) hh e).val x u d := by
    simpa only [zero_add] using Column.asTile (x:=x) (z:=u) (d:=d) sc (fixedZero c) hh e
  unfold minor at t
  simp only [et 0 0 (by decide),et 0 1 (by decide),et 1 0 le_rfl,et 1 1 le_rfl] at t
  unfold Hermite.wedge first second
  apply le_trans _ t
  rw [show ∀ a b d e : K, fac K h*a*(fac K h*b)-fac K h*d*(fac K h*e) =
    fac K h^2*(a*b-e*d) by intros; ring,norm_mul,norm_pow,factSmall c hh,one_pow,one_mul]

lemma coldSlope (sc : Scale c s) (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q) (hit : Hit (1*c.p+h) x u) :
    ‖loc c x rootP‖ * ‖(first sc (fixedZero c) hh).val x u 1‖ ≤ ‖rootP‖ := by
  have w := coldZoom cube hx hu
  have l : ‖rootP‖ ≤ 1 := by rw [scaleOfCube cube]; exact (c.small c.prime.pos).le
  have g := (coldRows cube hh hx hu hit 1 le_rfl).trans
    (show ‖rootP‖^2 ≤ ‖rootP‖ by rw [sq]; exact mul_le_of_le_one_right (norm_nonneg _) l)
  have r : ‖(-rootP)*tile c h 1 1 x u‖ ≤ ‖rootP‖ := by
    rw [mul_comm]
    exact leftBound (tileBound hh w.ix w.iu 1 1) (norm_neg rootP).le
  have e := subBound g r
  have a := Column.asTile (x:=x) (z:=u) (d:=1) sc (fixedZero c) hh (by decide : 0 ≤ 1)
  rw [zero_add] at a
  rw [add_sub_cancel_right,a,norm_mul,norm_mul,factSmall c hh,one_mul] at e
  exact e

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}

/-- Only the quadratic part of the opposite-branch calculation is needed. -/
theorem coldRate (sc : Scale c s) (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (ne : x ≠ y) (mx : s.r ≤ max ‖x‖ (max ‖y‖ ‖z‖))
    (hx : Bnd s 1 x) (hy : Bnd s 1 y) (hz : Bnd s 1 z)
    (ax : ‖x‖ ≤ c.q^2) (ay : ‖y‖ ≤ c.q^2) (au : ‖z^2‖ ≤ c.q)
    (a : Hit (1*c.p+h) x (z^2)) (b : Hit (1*c.p+h) y (z^2))
    (dl : ‖rootP‖ ≤ ‖x-y‖^4) :
    ‖z^2‖^(c.p+1) ≤ ‖(c.p:K)‖^2 := by
  let F := first sc (fixedZero c) hh
  let G := second sc (fixedZero c) hh
  have ind : Independent F G := rank sc (fixedZero c) hh
  have sz := hz.pw 2
  have gn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have gl := layer (hx.sub hy)
  have ea := coldMinor sc cube hh ax au a
  have eb := coldMinor sc cube hh ay au b
  have av : Bnd s 4 (Hermite.wedge F G x (z^2)) :=
    ea.trans (dl.trans (pow_le_pow_left₀ (norm_nonneg _) gl 4))
  have dd : Bnd s 2 ((Hermite.wedge F G x (z^2)-Hermite.wedge F G y (z^2))/(x-y)) := by
    rw [Bnd,norm_div,div_le_iff₀ gn]
    refine (subBound ea eb).trans (dl.trans ?_)
    rw [show 4 = 3+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ gn.le gl 3).trans (s.drop (by decide))) gn.le
  obtain ⟨q,m⟩ := center sc ind hx hy sz ne (av.weaken (by decide)) dd
  have f := wedgeCubic (fixedZero c) q hx sz av
  obtain ⟨_,t,et,side⟩ := signPair c hx hz mx (localQuad c (fixedZero c).le hx f) m
  have sl := slopeSize q sc side.normA sz
  have r := (mul_le_mul_of_nonneg_left sl (norm_nonneg _)).trans
    (coldSlope sc cube hh ax au a)
  have pr : 0 < ‖rootP‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  rw [loc,norm_div,norm_pow,norm_pow,side.normA,div_mul_eq_mul_div,div_le_iff₀
    (pow_pos pr _),← pow_succ,← pow_succ',← norm_pow,cube] at r
  rw [← et,norm_pow,side.size,← pow_mul,Nat.mul_comm,pow_mul]
  exact pow_le_pow_left₀ (pow_pos s.pos _).le r _

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}

/-- If both contacts reduce to zero in the top prime window, the heat alone
already pays for both derivative denominators. This does not assert merger. -/
theorem firstWindow [IsAlgClosed K] (cov : Covers c.U) (cube : rootP^3 = (c.p:K))
    (hh : h < c.p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < 1)
    (a : Hit (1*c.p+h) x u) (b : Hit (1*c.p+h) y u) (ne : x ≠ y) :
    ‖u‖^(c.p+1) ≤ ‖(c.p:K)‖^2 := by
  have hp := c.large
  have hi : (1*c.p+h)/c.p < c.p := by
    apply (Nat.div_lt_iff_lt_mul c.prime.pos).mpr
    have t := Nat.mul_le_mul_right c.p (show 2 ≤ c.p by omega)
    omega
  have gap := rawGap c (by omega) hi a b ne
  have su := heatFloor hh le_rfl (by omega) cov cube a b hx hy hu gap
  have sx := spatial hh (by omega) cov cube a hx su
  have sy := spatial hh (by omega) cov cube b hy su
  obtain ⟨z,hz2⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  subst u
  have hz : ‖z‖ < 1 := by
    rw [norm_pow] at hu
    exact lt_of_not_ge fun e => hu.not_ge (one_le_pow₀ e)
  have me : ‖x-y‖ ≤ max ‖x‖ (max ‖y‖ ‖z‖) := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  let s : Radius := ⟨_,(norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le me,max_lt hx (max_lt hy hz)⟩
  have dg : ‖x-y‖ < 1 := me.trans_lt s.lt
  have sc : Scale c s :=
    ⟨(show ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1) from gap).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (show ‖x-y‖ ≤ s.r from me) _).trans (s.drop (by omega)))⟩
  have dl : ‖rootP‖ ≤ ‖x-y‖^4 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,cube,← pow_mul]
    exact (show ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1) from gap).trans (pow_le_pow_of_le_one (norm_nonneg _) dg.le (by omega))
  exact coldRate sc cube hh ne le_rfl (oneLayer (le_max_left _ _))
    (oneLayer (le_max_of_le_right (le_max_left _ _)))
    (oneLayer (le_max_of_le_right (le_max_right _ _))) sx sy su a b dl

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x y u : PadicAlgCl p}

lemma heatPayment (large : 41 ≤ p) (le : p ≤ n) (nu : u ≠ 0)
    (b : ‖u‖^(p+1) ≤ ‖(p:PadicAlgCl p)‖^2) : (3:ℝ)/2 ≤ n*ord p u := by
  have t := log_le_log (pow_pos (norm_pos_iff.mpr nu) _) b
  rw [baseNorm,log_pow,log_pow] at t
  have g : (2:ℝ) ≤ (p+1:ℝ) * ord p u := by
    rw [ord,← mul_div_assoc,le_div_iff_of_neg (logBase p)]
    push_cast at t
    exact t
  have a : (3:ℝ) ≤ p := by exact_mod_cast (show 3 ≤ p by omega)
  have q : (p:ℝ) ≤ n := by exact_mod_cast le
  have o : 0 ≤ ord p u := by
    by_contra! h
    exact (mul_neg_of_pos_of_neg (by positivity : (0:ℝ)<p+1) h).not_ge (by linarith)
  linarith only [g,mul_le_mul_of_nonneg_right q o,mul_le_mul_of_nonneg_right a o]

theorem bothFirst (large : 41 ≤ p) (le : p ≤ n) (one : n/p=1)
    (a : Hit n x u) (b : Hit n y u) (ne : x ≠ y) (nu : u ≠ 0)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : (3:ℝ)/2 ≤ n*ord p u := by
  obtain ⟨c,e,cov,sc⟩ := localField p large
  have cube : c.scale^3 = (c.p:PadicAlgCl p) := by rwa [e]
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel (by omega : 2 ≤ n)])).2
  have d : ‖u‖ < 1 := hu.eq_or_lt.resolve_left
    (Hermite.noUnit c cov cube (by rw [e];omega) (by rw [e];omega) a b ne hx hy)
  have bare : 1*c.p+n%c.p=n := by
    rw [e,← one,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have g := firstWindow cov cube (Nat.mod_lt n c.prime.pos) hx hy d
    (by rw [bare];exact a) (by rw [bare];exact b) ne
  exact heatPayment large le nu (by rwa [e] at g)

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {p : ℕ} [hp : Fact p.Prime] {n : ℕ}
variable {x u : PadicAlgCl p}

lemma basicHit (hn : 2 ≤ n) (a : Hit n x u) : ‖x‖ ≤ 1 ∧ ‖u‖ ≤ 1 := by
  obtain ⟨j,rfl⟩ : ∃ j, n=j+2 := ⟨n-2,by omega⟩
  exact integralHit a

lemma unitOrd (hn : 2 ≤ n) (a : Hit n x u) (nz : x ≠ 0)
    (big : 5 ≤ p) (l : ord p x = 0) : ord p (curvature n x u) = 0 := by
  rw [ord,unitContact big hn a (orderUnit (basicHit hn a).1 nz l),log_one,zero_div]

lemma jetSite (hn : 2 ≤ n) (a : Hit n x u) (nu : u ≠ 0)
    (big : 5 ≤ p) (l : 0 < ord p x) :
    Budget.Site n p (ord p u) (ord p (curvature n x u)) :=
  JetBound.localSite p big hn a (orderPos l) nu

include hp in
lemma halfDomain (hn : 10726905041 ≤ n) (le : p ≤ n) (hi : n/2 < p) :
    41 ≤ p ∧ n.sqrt < p ∧ n/p = 1 := by
  have q : n.sqrt < p := Nat.sqrt_lt.mpr (by
    have r := Nat.mul_le_mul_right p (show 2 ≤ p by omega)
    omega)
  have lo := (Nat.le_div_iff_mul_le hp.out.pos).mpr (show 1*p ≤ n by omega)
  have ub := (Nat.div_lt_iff_lt_mul hp.out.pos).mpr (show n < 2*p by omega)
  exact ⟨by omega,q,by omega⟩

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {F : Type*} [Field F] {x y u : F} {n p : ℕ} [Fact p.Prime]

theorem usual (hn : 10726905041 ≤ n) (a : PairData n x y u) (f : F →+* PadicAlgCl p)
    (le : p ≤ n) (top : n/2 < p → ‖f x‖ < 1 → ‖f y‖ < 1 → False) :
    Nonempty (Row n p (f x) (f y) (f u)) := by
  have two : 2 ≤ n := by omega
  have A := (transport f).mp a.a
  have B := (transport f).mp a.b
  have X := (basicHit two A).1
  have Y := (basicHit two B).1
  have U := (basicHit two A).2
  have nx := (map_ne_zero_iff f f.injective).mpr a.nx
  have ny := (map_ne_zero_iff f f.injective).mpr a.ny
  have nu := (map_ne_zero_iff f f.injective).mpr a.nu
  refine standard hn le ⟨orderNonneg X,orderNonneg Y,orderNonneg U,
    jetOrd two A,jetOrd two B,unitOrd two A nx,unitOrd two B ny,
    jetSite two A nu,jetSite two B nu,fun t l r => top t (orderPos l) (orderPos r),?_,?_⟩
  · intro large lo hi mix
    rcases mix with ⟨e,l⟩|⟨e,l⟩
    · rw [e,zero_add]
      exact mixedDepth large two lo hi A B (orderUnit X nx e) (orderPos l) ny nu
    · rw [e,add_zero]
      exact mixedDepth large two lo hi B A (orderUnit Y ny e) (orderPos l) nx nu
  · intro large lo hi l r
    have L := orderPos l
    have R := orderPos r
    apply Budget.fromNorm large (norm_pos_iff.mpr nu)
    · exact (Hermite.initialBounds p large f lo hi a.a a.b a.ne L R).2.1
    · intro unmarked
      exact Hermite.contactLaw p large f lo hi unmarked a.a a.b a.ne L R

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {F : Type*} [Field F] {n p : ℕ} [pr : Fact p.Prime] {x y u : F}

/-- Apply either the genuine L13 valuation row or the paid quotient-one row. -/
theorem rowAt (hn : 10726905041 ≤ n) (a : PairData n x y u)
    (f : F →+* PadicAlgCl p) (le : p ≤ n) :
    Nonempty (Row n p (f x) (f y) (f u)) := by
  by_cases high : n/2 < p
  · obtain ⟨large,gt,one⟩ := halfDomain hn le high
    by_cases h : ‖f x‖ < 1 ∧ ‖f y‖ < 1
    · have A := (transport f).mp a.a
      have B := (transport f).mp a.b
      exact covered hn gt one A B (bothFirst large le one A B (f.injective.ne a.ne)
        ((map_ne_zero_iff f f.injective).mpr a.nu) h.1 h.2)
    exact usual hn a f le (fun _ l r => h ⟨l,r⟩)
  exact usual hn a f le (fun g => (high g).elim)

variable [CharZero F] [fin : FiniteDimensional ℚ F]
include fin

/-- The upper-range contradiction for a nonzero simultaneous pair defined
over a number field. No local facts, heights or product bounds are inputs. -/
theorem noPair (hn : 10726905041 ≤ n) (a : PairData n x y u) : False :=
  closeRows hn a (fun p _ le i => rowAt hn a (finiteAt F p i).toRingHom le)

/-- Expanded statement with genuine ordinary derivatives. -/
theorem uniqueContact (hn : 10726905041 ≤ n)
    (nx : x ≠ 0) (ny : y ≠ 0) (nu : u ≠ 0)
    (fx : (poly u n).IsRoot x) (dx : (Polynomial.derivative (poly u n)).IsRoot x)
    (fy : (poly u n).IsRoot y) (dy : (Polynomial.derivative (poly u n)).IsRoot y) :
    x=y := by
  by_contra ne
  exact noPair hn (x:=x) (y:=y) (u:=u) ⟨⟨fx,dx⟩,⟨fy,dy⟩,ne,nx,ny,nu⟩

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

variable {R S : Type*} [CommRing R] [CommRing S]

/-- Ring-valued version for specialization, with no division. -/
def model (x u : R) : ℕ → R
  | 0 => 1
  | 1 => x
  | 2 => x^2+u
  | i+3 => x*model x u (i+2) + ((i:R)+2)*u*model x u (i+1) +
    ((i:R)+2)*(i+1)*model x u i

lemma modelMap (f : R →+* S) (x u : R) (n : ℕ) :
    f (model x u n) = model (f x) (f u) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [model]
    | j+3 =>
      rw [model,model]
      simp only [map_add,map_mul,map_ofNat,map_natCast,map_one,ih (j+2) (by omega),
        ih (j+1) (by omega),ih j (by omega)]

def test (n : ℕ) (x u : R) := model x u n = 0 ∧ (n:R)*model x u (n-1) = 0

lemma testMap (f : R →+* S) {n : ℕ} {x u : R} :
    test n (f x) (f u) ↔ f (model x u n) = 0 ∧ f ((n:R)*model x u (n-1)) = 0 := by
  simp only [test,map_mul,map_natCast,modelMap]

variable {F : Type*} [Field F]

lemma modelEval (x u : F) (n : ℕ) : (poly u n).eval x = model x u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [poly,model]
    | j+3 =>
      rw [poly,model]
      simp only [Polynomial.eval_add,Polynomial.eval_mul,Polynomial.eval_C,
        Polynomial.eval_X,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

lemma contactTest (x u : F) (n : ℕ) : Place.Contact n x u ↔ test n x u := by
  cases n with
  | zero => simp [Place.Contact,Polynomial.IsRoot,poly,test,model]
  | succ j =>
    simp only [Place.Contact,Polynomial.IsRoot,polyDerivative,Polynomial.eval_mul,
      Polynomial.eval_C,modelEval,test,Nat.cast_succ,Nat.add_sub_cancel]

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

universe w

def Exclusion (n : ℕ) : Prop :=
  ∀ (F : Type w) [Field F] [CharZero F] [FiniteDimensional ℚ F],
    ∀ x y u : F, PairData n x y u → False

variable {R : Type w} [CommRing R] [Nontrivial R] [Algebra ℚ R] [Algebra.FiniteType ℚ R]

/-- A counterexample in a finitely generated algebra gives a number-field one.
The unit equation keeps the two locations distinct in every residue field. -/
theorem specialize {n : ℕ} (h : Exclusion.{w} n) (x y u v : R)
    (a : test n x u) (b : test n y u) (e : x*y*u*(x-y)*v=1) : False := by
  obtain ⟨m,hm⟩ := Ideal.exists_maximal R
  let _ := Ideal.Quotient.field m
  let A : Algebra ℚ (R ⧸ m) := inferInstance
  have finite : @FiniteDimensional ℚ (R ⧸ m) _ _ A.toModule :=
    finite_of_finite_type_of_isJacobsonRing ℚ (R ⧸ m)
  let _ : CharZero (R ⧸ m) := charZero_of_injective_algebraMap
    (algebraMap ℚ (R ⧸ m)).injective
  have eA := Subsingleton.elim A DivisionRing.toRatAlgebra
  rw [eA] at finite
  let f := Ideal.Quotient.mk m
  have t := congrArg f e
  simp only [map_mul,map_sub,map_one] at t
  have nz : f x * f y * f u * (f x - f y) * f v ≠ 0 := t.trans_ne one_ne_zero
  simp only [ne_eq,mul_eq_zero,sub_eq_zero,not_or] at nz
  have send (z : R) (l : test n z u) : Place.Contact n (f z) (f u) := by
    rw [contactTest,testMap f]
    rw [l.1,l.2,map_zero]
    trivial
  exact h _ _ _ _ ⟨send x a,send y b,nz.1.2,nz.1.1.1.1,nz.1.1.1.2,nz.1.1.2⟩

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

universe w
variable {F : Type w} [Field F] [CharZero F] {n : ℕ} {x y u : F}

theorem descend (h : Exclusion.{w} n) (a : PairData n x y u) : False := by
  let v := (x*y*u*(x-y))⁻¹
  let S : Set F := {x,y,u,v}
  have sm : S.Finite := by simp [S]
  let R := Algebra.adjoin ℚ S
  let _ : Algebra.FiniteType ℚ R := Algebra.FiniteType.adjoin_of_finite sm
  let f := R.val.toRingHom
  let X : R := ⟨x,Algebra.subset_adjoin (by simp [S])⟩
  let Y : R := ⟨y,Algebra.subset_adjoin (by simp [S])⟩
  let U : R := ⟨u,Algebra.subset_adjoin (by simp [S])⟩
  let V : R := ⟨v,Algebra.subset_adjoin (by simp [S])⟩
  have inj : Function.Injective f := fun _ _ e => Subtype.ext e
  have pull (z : R) (c : Place.Contact n (f z) (f U)) : test n z U := by
    rwa [contactTest,testMap f,map_eq_zero_iff f inj,map_eq_zero_iff f inj] at c
  refine specialize h X Y U V (pull X a.a) (pull Y a.b) ?_
  apply inj
  simp only [map_mul,map_sub,map_one]
  change x*y*u*(x-y)*(x*y*u*(x-y))⁻¹ = 1
  exact mul_inv_cancel₀ (mul_ne_zero (mul_ne_zero (mul_ne_zero a.nx a.ny) a.nu)
    (sub_ne_zero.mpr a.ne))

end
end CubicHeat.Global
end
section

namespace CubicHeat.Global
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block

universe w

/-- No algebraicity assumption. The hypotheses on the nonzero coordinates
are explicit; no finite prefix or origin exclusion is built into this result. -/
theorem upperRange {F : Type w} [Field F] [CharZero F]
    {n : ℕ} (hn : 10726905041 ≤ n) {x y u : F}
    (nx : x ≠ 0) (ny : y ≠ 0) (nu : u ≠ 0)
    (fx : (poly u n).IsRoot x) (dx : (Polynomial.derivative (poly u n)).IsRoot x)
    (fy : (poly u n).IsRoot y) (dy : (Polynomial.derivative (poly u n)).IsRoot y) :
    x=y := by
  by_contra ne
  have h : Exclusion.{w} n := fun _ _ _ _ _ _ _ a => noPair hn a
  exact descend h (x:=x) (y:=y) (u:=u) ⟨⟨fx,dx⟩,⟨fy,dy⟩,ne,nx,ny,nu⟩

theorem complexHeat {n : ℕ} (hn : 10726905041 ≤ n) {x y u : ℂ}
    (a : Place.Contact n x u) (b : Place.Contact n y u) (ne : x ≠ y) :
    x*y*u = 0 := by
  by_contra h
  simp only [mul_eq_zero,not_or] at h
  exact ne (upperRange hn h.1.1 h.1.2 h.2 a.1 a.2 b.1 b.2)

end
end CubicHeat.Global
end
