import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.Nat.Choose.Factorization

section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

/-- Pick a radius away from both characteristic roots. The first factor
may be expansive; the peak estimate then runs backwards. -/
theorem chooseRadius {A B : ℝ} (_ha : 0 ≤ A) (_hb : 0 ≤ B)
    (ord : B ≤ A) (prod : A*B ≤ 9/2) :
    ∃ d : ℝ, 5/2 ≤ d ∧ d ≤ 13/4 ∧ B < d ∧
      d ≤ 13*|d-A| ∧ 1 < d*(d-B)*|d-A| := by
  rcases le_or_gt A 3 with e|e
  · refine ⟨13/4,by norm_num,le_rfl,by linarith,?_,?_⟩
    · rw [abs_of_nonneg (by linarith : 0 ≤ 13/4-A)]
      linarith
    · rw [abs_of_nonneg (by linarith : 0 ≤ 13/4-A)]
      by_cases h : A ≤ 13/5
      · nlinarith [mul_nonneg (show 0 ≤ 13/5-A by linarith) (show 0 ≤ 13/5-B by linarith)]
      · have b : B ≤ 7/4 := by nlinarith
        nlinarith [mul_nonneg (show 0 ≤ 3-A by linarith) (show 0 ≤ 7/4-B by linarith)]
  · have b : B ≤ 3/2 := by nlinarith
    refine ⟨5/2,le_rfl,by norm_num,by linarith,?_,?_⟩
    · rw [abs_of_nonpos (by linarith : 5/2-A ≤ 0)]
      linarith
    · rw [abs_of_nonpos (by linarith : 5/2-A ≤ 0)]
      nlinarith [mul_nonneg (show 0 ≤ A-3 by linarith) (show 0 ≤ 3/2-B by linarith)]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

theorem startLog {n : ℕ} (hn : 10726905041 ≤ n) : 23 ≤ log (n:ℝ) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  apply (le_log_iff_exp_le hp).mpr
  have l : exp 1 ≤ 2.72 := by linarith [Real.exp_one_lt_d9]
  have e := pow_le_pow_left₀ (exp_pos 1).le l 23
  rw [← exp_nat_mul] at e
  norm_num at e
  have c : (10726905041:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [e,c]

theorem logFactorial (n : ℕ) : (n:ℝ) * log n - n ≤ log (n.factorial:ℝ) := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Real.log_mul (by positivity)
      (by exact_mod_cast (Nat.factorial_pos n).ne')]
    by_cases h : n = 0
    · subst n; norm_num
    have t : 0 < (n:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    have v := Real.log_le_sub_one_of_pos (show 0 < ((n:ℝ)+1)/n by positivity)
    rw [Real.log_div (by positivity) t.ne'] at v
    field_simp at v
    linarith

lemma archNumbers :
    10/9 + 4/3 * log (9/2) + 2*log (13/4) < 5.49 := by
  have a : log (9/2) = 2*log 3 - log 2 := by
    rw [Real.log_div (by norm_num) (by norm_num),show (9:ℝ)=3^2 by norm_num,
      Real.log_pow]
    norm_num
  have b := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < (13/4)/3)
  rw [Real.log_div (by norm_num) (by norm_num : (3:ℝ) ≠ 0)] at b
  linarith only [a,b,Real.log_three_lt_d9,Real.log_two_gt_d9]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

/-- An elementary majorant, summed over odd integers, not just primes. -/
def pot (x : ℝ) := (log x + 7/5)/(2*x)

theorem potPos {x : ℝ} (h : 1 ≤ x) : 0 ≤ pot x := by
  have := log_nonneg h
  unfold pot
  have hx : 0 < x := by linarith
  positivity

lemma oddStep {x : ℝ} (l : 7 ≤ x) :
    log x / (x*(x-1)) ≤ pot (x-2) - pot x := by
  have h : 0 < x := by linarith
  have t : 0 < x-2 := by linarith
  have b : 0 < x-1 := by linarith
  have q := log_le_sub_one_of_pos (div_pos h t)
  rw [log_div h.ne' t.ne'] at q
  have a := (div_le_iff₀ t).mpr (show x ≤ 7/5*(x-2) by linarith)
  have s : log x + 7/5 - x/(x-2) ≤ (2*x*(x-2)) * (pot (x-2) - pot x) / 2 := by
    unfold pot
    have z : (log x - log (x-2)+1)*(x-2) ≤ x :=
      (le_div_iff₀ t).mp (le_sub_iff_add_le.mp q)
    field_simp
    linarith only [mul_le_mul_of_nonneg_left z h.le]
  have p : log x ≤ x*(x-2)*(pot (x-2) - pot x) := by linarith
  exact (div_le_div_of_nonneg_left (log_nonneg (by linarith)) (mul_pos h t)
    (show x*(x-2) ≤ x*(x-1) by nlinarith)).trans
      ((div_le_iff₀ (mul_pos h t)).mpr (by rwa [mul_comm (pot _ - _)]))

lemma logFive : log 5 ≤ 1.64 := by
  have a := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<5/2^2)
  rw [log_div (by norm_num) (by norm_num),log_pow] at a
  norm_num at a
  linarith only [a,Real.log_two_lt_d9]

lemma initialCost : log 5/(5*4) + pot 5 < 0.3861 := by
  unfold pot
  linarith [logFive]

lemma tinyCost : log 2 + log 3/2 < 1.243 := by
  linarith [log_two_lt_d9,log_three_lt_d9]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

def extra (p : ℕ) : ℝ := log p / ((p:ℝ)*(p-1:ℝ))
def odds (b : ℕ) : Finset ℕ := (range b).image (fun i => 2*i+7)

lemma extra_nonneg {p : ℕ} (h : 1 ≤ p) : 0 ≤ extra p := by
  have l : 1 ≤ (p:ℝ) := by exact_mod_cast h
  exact div_nonneg (log_nonneg l) (mul_nonneg (by positivity) (sub_nonneg.mpr l))

lemma oddSum (b : ℕ) : ∑ p ∈ odds b, extra p ≤ pot 5 := by
  unfold odds
  rw [sum_image (by intro a _ c _ e; dsimp at e; omega)]
  let g (i : ℕ) := pot (2*i+5)
  calc
    _ ≤ ∑ i ∈ range b, (g i - g (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold g extra
      push_cast
      convert oddStep (show (7:ℝ) ≤ 2*i+7 by simp) using 2 <;>
        congr 1 <;> ring
    _ = g 0 - g b := sum_range_sub' _ _
    _ ≤ pot 5 := by
      have v := potPos (show (1:ℝ) ≤ 2*b+5 by linarith [Nat.cast_nonneg (α:=ℝ) b])
      simpa [g] using (sub_le_self (g 0) v)

lemma extraSum {S : Finset ℕ} (b : ℕ)
    (hs : ∀ p ∈ S, p.Prime ∧ 5 ≤ p ∧ p ≤ b) :
    ∑ p ∈ S, extra p < 0.3861 := by
  have t : S ⊆ insert 5 (odds b) := by
    intro p e
    obtain ⟨hp,l,j⟩ := hs p e
    rw [mem_insert]
    by_cases f : p=5
    · exact .inl f
    right
    have odd := hp.eq_two_or_odd
    apply mem_image.mpr
    exact ⟨(p-7)/2,mem_range.mpr (by omega),by omega⟩
  have L (p : ℕ) (e : p ∈ odds b) : 7 ≤ p := by
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    omega
  have v : 5 ∉ odds b := fun h => by have := L _ h; omega
  have hr := sum_le_sum_of_subset_of_nonneg (f:=extra) t (by
    intro i hi _
    apply extra_nonneg
    rcases mem_insert.mp hi with rfl|h
    · norm_num
    · exact le_trans (by decide) (L _ h))
  rw [sum_insert v] at hr
  have q : extra 5 = log 5/(5*4) := by norm_num [extra]
  rw [q] at hr
  exact lt_of_le_of_lt (hr.trans (add_le_add le_rfl (oddSum b))) initialCost

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

def primes (n : ℕ) := (range (n+1)).filter Nat.Prime
def F (n : ℕ) : ℝ := log (n.factorial:ℝ)
def val (n p : ℕ) : ℝ := (n.factorial.factorization p : ℝ)
def psi (n : ℕ) : ℝ := ∑ p ∈ primes n, (Nat.log p n : ℝ) * log p
def H (n : ℕ) : ℝ := ∑ p ∈ primes n, log p / ((p:ℝ)-1)

variable {p n b : ℕ}

lemma pmem : p ∈ primes n ↔ p.Prime ∧ p ≤ n := by
  simp [primes,and_comm]

lemma incl (h : n ≤ b) : primes n ⊆ primes b := by
  intro p l
  exact pmem.mpr ⟨(pmem.mp l).1,(pmem.mp l).2.trans h⟩

lemma primeLog (h : p.Prime) : 0 ≤ log p :=
  log_nonneg (by exact_mod_cast h.one_lt.le)

lemma Fsum (h : n ≤ b) :
    F n = ∑ p ∈ primes b, val n p * log p := by
  have t : n.factorial.primeFactors ⊆ primes b := by
    intro p e
    refine pmem.mpr ⟨Nat.prime_of_mem_primeFactors e,?_⟩
    by_contra! gt
    have ne : n.factorial.factorization p ≠ 0 := Finsupp.mem_support_iff.mp e
    exact ne (Nat.factorization_factorial_eq_zero_of_lt (h.trans_lt gt))
  have e := Nat.prod_factorization_pow_eq_self (Nat.factorial_ne_zero n)
  change (∏ p ∈ n.factorial.primeFactors, p^(n.factorial.factorization p)) = n.factorial at e
  have u : (∏ p ∈ primes b, p^(n.factorial.factorization p)) = n.factorial := by
    apply Eq.trans _ e
    exact Eq.symm (prod_subset t (by
      intro p _ hp
      have z : n.factorial.factorization p = 0 := by
        by_contra v
        exact hp (Finsupp.mem_support_iff.mpr v)
      simp [z]))
  have m : (∏ p ∈ primes b, (p:ℝ)^n.factorial.factorization p) = n.factorial := by
    exact_mod_cast u
  unfold F
  rw [← m,Real.log_prod]
  · simp only [Real.log_pow,val]
  · intro p e
    have l : (0:ℝ) < p := by exact_mod_cast (pmem.mp e).1.pos
    positivity

lemma vupper (hp : p.Prime) (n : ℕ) :
    val n p ≤ (n:ℝ)/(p-1:ℝ) := by
  have t : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  apply (le_div_iff₀ (by linarith : (0:ℝ)<p-1)).mpr
  rw [← Nat.cast_one (R:=ℝ),← Nat.cast_sub hp.one_lt.le]
  unfold val
  exact_mod_cast (Nat.mul_le_mul_right (p-1)
    (Nat.factorization_factorial_le_div_pred hp n)).trans (Nat.div_mul_le_self n (p-1))

lemma legendre (hp : p.Prime) (h : Nat.log p n ≤ b) :
    val n p = ∑ i ∈ range b, ((n/p^(i+1):ℕ):ℝ) := by
  unfold val
  rw [Nat.factorization_factorial hp (Nat.lt_succ_of_le h),
    ← sum_Ico_add' _ 0 b 1, Nat.Ico_zero_eq_range, Nat.cast_sum]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

lemma factorialUpper {n : ℕ} (h : 1 ≤ n) :
    F n ≤ ((n:ℝ)+1)*log n - n + 1 := by
  induction n,h using Nat.le_induction with
  | base => norm_num [F]
  | succ n l ih =>
    have p : 0 < (n:ℝ) := by exact_mod_cast l
    have v := log_le_sub_one_of_pos (div_pos p (show 0 < (n:ℝ)+1 by positivity))
    rw [Real.log_div p.ne' (by positivity)] at v
    field_simp at v
    unfold F at *
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,log_mul (by positivity)
       (by exact_mod_cast (Nat.factorial_pos n).ne')]
    linarith

/-- Tangent line to x log x - x at y. -/
lemma tangent {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    x * log y - y ≤ x * log x - x := by
  have q := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hy.ne' hx.ne'] at q
  field_simp at q
  linarith

lemma divBounds {n d : ℕ} (hd : 0 < d) :
    ((n/d:ℕ):ℝ) ≤ (n:ℝ)/d ∧ (n:ℝ)/d < ((n/d:ℕ):ℝ)+1 := by
  have t : (0:ℝ) < d := by exact_mod_cast hd
  rw [le_div_iff₀ t,div_lt_iff₀ t]
  exact ⟨by exact_mod_cast Nat.div_mul_le_self n d,
    by exact_mod_cast ((Nat.div_lt_iff_lt_mul hd).mp (Nat.lt_succ_self (n/d)))⟩

def mainTerm (n d : ℕ) := (n:ℝ)/d*(log n - log d) - (n:ℝ)/d

lemma floors {n : ℕ} (hn : 0 < n) (d : ℕ) (hd : 0 < d) :
    mainTerm n d - log n ≤ F (n/d) ∧ F (n/d) ≤ mainTerm n d + 1 + log n := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast hn
  have pd : 0 < (d:ℝ) := by exact_mod_cast hd
  have nn := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
  let x := ((n/d:ℕ):ℝ)
  let y := (n:ℝ)/d
  have py : 0 < y := div_pos pn pd
  have ub : y ≤ n := div_le_self pn.le (by exact_mod_cast hd)
  have l : x ≤ y := (divBounds (n:=n) hd).1
  have m : y < x+1 := (divBounds (n:=n) hd).2
  rw [mainTerm,← Real.log_div pn.ne' pd.ne']
  change y*log y-y-log n ≤ _ ∧ _ ≤ y*log y-y+1+log n
  by_cases e : n/d = 0
  · have z : x = 0 := by simp [x,e]
    have q := log_nonpos py.le (show y ≤ 1 by linarith)
    have w := tangent py (by norm_num : (0:ℝ) < 1)
    rw [log_one] at w
    rw [e,show F 0 = 0 by simp [F]]
    constructor <;> nlinarith
  have px : 1 ≤ x := by unfold x; exact_mod_cast Nat.pos_of_ne_zero e
  have xp : 0 < x := by linarith
  have a := log_nonneg (px.trans l)
  have b := Real.log_le_log py ub
  have c := Real.log_le_log xp (l.trans ub)
  have first : x*log x-x ≤ F (n/d) := logFactorial _
  have last : F (n/d) ≤ (x+1)*log x-x+1 := factorialUpper (Nat.pos_of_ne_zero e)
  constructor
  · nlinarith only [first,tangent xp py,b,mul_le_mul_of_nonneg_right m.le a]
  · nlinarith only [last,tangent py xp,c,mul_le_mul_of_nonneg_right l (log_nonneg px)]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {p n m : ℕ}

lemma logZero (hp : p.Prime) (h : n < p) : Nat.log p n = 0 := by
  by_cases hn : n = 0
  · simp [hn]
  by_contra! l
  have v := (Nat.le_log_iff_pow_le hp.one_lt hn).mp (by omega : 1 ≤ Nat.log p n)
  simp only [pow_one] at v
  exact h.not_ge v

lemma stepLog (hp : p.Prime) (h : p ≤ n) :
    Nat.log p n = Nat.log p (n/p) + 1 := by
  have pn : 0 < p := hp.pos
  have hn : 0 < n := by omega
  have lo : 0 < n / p := Nat.div_pos h pn
  have g := (Nat.le_log_iff_pow_le hp.one_lt hn.ne').mpr (show
      p^(Nat.log p (n/p)+1) ≤ n by
    rw [pow_succ,← Nat.le_div_iff_mul_le pn]
    exact Nat.pow_log_le_self _ lo.ne')
  apply le_antisymm _ g
  by_contra! bad
  have u := (Nat.le_log_iff_pow_le hp.one_lt hn.ne').mp
    (show Nat.log p (n/p)+1+1 ≤ Nat.log p n by omega)
  rw [pow_succ,← Nat.le_div_iff_mul_le pn] at u
  exact (Nat.lt_pow_succ_log_self hp.one_lt _).not_ge u

lemma splitVal (hp : p.Prime) (n : ℕ) :
    val n p = (↑(n/p:ℕ):ℝ) + val (n/p) p := by
  by_cases h : n < p
  · have e := Nat.div_eq_of_lt h
    simp only [val,Nat.factorization_factorial_eq_zero_of_lt h,e,
      Nat.factorization_factorial_eq_zero_of_lt hp.pos,Nat.cast_zero,add_zero]
  rw [legendre hp (le_refl _),stepLog hp (by omega),sum_range_succ',
    legendre hp (le_refl _),add_comm]
  simp only [zero_add,pow_one,Nat.div_div_eq_div_mul,← pow_succ']

lemma count (hp : p.Prime) {b : ℕ} (h : Nat.log p n ≤ b) :
    (Nat.log p n:ℝ) =
      ∑ i ∈ range b, if 1 ≤ n / p^(i+1) then (1:ℝ) else 0 := by
  have test (i : ℕ) : 1 ≤ n/p^(i+1) ↔ i < Nat.log p n := by
    rw [Nat.le_div_iff_mul_le (pow_pos hp.pos _),one_mul]
    by_cases hn : n=0
    · simp [hn,hp.ne_zero]
    exact (Nat.le_log_iff_pow_le hp.one_lt hn).symm
  simp_rw [test]
  rw [← sum_filter]
  have e : (range b).filter (fun i => i < Nat.log p n) = range (Nat.log p n) := by
    ext; simp only [mem_range,mem_filter]; omega
  simp [e]

lemma psiSum (h : n ≤ m) :
    psi n = ∑ p ∈ primes m, (Nat.log p n:ℝ)*log p := by
  exact sum_subset (incl h) (by
    intro p hp e
    have l := (pmem.mp hp).1
    have g : n < p := lt_of_not_ge (fun a => e (pmem.mpr ⟨l,a⟩))
    simp [logZero l g])

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

/-- Only the first five positive arguments need the +1.
The general floor inequality follows from division by 30. -/
lemma wheel (j : ℕ) :
    (if 1 ≤ j then (1:ℝ) else 0) + ↑(j/2:ℕ) + ↑(j/3:ℕ) + ↑(j/5:ℕ) ≤
    (if 1 ≤ j/6 then (1:ℝ) else 0) + j + ↑(j/30:ℕ) := by
  split_ifs <;> exact_mod_cast (by omega)

lemma wheelAtPrime {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (Nat.log p n:ℝ) + val (n/2) p + val (n/3) p + val (n/5) p ≤
    (Nat.log p (n/6):ℝ) + val n p + val (n/30) p := by
  have l (d : ℕ) : Nat.log p (n/d) ≤ Nat.log p n :=
    Nat.log_mono_right (Nat.div_le_self _ _)
  rw [count hp (le_refl _),count hp (l 6),legendre hp (l 2),legendre hp (l 3),
    legendre hp (l 5),legendre hp (l 30),legendre hp (le_refl _)]
  simp only [← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have div (d : ℕ) : n/d/p^(i+1) = n/p^(i+1)/d := by
    rw [Nat.div_div_eq_div_mul,Nat.div_div_eq_div_mul,Nat.mul_comm d]
  rw [div 2,div 3,div 5,div 6,div 30]
  exact wheel _

theorem psiStep (n : ℕ) :
    psi n + F (n/2) + F (n/3) + F (n/5) ≤ psi (n/6) + F n + F (n/30) := by
  have l (d : ℕ) := Nat.div_le_self n d
  rw [psiSum le_rfl,psiSum (l 6),Fsum (l 2),Fsum (l 3),Fsum (l 5),Fsum (l 30),
    Fsum (le_refl n)]
  simp only [← sum_add_distrib,← add_mul]
  exact sum_le_sum fun p hp => mul_le_mul_of_nonneg_right (wheelAtPrime (pmem.mp hp).1 n)
    (primeLog (pmem.mp hp).1)

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

lemma mainCost (n : ℕ) : mainTerm n 1 + mainTerm n 30 - mainTerm n 2 -
    mainTerm n 3 - mainTerm n 5 ≤ 0.925*n := by
  have a : log 30 = log 2 + log 3 + log 5 := by
    rw [show (30:ℝ) = 2*3*5 by norm_num,log_mul (by norm_num) (by norm_num),
      log_mul (by norm_num) (by norm_num)]
  have b : 7/15*log 2 + 3/10*log 3 + 1/6*log 5 ≤ 0.925 := by
    linarith only [Real.log_two_lt_d9,Real.log_three_lt_d9,Real.log_five_lt_d9]
  unfold mainTerm
  push_cast
  rw [log_one,a]
  linarith only [mul_le_mul_of_nonneg_right b (Nat.cast_nonneg (α:=ℝ) n)]

lemma psiTrivial (n : ℕ) : psi n ≤ F n := by
  unfold psi
  rw [Fsum (le_refl n)]
  apply sum_le_sum
  intro p e
  have hp := (pmem.mp e).1
  apply mul_le_mul_of_nonneg_right _ (primeLog hp)
  rw [count hp le_rfl,legendre hp le_rfl]
  refine sum_le_sum fun i _ => ?_
  split
  · exact_mod_cast ‹1 ≤ n / p^(i+1)›
  · positivity

lemma psiRecur {n : ℕ} (hn : 0 < n) :
    psi n ≤ psi (n/6) + 0.925*n + 2 + 5*log n := by
  have a := (floors hn 1 (by decide)).2
  rw [Nat.div_one] at a
  linarith only [psiStep n,mainCost n,a,(floors hn 30 (by decide)).2,
    (floors hn 2 (by decide)).1,(floors hn 3 (by decide)).1,(floors hn 5 (by decide)).1]

theorem psiAll {n : ℕ} (hn : 1 ≤ n) :
    psi n ≤ 1.11*n + 5*(1+log n)^2 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have ln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast hn)
    by_cases e : n < 6
    · have l : (n:ℝ) ≤ 5 := by exact_mod_cast (by omega : n ≤ 5)
      nlinarith only [psiTrivial n,factorialUpper hn,
        mul_le_mul_of_nonneg_right l ln,ln,sq_nonneg (log n),Nat.cast_nonneg (α:=ℝ) n]
    have lt : n/6 < n := by omega
    have l : 1 ≤ n/6 := by omega
    have m := ih (n/6) lt l
    have v : (1:ℝ) ≤ (n/6:ℕ) := by exact_mod_cast l
    have g := (divBounds (n:=n) (by decide : 0 < 6)).1
    push_cast at g
    have q := Real.log_le_log (by linarith : (0:ℝ) < (n/6:ℕ)) g
    rw [Real.log_div (by exact_mod_cast (by omega : n ≠ 0)) (by norm_num)] at q
    have z := Real.log_le_log (by norm_num : (0:ℝ)<3) (by norm_num : (3:ℝ) ≤ 6)
    have f : 1+log (n/6:ℕ) ≤ log n := by linarith [Real.log_three_gt_d9]
    have r := pow_le_pow_left₀ (add_nonneg zero_le_one (log_nonneg v)) f 2
    nlinarith only [psiRecur hn,m,g,r,ln]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

lemma rootLog {x : ℝ} (h : 100000 ≤ x) :
    1 + log x ≤ 13*√(x/100000) := by
  have px : 0 < x := by linarith
  have pr : 0 < √(x/100000) := by positivity
  have eq := Real.sq_sqrt (show 0 ≤ x/100000 by positivity)
  have lo : 1 ≤ √(x/100000) := by nlinarith
  have z := Real.log_le_sub_one_of_pos pr
  have q := congrArg Real.log eq
  rw [Real.log_pow,log_div px.ne' (by norm_num)] at q
  have u : log 100000 < 12 := by
    rw [show (100000:ℝ)=10^5 by norm_num,log_pow,show (10:ℝ)=2*5 by norm_num,
      log_mul (by norm_num) (by norm_num)]
    norm_num
    linarith only [log_two_lt_d9,log_five_lt_d9]
  push_cast at q
  linarith

lemma logCut {x : ℝ} (h : 100000 ≤ x) :
    1 + log x ≤ 0.00013*x := by
  have r := rootLog h
  have t := Real.sq_sqrt (show 0 ≤ x/100000 by linarith)
  have e : 1 ≤ √(x/100000) := by nlinarith [Real.sqrt_nonneg (x/100000)]
  nlinarith

theorem psiUniform {n : ℕ} (h : 100000 ≤ n) : psi n ≤ 1.12*n := by
  have l : (100000:ℝ) ≤ n := by exact_mod_cast h
  have r := pow_le_pow_left₀ (add_nonneg zero_le_one
    (log_nonneg (by linarith : (1:ℝ) ≤ n))) (rootLog l) 2
  rw [mul_pow,Real.sq_sqrt (by positivity)] at r
  linarith [psiAll (show 1 ≤ n by omega)]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

lemma log316 : log 316 < 6 := by
  have v := rootLog (by norm_num : (100000:ℝ) ≤ 100000)
  norm_num at v
  have t := log_lt_log (by norm_num : (0:ℝ) < 316^2)
    (by norm_num : (316:ℝ)^2 < 100000)
  rw [Real.log_pow] at t
  push_cast at t
  linarith

lemma lateTail (n : ℕ) :
    ∑ p ∈ (primes n).filter (fun p => 316 < p), extra p ≤ 0.012 := by
  let f (i : ℕ) := 2*i+317
  let g (i : ℕ) := pot (2*i+315)
  have h : (primes n).filter (fun p => 316 < p) ⊆ (range n).image f := by
    intro p hp
    obtain ⟨e,l⟩ := mem_filter.mp hp
    obtain ⟨t,v⟩ := pmem.mp e
    have j := t.eq_two_or_odd
    exact mem_image.mpr ⟨(p-317)/2,mem_range.mpr (by omega),by unfold f; omega⟩
  have a := sum_le_sum_of_subset_of_nonneg (f:=extra) h (by
    intro p e _
    obtain ⟨i,_,rfl⟩ := mem_image.mp e
    apply extra_nonneg
    unfold f
    omega)
  rw [sum_image (by intro i _ j _ e; unfold f at e; omega)] at a
  refine a.trans ?_
  calc
    _ ≤ ∑ i ∈ range n, (g i-g (i+1)) := by
      refine sum_le_sum fun i _ => ?_
      unfold g f extra
      push_cast
      convert oddStep (show (7:ℝ) ≤ 2*i+317 by linarith [Nat.cast_nonneg (α:=ℝ) i])
        using 2 <;> congr 1 <;> ring
    _ = g 0 - g n := sum_range_sub' _ _
    _ ≤ 0.012 := by
      have z := potPos (show (1:ℝ) ≤ 2*n+315 by linarith [Nat.cast_nonneg (α:=ℝ) n])
      have t := log_le_log (by norm_num : (0:ℝ)<315) (by norm_num : (315:ℝ) ≤ 316)
      have l : g 0 ≤ 0.012 := by
        simp only [g,pot,Nat.cast_zero,mul_zero,zero_add]
        linarith [log316]
      exact (sub_le_self (g 0) z).trans l

lemma remainderLe (n : ℕ) {p : ℕ} (hp : p.Prime) :
    (n:ℝ)/((p:ℝ)-1) ≤ val n p + Nat.log p n + 2 := by
  have lp : (2:ℝ) ≤ p := by exact_mod_cast hp.two_le
  have pp : (0:ℝ) < p-1 := by linarith
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases e : n < p
    · have t : (n:ℝ) ≤ (p:ℝ)-1 := by
        have q : (n:ℝ)+1 ≤ p := by exact_mod_cast e
        linarith
      have u := (div_le_one pp).mpr t
      have b : 0 ≤ val n p := by unfold val; positivity
      linarith [Nat.cast_nonneg (α:=ℝ) (Nat.log p n)]
    have k : 0 < n := hp.pos.trans_le (by omega)
    have t := ih (n/p) (Nat.div_lt_self k hp.one_lt)
    rw [splitVal hp,stepLog hp (by omega),Nat.cast_add,Nat.cast_one]
    have b := Nat.mod_lt n hp.pos
    have v := Nat.mod_add_div n p
    have r : (n:ℝ) ≤ (p:ℝ)*(↑(n/p:ℕ):ℝ) + ((p:ℝ)-1) := by
      have w : (n:ℝ)+1 ≤ (p:ℝ)*(↑(n/p:ℕ):ℝ) + p := by exact_mod_cast (by omega :
        n+1 ≤ p*(n/p)+p)
      linarith
    rw [div_le_iff₀ pp] at t ⊢
    linarith only [t,r]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

def loss (n p : ℕ) : ℝ := if 316 < p then n * extra p else 12

lemma weightAtPrime {p n : ℕ} (hp : p.Prime) (le : p ≤ n) :
    n * (log p / ((p:ℝ)-1)) ≤ val n p * log p +
      (Nat.log p n:ℝ)*log p + loss n p := by
  have lp := primeLog hp
  rw [loss]
  split
  next h =>
    have l : 1 ≤ Nat.log p n :=
      Nat.le_log_of_pow_le hp.one_lt (by simpa using le)
    have t := (divBounds (n:=n) hp.pos).2.le
    have u : (n:ℝ)/p ≤ val n p + 1 := by
      rw [splitVal hp]
      have z : 0 ≤ val (n/p) p := by unfold val; positivity
      linarith
    have v := mul_le_mul_of_nonneg_right (show (n:ℝ)/p ≤ val n p + (Nat.log p n:ℝ)
      by linarith [show (1:ℝ) ≤ Nat.log p n by exact_mod_cast l]) lp
    have b : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have id : n * (log p / ((p:ℝ)-1)) = (n:ℝ)/p * log p + n * extra p := by
      unfold extra
      have := sub_pos.mpr b
      field_simp
      ring
    rw [id]
    linarith only [v]
  next h =>
    have v := mul_le_mul_of_nonneg_right (remainderLe n hp) lp
    have b := Real.log_le_log (show (0:ℝ) < p by exact_mod_cast hp.pos)
      (show (p:ℝ) ≤ 316 by exact_mod_cast le_of_not_gt h)
    rw [show n * (log p / ((p:ℝ)-1)) = (n:ℝ)/((p:ℝ)-1)*log p by ring]
    linarith [log316]

lemma lossSum {n : ℕ} (hn : 100000 ≤ n) :
    ∑ p ∈ primes n, loss n p ≤ 0.051*n := by
  have e : ((primes n).filter (fun p => ¬316 < p)) ⊆ range 317 := by
    intro p hp
    have u := (mem_filter.mp hp).2
    exact mem_range.mpr (by omega)
  have v := card_le_card e
  rw [card_range] at v
  have l : (((primes n).filter (fun p => ¬316 < p)).card:ℝ) ≤ 317 := by exact_mod_cast v
  unfold loss
  rw [sum_ite,← mul_sum,sum_const,nsmul_eq_mul]
  linarith only [mul_le_mul_of_nonneg_left (lateTail n) (Nat.cast_nonneg (α:=ℝ) n),
    l,show (100000:ℝ) ≤ n by exact_mod_cast hn]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

theorem harmonic {n : ℕ} (hn : 100000 ≤ n) : H n ≤ log n + 0.18 := by
  have pn : (100000:ℝ) ≤ n := by exact_mod_cast hn
  have g : (n:ℝ) * H n ≤ F n + psi n + ∑ p ∈ primes n, loss n p := by
    unfold H psi
    rw [Fsum (le_refl n),mul_sum,← sum_add_distrib,← sum_add_distrib]
    exact sum_le_sum fun p e => weightAtPrime (pmem.mp e).1 (pmem.mp e).2
  apply le_of_mul_le_mul_left _ (by linarith : 0 < (n:ℝ))
  linarith only [g,factorialUpper (show 1 ≤ n by omega),psiUniform hn,lossSum hn,
    logCut pn,pn]

lemma startStrong {n : ℕ} (hn : 10726905041 ≤ n) : 23.08 ≤ log (n:ℝ) := by
  have pn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have q := one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ)<25/23)
  have c : (10726905041:ℝ) ≤ n := by exact_mod_cast hn
  have v : exp 23 * (25/23) ≤ (n:ℝ) := by
    have e := pow_le_pow_left₀ (exp_pos 1).le
      (by linarith [exp_one_lt_d9] : exp 1 ≤ 2.719) 23
    rw [← exp_nat_mul] at e
    norm_num at e
    linarith only [c,e]
  have g := log_le_log (by positivity) v
  rw [log_mul (by positivity) (by norm_num),log_exp] at g
  linarith only [g,q]

lemma isLarge {n : ℕ} (hn : 10726905041 ≤ n) : 100000 ≤ n.sqrt := by
  apply Nat.le_sqrt.mpr
  omega

lemma sqrtH {n : ℕ} (hn : 10726905041 ≤ n) :
    H n.sqrt ≤ log n/2+0.18 := by
  have h := isLarge hn
  have p : (0:ℝ) < n.sqrt := by exact_mod_cast (by omega : 0 < n.sqrt)
  have t : (n.sqrt:ℝ)^2 ≤ n := by
    rw [sq]
    exact_mod_cast (Nat.le_sqrt.mp (le_refl n.sqrt))
  have l := log_le_log (by positivity) t
  rw [log_pow] at l
  push_cast at l
  linarith [harmonic h]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n p : ℕ} {t j k M z : ℝ}

/-- The two permissible inputs per location: (9), or a unit location.
No promise of uniqueness of a small location. -/
def Site (n p : ℕ) (t j : ℝ) : Prop :=
  j = 0 ∨ ∃ l : ℝ, 1/3 ≤ l ∧ (1-p*t)/2 ≤ l ∧
    j ≤ (1-l)*((n/p:ℕ):ℝ) + val (n/p) p + 2/3

def share (n p : ℕ) (t M : ℝ) := 8/9 * val n p + 4/3*n*t - M

lemma siteHalf (s : Site n p t j) (ht : 0 ≤ t) :
    j ≤ (1+p*t)/2*((n/p:ℕ):ℝ) + val (n/p) p + 2/3 := by
  rcases s with rfl|⟨l,_,e,q⟩
  · unfold val; positivity
  · exact q.trans (by gcongr; linarith)

lemma siteThird (s : Site n p t j) :
    j ≤ 2/3*((n/p:ℕ):ℝ) + val (n/p) p + 2/3 := by
  rcases s with rfl|⟨l,e,_,q⟩
  · unfold val; positivity
  · exact q.trans (by gcongr; linarith)

lemma unrestricted (hp : p.Prime) (ht : 0 ≤ t)
    (a : Site n p t j) (b : Site n p t k) :
    j+k - 4/3*n*t ≤ val n p + val (n/p) p + 4/3 := by
  have h : (p:ℝ)*((n/p:ℕ):ℝ) ≤ n := by exact_mod_cast Nat.mul_div_le n p
  rw [splitVal hp]
  linarith only [siteHalf a ht,siteHalf b ht,mul_le_mul_of_nonneg_right h ht,
    mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht]

def debit (p : ℕ) : ℝ :=
  1/((p:ℝ)-1) + if p < 5 then 1/((p:ℝ)-1) else 1/((p:ℝ)*(p-1:ℝ))

def LowData (n p : ℕ) (t j k : ℝ) : Prop :=
  0 ≤ t ∧ (if p < 5 then j+k ≤ 2*val n p else Site n p t j ∧ Site n p t k)

lemma smallDebit (hp : p.Prime) (data : LowData n p t j k) :
    8/9 * val n p - n * debit p - 4/3 ≤ share n p t (j+k) := by
  obtain ⟨ht,hd⟩ := data
  have pn : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  unfold share debit
  split
  next l =>
    simp only [l,↓reduceIte] at hd
    rw [mul_add,mul_one_div]
    linarith only [hd,mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) ht,vupper hp n]
  next l =>
    simp only [l,↓reduceIte] at hd
    rw [mul_add,mul_one_div,mul_one_div]
    have g : val (n/p) p ≤ (n:ℝ)/((p:ℝ)*(p-1:ℝ)) := by
      rw [← div_div]
      exact (vupper hp _).trans (div_le_div_of_nonneg_right (divBounds hp.pos).1
        (by linarith))
    linarith only [g,unrestricted hp ht hd.1 hd.2,vupper hp n]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n p : ℕ} {t j k m : ℝ}

def marked (n p : ℕ) : ℝ := if p ∣ 2*n+1 then 1 else 0
def reserve (n p : ℕ) : ℝ := if p ≤ n/2 then 4/3 else 0
def shallow (n p : ℕ) : ℝ :=
  if n.sqrt < p then 8/3*n*(1/((p:ℝ)*(p-1:ℝ))) else 0

def cost (n p : ℕ) : ℝ :=
  (if p ≤ n.sqrt then n*debit p else 0) + reserve n p + shallow n p +
    (n:ℝ)/n.sqrt*marked n p

/-- Existing large-prime inputs. The last case uses the conclusion
of L12 only at primes strictly above sqrt(n). -/
def HighData (n p : ℕ) (t j k m : ℝ) : Prop :=
  0 ≤ t ∧ 0 ≤ m ∧
  (j+k ≤ 0 ∨
   (j+k ≤ val n p ∧ (1 ≤ t ∨ 1 ≤ m)) ∨
   (p ≤ n/2 ∧ Site n p t j ∧ Site n p t k ∧
     1/3 ≤ p*t ∧ (¬ p ∣ 2*n+1 → (p:ℝ)-3 ≤ p*((p:ℝ)-1)*t)))

lemma highVal (hp : p.Prime) (h : n.sqrt < p) : val n p = ((n/p:ℕ):ℝ) := by
  have u : n / p < p := (Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp h)
  rw [splitVal hp,val,Nat.factorization_factorial_eq_zero_of_lt u,Nat.cast_zero,add_zero]

lemma depthBound (hp : p.Prime) (h : n.sqrt < p)
    (e : (p:ℝ)-3 ≤ p*((p:ℝ)-1)*t) :
    (4/3:ℝ)*((n/p:ℕ):ℝ) ≤ 4/3*n*t + shallow n p := by
  have l : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have b := sub_pos.mpr l
  have pn := Nat.cast_nonneg (α:=ℝ) n
  have eq : (1:ℝ)/p ≤ t + 2/((p:ℝ)*(p-1:ℝ)) := by
    field_simp
    linarith only [e]
  have v := (divBounds (n:=n) hp.pos).1
  simp only [shallow,h,↓reduceIte]
  rw [← mul_one_div (n:ℝ)] at v
  have u := mul_le_mul_of_nonneg_left eq pn
  simp only [div_eq_mul_inv] at v u ⊢
  linarith only [v,u]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n p : ℕ} {t j k m : ℝ}

def Local (n p : ℕ) (t j k m : ℝ) : Prop :=
  if p ≤ n.sqrt then LowData n p t j k ∧ 0 ≤ m else HighData n p t j k m

lemma markNonneg (n p : ℕ) : 0 ≤ marked n p := by unfold marked; split <;> norm_num
lemma reserveNonneg (n p : ℕ) : 0 ≤ reserve n p := by unfold reserve; split <;> norm_num

lemma localBudget (hn : 10726905041 ≤ n) (hp : p.Prime) (e : Local n p t j k m) :
    8/9*val n p - cost n p ≤ share n p t (j+k) + (n:ℝ)/n.sqrt*m := by
  have y := isLarge hn
  have pn := Nat.cast_nonneg (α:=ℝ) n
  have yn : 0 < (n.sqrt:ℝ) := by exact_mod_cast (by omega : 0 < n.sqrt)
  have cn := div_nonneg pn yn.le
  have ma := mul_nonneg cn (markNonneg n p)
  unfold cost
  by_cases h : p ≤ n.sqrt
  · simp only [Local,h,↓reduceIte] at e
    have l : p ≤ n/2 := by
      have q := Nat.le_sqrt.mp h
      have u := (Nat.mul_le_mul_right p hp.two_le).trans q
      omega
    simp only [reserve,shallow,h,l,not_lt.mpr h,↓reduceIte]
    linarith only [smallDebit hp e.1,ma,mul_nonneg cn e.2]
  simp only [Local,h,↓reduceIte] at e ⊢
  have l := lt_of_not_ge h
  have pl : (n.sqrt:ℝ) < p := by exact_mod_cast l
  have pp : (1:ℝ) < p := by exact_mod_cast hp.one_lt
  have s : 0 ≤ shallow n p := by
    simp only [shallow,l,↓reduceIte]
    have := sub_pos.mpr pp
    positivity
  have z := reserveNonneg n p
  have a := highVal hp l
  have r := (divBounds (n:=n) hp.pos).1.trans (div_le_div_of_nonneg_left pn yn pl.le)
  have q : val n p ≤ n := by rw [a]; exact_mod_cast Nat.div_le_self n p
  obtain ⟨ht,hm,o⟩ := e
  have f := mul_nonneg pn ht
  have g := mul_nonneg cn hm
  unfold share
  rcases o with u|⟨w,b|b⟩|⟨b,hj,hk,mid,hard⟩
  · linarith only [ma,s,z,f,g,u]
  · linarith only [ma,s,z,g,w,q,mul_le_mul_of_nonneg_left b pn]
  · linarith only [ma,s,z,f,w,a,r,mul_le_mul_of_nonneg_left b cn]
  · simp only [reserve,b,↓reduceIte]
    have ct := add_le_add (siteThird hj) (siteThird hk)
    have v : val (n/p) p = 0 := by
      rw [val,Nat.factorization_factorial_eq_zero_of_lt
        ((Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp l)),Nat.cast_zero]
    rw [v] at ct
    by_cases d : p ∣ 2*n+1
    · simp only [marked,d,↓reduceIte]
      have floor := mul_le_mul_of_nonneg_right mid (Nat.cast_nonneg (α:=ℝ) (n/p))
      have lim := mul_le_mul_of_nonneg_right
        (show (p:ℝ)*((n/p:ℕ):ℝ) ≤ n by exact_mod_cast Nat.mul_div_le n p) ht
      linarith only [ct,s,g,r,cn,floor,lim]
    · linarith only [ct,ma,g,depthBound hp l (hard d)]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n b : ℕ}

lemma cutoff (h : b ≤ n) :
    (primes n).filter (fun p => p ≤ b) = primes b := by
  ext p
  simp only [mem_filter,pmem]
  exact ⟨fun a => ⟨a.1.1,a.2⟩,fun a => ⟨⟨a.1,a.2.trans h⟩,a.2⟩⟩

lemma debitBound (b : ℕ) :
    ∑ p ∈ primes b, debit p * log p ≤ H b + 1.243 + 0.3861 := by
  have eq (p : ℕ) : debit p * log p =
      log p / ((p:ℝ)-1) + if p < 5 then log p/((p:ℝ)-1) else extra p := by
    unfold debit extra
    split <;> ring
  have sub : (primes b).filter (fun p => p < 5) ⊆ ({2,3}:Finset ℕ) := by
    intro p h
    obtain ⟨e,t⟩ := mem_filter.mp h
    have hp := (pmem.mp e).1
    have l := hp.two_le
    have d := hp.eq_two_or_odd
    simp only [mem_insert,mem_singleton]
    omega
  have t := sum_le_sum_of_subset_of_nonneg
    (f:=fun p : ℕ => log p / ((p:ℝ)-1)) sub (by
      intro p hp _
      simp only [mem_insert,mem_singleton] at hp
      rcases hp with rfl|rfl <;> norm_num <;> positivity)
  norm_num at t
  have q := extraSum (S:=(primes b).filter (fun p => ¬ p < 5)) b
    (by intro p e
        obtain ⟨h,j⟩ := mem_filter.mp e
        exact ⟨(pmem.mp h).1,by omega,(pmem.mp h).2⟩)
  simp_rw [eq]
  rw [sum_add_distrib,sum_ite]
  unfold H
  linarith only [t,tinyCost,q]

lemma thetaBound (b : ℕ) : ∑ p ∈ primes b, log p ≤ psi b := by
  refine sum_le_sum fun p e => ?_
  obtain ⟨hp,h⟩ := pmem.mp e
  have l : 1 ≤ Nat.log p b := Nat.le_log_of_pow_le hp.one_lt (by simpa using h)
  exact le_mul_of_one_le_left (primeLog hp) (by exact_mod_cast l)

lemma reserveSum (hn : 10726905041 ≤ n) :
    ∑ p ∈ primes n, reserve n p * log p ≤ 0.75*n := by
  simp only [reserve,ite_mul,zero_mul,← sum_filter,cutoff (Nat.div_le_self n 2),← mul_sum]
  have l : (↑(n/2:ℕ):ℝ)*2 ≤ n := by exact_mod_cast Nat.div_mul_le_self n 2
  linarith only [thetaBound (n/2),psiUniform (by omega : 100000 ≤ n/2),l,
    Nat.cast_nonneg (α:=ℝ) n]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ}

lemma markedSum (n : ℕ) :
    ∑ p ∈ primes n, marked n p * log p ≤ log (2*n+1:ℝ) := by
  let m := 2*n+1
  have u : m ≠ 0 := by unfold m; omega
  have eq := Nat.prod_factorization_pow_eq_self u
  change (∏ p ∈ m.primeFactors, p^m.factorization p) = m at eq
  have q : (∏ p ∈ m.primeFactors, (p:ℝ)^m.factorization p) = m := by exact_mod_cast eq
  have lg : log (2*n+1:ℝ) = ∑ p ∈ m.primeFactors, (m.factorization p:ℝ)*log p := by
    rw [show (2*n+1:ℝ) = m by unfold m; push_cast; rfl,← q,Real.log_prod]
    · simp only [Real.log_pow]
    · intro p e
      have l : (0:ℝ) < p := by exact_mod_cast Nat.pos_of_mem_primeFactors e
      positivity
  rw [lg]
  simp only [marked,ite_mul,one_mul,zero_mul,← sum_filter]
  have s : (primes n).filter (fun p => p ∣ 2*n+1) ⊆ m.primeFactors := by
    intro p e
    obtain ⟨t,h⟩ := mem_filter.mp e
    exact Nat.mem_primeFactors.mpr ⟨(pmem.mp t).1,h,u⟩
  refine le_trans (sum_le_sum_of_subset_of_nonneg (f:=fun p : ℕ => log p)
    s (by intro p hp _; exact primeLog (Nat.prime_of_mem_primeFactors hp))) ?_
  refine sum_le_sum fun p e => ?_
  have a := Nat.prime_of_mem_primeFactors e
  have l : 1 ≤ m.factorization p := a.factorization_pos_of_dvd u (Nat.dvd_of_mem_primeFactors e)
  exact le_mul_of_one_le_left (primeLog a) (by exact_mod_cast l)

def spatial (n : ℕ) := 2*log (9/2) + 4/3*log n

lemma rates (hn : 10726905041 ≤ n) :
    log n ≤ 0.00026*n.sqrt ∧ spatial n ≤ 0.001*n.sqrt ∧ log (2*n+1:ℝ) ≤ 0.001*n.sqrt := by
  have y : (100000:ℝ) ≤ n.sqrt := by exact_mod_cast isLarge hn
  have l : (1:ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have pn : (0:ℝ) < n := by linarith
  have yp : (0:ℝ) < n.sqrt := by linarith
  have v : (n:ℝ) < ((n.sqrt:ℝ)+1)^2 := by
    exact_mod_cast (Nat.sqrt_lt'.mp (Nat.lt_succ_self n.sqrt))
  have c := Real.log_le_log pn v.le
  rw [log_pow] at c
  push_cast at c
  have t := log_le_sub_one_of_pos (show (0:ℝ) < ((n.sqrt:ℝ)+1)/n.sqrt by positivity)
  rw [log_div (by positivity) yp.ne'] at t
  have q : ((n.sqrt:ℝ)+1)/n.sqrt ≤ 2 := (div_le_iff₀ yp).mpr (by linarith)
  have r : log n ≤ 0.00026*n.sqrt := by linarith only [t,c,q,logCut y]
  have a := Real.log_le_log (by norm_num : (0:ℝ) < 9/2) (by norm_num : (9:ℝ)/2 ≤ 5)
  have b := Real.log_le_log (by positivity : (0:ℝ) < 2*n+1)
    (by linarith : (2*n+1:ℝ) ≤ 3*n)
  rw [log_mul (by norm_num) pn.ne'] at b
  refine ⟨r,?_,?_⟩
  · unfold spatial; linarith only [a,r,y,log_five_lt_d9]
  · linarith only [b,r,y,log_three_lt_d9]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ}

lemma harmonicTail (hn : 10726905041 ≤ n) :
    ∑ p ∈ (primes n).filter (fun p => n.sqrt < p), extra p ≤ 0.00026 := by
  let f (i : ℕ) := n.sqrt + i + 1
  let g (i : ℕ) := log n/((n.sqrt:ℝ)+i)
  have y : (100000:ℝ) ≤ n.sqrt := by exact_mod_cast isLarge hn
  have yp : (0:ℝ) < n.sqrt := by linarith
  have s : (primes n).filter (fun p => n.sqrt < p) ⊆ (range n).image f := by
    intro p hp
    obtain ⟨t,h⟩ := mem_filter.mp hp
    have b := (pmem.mp t).2
    exact mem_image.mpr ⟨p-n.sqrt-1,mem_range.mpr (by omega),by unfold f; omega⟩
  have ln := log_nonneg (show (1:ℝ) ≤ n by exact_mod_cast (by omega : 1 ≤ n))
  let u (p : ℕ) := log n / ((p:ℝ)*(p-1:ℝ))
  have nonneg (p) (hp : p ∈ (range n).image f) : 0 ≤ u p := by
    obtain ⟨j,_,rfl⟩ := mem_image.mp hp
    unfold u f
    push_cast
    rw [add_sub_cancel_right]
    positivity
  have v : ∑ p ∈ (primes n).filter (fun p => n.sqrt < p), extra p ≤
      ∑ p ∈ (range n).image f, u p := by
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (f:=u) s (fun i hi _ => nonneg i hi))
    refine sum_le_sum fun i hi => ?_
    obtain ⟨hp,h⟩ := pmem.mp (mem_filter.mp hi).1
    have r : (1:ℝ) < i := by exact_mod_cast hp.one_lt
    exact div_le_div_of_nonneg_right (log_le_log (by linarith : 0 < (i:ℝ))
      (by exact_mod_cast h)) (by have := sub_pos.mpr r; positivity)
  rw [sum_image (by intro a _ b _ e; unfold f at e; omega)] at v
  have step (i : ℕ) : u (f i) = g i - g (i+1) := by
    unfold u f g
    push_cast
    rw [add_sub_cancel_right,← add_assoc]
    field_simp
    ring
  simp_rw [step] at v
  rw [sum_range_sub'] at v
  have e : g 0 ≤ 0.00026 := by
    simpa [g] using (div_le_iff₀ yp).mpr (rates hn).1
  exact v.trans ((sub_le_self _ (by unfold g; positivity : 0 ≤ g n)).trans e)

theorem shallowSum (hn : 10726905041 ≤ n) :
    ∑ p ∈ primes n, shallow n p * log p ≤ 0.001*n := by
  have e (p : ℕ) : shallow n p * log p =
      if n.sqrt < p then 8/3*n * extra p else 0 := by
    unfold shallow extra
    split <;> ring
  simp_rw [e]
  rw [← sum_filter,← mul_sum]
  linarith only [mul_le_mul_of_nonneg_left (harmonicTail hn) (Nat.cast_nonneg (α:=ℝ) n),
    Nat.cast_nonneg (α:=ℝ) n]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ}

lemma smallSum (hn : 10726905041 ≤ n) :
    ∑ p ∈ primes n, (if p ≤ n.sqrt then n*debit p else 0)*log p ≤
       n*(log n/2 + 0.18 + 1.243 + 0.3861) := by
  simp only [ite_mul,zero_mul,← sum_filter,cutoff (Nat.sqrt_le_self n),
    mul_assoc,← mul_sum]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  linarith only [debitBound n.sqrt,sqrtH hn]

lemma markAndSpatial (hn : 10726905041 ≤ n) :
    (n:ℝ)/n.sqrt * (∑ p ∈ primes n, marked n p * log p) +
    (n:ℝ)/n.sqrt * spatial n ≤ 0.002*n := by
  have yp : (0:ℝ) < n.sqrt := by
    have h := isLarge hn
    exact_mod_cast (by omega : 0 < n.sqrt)
  obtain ⟨_,a,b⟩ := rates hn
  rw [← mul_add]
  refine le_trans (mul_le_mul_of_nonneg_left (add_le_add ((markedSum n).trans b) a)
    (by positivity)) ?_
  field_simp
  linarith

/-- Each prime pays the constant charge at most once. -/
theorem totalCost (hn : 10726905041 ≤ n) :
    (5.52:ℝ)*n + (n:ℝ)/n.sqrt * spatial n <
    8/9*F n - ∑ p ∈ primes n, cost n p * log p := by
  have l := logFactorial n
  change (n:ℝ)*log n - n ≤ F n at l
  have pn : 0 < (n:ℝ) := by exact_mod_cast (by omega : 0 < n)
  have q (p : ℕ) : cost n p * log p =
       (if p ≤ n.sqrt then n*debit p else 0)*log p +
       reserve n p * log p + shallow n p * log p +
       (n:ℝ)/n.sqrt * (marked n p * log p) := by unfold cost; ring
  simp_rw [q]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,← mul_sum]
  linarith only [smallSum hn,reserveSum hn,shallowSum hn,markAndSpatial hn,
    l,mul_le_mul_of_nonneg_left (startStrong hn) pn.le,pn]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ}

/-- A row has one place at each prime. Rows can be numbered independently
at different primes. The spatial charge will be bounded on the total only. -/
structure Places (n : ℕ) where
  t : ℕ → ℝ
  j : ℕ → ℝ
  k : ℕ → ℝ
  m : ℕ → ℝ
  data : ∀ p ∈ primes n, Local n p (t p) (j p) (k p) (m p)

namespace Places
def finite (R : Places n) :=
  ∑ p ∈ primes n, share n p (R.t p) (R.j p + R.k p) * log p
def mass (R : Places n) := ∑ p ∈ primes n, R.m p * log p

lemma byRow (hn : 10726905041 ≤ n) (R : Places n) :
    5.52*n + (n:ℝ)/n.sqrt * spatial n < R.finite + (n:ℝ)/n.sqrt * R.mass := by
  refine (totalCost hn).trans_le ?_
  unfold finite mass
  rw [Fsum (le_refl n),mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
  refine sum_le_sum fun p l => ?_
  have hp := (pmem.mp l).1
  simpa only [add_mul,sub_mul,mul_assoc] using
    mul_le_mul_of_nonneg_right (localBudget hn hp (R.data p l)) (primeLog hp)

theorem finiteBudget {ι : Type*} (hn : 10726905041 ≤ n)
    (I : Finset ι) (hi : I.Nonempty) (R : ι → Places n)
    (massBound : ∑ i ∈ I, (R i).mass ≤ I.card*spatial n) :
    (I.card:ℝ)*(5.52*n) < ∑ i ∈ I, (R i).finite := by
  have g := sum_lt_sum_of_nonempty hi (fun i _ => byRow hn (R i))
  rw [sum_const,nsmul_eq_mul,sum_add_distrib,← mul_sum] at g
  linarith only [g,mul_le_mul_of_nonneg_left massBound (by positivity :
    (0:ℝ) ≤ (n:ℝ)/n.sqrt)]
end Places

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {L : ℝ} {n : ℕ} {P : ℕ → ℂ}

def Peak (P : ℕ → ℂ) (n : ℕ) (L M : ℝ) : Prop :=
  (∀ i ≤ n, ‖P i‖ ≤ M*L^i) ∧ ∃ j ≤ n, ‖P j‖ = M*L^j

lemma peakExists (P : ℕ → ℂ) (n : ℕ) (pos : 0 < L) :
    ∃ M, 0 ≤ M ∧ Peak P n L M := by
  obtain ⟨j,h,e⟩ := exists_max_image (range (n+1)) (fun i => ‖P i‖ / L^i)
    (nonempty_range_iff.mpr (Nat.succ_ne_zero n))
  refine ⟨‖P j‖ / L^j,by positivity,fun i l => ?_,j,Nat.le_of_lt_succ (mem_range.mp h),?_⟩
  · exact (div_le_iff₀ (pow_pos pos i)).mp (e i (mem_range.mpr (by omega)))
  · rw [div_mul_cancel₀ _ (pow_pos pos _).ne']

def filtered (P : ℕ → ℂ) (a : ℂ) (i : ℕ) := P (i+1) - a * P i

lemma twoDirections {a : ℂ} {M N : ℝ} (pos : 0 < L) (hm : 0 < M)
    (u : Peak P n L M) (v : Peak (filtered P a) n L N)
    (zero : P 0 = 0) (last : P (n+1) = 0) :
    |L-‖a‖| * M ≤ N := by
  obtain ⟨i,hi,e⟩ := u.2
  cases i with
  | zero =>
    rw [zero,norm_zero,pow_zero,mul_one] at e
    exact False.elim (hm.ne e)
  | succ j =>
    have f : ‖P (j+1)‖ ≤ ‖filtered P a j‖ + ‖a * P j‖ := by
      simpa [filtered] using norm_add_le (filtered P a j) (a * P j)
    rw [e,norm_mul] at f
    have g := f.trans (add_le_add (v.1 j (by omega))
      (mul_le_mul_of_nonneg_left (u.1 j (by omega)) (norm_nonneg a)))
    have next : ‖P (j+1+1)‖ ≤ M * L^(j+1+1) := by
      rcases lt_or_eq_of_le hi with l|l
      · exact u.1 _ (by omega)
      · rw [l,last,norm_zero]; positivity
    have t : ‖a*P (j+1)‖ ≤ ‖P (j+1+1)‖ + ‖filtered P a (j+1)‖ := by
      simpa [filtered] using norm_sub_le (P (j+1+1)) (filtered P a (j+1))
    rw [norm_mul,e] at t
    have r := t.trans (add_le_add next (v.1 _ hi))
    rw [← abs_of_pos hm,← abs_mul,abs_le]
    constructor
    · apply le_of_mul_le_mul_right _ (pow_pos pos (j+1))
      rw [pow_succ L (j+1)] at r
      linarith only [r]
    · apply le_of_mul_le_mul_right _ (pow_pos pos j)
      rw [pow_succ L j] at g
      linarith only [g]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ} {L M N : ℝ} {P : ℕ → ℂ} {a b : ℂ}

structure Row (n : ℕ) (x u : ℂ) (P : ℕ → ℂ) : Prop where
  z : P 0 = 0
  o : P 1 = 0
  last : P (n+1) = 0
  top : P n = (n.factorial:ℂ)
  step : ∀ i, i+2 ≤ n →
    P (i+3) = -u*P (i+2) - x*P (i+1) + ((n-i:ℕ):ℂ)*P i

lemma secondStep {x u : ℂ} (row : Row n x u P) (sum : a+b = -u) (prod : a*b = x)
    (i : ℕ) (l : i+2 ≤ n) :
    filtered P a (i+2) = b * filtered P a (i+1) + ((n-i:ℕ):ℂ)*P i := by
  unfold filtered
  rw [row.step i l,← sum,← prod]
  ring

lemma initialPeak {x u : ℂ} (row : Row n x u P) (sum : a+b = -u) (prod : a*b = x)
    (pos : 0 < L) (hm : 0 < M) (bL : ‖b‖ < L)
    (gain : (n:ℝ) < L * (L - ‖b‖) * |L - ‖a‖|)
    (p : Peak P n L M) (q : Peak (filtered P a) n L N) : N*L ≤ ‖P 2‖ := by
  obtain ⟨j,l,e⟩ := q.2
  match j with
  | 0 =>
    simp [filtered,row.z,row.o] at e
    rw [← e,zero_mul]
    exact norm_nonneg _
  | 1 =>
    simpa [filtered,row.o] using e.ge
  | i+2 =>
    have r := norm_add_le (b * filtered P a (i+1)) (((n-i:ℕ):ℂ)*P i)
    rw [← secondStep row sum prod i l,e,norm_mul,norm_mul,Complex.norm_natCast] at r
    have le : ((n-i:ℕ):ℝ) ≤ (n:ℝ) := by exact_mod_cast Nat.sub_le n i
    have t := r.trans (add_le_add
      (mul_le_mul_of_nonneg_left (q.1 (i+1) (by omega)) (norm_nonneg _))
      (mul_le_mul le (p.1 i (by omega)) (norm_nonneg _) (by positivity)))
    have inc : N * (L*(L-‖b‖)) ≤ n * M := by
      apply le_of_mul_le_mul_right _ (pow_pos pos i)
      rw [pow_succ L (i+1),pow_succ L i] at t
      linarith only [t]
    have lt := mul_lt_mul_of_pos_right gain hm
    have step := mul_le_mul_of_nonneg_right (twoDirections pos hm p q row.z row.last)
      (mul_nonneg pos.le (sub_nonneg.mpr bL.le))
    linarith only [lt,step,inc]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

lemma roots (x u : ℂ) : ∃ a b : ℂ, a + b = -u ∧ a*b = x ∧ ‖b‖ ≤ ‖a‖ := by
  obtain ⟨s,e⟩ := IsAlgClosed.exists_pow_nat_eq (u^2-4*x) (by decide : 0 < 2)
  let a := (-u+s)/2
  let b := (-u-s)/2
  have l : a + b = -u := by unfold a b; ring
  have m : a*b = x := by unfold a b; linear_combination -e/4
  rcases le_total ‖b‖ ‖a‖ with g|g
  · exact ⟨a,b,l,m,g⟩
  · exact ⟨b,a,(add_comm b a).trans l,(mul_comm b a).trans m,g⟩

lemma factors {r : ℝ} (hr : 2 ≤ r) (x u : ℂ) (hx : ‖x‖ ≤ 9/2*r^2) :
    ∃ (a b : ℂ) (L : ℝ), a+b = -u ∧ a*b = x ∧ 5 ≤ L ∧ L ≤ 13/4*r ∧
      ‖b‖ < L ∧ L ≤ 13*|L-‖a‖| ∧ r^3 < L*(L-‖b‖)*|L-‖a‖| := by
  have pr : 0 < r := by linarith
  obtain ⟨a,b,h,g,s⟩ := roots x u
  have hmul : (‖a‖/r)*(‖b‖/r) ≤ 9/2 := by
    rw [div_mul_div_comm,← norm_mul,g,← sq]
    exact (div_le_iff₀ (sq_pos_of_pos pr)).mpr hx
  obtain ⟨d,dl,dh,e,f,t⟩ := chooseRadius (by positivity) (by positivity)
    (div_le_div_of_nonneg_right s pr.le) hmul
  have eq : |d-‖a‖/r| * r = |d*r-‖a‖| := by
    calc
      _ = |(d-‖a‖/r)*r| := by rw [abs_mul,abs_of_pos pr]
      _ = _ := by rw [sub_mul,div_mul_cancel₀ _ pr.ne']
  refine ⟨a,b,d*r,h,g,by nlinarith, mul_le_mul_of_nonneg_right dh pr.le,
    (div_lt_iff₀ pr).mp e,?_,?_⟩
  · rw [← eq,← mul_assoc]
    exact mul_le_mul_of_nonneg_right f pr.le
  · have e2 : d*r-‖b‖ = (d-‖b‖/r)*r := by rw [sub_mul,div_mul_cancel₀ _ pr.ne']
    rw [← eq,e2]
    have good := mul_lt_mul_of_pos_right t (pow_pos pr 3)
    rw [one_mul] at good
    exact good.trans_eq (by ring)

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

theorem rowGrowth {n : ℕ} {r : ℝ} {P : ℕ → ℂ} {x u : ℂ}
    (row : Row n x u P) (hr : 2 ≤ r) (cube : r^3 = (n:ℝ)) (hx : ‖x‖ ≤ 9/2*r^2) :
    (n.factorial:ℝ) ≤ ‖P 2‖ * (13/4*r)^n := by
  obtain ⟨a,b,L,s,g,l,h,bL,e,t⟩ := factors hr x u hx
  rw [cube] at t
  have pos : 0 < L := by linarith
  obtain ⟨M,_,p⟩ := peakExists P n pos
  obtain ⟨N,_,q⟩ := peakExists (filtered P a) n pos
  have top := p.1 n le_rfl
  rw [row.top,Complex.norm_natCast] at top
  have hm : 0 < M := pos_of_mul_pos_left
    ((show (0:ℝ) < n.factorial by exact_mod_cast Nat.factorial_pos n).trans_le top)
    (pow_pos pos n).le
  have v := initialPeak row s g pos hm bL t p q
  have f := twoDirections pos hm p q row.z row.last
  have t1 : M*L ≤ 13*N := by nlinarith [mul_le_mul_of_nonneg_left e hm.le]
  have t2 : M ≤ ‖P 2‖ := by
    have i : 13 ≤ L*L := by nlinarith
    nlinarith only [v,mul_le_mul_of_nonneg_left i hm.le,mul_le_mul_of_nonneg_right t1 pos.le]
  exact top.trans (mul_le_mul t2 (pow_le_pow_left₀ pos.le h n)
    (pow_pos pos _).le (norm_nonneg _))

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ} {r : ℝ} {x y u : ℂ} {P Q : ℕ → ℂ}

lemma rowLog (row : Row n x u P) (hr : 2 ≤ r) (cube : r^3 = (n:ℝ))
    (hx : ‖x‖ ≤ 9/2*r^2) :
    0 < ‖P 2‖ ∧ log (n.factorial:ℝ) ≤ log ‖P 2‖ + n * (log (13/4) + log r) := by
  have pr : 0 < r := by linarith
  have l := rowGrowth row hr cube hx
  have p : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have hp := pos_of_mul_pos_left (p.trans_le l) (by positivity)
  have b := Real.log_le_log p l
  refine ⟨hp,?_⟩
  rwa [Real.log_mul hp.ne' (by positivity),Real.log_pow,Real.log_mul
    (by norm_num : (13/4:ℝ) ≠ 0) pr.ne'] at b

def omegaArch (n : ℕ) (u J K : ℂ) : ℂ :=
  (n.factorial:ℂ)^8 * u^(12*n) / (J*K)^9

/-- Upper bound for the actual number in (11), at one embedding. -/
theorem archBudget (p : Row n x u P) (q : Row n y u Q)
    (hr : 2 ≤ r) (cube : r^3 = (n:ℝ))
    (hx : ‖x‖ ≤ 9/2*r^2) (hy : ‖y‖ ≤ 9/2*r^2)
    (nz : u ≠ 0) (hu : ‖u‖ ≤ 9/2*r) :
    log ‖omegaArch n u (P 2) (Q 2)‖ / (9*n) < 5.49 := by
  have pr : 0 < r := by linarith
  have pn : 0 < (n:ℝ) := cube ▸ pow_pos pr 3
  have fn : 0 < (n.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos n
  have un := norm_pos_iff.mpr nz
  obtain ⟨pa,a⟩ := rowLog p hr cube hx
  obtain ⟨pb,b⟩ := rowLog q hr cube hy
  have c := Real.log_le_log un hu
  rw [Real.log_mul (by norm_num) pr.ne'] at c
  have f := logFactorial n
  have lr : log n = 3*log r := by rw [← cube, Real.log_pow]; norm_num
  rw [lr] at f
  unfold omegaArch
  rw [norm_div,norm_mul,norm_pow,norm_pow,norm_pow,norm_mul,Complex.norm_natCast,
    Real.log_div (by positivity) (by positivity),Real.log_mul (by positivity)
    (by positivity),Real.log_pow,Real.log_pow,Real.log_pow,Real.log_mul pa.ne' pb.ne']
  push_cast
  apply (div_lt_iff₀ (by positivity : (0:ℝ) < 9*n)).mpr
  linarith only [a,b,f,mul_le_mul_of_nonneg_left c pn.le,mul_lt_mul_of_pos_left archNumbers pn]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ} {ι : Type*}

/-- Two contact rows at a complex embedding, with the original height bounds. -/
structure Arch (n : ℕ) where
  r : ℝ
  x : ℂ
  y : ℂ
  u : ℂ
  P : ℕ → ℂ
  Q : ℕ → ℂ
  p : Row n x u P
  q : Row n y u Q
  hr : 2 ≤ r
  cube : r^3 = (n:ℝ)
  hx : ‖x‖ ≤ 9/2*r^2
  hy : ‖y‖ ≤ 9/2*r^2
  hu : ‖u‖ ≤ 9/2*r
  nz : u ≠ 0
  ab : x*y ≠ 0

namespace Arch
def paid (A : Arch n) := log ‖omegaArch n A.u (A.P 2) (A.Q 2)‖ / 9
def space (A : Arch n) := log ‖A.x*A.y‖

lemma paidLt (A : Arch n) : A.paid < 5.49*n := by
  have r : 0 < A.r := by linarith [A.hr]
  have v : 0 < (n:ℝ) := A.cube ▸ pow_pos r 3
  have t := archBudget A.p A.q A.hr A.cube A.hx A.hy A.nz A.hu
  unfold paid
  linarith only [(div_lt_iff₀ (by positivity : (0:ℝ) < 9*n)).mp t]

lemma spaceLe (A : Arch n) : A.space ≤ spatial n := by
  have r : 0 < A.r := by linarith [A.hr]
  have t := log_le_log (norm_pos_iff.mpr A.ab) ((norm_mul_le A.x A.y).trans
    (mul_le_mul A.hx A.hy (norm_nonneg _) (by positivity)))
  have l : log n = 3*log A.r := by rw [← A.cube,log_pow]; norm_num
  rw [log_mul (by positivity) (by positivity),log_mul (by norm_num) (by positivity),
    log_pow] at t
  unfold space spatial
  push_cast at t
  linarith only [t,l]
end Arch

/-- The two sides before imposing the product formula for Omega.
Only the summed spatial inequality is used, not a bound at each place. -/
theorem replacementBudget (hn : 10726905041 ≤ n) (I : Finset ι) (hi : I.Nonempty)
    (A : ι → Arch n) (R : ι → Places n)
    (massPF : ∑ i ∈ I, (R i).mass ≤ ∑ i ∈ I, (A i).space) :
    (∑ i ∈ I, (A i).paid) < I.card*(5.49*n : ℝ) ∧
    I.card*(5.52*n : ℝ) < ∑ i ∈ I, (R i).finite := by
  constructor
  · simpa only [sum_const,nsmul_eq_mul] using
      sum_lt_sum_of_nonempty hi (fun i _ => (A i).paidLt)
  · apply Places.finiteBudget hn I hi R
    refine massPF.trans ?_
    simpa only [sum_const,nsmul_eq_mul] using
      sum_le_sum (s := I) (fun i _ => (A i).spaceLe)

theorem incompatible (hn : 10726905041 ≤ n) (I : Finset ι) (hi : I.Nonempty)
    (A : ι → Arch n) (R : ι → Places n)
    (massPF : ∑ i ∈ I, (R i).mass ≤ ∑ i ∈ I, (A i).space)
    (omegaPF : ∑ i ∈ I, (R i).finite ≤ ∑ i ∈ I, (A i).paid) : False := by
  obtain ⟨a,b⟩ := replacementBudget hn I hi A R massPF
  have h : (I.card:ℝ)*(5.49*n) ≤ I.card*(5.52*n : ℝ) := by gcongr; norm_num
  exact (not_lt.mpr omegaPF) (a.trans_le (h.trans b.le))

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n : ℕ} {x u : ℂ} {H : ℕ → ℂ}

/-- Coefficients H_i = C_i(x,u)/i!, in the normalization of L11.
Without the factor n! in the row, the top entry and (11) would change. -/
structure Coeff (x u : ℂ) (H : ℕ → ℂ) : Prop where
  base : H 0 = 1
  pair : 2*H 2 = x*H 1 + u*H 0
  rec3 : ∀ j, ((j+3:ℕ):ℂ)*H (j+3) = x*H (j+2) + u*H (j+1) + H j

def appRow (n : ℕ) (H : ℕ → ℂ) (i : ℕ) :=
  if i ≤ n then (n.factorial:ℂ)*H (n-i) else 0

theorem rowOfCoeff (hn : 2 ≤ n) (c : Coeff x u H) (a : H n = 0) (b : H (n-1) = 0) :
    Row n x u (appRow n H) := by
  refine ⟨by simp [appRow,a],by simp [appRow,b,show 1 ≤ n by omega],
    by simp [appRow],by simp [appRow,c.base],?_⟩
  intro i hi
  have l : i+1 ≤ n := by omega
  have t : i ≤ n := by omega
  simp only [appRow,hi,l,t,↓reduceIte]
  split
  next h =>
    let j := n-(i+3)
    rw [show n-i = j+3 by unfold j; omega,show n-(i+1) = j+2 by unfold j; omega,
      show n-(i+2) = j+1 by unfold j; omega]
    change (n.factorial:ℂ)*H j = _
    linear_combination -(n.factorial:ℂ) * c.rec3 j
  next h =>
    rw [show n-i = 2 by omega,show n-(i+1) = 1 by omega,show n-(i+2) = 0 by omega]
    norm_num
    linear_combination -(n.factorial:ℂ)*c.pair

/-- A simultaneous pair, from the coefficient recurrence and height inputs. -/
def archOfCoeff {y : ℂ} {G : ℕ → ℂ} {r : ℝ}
    (hn : 2 ≤ n) (c : Coeff x u H) (d : Coeff y u G)
    (a : H n = 0) (b : H (n-1) = 0) (a' : G n = 0) (b' : G (n-1) = 0)
    (hr : 2 ≤ r) (cube : r^3 = (n:ℝ)) (hx : ‖x‖ ≤ 9/2*r^2) (hy : ‖y‖ ≤ 9/2*r^2)
    (hu : ‖u‖ ≤ 9/2*r) (nz : u ≠ 0) (ab : x*y ≠ 0) : Arch n :=
  ⟨r,x,y,u,appRow n H,appRow n G,rowOfCoeff hn c a b,rowOfCoeff hn d a' b',
    hr,cube,hx,hy,hu,nz,ab⟩

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {n p : ℕ} {a b t j k : ℝ}

/-- Inputs written in terms of the two location valuations a,b.
Only the final two fields involve a heat restriction, and both explicitly
require a quotient strictly smaller than the residue characteristic. -/
structure Valuations (n p : ℕ) (a b t j k : ℝ) : Prop where
  an : 0 ≤ a
  bn : 0 ≤ b
  tn : 0 ≤ t
  jj : j ≤ val n p
  kk : k ≤ val n p
  unitA : 5 ≤ p → a = 0 → j = 0
  unitB : 5 ≤ p → b = 0 → k = 0
  first : 5 ≤ p → 0 < a → Site n p t j
  second : 5 ≤ p → 0 < b → Site n p t k
  half : n/2 < p → 0 < a → 0 < b → False
  mixed : 41 ≤ p → 1 ≤ n/p → n/p < p →
    ((a = 0 ∧ 0 < b) ∨ (b = 0 ∧ 0 < a)) → 1 ≤ t ∨ 1 ≤ a+b
  both : 41 ≤ p → 2 ≤ n/p → n/p < p → 0 < a → 0 < b →
    1/(3*(p:ℝ)) ≤ t ∧ (¬ p ∣ 2*n+1 → (1-2/((p:ℝ)-1))/p ≤ t)

theorem domain (hn : 10726905041 ≤ n) (hp : p.Prime) (le : p ≤ n)
    (h : n.sqrt < p) : 41 ≤ p ∧ 1 ≤ n/p ∧ n/p < p := by
  refine ⟨by have := isLarge hn; omega,?_,(Nat.div_lt_iff_lt_mul hp.pos).mpr (Nat.sqrt_lt.mp h)⟩
  exact (Nat.le_div_iff_mul_le hp.pos).mpr (by simpa)

theorem ofValuations (hn : 10726905041 ≤ n) (hp : p.Prime) (le : p ≤ n)
    (v : Valuations n p a b t j k) : Local n p t j k (a+b) := by
  have fj (h : 5 ≤ p) : Site n p t j := by
    rcases v.an.eq_or_lt with e|e
    · exact Or.inl (v.unitA h e.symm)
    · exact v.first h e
  have fk (h : 5 ≤ p) : Site n p t k := by
    rcases v.bn.eq_or_lt with e|e
    · exact Or.inl (v.unitB h e.symm)
    · exact v.second h e
  have m := add_nonneg v.an v.bn
  unfold Local
  split
  · refine ⟨⟨v.tn,?_⟩,m⟩
    split
    next => linarith only [v.jj,v.kk]
    next h => exact ⟨fj (by omega),fk (by omega)⟩
  next h =>
    obtain ⟨large,lo,hi⟩ := domain hn hp le (lt_of_not_ge h)
    have five : 5 ≤ p := by omega
    have l := v.mixed large lo hi
    refine ⟨v.tn,m,?_⟩
    rcases v.an.eq_or_lt with e|e <;> rcases v.bn.eq_or_lt with q|q
    · left; rw [v.unitA five e.symm,v.unitB five q.symm]; norm_num
    · exact .inr (.inl ⟨by linarith only [v.unitA five e.symm,v.kk],l (.inl ⟨e.symm,q⟩)⟩)
    · exact .inr (.inl ⟨by linarith only [v.unitB five q.symm,v.jj],l (.inr ⟨q.symm,e⟩)⟩)
    have bnd : p ≤ n/2 := le_of_not_gt (fun g => v.half g e q)
    have d : 2 ≤ n/p := (Nat.le_div_iff_mul_le hp.pos).mpr (by omega)
    have pos : (1:ℝ) < p := by exact_mod_cast hp.one_lt
    have pn : 0 < (p:ℝ) := by linarith
    obtain ⟨f,g⟩ := v.both large d hi e q
    refine .inr (.inr ⟨bnd,fj five,fk five,?_,?_⟩)
    · exact by linarith only [(div_le_iff₀ (by positivity : (0:ℝ) < 3*p)).mp f]
    · intro nh
      have aux := (div_le_iff₀ pn).mp (g nh)
      have r := sub_pos.mpr pos
      field_simp at aux
      linarith only [aux]

end
end CubicHeat.Budget
end
section

namespace CubicHeat.Budget
noncomputable section
open Finset Real

variable {ι : Type*} {n p : ℕ}

/-- Read the two norm bounds of L12 at a nonzero heat without changing
their denominator or the marked-prime exception. -/
theorem fromNorm {w : ℝ} (hp : 41 ≤ p) (pr : 0 < w)
    (initial : w^(3*p) ≤ (p:ℝ)⁻¹)
    (deep : ¬ p ∣ 2*n+1 → w^(p*(p-1)) ≤ ((p:ℝ)⁻¹)^(p-3)) :
    1/(3*(p:ℝ)) ≤ log w / log ((p:ℝ)⁻¹) ∧
    (¬ p ∣ 2*n+1 → (1-2/((p:ℝ)-1))/p ≤ log w / log ((p:ℝ)⁻¹)) := by
  have b : (1:ℝ) < p := by exact_mod_cast (by omega : 1 < p)
  have c : 0 < (p:ℝ) := by linarith
  have ng : log ((p:ℝ)⁻¹) < 0 := by rw [Real.log_inv]; exact neg_neg_of_pos (log_pos b)
  constructor
  · have e := log_le_log (pow_pos pr _) initial
    rw [Real.log_pow] at e
    push_cast at e
    apply (le_div_iff_of_neg ng).mpr
    field_simp
    rw [one_div]
    linarith only [e]
  · intro unmarked
    have e := log_le_log (pow_pos pr _) (deep unmarked)
    rw [Real.log_pow,Real.log_pow,Nat.cast_mul,Nat.cast_sub (by omega : 1 ≤ p),
      Nat.cast_sub (by omega : 3 ≤ p)] at e
    norm_num at e
    have l := sub_pos.mpr b
    apply (le_div_iff_of_neg ng).mpr
    field_simp
    rw [one_div,Real.log_inv]
    linarith only [e]

/-- No averaged analytic inequalities are supplied as hypotheses. Both
truncated product inequalities and the pointwise contact inputs are explicit. -/
theorem noBudget (hn : 10726905041 ≤ n) (I : Finset ι) (hi : I.Nonempty)
    (A : ι → Arch n) (a b t j k : ι → ℕ → ℝ)
    (localFacts : ∀ i ∈ I, ∀ p ∈ primes n,
      Valuations n p (a i p) (b i p) (t i p) (j i p) (k i p))
    (abPF : ∑ i ∈ I, ∑ p ∈ primes n, (a i p + b i p) * log p ≤
      ∑ i ∈ I, (A i).space)
    (omegaPF : ∑ i ∈ I, ∑ p ∈ primes n,
      (8/9*val n p + 4/3*n*t i p - (j i p + k i p))*log p ≤
      ∑ i ∈ I, (A i).paid) : False := by
  let R (i : {i // i ∈ I}) : Places n :=
    ⟨t i,j i,k i,fun p => a i p + b i p,fun p h => ofValuations hn
      (pmem.mp h).1 (pmem.mp h).2 (localFacts i i.property p h)⟩
  apply incompatible hn I.attach (by simpa using hi) (fun i => A i) R
  · rw [← Finset.sum_attach I (fun i => (A i).space),
        ← Finset.sum_attach I (fun i => ∑ p ∈ primes n, (a i p + b i p) * log p)] at abPF
    exact abPF
  · rw [← Finset.sum_attach I (fun i => (A i).paid),
        ← Finset.sum_attach I (fun i => ∑ p ∈ primes n,
          (8/9*val n p + 4/3*n*t i p - (j i p + k i p))*log p)] at omegaPF
    exact omegaPF

end
end CubicHeat.Budget
end
