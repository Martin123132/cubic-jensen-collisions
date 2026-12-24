import RealWitness
import Simple
import Mathlib.Analysis.Complex.Polynomial.Basic

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000

/-- Prefix identification on a specified subclass of centred monic sextics. -/
def Identifies {K : Type} [Field K] (P : K[X] → Prop) (k : ℕ) : Prop :=
  ∀ ⦃p q⦄, Sext p → Sext q → P p → P q → Matches k p q → Mirrors p q

lemma complex_cube (a : ℂ) : ∃ l : ℂ, l^3 = a :=
  IsAlgClosed.exists_pow_nat_eq a (by decide)

/-- The entire nontrivial fibre through ten is the displayed two-point
pair modulo reflection. The same statement holds through eleven. -/
theorem tenth_iff {p q : ℂ[X]} (hp : Sext p) (hq : Sext q) :
    Matches 10 p q ↔ Mirrors p q ∨ Exceptional p q := by
  refine ⟨classify complex_cube hp hq, ?_⟩
  rintro (hm|he)
  · exact mirror_matches hp hm _
  exact (exception_exact hp hq he).1.shorten (by decide)

theorem eleventh_iff {p q : ℂ[X]} (hp : Sext p) (hq : Sext q) :
    Matches 11 p q ↔ Mirrors p q ∨ Exceptional p q := by
  refine ⟨fun h => (tenth_iff hp hq).mp (h.shorten (by decide)), ?_⟩
  rintro (hm|he)
  · exact mirror_matches hp hm _
  exact (exception_exact hp hq he).1

theorem classification {p q : ℂ[X]} (hp : Sext p) (hq : Sext q) :
    (Matches 10 p q ∧ ¬ Mirrors p q) ↔ Exceptional p q := by
  refine ⟨fun h => ((tenth_iff hp hq).mp h.1).resolve_left h.2, ?_⟩
  exact fun h => ⟨(tenth_iff hp hq).mpr (.inr h),exceptional_distinct h⟩

theorem exceptional_consequences {p q : ℂ[X]} (hp : Sext p) (hq : Sext q)
    (h : Exceptional p q) :
    ¬ Mirrors p q ∧ Matches 11 p q ∧ ¬ Matches 12 p q ∧
      Squarefree (record p) ∧ Squarefree (record q) := by
  obtain ⟨h11,h12⟩ := exception_exact hp hq h
  exact ⟨exceptional_distinct h,h11,h12,exceptional_squarefree h⟩

def exceptionalV : ℂ := Complex.I * (Real.sqrt 21 : ℂ)
def plus : ℂ[X] := X^6 + C 40 * X^3 + C (40 + 120*exceptionalV)
def minus : ℂ[X] := X^6 + C 40 * X^3 + C (40 - 120*exceptionalV)

theorem complex_witness : Sext plus ∧ Sext minus ∧ Exceptional plus minus := by
  have hv : exceptionalV ^ 2 = -21 := by
    rw [exceptionalV,mul_pow, Complex.I_sq, ← Complex.ofReal_pow,Real.sq_sqrt (by norm_num)]
    norm_num
  have h1 : plus = F 0 (1^3) 0 0 (1^6*exceptionalV) := by
    norm_num [plus,F]
  have h2 : minus = F 0 (1^3) 0 0 (-(1^6*exceptionalV)) := by
    norm_num [minus,F, sub_eq_add_neg]
  exact ⟨h1.symm ▸ sext_F ..,h2.symm ▸ sext_F ..,0,1,exceptionalV,one_ne_zero,hv,h1,.inl h2⟩

theorem complex_sharp_on (P : ℂ[X] → Prop) (hP : P plus) (hM : P minus) (k : ℕ) :
    Identifies P k ↔ 12 ≤ k := by
  constructor
  · intro hk
    obtain ⟨hp,hq,he⟩ := complex_witness
    by_contra! h
    exact exceptional_distinct he (hk hp hq hP hM ((exception_exact hp hq he).1.shorten (by omega)))
  intro hk p q hp hq _ _ h
  exact sharp_upper complex_cube hp hq (h.shorten hk)

theorem real_sharp_on (P : ℝ[X] → Prop) (hP : ∀ p, Sext p → SixReal p → P p) (k : ℕ) :
    Identifies P k ↔ 10 ≤ k := by
  constructor
  · intro hk
    obtain ⟨y,hy,hj⟩ := choose_y
    obtain ⟨hp,hq,hr,hs,hm,_,hn⟩ := real_witness y hy hj
    by_contra! h
    exact hn (hk hp hq (hP _ hp hr) (hP _ hq hs) (hm.shorten (by omega)))
  intro hk p q hp hq _ _ h
  exact real_upper hp hq (h.shorten hk)

/-- Sharp thresholds, with and without the indicated restrictions. -/
theorem thresholds (k : ℕ) :
    (Identifies (fun _ : ℂ[X] => True) k ↔ 12 ≤ k) ∧
    (Identifies (fun p : ℂ[X] => Squarefree (record p)) k ↔ 12 ≤ k) ∧
    (Identifies (fun _ : ℝ[X] => True) k ↔ 10 ≤ k) ∧
    (Identifies SixReal k ↔ 10 ≤ k) := by
  obtain ⟨h1,h2⟩ := exceptional_squarefree complex_witness.2.2
  exact ⟨complex_sharp_on _ trivial trivial k,complex_sharp_on _ h1 h2 k,
    real_sharp_on _ (fun _ _ _ => trivial) k,real_sharp_on _ (fun _ _ h => h) k⟩

end Sextic
