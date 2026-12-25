import Planted
import Mathlib.RingTheory.Ideal.Quotient.Operations

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial

structure Arc (K : Type) [CommRing K] where
  a : K[X]
  b : K[X]
  c : K[X]
  d : K[X]

variable {K : Type} [Field K] [CharZero K]
def test5L (K : Type) [CommRing K] : Arc K :=
  ⟨8*X, 8*X, 640*X^2 - X, 0⟩
def test5R (K : Type) [CommRing K] : Arc K :=
  ⟨8*X, -8*X, -640*X^2 - X, 0⟩
def test9L (K : Type) [CommRing K] : Arc K :=
  ⟨-31375000*X^7 - 50*X^2, 20*X, 1 - 62500*X^5, 49500*X^4⟩
def test9R (K : Type) [CommRing K] : Arc K :=
  ⟨31375000*X^7 - 50*X^2, -20*X, 62500*X^5 + 1, 49500*X^4⟩
variable (v w : Arc K)

def Arc.point (x : K) := F (-100) (v.a.eval x) (v.b.eval x) (v.c.eval x) (v.d.eval x)
def Arc.data := out (-100) v.a v.b v.c v.d
def Arc.source := F (-100) v.a v.b v.c v.d

theorem Arc.input (x : K) (i : ℕ) :
    (v.point x).coeff i = (v.source.coeff i).eval x := by
  change _ = evalRingHom x _
  rw [Arc.source,←coeff_map,mapF,map_neg,map_ofNat]
  rfl

theorem Arc.output (x : K) (i : ℕ) :
    (record (v.point x)).coeff i = (v.data.coeff i).eval x := by
  change _ = evalRingHom x _
  rw [Arc.data,←coeff_map,mapOut,map_neg,map_ofNat,Arc.point,actual]
  rfl

def DivRecord (k m : ℕ) : Prop :=
  ∀ i ≤ k, X^m ∣ v.data.coeff (15-i) - w.data.coeff (15-i)

theorem translateDiv {k m : ℕ} (hk : k ≤ 15)
    (h : ∀ i : ℕ, 1 ≤ i → i ≤ k → X^m ∣
      (raw v.a v.b v.c v.d).coeff (15-i) - (raw w.a w.b w.c w.d).coeff (15-i)) :
    DivRecord v w k m := by
  let J := Ideal.span ({(X:K[X])^m} : Set K[X])
  let G := Ideal.Quotient.mk J
  have eq (x y : K[X]) : G x = G y ↔ X^m ∣ x-y := Ideal.Quotient.eq.trans Ideal.mem_span_singleton
  have g (i : ℕ) (lo : 1 ≤ i) (hi : i ≤ k) :
      (raw (G v.a) (G v.b) (G v.c) (G v.d)).coeff (15-i) =
      (raw (G w.a) (G w.b) (G w.c) (G w.d)).coeff (15-i) := by
    rw [← mapRaw,← mapRaw,coeff_map,coeff_map]
    exact (eq ..).2 (h i lo hi)
  intro i hi
  apply (eq ..).mp
  rw [Arc.data,Arc.data,←coeff_map,←coeff_map,mapOut,mapOut]
  by_cases z : i = 0
  · subst i
    simp only [out,raw,add_comp,mul_comp,pow_comp,X_comp,C_comp,coeff_add,coeff_C_mul,coeff_X_add_C_pow]
    norm_num [r0,Nat.choose]
  by_cases top : k = 15
  · have all : raw (G v.a) (G v.b) (G v.c) (G v.d) =
        raw (G w.a) (G w.b) (G w.c) (G w.d) := by
      ext j
      by_cases lt : j < 15
      · have z' := g (15-j) (by omega) (by omega)
        rwa [show 15-(15-j)=j by omega] at z'
      obtain he|he := eq_or_lt_of_le (le_of_not_gt lt)
      · rw [←he];norm_num [raw,coeff_C_mul,coeff_X_pow,r0]
      rw [coeff_eq_zero_of_natDegree_lt,coeff_eq_zero_of_natDegree_lt]
      all_goals exact lt_of_le_of_lt (by unfold raw;compute_degree! : _ ≤ 15) he
    rw [out,out,all]
  exact (transRaw _ _ _ _ _ _ _ _ _ (by omega : k < 15)).mpr g i (by omega) hi

theorem fiveArc : DivRecord (test5L K) (test5R K) 15 5 :=
  translateDiv _ _ (by decide) (planted5 X)
theorem nineArc : DivRecord (test9L K) (test9R K) 10 9 :=
  translateDiv _ _ (by decide) (planted9 X)

end S4
