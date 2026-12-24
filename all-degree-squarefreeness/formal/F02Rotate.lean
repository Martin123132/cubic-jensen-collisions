import F01Move
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
open Orbit Finish CubicAppell.Multiplicity
attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {n : ℕ}

lemma rotated {t : A} (r : t^3=1) (x u : A) (i : ℕ) :
    model (t*x) (t^2*u) i = t^i * model x u i := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 | 1 | 2 => simp [model] <;> ring
    | j+3 =>
      rw [model,model,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      linear_combination - t^j * (((j:A)+2)*(j+1)*model x u j) * r

lemma scalePoint {t : A} (r : t^3=1) (i : Bad n) :
    ∃ j : Bad n, loc j=t^2*loc i ∧ ht j=t*ht i := by
  obtain ⟨y,d⟩ := existsPair i
  have nz : t ≠ 0 := fun s => by simp [s] at r
  have c (x : A) (e : CubicHeat.Place.Contact n x (ht i)) :
      CubicHeat.Place.Contact n (t^2*x) (t*ht i) := by
    have a : (t^2)^3=1 := by rw [← pow_mul,mul_comm,pow_mul,r,one_pow]
    have b : (t^2)^2=t := by rw [← pow_mul,show 2*2=3+1 by decide,pow_succ,r,one_mul]
    have w (j : ℕ) := rotated a x (ht i) j
    simp only [b] at w
    have f := (contactTest _ _ _).mp e
    rw [contactTest,test,w,w,f.1,mul_zero,mul_left_comm (n:A),f.2,mul_zero]
    exact ⟨rfl,rfl⟩
  have a : PairData n (t^2*loc i) (t^2*y) (t*ht i) :=
    ⟨c _ d.a,c _ d.b,(mul_right_injective₀ (pow_ne_zero 2 nz)).ne d.ne,
      mul_ne_zero (pow_ne_zero 2 nz) d.nx,mul_ne_zero (pow_ne_zero 2 nz) d.ny,
      mul_ne_zero nz d.nu⟩
  exact ⟨⟨(_, _),_,a⟩,rfl,rfl⟩

open scoped Classical

theorem six (i : Bad n) :
    6 ≤ Fintype.card {j : Bad n // ht j ^ 3 = ht i ^ 3} := by
  classical
  obtain ⟨ζ,hζ⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot A 3
  obtain ⟨y,s,t⟩ := mate i
  let l (b : Bool) := if b then i else y
  have htL (b : Bool) : ht (l b) = ht i := by cases b <;> simp [l,s]
  have inj : Function.Injective l := by
    intro b c e
    cases b <;> cases c <;> simp [l,t,t.symm] at *
  have eq (a : Fin 3) : (ζ^a.val)^3=1 := by
    rw [← pow_mul,mul_comm,pow_mul,hζ.pow_eq_one,one_pow]
  choose m mx mu using fun v : Fin 3 × Bool => scalePoint (eq v.1) (l v.2)
  let f (v : Fin 3 × Bool) : {j : Bad n // ht j ^ 3 = ht i ^ 3} :=
    ⟨m v,by rw [mu,htL,mul_pow,eq,one_mul]⟩
  have one : Function.Injective f := by
    rintro ⟨a,b⟩ ⟨c,d⟩ e
    have w : m (a,b) = m (c,d) := congrArg Subtype.val e
    have v := congrArg ht w
    rw [mu,mu,htL,htL] at v
    have r : a=c := Fin.ext (hζ.pow_inj a.isLt c.isLt (mul_right_cancel₀ (existsPair i).choose_spec.nu v))
    subst c
    have g := congrArg loc w
    rw [mx,mx] at g
    have nz : ζ^a.val ≠ 0 := fun z => by have b := eq a; simp [z] at b
    have p := inj (apart _ _ (mul_left_cancel₀ (pow_ne_zero 2 nz) g) ((htL b).trans (htL d).symm))
    exact Prod.ext rfl p
  simpa using Fintype.card_le_of_injective f one

end
end CubicHeat.Cert
