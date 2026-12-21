import Matching
import Mathlib.RingTheory.Trace.Basic

noncomputable section
namespace WildTrace
variable {p t j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B)

omit [Fact p.Prime] in
lemma equivalent_of_iso (φ : A ≃ₐ[R] B) : Equivalent R A B := by
  refine ⟨φ.toLinearEquiv, fun z => ?_⟩
  change Algebra.trace R B (φ z ^ 3) = _
  rw [← map_pow, Algebra.trace_eq_of_algEquiv]

include N in
lemma eval_equiv (hs : 0 < s) (he : 0 < E) (hn : IsNilpotent N.x) (y : B) (hy : At N.x 1 y)
    (hf : evalAt p E (algebraMap R B a) y = 0) :
    Nonempty (Order p E a ≃ₐ[R] B) := by
  have h : Polynomial.aeval y (trinomial p E a) = 0 := by
    rw [eval_trinomial, ← add_assoc]; exact hf
  let F : Order p E a →ₐ[R] B :=
    AdjoinRoot.liftAlgHom (trinomial p E a) (Algebra.ofId R B) y h
  have hroot : F (AdjoinRoot.root (trinomial p E a)) = y :=
    AdjoinRoot.liftAlgHom_root _ _ _ _
  have hx : y ∣ N.x := by
    obtain ⟨u,hu,rfl⟩ := hy
    obtain ⟨v,rfl⟩ := hu
    exact ⟨↑v⁻¹, by rw [pow_one, mul_assoc, Units.mul_inv, mul_one]⟩
  have hnil := nil_of_factor hn (by simpa using hy.dvd : N.x ∣ y)
  have iso_surj : Function.Surjective F := by
    have approx (k : ℕ) (z : B) : ∃ w : Order p E a, y^k ∣ z - F w := by
      induction k generalizing z with
      | zero => exact ⟨0,by simp⟩
      | succ k ih =>
        obtain ⟨r,v,hv⟩ := N.split z
        obtain ⟨u,hu⟩ := dvd_mul_of_dvd_left hx v
        obtain ⟨w,c,hc⟩ := ih u
        refine ⟨algebraMap R _ r + AdjoinRoot.root (trinomial p E a)*w,c,?_⟩
        rw [map_add, F.commutes, map_mul, hroot, hv, hu, pow_succ']
        linear_combination y * hc
    obtain ⟨k,hk⟩ := hnil
    intro z
    obtain ⟨w,hw⟩ := approx k z
    rw [hk,zero_dvd_iff,sub_eq_zero] at hw
    exact ⟨w,hw.symm⟩
  have : Fact (1 < p^s) := ⟨(Fact.out : p.Prime).one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  let M₀ := standard p a he
  have : Finite (Order p E a) := Finite.of_injective M₀.b.equivFun M₀.b.equivFun.injective
  let g := (M₀.move N 1).symm
  have inj := Finite.injective_iff_surjective.mpr (g.surjective.comp iso_surj)
  exact ⟨AlgEquiv.ofBijective F ⟨fun _ _ h' => inj (congrArg g h'),iso_surj⟩⟩

namespace Digit
variable (W : Digit p t j s)

include N in
lemma common_ring (ha : IsUnit a) (heq : W.residue a = W.residue b) :
    Nonempty (Order p E a ≃ₐ[R] B) := by
  have hd : (p:B) ∣ algebraMap R B a - algebraMap R B b := by
    have h : W.residue (a-b) = 0 := by rw [map_sub,heq,sub_self]
    rw [← map_sub]
    generalize a-b = c at h ⊢
    obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:R) = c := ⟨c.val, ZMod.natCast_zmod_val _⟩
    rw [map_natCast, ZMod.natCast_eq_zero_iff] at h
    rw [map_natCast]
    exact Nat.cast_dvd_cast h
  obtain ⟨y,hy,hf⟩ := match_root Fact.out W.pos (W.generator_nil N)
    (W.ramification N) (ha.map (algebraMap R B)) hd (root N)
  exact eval_equiv N (by have := W.level; omega) (by have := W.dim; omega) (W.generator_nil N) y hy hf

include M N in
theorem final_digit (ha : IsUnit a) (hb : IsUnit b) (hj : t < j) :
    Equivalent R A B ↔ W.residue a = W.residue b := by
  constructor
  · rintro ⟨F,hF⟩
    obtain ⟨φ,_,_⟩ := descend (tr R A) (tr R B) F.toAddEquiv (six_unit W.large) hF
    exact W.label_necessary M N hb hj φ
  · intro h
    obtain ⟨f⟩ := W.common_ring M ha rfl
    obtain ⟨g⟩ := W.common_ring N ha h
    exact equivalent_of_iso (f.symm.trans g)

end Digit
end WildTrace
