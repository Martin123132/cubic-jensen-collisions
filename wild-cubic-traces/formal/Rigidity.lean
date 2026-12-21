import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Trace.Defs
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp

/- Cubic rigidity for an additive functional. No freeness or identity
   preservation is imposed on the quotient equivalence. -/
namespace WildTrace

variable {A B R : Type*} [CommRing A] [CommRing B] [CommRing R]

def radical (T : A →+ R) : Ideal A where
  carrier := {x | ∀ y, T (x * y) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb y
    rw [add_mul, map_add, ha y, hb y, add_zero]
  smul_mem' := by
    intro a b hb y
    change T (a * b * y) = 0
    rw [mul_comm a b, mul_assoc]
    exact hb _

abbrev Reduced (T : A →+ R) := A ⧸ radical T
abbrev proj (T : A →+ R) := Ideal.Quotient.mk (radical T)

lemma proj_eq (T : A →+ R) (x y : A) :
    proj T x = proj T y ↔ ∀ z, T (x*z) = T (y*z) := by
  rw [← sub_eq_zero, ← map_sub, Ideal.Quotient.eq_zero_iff_mem]
  change (∀ z, T ((x-y)*z) = 0) ↔ _
  simp only [sub_mul, map_sub, sub_eq_zero]

lemma trace_congr (T : A →+ R) {x y : A} (h : proj T x = proj T y) : T x = T y := by
  simpa using (proj_eq T x y).mp h 1

lemma polar (T : A →+ R) (x y z : A) :
    6 * T (x*y*z) = T ((x+y+z)^3) - T ((x+y)^3) - T ((x+z)^3)
      - T ((y+z)^3) + T (x^3) + T (y^3) + T (z^3) := by
  have h : 6 • (x*y*z) = (x+y+z)^3 - (x+y)^3 - (x+z)^3 - (y+z)^3
      + x^3 + y^3 + z^3 := by rw [nsmul_eq_mul]; norm_num; ring
  have h' := congrArg T h
  rw [map_nsmul] at h'
  simpa only [nsmul_eq_mul, Nat.cast_ofNat, map_sub, map_add] using h'

variable (T : A →+ R) (U : B →+ R) (F : A ≃+ B)

theorem cubic_iff_triple (six : IsUnit (6 : R)) :
    (∀ x, U (F x ^ 3) = T (x^3)) ↔
    (∀ x y z, U (F x * F y * F z) = T (x*y*z)) := by
  constructor
  · intro h x y z
    apply six.mul_right_inj.mp
    rw [polar, polar]
    simp only [← map_add F, h]
  · intro h x
    simpa only [pow_succ, pow_zero, one_mul] using h x x x

/-- Every unmarked equivalence of cubics induces a ring equivalence of
the radical quotients, with the original map equal to a unit times it. -/
theorem descend (six : IsUnit (6 : R)) (h : ∀ x, U (F x ^ 3) = T (x^3)) :
    ∃ (φ : Reduced T ≃+* Reduced U) (u : (Reduced U)ˣ),
      ∀ x, proj U (F x) = ↑u * φ (proj T x) := by
  have ht := (cubic_iff_triple T U F six).mp h
  let g : A →+ Reduced U := (proj U).toAddMonoidHom.comp F.toAddMonoidHom
  have mult (x y : A) : g x * g y = g 1 * g (x*y) := by
    change proj U (F x) * proj U (F y) = proj U (F 1) * proj U (F (x*y))
    rw [← map_mul (proj U), ← map_mul (proj U), proj_eq]
    intro z
    obtain ⟨z,rfl⟩ := F.surjective z
    rw [ht, ht, one_mul]
  obtain ⟨a,ha⟩ := F.surjective 1
  have hu : IsUnit (g 1) := by
    have ho : g a = 1 := by change proj U (F a) = 1; rw [ha, map_one]
    have hu' : g 1 * g (a*a) = 1 := by rw [← mult, ho, mul_one]
    exact ⟨⟨g 1, g (a*a), hu', by rw [mul_comm, hu']⟩, rfl⟩
  obtain ⟨u,hu⟩ := hu
  have ker (x : A) : g x = 0 ↔ x ∈ radical T := by
    change proj U (F x) = 0 ↔ ∀ y, T (x*y) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change (∀ z, U (F x * z) = 0) ↔ _
    constructor
    · intro hx y
      simpa only [mul_one] using (ht x y 1).symm.trans
        (by rw [mul_assoc]; exact hx _)
    · intro hx z
      obtain ⟨y, rfl⟩ := F.surjective z
      rw [show F x * F y = F x * F y * F a by rw [ha, mul_one], ht, mul_assoc, hx]
  let k : A →+* Reduced U :=
    { toFun := fun x => ↑u⁻¹ * g x
      map_zero' := by simp
      map_one' := by rw [← hu]; simp
      map_add' := by intro x y; rw [map_add, mul_add]
      map_mul' := by
        intro x y
        calc
          _ = ↑u⁻¹ * (↑u⁻¹ * (g 1 * g (x*y))) := by rw [← hu, ← mul_assoc (↑u⁻¹ : Reduced U) (↑u), Units.inv_mul, one_mul]
          _ = _ := by rw [← mult]; ring }
  have hk (x : A) : k x = 0 ↔ x ∈ radical T := by
    change ↑u⁻¹ * g x = 0 ↔ _
    rw [← ker x]
    simpa only [mul_zero] using (u⁻¹).isUnit.mul_right_inj (b := g x) (c := 0)
  let e := Ideal.Quotient.lift (radical T) k (fun x hx => (hk x).mpr hx)
  have he (x : A) : e (proj T x) = k x := rfl
  have inj : Function.Injective e := by
    intro x y heq
    obtain ⟨x,rfl⟩ := Ideal.Quotient.mk_surjective x
    obtain ⟨y,rfl⟩ := Ideal.Quotient.mk_surjective y
    change e (proj T x) = e (proj T y) at heq
    rw [he, he, ← sub_eq_zero, ← map_sub, hk] at heq
    exact sub_eq_zero.mp (by rw [← map_sub]; exact Ideal.Quotient.eq_zero_iff_mem.mpr heq)
  have sur : Function.Surjective e := by
    intro z
    obtain ⟨y,hy⟩ := Ideal.Quotient.mk_surjective (I := radical U) ((u : Reduced U) * z)
    obtain ⟨x,rfl⟩ := F.surjective y
    refine ⟨proj T x, ?_⟩
    change ↑u⁻¹ * proj U (F x) = z
    rw [hy, ← mul_assoc, Units.inv_mul, one_mul]
  refine ⟨RingEquiv.ofBijective e ⟨inj,sur⟩, u, fun x => ?_⟩
  change g x = ↑u * (↑u⁻¹ * g x)
  rw [← mul_assoc, Units.mul_inv, one_mul]

/-- The factorization and the twisted functional identity are necessary
and sufficient for this particular ambient substitution. -/
theorem cubic_iff_twist (six : IsUnit (6 : R)) :
    (∀ x, U (F x ^ 3) = T (x^3)) ↔
    ∃ (φ : Reduced T ≃+* Reduced U) (u : (Reduced U)ˣ),
      (∀ x, proj U (F x) = ↑u * φ (proj T x)) ∧
      ∀ x y, proj U y = (u : Reduced U)^3 * φ (proj T x) → U y = T x := by
  constructor
  · intro h
    obtain ⟨φ,u,he⟩ := descend T U F six h
    refine ⟨φ,u,he,fun x y hy => ?_⟩
    have h₁ : proj U y = proj U (F x * F 1 * F 1) := by
      rw [hy, map_mul, map_mul, he, he, map_one, map_one]
      ring
    rw [trace_congr U h₁, (cubic_iff_triple T U F six).mp h, mul_one, mul_one]
  · rintro ⟨φ,u,he,ht⟩ x
    apply ht
    rw [map_pow, he, mul_pow, map_pow, map_pow]

end WildTrace
