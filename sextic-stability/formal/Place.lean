import Recovery

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

class Place {R K : Type} [CommRing R] [Field K] (f : R →+* K) : Prop where
  total : ∀ x y : R, x ∣ y ∨ y ∣ x
  unit : ∀ x : R, f x ≠ 0 → IsUnit x

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

def Tiny (s x : R) := ∃ y, f y = 0 ∧ x = s*y

variable {f} {a b c t x y : R}
theorem Tiny.dvd (h : Tiny f a x) : a ∣ x := by
  obtain ⟨z,_,hz⟩ := h
  exact ⟨z,hz⟩
theorem Tiny.zero (h : Tiny f a x) : f x = 0 := by
  obtain ⟨z,hz,rfl⟩ := h
  simp [hz]
theorem Tiny.weaken (h : Tiny f a x) (e : b ∣ a) : Tiny f b x := by
  obtain ⟨w,rfl⟩ := e
  obtain ⟨z,hz,rfl⟩ := h
  exact ⟨w*z,by simp [hz],mul_assoc ..⟩
theorem Tiny.mul (h : Tiny f a x) (e : b ∣ y) : Tiny f (a*b) (x*y) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,rfl⟩ := e
  exact ⟨z*w,by simp [hz],by ring⟩
theorem Tiny.times (h : Tiny f a x) (b : R) : Tiny f a (x*b) := by
  simpa using h.mul (one_dvd b)
theorem Tiny.left (h : Tiny f a x) (b : R) : Tiny f a (b*x) := by
  rw [mul_comm]; exact h.times b
theorem Tiny.add (h : Tiny f a x) (g : Tiny f a y) : Tiny f a (x+y) := by
  obtain ⟨z,hz,rfl⟩ := h
  obtain ⟨w,hw,rfl⟩ := g
  exact ⟨z+w,by simp [hz,hw],by ring⟩
theorem Tiny.sub (h : Tiny f a x) (g : Tiny f a y) : Tiny f a (x-y) := by
  simpa [sub_eq_add_neg] using h.add (g.times (-1))
theorem Tiny.cancel (h : Tiny f (a*b) (a*x)) (ha : a ≠ 0) : Tiny f b x := by
  obtain ⟨z,hz,he⟩ := h
  exact ⟨z,hz,mul_left_cancel₀ ha (by rw [he,mul_assoc])⟩
theorem Tiny.out (h : Tiny f a (a*x)) (ha : a ≠ 0) : f x = 0 := by
  obtain ⟨z,hz,he⟩ := h
  rwa [mul_left_cancel₀ ha he]
theorem Tiny.of_unit (h : Tiny f a (b*x)) (hb : f b ≠ 0) : Tiny f a x := by
  obtain ⟨v,hv⟩ := (Place.unit (f:=f) b hb).exists_right_inv
  convert h.times v using 1
  rw [mul_comm b,mul_assoc,hv,mul_one]
theorem Tiny.no (h : Tiny f a x) (ha : a ≠ 0) (e : x ∣ a) : False := by
  obtain ⟨y,hy⟩ := e
  have g := h.times y
  rw [← hy] at g
  have l : Tiny f a (a*1) := by simpa using g
  simpa using l.out ha
theorem not_dvd_tiny (f : R →+* K) [Place f] (h : ¬ x ∣ a) : Tiny f a x := by
  obtain ⟨z,rfl⟩ := (Place.total (f:=f) x a).resolve_left h
  refine ⟨z,?_,rfl⟩
  by_contra hn
  obtain ⟨v,hv⟩ := (Place.unit (f:=f) z hn).exists_right_inv
  exact h ⟨v, by rw [mul_assoc,hv,mul_one]⟩

theorem byDvd (f : R →+* K) [Place f] (h : ¬ Tiny f a x) : x ∣ a :=
  by_contra fun e => h (not_dvd_tiny f e)

theorem tiny0 (f : R →+* K) (a : R) : Tiny f a 0 := ⟨0,map_zero f, by simp⟩
theorem tinyOf (e : a ∣ x) (h : f y = 0) : Tiny f a (x*y) := by
  obtain ⟨z,rfl⟩ := e
  exact ⟨z*y,by simp [h],mul_assoc ..⟩
theorem tinyOne (h : f x = 0) : Tiny f 1 x := ⟨x,h,(one_mul _).symm⟩


theorem Tiny.pow_lt {m n : ℕ} (_hm : 0 < m) (hmn : m ≤ n)
    (ha : a ≠ 0) (h : Tiny f (a^n) (x^m)) : Tiny f a x := by
  by_contra H
  exact h.no (pow_ne_zero n ha)
    ((pow_dvd_pow_of_dvd (byDvd f H) m).trans (pow_dvd_pow a hmn))

theorem Tiny.pow {m : ℕ} (h : Tiny f a x) (hm : 0 < m) : Tiny f (a^m) (x^m) := by
  obtain ⟨y,hy,rfl⟩ := h
  exact ⟨y^m, by rw [map_pow,hy,zero_pow hm.ne'], mul_pow ..⟩

theorem Tiny.neg (h : Tiny f a x) : Tiny f a (-x) := by simpa using h.times (-1)

theorem unit_dvd (f : R →+* K) [Place f] (hb : f b ≠ 0) (x : R) : b ∣ x :=
  (Place.unit (f:=f) b hb).dvd

end S4
