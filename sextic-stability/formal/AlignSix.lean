import Place

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {s z a A c C x y : R}

theorem splitSmall (sn : s ≠ 0) (h : Tiny f (s^2) (x*y)) :
    Tiny f s x ∨ Tiny f s y := by
  by_cases g : Tiny f s x
  · exact Or.inl g
  by_cases k : Tiny f s y
  · exact Or.inr k
  rw [sq] at h
  exact (h.no (mul_ne_zero sn sn) (mul_dvd_mul (byDvd f g) (byDvd f k))).elim

theorem crossSmall (_sn : s ≠ 0) (h : Tiny f s (x+y)) (p : Tiny f (s*s) (x*y)) :
    Tiny f s x ∧ Tiny f s y := by
  have hx : Tiny f s x := by
    by_contra g
    have d := byDvd f g
    have hn : x ≠ 0 := fun e => g (by rw [e];exact tiny0 f _)
    have q := (p.weaken (mul_dvd_mul d (dvd_refl s))).cancel hn
    exact g (by simpa using h.sub q)
  exact ⟨hx,by simpa using h.sub hx⟩

def Aligned (z s a c A C : R) : Prop :=
    (Tiny f (z*s) (a-A) ∧ Tiny f s (z*(c-C))) ∨
    (Tiny f (z*s) (a+A) ∧ Tiny f s (z*(c+C)))

theorem alignSix (sn : s ≠ 0) (zn : z ≠ 0)
    (aa : Tiny f (z^2*s^2) (a^2-A^2)) (cc : Tiny f (s^2) (c^2-C^2))
    (ee : Tiny f (s^2) (a*c-A*C)) : Aligned f z s a c A C := by
  have da := aa.weaken (dvd_mul_left ..)
  have cx : Tiny f (s^2) ((a-A)*(c+C)) ∧ Tiny f (s^2) ((a+A)*(c-C)) := by
    apply crossSmall f (pow_ne_zero _ sn)
    · convert ee.times 2 using 1;ring
    · convert da.mul cc.dvd using 1;ring
  rw [← mul_pow,show a^2-A^2 = (a-A)*(a+A) by ring] at aa
  rw [show c^2-C^2 = (c-C)*(c+C) by ring] at cc
  have ac := splitSmall f (mul_ne_zero zn sn) aa
  have bc := splitSmall f sn cc
  have no (x y : R) (h : Tiny f (s^2) (x*y)) (k : ¬ Tiny f (z*s) x) :
      Tiny f s (z*y) := by
    by_contra g
    have u : Tiny f (z*s*s) (x*(z*y)) := by convert (h.mul (dvd_refl z)) using 1 <;> ring
    exact u.no (mul_ne_zero (mul_ne_zero zn sn) sn) (mul_dvd_mul (byDvd f k) (byDvd f g))
  rcases ac with l|r
  · by_cases h : Tiny f (z*s) (a+A)
    · exact bc.imp (fun c => ⟨l,c.left _⟩) (fun c => ⟨h,c.left _⟩)
    exact Or.inl ⟨l,no _ _ cx.2 h⟩
  · by_cases h : Tiny f (z*s) (a-A)
    · exact bc.imp (fun c => ⟨h,c.left _⟩) (fun c => ⟨r,c.left _⟩)
    exact Or.inr ⟨r,no _ _ cx.1 h⟩

end S4
