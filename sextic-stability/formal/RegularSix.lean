import CornerSix
import ChartFive

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {A b C E d a B c e D s t : R}

theorem regularSix 
    (norm : f A ≠ 0 ∨ f b ≠ 0 ∨ f C ≠ 0 ∨ f d ≠ 0)
    (same : f A = f a ∧ f b = f B ∧ f C = f c ∧ f E = f e ∧ f d = f D)
    (r : E^2 = A*C) (r' : e^2 = a*c) (near : Near f s t A b C E d a B c e D) :
    Tiny f s (b-B) ∧ Tiny f (s^2) (C-c) ∧ Tiny f (s^2) (E-e) ∧ Tiny f (s^2) (d-D) := by
  obtain ⟨mA,hA,rfl,rfl⟩ := halfPair f A a
  obtain ⟨mb,hb,rfl,rfl⟩ := halfPair f b B
  obtain ⟨mC,hC,rfl,rfl⟩ := halfPair f C c
  obtain ⟨mE,hE,rfl,rfl⟩ := halfPair f E e
  obtain ⟨md,hd,rfl,rfl⟩ := halfPair f d D
  obtain ⟨l,U,Z,Q,V,W,g1,g2,g3,g4,g5,gu,dir⟩ := chartFive f hb hA hC hE hd
  subst hb hA hC hE hd
  have mid (x y : R) (g : f (x+l*y) = f (x-l*y)) : f l = 0 ∨ f y = 0 := by
    simp only [map_add,map_sub,map_mul] at g
    exact mul_eq_zero.mp (show f l*f y=0 by linear_combination g/2)
  have h0 : f l = 0 := by
    by_contra h
    rcases same with ⟨g1,g2,g3,g4,g5⟩
    simp only [(mid _ _ g1).resolve_left h,(mid _ _ g2).resolve_left h,
      (mid _ _ g3).resolve_left h,(mid _ _ g4).resolve_left h,(mid _ _ g5).resolve_left h] at dir
    simp at dir
  simp only [map_add,map_mul,h0,zero_mul,add_zero] at norm
  have midRes : Tiny f s (l*U) ∧ Tiny f (s^2) (l*Q) ∧ Tiny f (s^2) (l*V) ∧ Tiny f (s^2) (l*W) := by
    by_cases h : Tiny f (s^2) l
    · exact ⟨(h.times U).weaken (dvd_pow_self _ (by decide)),h.times _,h.times _,h.times _⟩
    have dv := byDvd f h
    have hn : l ≠ 0 := fun e => h (e.symm ▸ tiny0 f _)
    exact cornerSix f h0 hn dv norm (by tauto) gu r r' near
  obtain ⟨u,q,v,w⟩ := midRes
  refine ⟨?_,?_,?_,?_⟩
  · convert u.left 2 using 1; ring
  · convert q.left 2 using 1; ring
  · convert v.left 2 using 1; ring
  · convert w.left 2 using 1; ring
end S4
