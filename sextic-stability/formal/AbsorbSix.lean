import Dominant
import SixTerms

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {A b C E d Z Q V W l s : R}

theorem multTiny {f : R →+* K} [Place f] {s p x : R} (h : Tiny f s p) (d : p ∣ x) : Tiny f s x := by
  obtain ⟨w,rfl⟩ := d
  exact h.times w

theorem absorbSix (hC : f C ≠ 0)
    (hA : f A = 0) (hE : f E = 0) (hd : f d = 0) (hq : f Q = 0) (hv : f V = 0) (hw : f W = 0)
    (rel : A*C-E^2-l^2*(V^2-Z*Q) = 0)
    (hl : Tiny f s (l^2)) (hz : Tiny f s Z) (hb : Tiny f s b)
    (j5 : Tiny f s (J5 A b C E d Z 1 Q V W l))
    (j6 : Tiny f s (J6 A b C E d Z 1 Q V W l))
    (j8 : Tiny f s (J8 A b C E d Z 1 Q V W l))
    (j9 : Tiny f s (J9 A b C E d Z 1 Q V W l))
    (j10 : Tiny f s (J10 A b C E d Z 1 Q V W l)) :
    Tiny f s A ∧ Tiny f s E ∧ Tiny f s d ∧ Tiny f s Q ∧ Tiny f s V ∧ Tiny f s W := by
  obtain ⟨p,pa,pe,pd,pq,pv,pw,g⟩ := choose6 f A E d Q V W
  by_cases h : Tiny f s p
  · exact ⟨multTiny h pa,multTiny h pe,multTiny h pd,multTiny h pq,multTiny h pv,multTiny h pw⟩
  have ps := byDvd f h
  have hp : f p = 0 := by rcases g with h|h|h|h|h|h <;> rw [← h] <;> assumption
  have hn : p ≠ 0 := fun e => h (e.symm ▸ tiny0 f s)
  obtain ⟨H,hH,rH⟩ := hl.weaken ps
  obtain ⟨z,hz0,rfl⟩ := hz.weaken ps
  obtain ⟨b',hb0,rfl⟩ := hb.weaken ps
  obtain ⟨a,rfl⟩ := pa
  obtain ⟨e,rfl⟩ := pe
  obtain ⟨m,rfl⟩ := pd
  obtain ⟨q,rfl⟩ := pq
  obtain ⟨v,rfl⟩ := pv
  obtain ⟨w,rfl⟩ := pw
  obtain ⟨r0,e0⟩ := lo0 a b' C e m z q v w l p H rH
  rw [e0] at rel
  have t0 := congrArg f ((mul_eq_zero.mp rel).resolve_left hn)
  obtain ⟨r5,e5⟩ := lo5 a b' C e m z q v w l p H rH
  rw [e5] at j5
  have t5 := (j5.weaken ps).out hn
  obtain ⟨r6,e6⟩ := lo6 a b' C e m z q v w l p H rH
  rw [e6] at j6
  have t6 := (j6.weaken ps).out hn
  obtain ⟨r8,e8⟩ := lo8 a b' C e m z q v w l p H rH
  rw [e8] at j8
  have t8 := (j8.weaken ps).out hn
  obtain ⟨r9,e9⟩ := lo9 a b' C e m z q v w l p H rH
  rw [e9] at j9
  have t9 := (j9.weaken ps).out hn
  obtain ⟨r10,e10⟩ := lo10 a b' C e m z q v w l p H rH
  rw [e10] at j10
  have t10 := (j10.weaken ps).out hn
  simp only [map_add,map_sub,map_neg,map_mul,map_ofNat,map_zero,hp,hH,hz0,hb0,mul_zero,zero_mul,
    add_zero,sub_zero] at t0 t5 t6 t8 t9 t10
  have ea : f a = 0 := (mul_eq_zero.mp t0).resolve_right hC
  have eq : f q = 0 := by rw [ea] at t5; linear_combination t5/72
  have ee : f e = 0 := by linear_combination -t6/720
  have ew : f w = 0 := (mul_eq_zero.mp t8).resolve_left (mul_ne_zero (by norm_num) hC)
  have ev : f v = 0 := (mul_eq_zero.mp t9).resolve_left (mul_ne_zero (by norm_num) hC)
  have ed : f m = 0 := by
    rw [ea,eq] at t10
    exact (mul_eq_zero.mp (show f C * f m = 0 by linear_combination -t10/6480)).resolve_left hC
  exfalso
  have no (x : R) (hx : p*x = p) (hr : f x = 0) : False := by
    have : x = 1 := mul_left_cancel₀ hn (hx.trans (mul_one p).symm)
    simp [this] at hr
  rcases g with h|h|h|h|h|h <;> exact no _ h (by assumption)
end S4
