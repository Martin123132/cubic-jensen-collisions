import Dominant

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {a b c d A B C D s : R}


def lin5 (a b c _d t : R) := 180*a^2*b + 72*c^2*t
theorem jump5 (a b c d t : R) : r5 a (t*b) (t*c) d = t*lin5 a b c d t := by
  unfold r5 lin5; ring


def lin7 (a b c d t : R) := 720*a^3*c + 1440*a^2*b^2*t + 720*a*c*d + 360*b^2*d*t
theorem jump7 (a b c d t : R) : r7 a (t*b) (t*c) d = t*lin7 a b c d t := by
  unfold r7 lin7; ring


def lin10 (a b c d t : R) := -4320*a^5*c - 18900*a^4*b^2*t + 7200*a^3*c*d + 4680*a^2*b^2*d*t + 12960*a^2*b*c^2*t^2 + 8640*a*b^3*c*t^3 + 2880*a*c*d^2 + 2916*b^5*t^4 - 1260*b^2*d^2*t - 6480*b*c^2*d*t^2 + 432*c^4*t^3
theorem jump10 (a b c d t : R) : r10 a (t*b) (t*c) d = t*lin10 a b c d t := by
  unfold r10 lin10; ring

theorem detSix {a A d c C : K} (ha : a ≠ 0) (hA : A^2 = a^2)
    (hd : d ≠ 0) (hd2 : d^2 = -21*a^4)
    (r : 720*a^3*c+720*a*c*d = 720*A^3*C+720*A*C*(-d))
    (m : -4320*a^5*c+7200*a^3*c*d+2880*a*c*d^2 =
         -4320*A^5*C+7200*A^3*C*(-d)+2880*A*C*(-d)^2) : c = 0 ∧ C = 0 := by
  have hA' : A ≠ 0 := fun h => pow_ne_zero 2 ha (by rw [← hA,h];norm_num)
  have n : a^2*(a*c-A*C)+d*(a*c+A*C) = 0 := by
    linear_combination r/720 + A*C*hA
  have l : -64800*a^4*(a*c-A*C)+7200*a^2*d*(a*c+A*C) = 0 := by
    linear_combination m - (4320*A*C*(A^2+a^2)+7200*A*C*d)*hA - 2880*(a*c-A*C)*hd2
  have x : a*c-A*C=0 := (mul_eq_zero.mp (show a^4*(a*c-A*C)=0 by
    linear_combination a^2*n/10 - l/72000)).resolve_left (pow_ne_zero _ ha)
  have y : a*c+A*C=0 := (mul_eq_zero.mp (show d*(a*c+A*C)=0 by
    linear_combination n - a^2*x)).resolve_left hd
  exact ⟨(mul_eq_zero.mp (show a*c=0 by linear_combination (x+y)/2)).resolve_left ha,
    (mul_eq_zero.mp (show A*C=0 by linear_combination (y-x)/2)).resolve_left hA'⟩

theorem exceptionSix (ha : f a ≠ 0) (hA : f A^2 = f a^2)
    (hd : f d ≠ 0) (hd2 : f d^2 = -21*f a^4) (hD : f D = -f d)
    (hb : f b = 0) (hB : f B = 0) (hc : f c = 0) (hC : f C = 0)
    (h4 : Tiny f (s^5) (r4 a b c d - r4 A B C D))
    (h5 : Tiny f (s^5) (r5 a b c d - r5 A B C D))
    (h7 : Tiny f (s^5) (r7 a b c d - r7 A B C D))
    (h10 : Tiny f (s^5) (r10 a b c d - r10 A B C D)) :
    Tiny f s (b-B) := by
  by_contra h
  have dv := byDvd f h
  have bn : b-B ≠ 0 := fun e => h (by rw [e]; exact tiny0 f _)
  have sum : Tiny f s (b+B) := by
    have q := h4.weaken ((mul_dvd_mul dv (dvd_refl s)).trans
      (show s*s ∣ s^5 by exact ⟨s^3,by ring⟩))
    rw [show r4 a b c d - r4 A B C D = -45*((b-B)*(b+B)) by unfold r4;ring] at q
    exact (q.of_unit (by norm_num [map_ofNat])).cancel bn
  obtain ⟨p,pb,pB,pc,pC,g⟩ := choose4 f b B c C
  have ps := (dvd_sub pb pB).trans dv
  have ps' := ps.trans (dvd_pow_self s (by decide : 5 ≠ 0))
  have pn : p ≠ 0 := by
    rintro rfl
    exact bn (zero_dvd_iff.mp (dvd_sub pb pB))
  have hp : f p = 0 := by rcases g with g|g|g|g <;> rw [←g] <;> assumption
  obtain ⟨x,rfl⟩ := pb
  obtain ⟨y,rfl⟩ := pB
  obtain ⟨z,rfl⟩ := pc
  obtain ⟨w,rfl⟩ := pC
  have su := sum.weaken ps
  rw [← mul_add] at su
  have t := su.out pn
  rw [map_add] at t
  rw [jump5,jump5,← mul_sub] at h5
  have e5 := (h5.weaken ps').out pn
  rw [map_sub,sub_eq_zero] at e5
  rw [jump7,jump7,← mul_sub] at h7
  have e7 := (h7.weaken ps').out pn
  rw [map_sub,sub_eq_zero] at e7
  rw [jump10,jump10,← mul_sub] at h10
  have e10 := (h10.weaken ps').out pn
  rw [map_sub,sub_eq_zero] at e10
  simp only [lin5,lin7,lin10,map_add,map_sub,map_mul,map_neg,map_pow,map_ofNat,hp,hD,
     mul_zero,zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),
     zero_pow (by decide : 4 ≠ 0),add_zero,sub_zero] at e5 e7 e10
  rw [hA] at e5
  have ex : f x-f y = 0 := (mul_eq_zero.mp (show f a^2*(f x-f y)=0 by
    linear_combination e5/180)).resolve_left (pow_ne_zero _ ha)
  have ex' : f x = 0 := by linear_combination (t+ex)/2
  have ey : f y = 0 := by linear_combination (t-ex)/2
  obtain ⟨ez,ew⟩ := detSix ha hA hd hd2 e7 e10
  have no (r : R) (hr : p*r=p) (hz : f r=0) : False := by
    rw [mul_left_cancel₀ pn (hr.trans (mul_one _).symm)] at hz; simp at hz
  rcases g with g|g|g|g <;> exact no _ g (by assumption)
end S4
