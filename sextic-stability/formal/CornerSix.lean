import SingularSix
import RankSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

structure Near (s t A b C E d a B c e D : R) : Prop where
  r3 : Tiny f (t^4*s^5) (G3 A b C E d - G3 a B c e D)
  r4 : Tiny f (t^4*s^5) (G4 A b C E d - G4 a B c e D)
  r5 : Tiny f (t^4*s^5) (G5 A b C E d - G5 a B c e D)
  r6 : Tiny f (t^4*s^5) (G6 A b C E d - G6 a B c e D)
  r7 : Tiny f (s^5) (G7 A b C E d - G7 a B c e D)
  r8 : Tiny f (s^5) (G8 A b C E d - G8 a B c e D)
  r9 : Tiny f (t^2*s^5) (G9 A b C E d - G9 a B c e D)
  r10 : Tiny f (s^5) (G10 A b C E d - G10 a B c e D)
  r11 : t = s ∨ Tiny f (s^5) (t^2*(G11 A b C E d - G11 a B c e D))

variable {A b C E d Z U Q V W l s t : R}

theorem cornerSix (h0 : f l = 0) (hn : l ≠ 0) (dv : l ∣ s^2)
    (norm : f A ≠ 0 ∨ f b ≠ 0 ∨ f C ≠ 0 ∨ f d ≠ 0)
    (dir : f Z ≠ 0 ∨ f U ≠ 0 ∨ f Q ≠ 0 ∨ f V ≠ 0 ∨ f W ≠ 0)
    (special : U = 1 ∨ f U = 0)
    (r : (E+l*V)^2 = (A+l*Z)*(C+l*Q)) (r' : (E-l*V)^2 = (A-l*Z)*(C-l*Q))
    (near : Near f s t (A+l*Z) (b+l*U) (C+l*Q) (E+l*V) (d+l*W)
      (A-l*Z) (b-l*U) (C-l*Q) (E-l*V) (d-l*W)) :
    Tiny f s (l*U) ∧ Tiny f (s^2) (l*Q) ∧ Tiny f (s^2) (l*V) ∧ Tiny f (s^2) (l*W) := by
  have rel : A*C-E^2-l^2*(V^2-Z*Q) = 0 := by
    apply mul_left_cancel₀ (show (2:R) ≠ 0 from fun e => by
      have := congrArg f e; norm_num [map_ofNat] at this)
    linear_combination -r-r'
  have dif : 2*E*V=A*Q+C*Z := by
    apply mul_left_cancel₀ (mul_ne_zero (show (2:R) ≠ 0 from fun e => by
      have := congrArg f e; norm_num [map_ofNat] at this) hn)
    linear_combination r-r'
  have rr : f E^2=f A*f C := by simpa [h0] using congrArg f r
  have dd : 2*f E*f V=f A*f Q+f C*f Z := by simpa [map_ofNat] using congrArg f dif
  have h3 := near.r3
  rw [sec3] at h3
  have h4 := near.r4
  rw [sec4] at h4
  have h5 := near.r5
  rw [sec5] at h5
  have h6 := near.r6
  rw [sec6] at h6
  have h7 := near.r7
  rw [sec7] at h7
  have h8 := near.r8
  rw [sec8] at h8
  have h9 := near.r9
  rw [sec9] at h9
  have h10 := near.r10
  rw [sec10] at h10
  have h11 := near.r11
  rw [sec11] at h11
  have u3 := (divideScale f hn dv (h3.weaken (dvd_mul_left ..))).zero
  have k3 : J3 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J3,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u3
  have u4 := (divideScale f hn dv (h4.weaken (dvd_mul_left ..))).zero
  have k4 : J4 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J4,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u4
  have u5 := (divideScale f hn dv (h5.weaken (dvd_mul_left ..))).zero
  have k5 : J5 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J5,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u5
  have u6 := (divideScale f hn dv (h6.weaken (dvd_mul_left ..))).zero
  have k6 : J6 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J6,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u6
  have u7 := (divideScale f hn dv h7).zero
  have k7 : J7 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J7,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u7
  have u8 := (divideScale f hn dv h8).zero
  have k8 : J8 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J8,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u8
  have u9 := (divideScale f hn dv (h9.weaken (dvd_mul_left ..))).zero
  have k9 : J9 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J9,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u9
  have u10 := (divideScale f hn dv h10).zero
  have k10 : J10 (f A) (f b) (f C) (f E) (f d) (f Z) (f U) (f Q) (f V) (f W) 0 = 0 := by
    simpa only [J10,map_neg,map_ofNat,map_mul,map_add,map_pow,map_sub,h0] using u10
  obtain ⟨_,hq,hv,hw,hu⟩ := rankSix norm rr dd k3 k4 k5 k6 k7 k8 k9 k10
  have hz : f Z = 0 := by unfold J3 at k3;linear_combination k3/20
  have nu : f U ≠ 0 := by tauto
  obtain ⟨ha,_,he,hd,hc⟩ := hu.resolve_left nu
  obtain rfl := special.resolve_right nu
  have z : Tiny f (t^4*s^5) ((2*l)*Z) := by
    rw [show (2*l)*J3 A b C E d Z 1 Q V W l = 20*((2*l)*Z) by unfold J3;ring] at h3
    exact h3.of_unit (by norm_num [map_ofNat])
  have B : Tiny f (t^4*s^5) ((2*l)*b) := by
    rw [show (2*l)*J4 A b C E d Z 1 Q V W l = -90*((2*l)*b) by unfold J4;ring] at h4
    exact h4.of_unit (by norm_num [map_ofNat])
  obtain ⟨hh,pq,pv,pw⟩ := singularSix f hc h0 hn ha he hd hq hv hw rel dif dv z B h5 h6 h8 h9 h10 h11
  exact ⟨hh.times _,pq.left _,pv.left _,pw.left _⟩

end S4
