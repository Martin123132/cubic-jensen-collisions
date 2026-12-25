import SixTerms
import Place

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {A b C E d Z Q V W l : R}

theorem forceNine (hC : f C ≠ 0) (hl : f l = 0) (hn : l ≠ 0)
    (rel : A*C-E^2-l^2*(V^2-Z*Q) = 0) (dif : 2*E*V = A*Q+C*Z)
    (pe : l^2 ∣ E) (pd : l^2 ∣ d) (pv : l^2 ∣ V) (pw : l^2 ∣ W)
    (hz : Tiny f (l^8) Z) (hb : Tiny f (l^8) b)
    (j5 : Tiny f (l^8) (J5 A b C E d Z 1 Q V W l))
    (j6 : Tiny f (l^8) (J6 A b C E d Z 1 Q V W l))
    (j9 : Tiny f (l^6) (J9 A b C E d Z 1 Q V W l))
    (j10 : Tiny f (l^4) (J10 A b C E d Z 1 Q V W l)) : False := by
  obtain ⟨e,rfl⟩ := pe
  obtain ⟨m,rfl⟩ := pd
  obtain ⟨v,ev⟩ := pv
  obtain ⟨w,rfl⟩ := pw
  obtain ⟨z,hz0,rfl⟩ := hz
  obtain ⟨b',_,rfl⟩ := hb
  have hA : l^4 ∣ A := by
    apply (IsUnit.dvd_mul_right (Place.unit (f:=f) C hC)).mp
    rw [ev] at rel
    exact ⟨e^2+l^2*v^2-l^6*z*Q, by linear_combination rel⟩
  obtain ⟨a,rfl⟩ := hA
  have hq : l^4 ∣ Q := by
    obtain ⟨y,hy⟩ := j5.dvd
    unfold J5 at hy
    apply (IsUnit.dvd_mul_left (Place.unit (f:=f) (72:R) (by norm_num [map_ofNat]))).mp
    exact ⟨l^4*y-180*a-180*l^12*z*b', by linear_combination hy⟩
  obtain ⟨q,rfl⟩ := hq
  have ea : f a*f C = f e^2 := by
    rw [ev] at rel
    have u : a*C = e^2+l^2*v^2-l^10*z*q := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hn)
      linear_combination rel
    simpa [map_ofNat,hl] using congrArg f u
  have eq : 180*f a + 72*f q = 0 := by
    have h := j5.weaken (pow_dvd_pow l (by decide : 4 ≤ 8))
    rw [show J5 (l^4*a) (l^8*b') C (l^2*e) (l^2*m) (l^8*z) 1 (l^4*q) V (l^2*w) l = l^4*(180*a+72*q+180*l^12*z*b') by unfold J5;ring] at h
    simpa [map_ofNat,hl] using h.out (pow_ne_zero _ hn)
  have ee : f e = -1/8 := by
    have h := j6.weaken (pow_dvd_pow l (by decide : 2 ≤ 8))
    rw [show J6 (l^4*a) (l^8*b') C (l^2*e) (l^2*m) (l^8*z) 1 (l^4*q) V (l^2*w) l =
      l^2*(-720*e-90+l*(80*l^9*a*z-720*V*l^5*b'-120*l*w*m-270*l^13*b'^2)) by unfold J6; ring] at h
    have t := h.out (pow_ne_zero _ hn)
    simp [map_ofNat,hl] at t
    linear_combination -t/720
  obtain ⟨x,hx⟩ := hi10 a b' C e m z q v w l
  rw [ev,hx] at j10
  obtain ⟨y,hy0,hy⟩ := j10
  have hu : f (-6480*C) ≠ 0 := by norm_num [map_ofNat,hC]
  have hm : l^4 ∣ l^2*m := by
    apply (IsUnit.dvd_mul_left (Place.unit (f:=f) _ hu)).mp
    exact ⟨y-(12960*a*C+864*C*q+8640*e+2916+l*x),by linear_combination hy⟩
  obtain ⟨d',ed⟩ := hm
  rw [ed] at hy j9
  have em : -6480*f C*f d'+(12960*f a*f C+864*f C*f q+8640*f e+2916) = 0 := by
    have u : -6480*C*d'+(12960*a*C+864*C*q+8640*e+2916+l*x) = y := by
      apply mul_left_cancel₀ (pow_ne_zero 4 hn)
      linear_combination hy
    simpa [map_ofNat,hl,hy0] using congrArg f u
  have hv : 2*e*V = l^6*(a*q+C*z) := by
    apply mul_left_cancel₀ (pow_ne_zero 2 hn)
    linear_combination dif
  obtain ⟨v',ev'⟩ : l^6 ∣ V := by
    apply (IsUnit.dvd_mul_left (Place.unit (f:=f) (2*e) (by norm_num [map_ofNat,ee]))).mp
    exact ⟨_,hv⟩
  rw [ev'] at j9 hv
  have eV : 2*f e*f v' = f a*f q := by
    have u : 2*e*v'=a*q+C*z := by
      apply mul_left_cancel₀ (pow_ne_zero 6 hn)
      linear_combination hv
    simpa [map_ofNat,hz0] using congrArg f u
  obtain ⟨r,hr⟩ := hi9 a b' C e d' z q v' w l
  rw [hr] at j9
  have bad := j9.out (pow_ne_zero _ hn)
  simp only [map_mul,map_add,map_sub,map_ofNat,hl,zero_mul,add_zero] at bad
  have ac : f a*f C = 1/64 := by rw [ea,ee]; norm_num
  have qc : f C*f q = -5/128 := by linear_combination f C/72*eq - 5*ac/2
  have mc : f C*f d' = 99/320 := by rw [ee] at em; linear_combination -em/6480 + 2*ac + 2*qc/15
  have vc : f C^2*f v' = 5/2048 := by
    rw [ee] at eV
    linear_combination -4*f C^2*eV - 4*f C*f q*ac - qc/16
  rw [ee] at bad
  have : (0:K) = 1 := by
    linear_combination 32/2259 * (f C*bad - 7470*ac + 2880*vc + 1800*qc + 810*mc)
  exact zero_ne_one this

end S4
