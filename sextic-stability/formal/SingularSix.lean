import AbsorbSix
import ForceNine

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {A b C E d Z Q V W l s t : R}

theorem subProduct {x y a b : R} (hn : a ≠ 0)
    (h : Tiny f (x*b) (a*y)) (da : a ∣ x) : Tiny f b y := by
  obtain ⟨v,rfl⟩ := da
  rw [mul_assoc] at h
  exact (h.cancel hn).weaken (dvd_mul_left ..)

theorem divideScale {x : R} (hn : l ≠ 0) (dl : l ∣ s^2)
    (h : Tiny f (s^5) ((2*l)*x)) : Tiny f (s^2) x := by
  rw [show s^5=s^2*s^3 by ring, mul_assoc] at h
  exact (subProduct f hn (h.of_unit (by norm_num [map_ofNat])) dl).weaken (pow_dvd_pow s (by decide : 2 ≤ 3))

theorem divideFine {x : R} (hn : l ≠ 0) (dl : l ∣ s)
    (h : Tiny f (s^5) ((2*l)*x)) : Tiny f (l^4) x := by
  have g := h.weaken (pow_dvd_pow_of_dvd dl 5)
  rw [show l^5=l*l^4 by ring, mul_assoc] at g
  exact (g.of_unit (by norm_num [map_ofNat])).cancel hn

theorem weightedFine {x : R} {k : ℕ} (hn : l ≠ 0) (dl : l ∣ s) (dt : l ∣ t)
    (h : Tiny f (t^k*s^5) ((2*l)*x)) : Tiny f (l^(k+4)) x := by
  have g := h.weaken (mul_dvd_mul (pow_dvd_pow_of_dvd dt k) (pow_dvd_pow_of_dvd dl 5))
  rw [show l^k*l^5=l*l^(k+4) by rw [pow_add];ring, mul_assoc] at g
  exact (g.of_unit (by norm_num [map_ofNat])).cancel hn

theorem singularSix (hC : f C ≠ 0) (hl : f l = 0) (hn : l ≠ 0)
    (hA : f A = 0) (hE : f E = 0) (hd : f d = 0) (hq : f Q = 0) (hv : f V = 0) (hw : f W = 0)
    (rel : A*C-E^2-l^2*(V^2-Z*Q) = 0) (dif : 2*E*V = A*Q+C*Z)
    (hdv : l ∣ s^2)
    (hz : Tiny f (t^4*s^5) ((2*l)*Z)) (hb : Tiny f (t^4*s^5) ((2*l)*b))
    (j5 : Tiny f (t^4*s^5) ((2*l)*J5 A b C E d Z 1 Q V W l))
    (j6 : Tiny f (t^4*s^5) ((2*l)*J6 A b C E d Z 1 Q V W l))
    (j8 : Tiny f (s^5) ((2*l)*J8 A b C E d Z 1 Q V W l))
    (j9 : Tiny f (t^2*s^5) ((2*l)*J9 A b C E d Z 1 Q V W l))
    (j10 : Tiny f (s^5) ((2*l)*J10 A b C E d Z 1 Q V W l))
    (j11 : t = s ∨ Tiny f (s^5) (t^2*((2*l)*J11 A b C E d Z 1 Q V W l))) :
    Tiny f s l ∧ Tiny f (s^2) Q ∧ Tiny f (s^2) V ∧ Tiny f (s^2) W := by
  have z := hz.weaken (dvd_mul_left ..)
  have B := hb.weaken (dvd_mul_left ..)
  have n := j9.weaken (dvd_mul_left ..)
  by_cases g : Tiny f s l
  · obtain ⟨_,_,_,q,v,w⟩ := absorbSix f hC hA hE hd hq hv hw rel (g.pow (by decide : 0 < 2))
      (divideScale f hn hdv z)
      (divideScale f hn hdv B)
      (divideScale f hn hdv (j5.weaken (dvd_mul_left ..)))
      (divideScale f hn hdv (j6.weaken (dvd_mul_left ..)))
      (divideScale f hn hdv j8)
      (divideScale f hn hdv n)
      (divideScale f hn hdv j10)
    exact ⟨g,q,v,w⟩
  have dl := byDvd f g
  have gz := divideFine f hn dl z
  have gB := divideFine f hn dl B
  have gj5 := divideFine f hn dl (j5.weaken (dvd_mul_left ..))
  have gj6 := divideFine f hn dl (j6.weaken (dvd_mul_left ..))
  have gj8 := divideFine f hn dl j8
  have gn := divideFine f hn dl n
  have gj10 := divideFine f hn dl j10
  have bound (s' : R) (h : Tiny f s' (l^2)) :=
    absorbSix f hC hA hE hd hq hv hw rel h
      (gz.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gB.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gj5.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gj6.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gj8.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gn.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
      (gj10.weaken (h.dvd.trans (pow_dvd_pow l (by decide : 2 ≤ 4))))
  have lift (x : R) (H : ∀ s', Tiny f s' (l^2) → Tiny f s' x) : l^2 ∣ x := by
    by_contra he
    have u := H x (not_dvd_tiny f he)
    exact u.no (fun h => he (h.symm ▸ dvd_zero _)) (dvd_refl _)
  have pA := lift A (fun s' h => (bound s' h).1)
  have pE := lift E (fun s' h => (bound s' h).2.1)
  have pd := lift d (fun s' h => (bound s' h).2.2.1)
  have pQ := lift Q (fun s' h => (bound s' h).2.2.2.1)
  have pV := lift V (fun s' h => (bound s' h).2.2.2.2.1)
  have pW := lift W (fun s' h => (bound s' h).2.2.2.2.2)
  have dt : l ∣ t := by
    rcases j11 with h|h
    · exact h.symm ▸ dl
    rw [show t^2*((2*l)*J11 A b C E d Z 1 Q V W l) =
      (2*l)*(t^2*J11 A b C E d Z 1 Q V W l) by ring] at h
    have u := divideFine f hn dl h
    obtain ⟨a,rfl⟩ := pA
    obtain ⟨e,rfl⟩ := pE
    obtain ⟨m,rfl⟩ := pd
    obtain ⟨q,rfl⟩ := pQ
    obtain ⟨v,rfl⟩ := pV
    obtain ⟨w,rfl⟩ := pW
    obtain ⟨z',_,rfl⟩ := gz
    obtain ⟨b',_,rfl⟩ := gB
    obtain ⟨r,hr⟩ := hi11 a b' C e m z' q v w l
    rw [hr,show l^4=l^2*l^2 by ring,mul_left_comm] at u
    have ut := u.cancel (pow_ne_zero 2 hn)
    rw [mul_comm] at ut
    exact ((ut.of_unit (by norm_num [map_ofNat,hl,hC])).pow_lt (by decide) le_rfl hn).dvd
  exact (forceNine f hC hl hn rel dif pE pd pV pW
    (weightedFine f hn dl dt hz) (weightedFine f hn dl dt hb)
    (weightedFine f hn dl dt j5) (weightedFine f hn dl dt j6) (weightedFine f hn dl dt j9) gj10).elim

end S4
