import Dominant

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [pl : Place f]

include f pl
theorem chartFive (x y z w v : R) :
    ∃ p X Y Z W V : R, x = p*X ∧ y = p*Y ∧ z = p*Z ∧ w = p*W ∧ v = p*V ∧
      (X = 1 ∨ f X = 0) ∧ (f X ≠ 0 ∨ f Y ≠ 0 ∨ f Z ≠ 0 ∨ f W ≠ 0 ∨ f V ≠ 0) := by
  obtain ⟨t,dx,dy,dz,dw,dv,g⟩ := choose5 f x y z w v
  by_cases h : x ∣ t
  · obtain ⟨Y,rfl⟩ := h.trans dy
    obtain ⟨Z,rfl⟩ := h.trans dz
    obtain ⟨W,rfl⟩ := h.trans dw
    obtain ⟨V,rfl⟩ := h.trans dv
    exact ⟨x,1,Y,Z,W,V,(mul_one _).symm,rfl,rfl,rfl,rfl,Or.inl rfl,Or.inl (by simp)⟩
  have ht : t ≠ 0 := by rintro rfl; exact h (dvd_zero _)
  obtain ⟨X,hX,rfl⟩ := not_dvd_tiny f h
  obtain ⟨Y,rfl⟩ := dy
  obtain ⟨Z,rfl⟩ := dz
  obtain ⟨W,rfl⟩ := dw
  obtain ⟨V,rfl⟩ := dv
  refine ⟨t,X,Y,Z,W,V,rfl,rfl,rfl,rfl,rfl,Or.inr hX,?_⟩
  have one (a : R) (ha : t*a=t) : f a ≠ 0 := by
    rw [mul_left_cancel₀ ht (ha.trans (mul_one _).symm)];simp
  exact g.imp (one _) (fun g => g.imp (one _) (fun g => g.imp (one _) (fun g => g.imp (one _) (one _))))

theorem halfPair (x y : R) : ∃ m t : R, x = m+t ∧ y = m-t := by
  obtain ⟨u,hu⟩ := (Place.unit (f:=f) (2:R) (by norm_num [map_ofNat])).exists_right_inv
  exact ⟨(x+y)*u,(x-y)*u,by linear_combination -x*hu,by linear_combination -y*hu⟩
end S4
