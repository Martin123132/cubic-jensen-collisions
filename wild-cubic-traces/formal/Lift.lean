import Early

noncomputable section
namespace WildTrace
section
variable {D : Type*} [CommRing D]

lemma nil_of_factor {x y : D} (hx : IsNilpotent x) (h : x ∣ y) : IsNilpotent y := by
  obtain ⟨n,hn⟩ := hx
  obtain ⟨c,rfl⟩ := h
  exact ⟨n,by rw [mul_pow, hn, zero_mul]⟩

lemma near_unit {x y : D} (hy : IsUnit y) (h : IsNilpotent (x-y)) : IsUnit x := by
  obtain ⟨u,rfl⟩ := hy
  have h₁ := nil_of_factor h (dvd_mul_right (x-↑u) (↑u⁻¹:D))
  have h₂ := u.isUnit.mul h₁.isUnit_one_add
  rwa [mul_add, mul_one, mul_comm (↑u:D) (_ * _), mul_assoc, Units.inv_mul, mul_one,
    add_sub_cancel] at h₂

/-- Lift a cube through any nilpotent error. The update squares the error
ideal. The hypothesis on 3 is essential for this update. -/
theorem lift_cube {v w u : D} (h3 : IsUnit (3:D)) (hv : IsUnit v)
    (hu : IsUnit u) (h : IsNilpotent (u^3*v - w)) :
    ∃ c : D, IsUnit c ∧ c^3*v = w := by
  obtain ⟨n,hn⟩ := h
  have hn' : (u^3*v-w)^(n+1) = 0 := by rw [pow_succ, hn, zero_mul]
  clear hn
  induction n generalizing u with
  | zero =>
    rw [zero_add, pow_one] at hn'
    exact ⟨u,hu,sub_eq_zero.mp hn'⟩
  | succ n ih =>
    let d := u^3*v-w
    obtain ⟨q,hq⟩ := (h3.mul (hu.pow 2)).mul hv
    let a : D := ↑q⁻¹
    have ha : 3*u^2*v*a = 1 := by rw [← hq]; exact q.val_inv
    apply ih (u := u-d*a)
    · apply near_unit hu
      apply nil_of_factor (show IsNilpotent d from ⟨_, hn'⟩)
      exact ⟨-a,by ring⟩
    · have hstep : (u-d*a)^3*v-w = d^2*(3*u*v*a^2-d*a^3*v) := by
        have hd : u^3*v-w = d := rfl
        linear_combination hd - d*ha
      have hz : d^(2*(n+1)) = 0 := by
        have hdiv := pow_dvd_pow d (show n+1+1 ≤ 2*(n+1) by omega)
        rw [show d^(n+1+1) = 0 from hn', zero_dvd_iff] at hdiv
        exact hdiv
      rw [hstep, mul_pow, ← pow_mul, hz, zero_mul]

def unitMul (R : Type*) [CommRing R]
    [Algebra R D] (u : Dˣ) : D ≃ₗ[R] D where
  toFun x := ↑u * x
  invFun x := ↑u⁻¹ * x
  left_inv x := by dsimp only; rw [← mul_assoc, Units.inv_mul, one_mul]
  right_inv x := by dsimp only; rw [← mul_assoc, Units.mul_inv, one_mul]
  map_add' _ _ := mul_add _ _ _
  map_smul' r x := by simp [Algebra.smul_def]; ring

end
end WildTrace
