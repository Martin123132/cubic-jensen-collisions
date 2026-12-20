import Signs

/- A zero descends using two closed sign conditions, with no division. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge

private theorem back {a w u : ℂ} (ha : a.im ≠ 0) (j : ℝ) (hj : 0 ≤ j)
    (h : S a w u ≤ 0) (hd : S a (-u) (-4*a*u - 4*(j:ℂ)*w) ≤ 0) : u = 0 := by
  have eq : S a (-u) (-4*a*u - 4*(j:ℂ)*w) =
      4*a.im^2*(u.re^2+u.im^2) - 4*j*S a w u := by
    simp [S]; ring
  rw [eq] at hd
  by_contra hu
  have hpos := size_pos hu
  have hleft : 0 < 4*a.im^2*(u.re^2+u.im^2) := by positivity
  exact (not_lt.mpr hd) (sub_pos.mpr (lt_of_le_of_lt
    (mul_nonpos_of_nonneg_of_nonpos (by positivity) h) hleft))

theorem descend {a q u v : ℂ} (ha : a.im ≠ 0) (hs : Signs a (jet q a u v)) (j : ℕ)
    (hz : jet q a u v (j+1) = 0) : jet q a u v j = 0 := by
  have hd := (hs j).2 1
  simp only [Complex.ofReal_one,one_mul] at hd
  cases j with
  | zero =>
    rw [jet.eq_3, jet.eq_1,jet.eq_2] at hd
    rw [jet.eq_2] at hz
    rw [jet.eq_1]
    apply back (w := 0) ha 0 le_rfl (by simp [S])
    simpa [hz,neg_mul] using hd
  | succ j =>
    rw [jet.eq_4,hz] at hd
    apply back ha ((j:ℝ)+1) (by positivity) (hs j).1
    simpa [neg_mul] using hd

theorem all_nonzero {a q u v : ℂ} (ha : a.im ≠ 0) (hs : Signs a (jet q a u v))
    (h : (u,v) ≠ (0,0)) (j : ℕ) : jet q a u v (j+1) ≠ 0 := by
  induction j with
  | zero =>
    intro hz
    have h0 : u = 0 := descend ha hs 0 hz
    have h1 : v = 0 := hz
    exact h (by rw [h0,h1])
  | succ j ih => exact fun hz => ih (descend ha hs (j+1) hz)

/-- The extra shift at level one also excludes a zero of the seed itself. -/
theorem full_nonzero {a u v : ℂ} (q : ℝ) (ha : a.im ≠ 0) (hs : Signs a (jet (q:ℂ) a u v))
    (h : (u,v) ≠ (0,0)) (j : ℕ) : jet (q:ℂ) a u v j ≠ 0 := by
  cases j with
  | succ j => exact all_nonzero ha hs h j
  | zero =>
    change u ≠ 0
    intro hz
    have hv : v ≠ 0 := fun he => h (by rw [hz,he])
    have hd := (hs 1).2 (8*q+1)
    have he : S a (jet (q:ℂ) a u v 2 - ((8*q+1:ℝ):ℂ)*jet (q:ℂ) a u v 1)
        (jet (q:ℂ) a u v 3 - ((8*q+1:ℝ):ℂ)*jet (q:ℂ) a u v 2) =
        4*a.im^2*(v.re^2+v.im^2) := by
      simp [jet,hz,S]; ring
    have hvp := size_pos hv
    exact (not_lt.mpr hd) (he.symm ▸ (show 0 < 4*a.im^2*(v.re^2+v.im^2) by positivity))

#print axioms all_nonzero
#print axioms full_nonzero
end CubicAppell.Edge
