import TopPair

/- Independent parameters q, k for the exponent z*w + q*w^2 + (k/3)*w^3. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial

def Q {R : Type*} [CommRing R] (q k : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 + C (2*q)
  | j+3 => X * Q q k (j+2) + C (2*q*(j+2))*Q q k (j+1) +
      C (k*((j:R)+2)*(j+1))*Q q k j

def power (m : ℕ) (l t : ℂ) := Q (-t/(2*m)) (-t*l/m^2) m

theorem at_quarter (q : ℂ) (m : ℕ) : Q q (1/4) m = P q m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [Q,P]
    | j+3 =>
      rw [Q.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [show (1/4:ℂ)*(j+2)*(j+1) = (j+2)*(j+1)/4 by ring]

theorem Q_diff (q k : ℂ) (n : ℕ) :
    (Q q k (n+1)).derivative = C ((n:ℂ)+1)*Q q k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Q,pow_two,map_ofNat,derivative_mul] <;> ring
    | j+3 =>
      rw [Q.eq_4 q k (j+1)]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [Q.eq_4 q k j]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,map_ofNat]
      ring

theorem Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q k : R) (n : ℕ) : (Q q k n).map φ = Q (φ q) (φ k) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Q,map_ofNat]
    | j+3 =>
      rw [Q.eq_4,Q.eq_4]
      simp only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
        ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      simp only [map_mul,map_add,map_natCast,map_one,map_ofNat]

private theorem lower {R : Type*} [CommRing R] [Nontrivial R] {p b : R[X]} {n : ℕ}
    (hp : p.Monic ∧ p.natDegree = n) (hb : b.natDegree < n) :
    (p+b).Monic ∧ (p+b).natDegree = n := by
  have h : b.natDegree < p.natDegree := hp.2.symm ▸ hb
  exact ⟨hp.1.add_of_left (degree_lt_degree (by exact h)),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hp.2⟩

theorem Q_shape {R : Type*} [CommRing R] [Nontrivial R] (q k : R) (m : ℕ) : (Q q k m).Monic ∧ (Q q k m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Q]
    | 1 => simp [Q]
    | 2 =>
      rw [Q.eq_3]
      exact lower ⟨monic_X_pow _,by simp⟩ (by rw [natDegree_C]; decide)
    | j+3 =>
      obtain ⟨h2,d2⟩ := ih (j+2) (by omega)
      have d1 := (ih (j+1) (by omega)).2
      have d0 := (ih j (by omega)).2
      rw [Q.eq_4]
      apply lower
      · apply lower
        · exact ⟨monic_X.mul h2,by rw [monic_X.natDegree_mul h2,natDegree_X,d2]; omega⟩
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)


#print axioms at_quarter
#print axioms Q_diff
#print axioms Q_map
#print axioms Q_shape
end CubicAppell.Census
