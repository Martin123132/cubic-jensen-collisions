import A02Read

namespace CubicHeat.Cert
noncomputable section
open Polynomial

/-- Evaluate the inner heat polynomial at u and the outer spatial one at x. -/
def atTwo {K : Type*} [CommSemiring K] (x u : K) : ℕ[X][X] →+* K :=
  eval₂RingHom (eval₂RingHom (Nat.castRingHom K) u) x

lemma asNat (x u : ℕ) (f : ℕ[X][X]) :
    atTwo x u f = (f.map (evalRingHom u)).eval x := by
  rw [eval_map]
  have t : Nat.castRingHom ℕ = RingHom.id ℕ := Subsingleton.elim _ _
  unfold atTwo
  rw [t]
  rfl

lemma unpack {p B r : ℕ} (f : ℕ[X][X]) (pos : 0 < B)
    (l : atTwo 1 1 f < B) (h : atTwo 1 B f < B^r)
    (a : Clean B p (atTwo (B^r) B f)) (i j : ℕ) :
    p ∣ (f.coeff i).coeff j := by
  rw [asNat] at l h a
  have u := cost (f.map (evalRingHom 1)) i
  rw [coeff_map,coe_evalRingHom] at u
  have c := slice pos a r i
  rw [read _ h,coeff_map,coe_evalRingHom] at c
  rw [← read _ (u.trans_lt l)]
  exact c j

theorem reflect {p B r : ℕ} {K : Type*} [CommRing K] (hp : (p:K)=0)
    (f : ℕ[X][X]) (pos : 0 < B) (l : atTwo 1 1 f < B) (h : atTwo 1 B f < B^r)
    (a : Clean B p (atTwo (B^r) B f)) (x u : K) : atTwo x u f = 0 := by
  change f.eval₂ (eval₂RingHom (Nat.castRingHom K) u) x = 0
  rw [eval₂_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i _
  have eq : eval₂RingHom (Nat.castRingHom K) u (f.coeff i) = 0 :=
    vanishes p hp _ (unpack f pos l h a i) u
  rw [eq,zero_mul]

theorem quotient {p B : ℕ} (f : ℕ[X]) (l : f.eval 1 < B) (a : Clean B p (f.eval B)) :
    ∃ g : ℕ[X], f = C p * g := by
  apply (C_dvd_iff_dvd_coeff p f).mpr
  intro i
  rw [← read f l]
  exact a i

end
end CubicHeat.Cert
