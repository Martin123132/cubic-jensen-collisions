import A01Guard
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.Degree

namespace CubicHeat.Cert
noncomputable section
open Polynomial

lemma pop (f : ℕ[X]) (t : ℕ) :
    f.eval t = f.coeff 0 + t*f.divX.eval t := by
  have h := congrArg (eval t) f.divX_mul_X_add
  rw [eval_add,eval_mul,eval_X,eval_C] at h
  rw [← h];ring

lemma cost (f : ℕ[X]) (i : ℕ) : f.coeff i ≤ f.eval 1 := by
  induction i generalizing f with
  | zero => rw [pop f 1];omega
  | succ i ih =>
    rw [← coeff_divX,pop f 1,one_mul]
    exact (ih f.divX).trans (Nat.le_add_left _ _)

lemma read {B : ℕ} (f : ℕ[X]) (h : f.eval 1 < B) (i : ℕ) :
    lane B (f.eval B) i = f.coeff i := by
  induction i generalizing f with
  | zero =>
    have e := (cost f 0).trans_lt h
    simp [lane,pop f B,Nat.mod_eq_of_lt e]
  | succ i ih =>
    have e := (cost f 0).trans_lt h
    rw [pop f 1,one_mul] at h
    unfold lane
    rw [pow_succ',← Nat.div_div_eq_div_mul,pop f B,Nat.add_mul_div_left _ _ (by omega),
      Nat.div_eq_of_lt e,zero_add,← coeff_divX]
    exact ih f.divX (by omega)

lemma slice {B p n : ℕ} (pos : 0 < B) (a : Clean B p n) (r k : ℕ) :
    Clean B p (lane (B^r) n k) := by
  intro j
  unfold lane
  by_cases t : j < r
  · have s : B^r = B^j * B^(r-j) := by rw [← pow_add,Nat.add_sub_cancel' t.le]
    rw [s,Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (dvd_pow_self B (by omega)),
      Nat.div_div_eq_div_mul,← s,← pow_mul,← pow_add]
    exact a _
  have e : n/(B^r)^k % B^r < B^j := by
    exact lt_of_lt_of_le (Nat.mod_lt _ (by positivity))
      (Nat.pow_le_pow_right (by omega) (by omega))
  rw [Nat.div_eq_of_lt e,Nat.zero_mod]
  exact dvd_zero _

lemma vanishes {K : Type*} [CommRing K] (p : ℕ) (hp : (p:K)=0)
    (f : ℕ[X]) (a : ∀ i, p ∣ f.coeff i) (z : K) :
    f.eval₂ (Nat.castRingHom K) z = 0 := by
  rw [eval₂_eq_sum_range]
  apply Finset.sum_eq_zero
  intro i _
  obtain ⟨j,e⟩ := a i
  rw [e,map_mul,show Nat.castRingHom K p=0 from hp,zero_mul,zero_mul]

end
end CubicHeat.Cert
