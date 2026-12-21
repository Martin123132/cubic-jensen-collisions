import Digit

noncomputable section
namespace WildTrace
variable {p t j s : ℕ} [Fact p.Prime]

section
variable {D : Type*} [CommRing D]

lemma left_pow {L y z : D} (h : L*y = L*z) (n : ℕ) :
    L*y^n = L*z^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ← mul_assoc, ih, mul_right_comm, h, mul_right_comm, mul_assoc, ← pow_succ]

/-- Comparing the two defining equations on the penultimate layer
forces the slope to be one. No marking of the generator is required. -/
lemma fixed_layer (X Y : D) (hj : 0 < j)
    (div : X ∣ (p:D))
    (split : ∀ y : D, ∃ n : ℕ, ∃ z : D, y = n + X*z)
    (hx : ∃ z : D, X^(p^t) + p = p*(X*z))
    (hy : ∃ z : D, Y^(p^t) + p = p*(Y*z))
    (kill : ((p:D)^j*X)*X = 0)
    (test : ∀ n k : ℕ, ((p:D)^j*X)*n = ((p:D)^j*X)*k ↔
        (n : ZMod p) = (k : ZMod p)) :
    (p:D)^j * Y = (p:D)^j * X := by
  let L := (p:D)^j * X
  obtain ⟨c,hc⟩ := div
  obtain ⟨a,ha⟩ := hx
  obtain ⟨b,hb⟩ := hy
  have hpL : L * p = 0 := by
    calc
      _ = L * (X*c) := congrArg (L * ·) hc
      _ = 0 := by rw [← mul_assoc, show L * X = 0 from kill, zero_mul]
  have scalar (n : ℕ) (z : D) : L*(n+X*z) = L*n := by
    rw [mul_add, ← mul_assoc, show L*X = 0 from kill, zero_mul, add_zero]
  have Ydiv : X ∣ Y := by
    obtain ⟨n,z,hn⟩ := split Y
    have hv : L*Y^(p^t) = 0 := by
      have eq := congrArg (L * ·) hb
      rw [mul_add, hpL, ← mul_assoc, hpL, zero_mul, add_zero] at eq
      exact eq
    have hn0 := (test (n^(p^t)) 0).mp (by
      change L * _ = L * _
      rw [Nat.cast_pow, ← left_pow (scalar n z), ← hn, hv, Nat.cast_zero, mul_zero])
    rw [Nat.cast_zero, ZMod.natCast_eq_zero_iff] at hn0
    obtain ⟨k,hk⟩ := (Fact.out : Nat.Prime p).dvd_of_dvd_pow hn0
    refine ⟨c*k+z, ?_⟩
    rw [hn, hk, Nat.cast_mul, hc]
    ring
  obtain ⟨u,hu⟩ := Ydiv
  obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  let P := (p:D)^k*X
  have hP : P*p = L := by dsimp [P,L]; rw [hk, pow_succ]; ring
  have PX : P*X^(p^t) = -L := by
    have he := congrArg (P * ·) ha
    rw [mul_add, hP, ← mul_assoc, hP, ← mul_assoc, show L*X = 0 from kill, zero_mul] at he
    exact eq_neg_of_add_eq_zero_left he
  have PY : P*Y^(p^t) = -L := by
    have he := congrArg (P * ·) hb
    have hl : L*Y = 0 := by rw [hu, ← mul_assoc, show L*X = 0 from kill, zero_mul]
    rw [mul_add, hP, ← mul_assoc, hP, ← mul_assoc, hl, zero_mul] at he
    exact eq_neg_of_add_eq_zero_left he
  rw [hu, mul_pow, ← mul_assoc, PX, neg_mul, neg_inj] at PY
  obtain ⟨n,z,hn⟩ := split u
  have sn : L*u = L*n := hn ▸ scalar n z
  have hn1 := (test (n^(p^t)) 1).mp (by
    change L * _ = L * _
    rw [Nat.cast_pow, ← left_pow sn, PY, Nat.cast_one, mul_one])
  rw [Nat.cast_pow, ZMod.pow_card_pow] at hn1
  have hf := (test n 1).mpr hn1
  rw [hu, ← mul_assoc, sn, hf, Nat.cast_one, mul_one]

end

namespace Digit
local notation "R" => ZMod (p^s)
variable (W : Digit p t j s)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B)

omit [Fact p.Prime] in
include W in
lemma weak_eqn : ∃ z : A, M.x^(p^t) + p = p*(M.x*z) := by
  obtain ⟨k,hk⟩ := W.dvd
  refine ⟨-(k:A) * algebraMap R A a * M.x^(p^t-2), ?_⟩
  have he : (↑(p^t):A) = (p:A)*k := by rw [hk, Nat.cast_mul]
  rw [M.eqn, Algebra.smul_def, map_mul, map_neg, map_natCast, he,
      show p^t-1 = p^t-2+1 by have := W.dim; omega, pow_succ]
  ring

include N in
lemma split_reduced (y : Reduced (tr R B)) :
    ∃ n : ℕ, ∃ z : Reduced (tr R B), y = n + red R B N.x*z := by
  obtain ⟨v,rfl⟩ := Ideal.Quotient.mk_surjective y
  obtain ⟨r,z,rfl⟩ := N.split v
  refine ⟨r.val,red R B z,?_⟩
  change red R B _ = _
  rw [map_add, map_mul, ← map_natCast (red R B), ← map_natCast (algebraMap R B),
    ZMod.natCast_zmod_val]

include W in
theorem preserves_layer (hb : IsUnit b) (hj : 0 < j)
    (φ : Reduced (tr R A) ≃+* Reduced (tr R B)) :
    φ (red R A ((p:A)^j*M.x)) = red R B ((p:B)^j*N.x) := by
  rw [map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast, map_mul, map_pow, map_natCast]
  apply fixed_layer (t := t) _ _ hj
  · simpa using map_dvd (red R B) (N.x_dvd_p (by have := W.dim; omega))
  · exact split_reduced N
  · obtain ⟨z,hz⟩ := W.weak_eqn N
    exact ⟨red R B z, by simpa using congrArg (red R B) hz⟩
  · obtain ⟨z,hz⟩ := W.weak_eqn M
    exact ⟨φ (red R A z), by simpa using congrArg (fun w => φ (red R A w)) hz⟩
  · simpa only [map_mul, map_pow, map_natCast, sq, mul_assoc] using N.kill_xsq W.dvd W.hz
  · intro n k
    have H := W.last_cancel N hb ((n:R)-(k:R))
    simpa only [map_mul, map_pow, map_natCast, map_sub, mul_sub, sub_eq_zero] using H

include W M N in
/-- The cube obstruction holds at every digit past the first nonzero one,
even beyond the range where it suffices. -/
theorem cube_necessary (hb : IsUnit b) (hj : 0 < j)
    (F : A ≃+ B) (hF : ∀ z, tr R B (F z ^ 3) = tr R A (z^3)) :
    ∃ c : ZMod p, W.residue a = W.residue b * c^3 := by
  obtain ⟨φ,u,_,hu⟩ := (cubic_iff_twist _ _ F (six_unit W.large)).mp hF
  obtain ⟨n,z,hn⟩ := split_reduced N (u : Reduced (tr R B))
  let L := red R B ((p:B)^j*N.x)
  have hk : L * red R B N.x = 0 := by
    dsimp [L]
    rw [← map_mul, mul_assoc, ← sq]
    exact N.kill_xsq W.dvd W.hz
  have hm : L * (u : Reduced (tr R B)) = L * (n : Reduced (tr R B)) := by
    rw [hn, mul_add, ← mul_assoc, hk, zero_mul, add_zero]
  have H := hu ((p:A)^j*M.x) ((n:B)^3*((p:B)^j*N.x)) (by
    rw [W.preserves_layer M N hb hj φ, map_mul, map_pow, map_natCast]
    exact (mul_comm _ L).trans ((left_pow hm 3).symm.trans (mul_comm L _)))
  rw [show (n:B)^3*((p:B)^j*N.x) = ((n:R)^3) • ((p:B)^j*N.x) by
    rw [Algebra.smul_def, map_pow, map_natCast]] at H
  change Algebra.trace R B _ = _ at H
  rw [map_smul, smul_eq_mul] at H
  change (n:R)^3 * tr R B _ = _ at H
  rw [W.tr_last M, W.tr_last N] at H
  refine ⟨n, ?_⟩
  have eq := (W.last_eq a (b*(n:R)^3)).mp (by linear_combination H)
  simpa only [map_mul, map_pow, map_natCast] using eq

end Digit
end WildTrace
