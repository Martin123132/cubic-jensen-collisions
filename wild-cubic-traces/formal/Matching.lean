import Obstruction

namespace WildTrace
variable {D : Type*} [CommRing D] {X x a b : D} {k p e t : ℕ}

/-- For increments already divisible by p, each p-th powering contributes
another p. This is exact divisibility, not a valuation of a zero divisor. -/
lemma deep_pow (hp : p.Prime) (hX : (p:D) ∣ X) (z : D) (n : ℕ) :
    (p:D)^n * X ∣ (1+X*z)^(p^n) - 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨v,hv⟩ := ih
    let y := (p:D)^n*X*v
    have hu : (1+X*z)^(p^n) = 1+y := by
      rw [add_comm (1:D) y, ← sub_eq_iff_eq_add]
      exact hv
    obtain ⟨c,hc⟩ := binomial hp y
    rw [pow_succ p n, pow_mul, hu, hc]
    have hd : (p:D)^(n+1)*X ∣ (p:D)*y := ⟨v,by dsimp [y]; rw [pow_succ]; ring⟩
    have hpy : (p:D) ∣ y^(p-1) :=
      dvd_trans (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hX _) _)
        (dvd_pow_self _ (by have := hp.two_le; omega))
    apply dvd_add _ (dvd_mul_of_dvd_left hd _)
    exact dvd_trans hd (by
      conv => rhs; rw [← Nat.sub_add_cancel hp.pos, pow_succ]
      exact mul_dvd_mul hpy (dvd_refl _))

def evalAt (p e : ℕ) (a x : D) := x^e + (↑e:D)*a*x^(e-1) + p

lemma improve (hp : p.Prime) (ht : 0 < t) (hn : IsNilpotent X)
    (pe : At X (p^t) (p:D)) (ha : IsUnit a) (hk : p^t ≤ k)
    (hx : At X 1 x) (herr : (↑(p^t):D) * x^(p^t-1) * X^k ∣ evalAt p (p^t) a x) :
    ∃ y, At X 1 y ∧ (↑(p^t):D)*y^(p^t-1)*X^(k+1) ∣ evalAt p (p^t) a y := by
  let E := p^t
  have he : 0 < E := pow_pos hp.pos _
  obtain ⟨c,hc⟩ := herr
  obtain ⟨z,rfl⟩ : a ∣ c := ha.dvd
  let u := 1 + X^k*z
  have dX := dvd_pow_self X (show k ≠ 0 by omega)
  have hu : IsUnit u := (nil_of_factor hn (dvd_mul_of_dvd_left dX z)).isUnit_one_add
  have hd : (p:D) ∣ X^k := by
    obtain ⟨v,hv,hp'⟩ := pe
    rw [hp']
    exact dvd_trans (mul_dvd_mul (dvd_refl (X^(p^t))) (hv.dvd (a := 1)) |>.trans
      (by simp : X^(p^t)*1 ∣ X^(p^t))) (pow_dvd_pow X hk)
  obtain ⟨q,hq⟩ := deep_pow hp hd z t
  rw [← Nat.cast_pow] at hq
  have hu1 : X ∣ u-1 := by
    dsimp [u]; rw [add_sub_cancel_left]; exact dvd_mul_of_dvd_left dX z
  have hu2 : X ∣ u^(E-1)-1 := by
    simpa only [one_pow] using dvd_trans hu1 (sub_dvd_pow_sub_pow u 1 (E-1))
  have h₁ : X ∣ (↑E:D) :=
    dvd_trans (dvd_trans (dvd_pow_self X he.ne') pe.dvd)
      (Nat.cast_dvd_cast (dvd_pow_self p ht.ne'))
  have h₂ : X ∣ x := by simpa using hx.dvd
  obtain ⟨r,hr⟩ := dvd_add (dvd_mul_of_dvd_left (dvd_add h₂
    (dvd_mul_of_dvd_right h₁ a)) q) (dvd_mul_of_dvd_right hu2 (-(a*z)))
  have step : evalAt p E a (x*u) = (↑E:D)*x^(E-1)*X^(k+1)*r := by
    have hpow : u^E-1 = (↑E:D)*X^k*q := hq
    have hlow : u^(E-1)-1 = (↑E:D)*X^k*q - u^(E-1)*(X^k*z) := by
      rw [← hpow]
      have hu3 : u^(E-1)*u = u^E := by rw [← pow_succ, Nat.sub_add_cancel he]
      have hut : X^k*z = u-1 := by dsimp [u]; ring
      rw [hut, mul_sub, hu3]; ring
    have hc' : evalAt p E a x = (↑E:D)*x^(E-1)*X^k*(a*z) := hc
    unfold evalAt at hc' ⊢
    rw [mul_pow, mul_pow, pow_succ X k]
    have hr' : (x + a*(↑E:D))*q + -(a*z)*(u^(E-1)-1) = X*r := hr
    have eqx : x^E = x^(E-1)*x := by rw [← pow_succ, Nat.sub_add_cancel he]
    rw [eqx] at hc' ⊢
    linear_combination hc' + x^(E-1)*x*hpow + (↑E:D)*a*x^(E-1)*hlow +
      (↑E:D)*x^(E-1)*X^k*hr'
  refine ⟨x*u,hx.unit hu,?_⟩
  obtain ⟨w,hw⟩ : u^(E-1) ∣ r := (hu.pow _).dvd
  refine ⟨w,?_⟩
  change evalAt p E a (x*u) = (↑E:D)*(x*u)^(E-1)*X^(k+1)*w
  rw [step, hw, mul_pow]
  ring

lemma match_root (hp : p.Prime) (ht : 0 < t) (hn : IsNilpotent X)
    (pe : At X (p^t) (p:D)) (ha : IsUnit a) (hd : (p:D) ∣ a-b)
    (hb : evalAt p (p^t) b X = 0) :
    ∃ y, At X 1 y ∧ evalAt p (p^t) a y = 0 := by
  have go (n : ℕ) : ∃ y, At X 1 y ∧
      (↑(p^t):D)*y^(p^t-1)*X^(p^t+n) ∣ evalAt p (p^t) a y := by
    induction n with
    | zero =>
      obtain ⟨z,hz⟩ := dvd_trans pe.dvd hd
      refine ⟨X,by simpa using at_self X 1,z,?_⟩
      unfold evalAt at hb ⊢
      rw [Nat.add_zero]
      linear_combination hb + (↑(p^t):D)*X^(p^t-1)*hz
    | succ n ih =>
      obtain ⟨y,hy,he⟩ := ih
      exact improve hp ht hn pe ha (Nat.le_add_right _ _) hy he
  obtain ⟨n,hn⟩ := hn
  obtain ⟨y,hy,he⟩ := go n
  rw [pow_add X, hn, mul_zero, mul_zero, zero_dvd_iff] at he
  exact ⟨y,hy,he⟩

end WildTrace
