import Middle
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Algebra.Ring.GeomSum

namespace WildTrace
variable {D : Type*} [CommRing D] {x y z : D} {i k p t : ℕ}

/-- This relation deliberately allows the indicated power to have
vanished in a truncated ring. Cancellation uses a separate witness. -/
def At (x : D) (k : ℕ) (y : D) : Prop := ∃ u : D, IsUnit u ∧ y = x^k * u

lemma at_zero : At x 0 y ↔ IsUnit y := by simp [At]
lemma at_self (x : D) (i : ℕ) : At x i (x^i) := ⟨1,isUnit_one,(mul_one _).symm⟩

lemma At.mul (h : At x i y) (h' : At x k z) : At x (i+k) (y*z) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb,rfl⟩ := h'
  exact ⟨a*b,ha.mul hb,by rw [pow_add]; ring⟩

lemma At.unit (h : At x i y) (h' : IsUnit z) : At x i (y*z) := by
  simpa using h.mul (at_zero.mpr h')

lemma At.pow (h : At x i y) (k : ℕ) : At x (i*k) (y^k) := by
  obtain ⟨a,ha,rfl⟩ := h
  exact ⟨a^k,ha.pow k,by rw [mul_pow,pow_mul]⟩

lemma At.dvd (h : At x i y) : x^i ∣ y := by
  obtain ⟨a,_,ha⟩ := h
  exact ⟨a,ha⟩

lemma At.nonzero (h : At x i y) (hx : x^i ≠ 0) : y ≠ 0 := by
  obtain ⟨a,ha,rfl⟩ := h
  exact fun he => hx (ha.mul_left_inj.mp (he.trans (zero_mul _).symm))

lemma At.lower (h : At x i y) (hn : IsNilpotent x) (hi : i < k)
    (h' : x^k ∣ z) : At x i (y+z) := by
  obtain ⟨a,ha,rfl⟩ := h
  obtain ⟨b,hb⟩ := dvd_trans (pow_dvd_pow x (show i+1 ≤ k from hi)) h'
  exact ⟨a+x*b, near_unit ha (nil_of_factor hn ⟨b,by ring⟩),
    by rw [hb, pow_succ]; ring⟩

lemma At.eq_index (h : At x i y) (h' : At x k y) (hn : IsNilpotent x) (hy : y ≠ 0) :
    i = k := by
  have aux {a b : ℕ} (ha : At x a y) (hb : At x b y) (lt : a < b) : False := by
    have hz : x^a ≠ 0 := fun e => hy (zero_dvd_iff.mp (e ▸ ha.dvd))
    exact (ha.lower hn lt (dvd_neg.mpr hb.dvd)).nonzero hz (add_neg_cancel y)
  exact le_antisymm (le_of_not_gt (aux h' h)) (le_of_not_gt (aux h h'))

/-- A finite descent. Only a nonzero element needs an exact order. -/
lemma at_exists (hn : IsNilpotent x) (locality : ∀ a, IsUnit a ∨ x ∣ a)
    (hy : y ≠ 0) : ∃ k, At x k y := by
  obtain ⟨n,hn⟩ := hn
  have go (r : ℕ) : (∃ k, At x k y) ∨ x^r ∣ y := by
    induction r with
    | zero => right; simp
    | succ r ih =>
      rcases ih with h|⟨u,hu⟩
      · exact .inl h
      rcases locality u with h|⟨v,hv⟩
      · exact .inl ⟨r,u,h,hu⟩
      · exact .inr ⟨v,by rw [hu,hv,pow_succ,mul_assoc]⟩
  exact (go n).resolve_right (by rw [hn, zero_dvd_iff]; exact hy)

lemma binomial (hp : p.Prime) (z : D) :
    ∃ c : D, (1+z)^p - 1 = z^p + (p:D)*z*(1+z*c) := by
  have hp2 := hp.two_le
  let f (i : ℕ) : D := z^i * 1^(p-i) * ↑(p.choose i)
  have h : (p:D)*z^2 ∣ ∑ i ∈ Finset.Ico 2 p, f i := by
    apply Finset.dvd_sum
    intro i hi
    obtain ⟨hi,hp'⟩ := Finset.mem_Ico.mp hi
    rw [show f i = (p.choose i:D)*z^i by simp [f,mul_comm]]
    exact mul_dvd_mul (Nat.cast_dvd_cast (hp.dvd_choose_self (by omega) hp')) (pow_dvd_pow z hi)
  obtain ⟨c,hc⟩ := h
  refine ⟨c,?_⟩
  rw [add_comm (1:D), add_pow]
  change (∑ i ∈ Finset.range (p+1), f i) - 1 = _
  rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico f hp2, hc]
  simp [Finset.sum_range_succ, f, Nat.choose_one_right]
  ring

lemma no_tie (hp : p.Prime) (big : 3 < p) (k t : ℕ) : p^t+k ≠ k*p := by
  intro h
  have h1 : Nat.Coprime (p-1) (p^t) :=
    (hp.coprime_iff_not_dvd.mpr
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega))).symm.pow_right t
  have hd : p-1 ∣ p^t := by
    refine ⟨k,?_⟩
    rw [Nat.sub_mul, one_mul, mul_comm p k, ← h, Nat.add_sub_cancel]
  have he : p-1 = 1 := (Nat.gcd_eq_left hd).symm.trans h1
  omega

lemma power_step (hp : p.Prime) (big : 3 < p) (hn : IsNilpotent x)
    (pe : At x (p^t) (p:D)) (hz : At x k z) :
    At x (min (k*p) (p^t+k)) ((1+z)^p-1) := by
  obtain ⟨c,hc⟩ := binomial hp z
  rw [hc]
  have ht := pe.mul hz
  rcases lt_or_gt_of_ne (no_tie hp big k t) with h|h
  · have hk : k ≠ 0 := by intro he; rw [he,zero_mul] at h; omega
    have hd := dvd_trans (dvd_pow_self x hk) hz.dvd
    rw [min_eq_right h.le, add_comm (z^p)]
    exact (ht.unit (nil_of_factor hn (dvd_mul_of_dvd_left hd c)).isUnit_one_add).lower
      hn h (hz.pow p).dvd
  · rw [min_eq_left h.le]
    exact (hz.pow p).lower hn h (dvd_mul_of_dvd_left ht.dvd _)

/-- The order of u^(p^n)-1 either retains the full n increments
or has gone through a p-multiplication. -/
lemma power_orders (hp : p.Prime) (big : 3 < p) (ht : 0 < t) (hn : IsNilpotent x)
    (pe : At x (p^t) (p:D)) {u : D} (hu : At x k (u-1)) (n : ℕ) :
    ∃ l, At x l (u^(p^n)-1) ∧ (p ∣ l ∨ p^t*n ≤ l) ∧ (k = 0 → l = 0) := by
  induction n with
  | zero => exact ⟨k, by simpa using hu, .inr (by simp), id⟩
  | succ n ih =>
    obtain ⟨l,hl,hd,hk⟩ := ih
    have h := power_step hp big hn pe hl
    rw [add_comm (1:D), sub_add_cancel, ← pow_mul, ← pow_succ] at h
    refine ⟨_,h,?_,fun e => by simp [hk e]⟩
    rcases le_total (l*p) (p^t+l) with h₁|h₁
    · rw [min_eq_left h₁]; exact .inl (dvd_mul_left _ _)
    rw [min_eq_right h₁]
    rcases hd with h₂|h₂
    · exact .inl (dvd_add (dvd_pow_self _ ht.ne') h₂)
    · exact .inr (by rw [Nat.mul_succ]; omega)

end WildTrace
