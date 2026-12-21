import Orders

namespace WildTrace
variable {D : Type*} [CommRing D] {x y : D} {p t : ℕ}

lemma gap_arith (hp : p.Prime) (big : 3 < p) (ht : 0 < t) {l : ℕ}
    (h : p ∣ l ∨ p^t*t ≤ l) : p^t+l ≠ p^t*t+(p^t-1) := by
  have he : 3 < p^t := big.trans_le (Nat.le_self_pow ht.ne' _)
  intro eq
  rcases h with h|h
  · have hd : p ∣ p^t := dvd_pow_self _ ht.ne'
    have h₁ : p ∣ p^t*t := dvd_mul_of_dvd_left hd t
    have h₂ : p ∣ p^t+l+1 := by
      rw [eq, add_assoc, Nat.sub_add_cancel (by omega)]
      exact dvd_add h₁ hd
    have dd := Nat.dvd_sub h₂ (dvd_add hd h)
    rw [Nat.add_sub_cancel_left] at dd
    exact hp.not_dvd_one dd
  · omega

/-- In a truncated local ring, the last required nonzero power
suffices. We never cancel the uniformizer. -/
lemma obstruction (hp : p.Prime) (big : 3 < p) (ht : 0 < t) (hn : IsNilpotent x)
    (locality : ∀ y, IsUnit y ∨ x ∣ y)
    (pe : At x (p^t) (p:D)) (live : x^(p^t*t+(p^t-1)) ≠ 0)
    (hy : x ∣ y) {a b : D} (diff : IsUnit (a-b))
    (fx : x^(p^t) + (↑(p^t):D)*b*x^(p^t-1) + p = 0)
    (fy : y^(p^t) + (↑(p^t):D)*a*y^(p^t-1) + p = 0) : False := by
  let E := p^t
  let H := E*t+(E-1)
  have he : 3 < E := big.trans_le (Nat.le_self_pow ht.ne' _)
  have hE : E < H := by
    have hle := Nat.le_mul_of_pos_right E ht
    dsimp [H]
    omega
  obtain ⟨u,rfl⟩ := hy
  let f := (↑E:D) * x^(E-1)
  have hf : At x H f := by
    have hh := (pe.pow t).mul (at_self x (E-1))
    rw [← Nat.cast_pow] at hh
    exact hh
  let v := a*u^(E-1)-b
  have eq : x^E*(u^E-1) + f*v = 0 := by
    dsimp [f,v,E]
    rw [mul_pow, mul_pow] at fy
    linear_combination fy - fx
  have hu : x ∣ u-1 := by
    rcases locality (u-1) with h|h
    · obtain ⟨l,h₁,_,h₃⟩ := power_orders hp big ht hn pe (at_zero.mpr h) t
      rw [h₃ rfl, at_zero] at h₁
      have h₂ := ((at_self x E).unit h₁).lower hn hE (dvd_mul_of_dvd_left hf.dvd v)
      have hz : x^E ≠ 0 := fun e => live (zero_dvd_iff.mp
        (by have q := pow_dvd_pow x hE.le; rw [e] at q; exact q))
      exact False.elim (h₂.nonzero hz eq)
    · exact h
  have hv : IsUnit v := by
    apply near_unit diff
    apply nil_of_factor hn
    have hl := dvd_trans hu (sub_dvd_pow_sub_pow u 1 (E-1))
    rw [one_pow] at hl
    rw [show v - (a-b) = a*(u^(E-1)-1) by dsimp [v]; ring]
    exact dvd_mul_of_dvd_right hl a
  have right : At x H (x^E*(u^E-1)) := by
    rw [eq_neg_of_add_eq_zero_left eq, ← mul_neg]
    exact hf.unit hv.neg
  have nz := right.nonzero live
  have hnz : u-1 ≠ 0 := by
    intro h
    rw [sub_eq_zero.mp h, one_pow, sub_self, mul_zero] at nz
    exact nz rfl
  obtain ⟨k,hk⟩ := at_exists hn locality hnz
  obtain ⟨l,hl,hgap,_⟩ := power_orders hp big ht hn pe hk t
  exact gap_arith hp big ht hgap (((at_self x E).mul hl).eq_index right hn nz)

namespace Digit
variable {j s : ℕ} [Fact p.Prime]
local notation "R" => ZMod (p^s)
local notation "E" => (p^t)
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra (ZMod (p^s)) A]
    [Algebra (ZMod (p^s)) B] {a b : ZMod (p^s)}
    (M : Model p (p^t) a A) (N : Model p (p^t) b B) (W : Digit p t j s)

omit [Fact p.Prime] in
include W in
lemma ramification : At M.x E (p:A) := by
  obtain ⟨z,hz⟩ := W.weak_eqn M
  have hu : IsUnit (M.x*z-1) := by
    rw [show M.x*z-1 = -(1+M.x*(-z)) by ring]
    exact (nil_of_factor (W.generator_nil M) (dvd_mul_right _ _)).isUnit_one_add.neg
  obtain ⟨u,hu⟩ := hu
  refine ⟨↑u⁻¹,u⁻¹.isUnit,?_⟩
  have he : M.x^E = (p:A)*↑u := by rw [hu]; linear_combination hz
  rw [he, mul_assoc, Units.mul_inv, mul_one]

omit [Fact p.Prime] in
lemma root : M.x^E + (↑E:A)*algebraMap R A a*M.x^(E-1) + p = 0 := by
  rw [M.eqn, Algebra.smul_def, map_mul, map_neg, map_natCast]
  ring

include W in
lemma reduced_local (z : Reduced (tr R B)) :
    IsUnit z ∨ red R B N.x ∣ z := by
  obtain ⟨n,u,hu⟩ := split_reduced N z
  by_cases h : p ∣ n
  · right
    rw [hu]
    have hd : red R B N.x ∣ (p:Reduced (tr R B)) := by
      simpa using map_dvd (red R B) (N.x_dvd_p (by have := W.dim; omega))
    exact dvd_add (dvd_trans hd (Nat.cast_dvd_cast h)) (dvd_mul_right _ _)
  left
  have hm : IsUnit (n:R) := (ZMod.isUnit_iff_coprime n _).mpr
    (((Fact.out : Nat.Prime p).coprime_iff_not_dvd.mpr h).symm.pow_right s)
  have hr : IsUnit (n : Reduced (tr R B)) := by
    simpa only [map_natCast] using (hm.map (algebraMap R B)).map (red R B)
  apply near_unit hr
  rw [hu, add_sub_cancel_left]
  exact nil_of_factor ((W.generator_nil N).map (red R B)) (dvd_mul_right _ _)

local notation "πB" => red (ZMod (p^s)) B

include W in
lemma reduced_live (hb : IsUnit b) (hj : t < j) :
    (πB N.x)^(E*t+(E-1)) ≠ 0 := by
  have nz : πB ((p:B)^j*N.x) ≠ 0 := by
    intro h
    exact W.tr_nonzero N hb ((trace_congr (tr R B)
      (h.trans (map_zero πB).symm)).trans (map_zero _))
  intro huv
  have hp := W.ramification N
  have he : E*t+(E-1) ≤ E*j+1 := by
    have hm := Nat.mul_le_mul_left E hj
    rw [Nat.mul_succ] at hm
    omega
  obtain ⟨z,hz⟩ := dvd_trans (pow_dvd_pow N.x he)
    (((hp.pow j).mul (at_self N.x 1)).dvd)
  rw [pow_one] at hz
  apply nz
  rw [hz, map_mul, map_pow, huv, zero_mul]

include M N in
theorem label_necessary (hb : IsUnit b) (hj : t < j)
    (φ : Reduced (tr R A) ≃+* Reduced (tr R B)) :
    W.residue a = W.residue b := by
  by_contra hne
  let X := πB N.x
  let Y := φ (red R A M.x)
  have hn := (W.generator_nil N).map πB
  have hl := W.reduced_live N hb hj
  have hdiv : X ∣ Y := by
    rcases W.reduced_local N Y with h|h
    · obtain ⟨k,hk⟩ := ((W.generator_nil M).map (red R A)).map φ
      have hzero : (1 : Reduced (tr R B)) = 0 :=
        (h.pow k).mul_right_inj.mp (by rw [mul_one, mul_zero]; exact hk)
      exact False.elim (hl (by rw [← mul_one ((πB N.x)^_), hzero, mul_zero]))
    · exact h
  have hd : IsUnit (πB (algebraMap R B a) - πB (algebraMap R B b)) := by
    have h : IsUnit (a-b) := W.unit_of_residue (by rw [map_sub]; exact sub_ne_zero.mpr hne)
    simpa only [map_sub] using (h.map (algebraMap R B)).map πB
  have hr : At X E (p:Reduced (tr R B)) := by
    obtain ⟨u,hu,h⟩ := W.ramification N
    refine ⟨πB u,hu.map πB,?_⟩
    simpa only [map_mul, map_pow, map_natCast] using congrArg (red R B) h
  apply obstruction Fact.out W.large W.pos hn (W.reduced_local N) hr hl hdiv hd
  · simpa only [map_add, map_mul, map_pow, map_natCast, map_zero] using congrArg (red R B) (root N)
  · have hc : φ (red R A (algebraMap R A a)) = πB (algebraMap R B a) := by
      have hk (c : R) : φ (red R A (algebraMap R A c)) = πB (algebraMap R B c) := by
        obtain ⟨n,rfl⟩ : ∃ n : ℕ, (n:R) = c := ⟨c.val, ZMod.natCast_zmod_val _⟩
        simp only [map_natCast]
      exact hk a
    simpa only [map_add, map_mul, map_pow, map_natCast, map_zero, hc] using
      congrArg (fun z => φ (red R A z)) (root M)

end Digit
end WildTrace
