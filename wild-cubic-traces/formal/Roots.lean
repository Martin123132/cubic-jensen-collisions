import Compact

noncomputable section
namespace WildTrace
variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "E" => (p^t)
local notation "R" => ZMod (p^s)

lemma reduce_constant (b : ℤ_[p]ˣ) (c : Z) :
    reduce t s b (algebraMap Z (whole t b) c) =
      algebraMap R (fiber t s b) (PadicInt.toZModPow s c) :=
  AdjoinRoot.map_of (PadicInt.toZModPow s) _ _ _ c

lemma approximate (hp : 3 < p) (ht : 0 < t) {a b : ℤ_[p]ˣ} (h : label a = label b) :
    ∃ y : whole t b, evalAt p E (algebraMap Z (whole t b) (a : Z)) y = 0 := by
  apply compact_root b ht
  intro n hn
  have hs : 0 < n := by omega
  have W : Digit p t (n-(t+1)) n := ⟨hp,ht,by omega⟩
  rw [reduce_constant]
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^n) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  let M := standard p (PadicInt.toZModPow n (b : Z)) (pow_pos pr.pos t)
  have hd : (p:Z) ∣ (a:Z)-b := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod,
      RingHom.mem_ker, map_sub, sub_eq_zero]
    exact congrArg Units.val h
  let f := algebraMap (ZMod (p^n)) (fiber t n b)
  have hd' := map_dvd f (map_dvd (PadicInt.toZModPow n) hd)
  rw [map_natCast,map_natCast,map_sub,map_sub] at hd'
  obtain ⟨y,_,hy⟩ := match_root pr ht (W.generator_nil M) (W.ramification M)
    ((a.isUnit.map (PadicInt.toZModPow n)).map f) hd' (Digit.root M)
  exact ⟨y,hy⟩

lemma root_label {j : ℕ} (W : Digit p t j s) (hj : t < j)
    (a b : R) (hb : IsUnit b) {B : Type*} [CommRing B] [Algebra R B]
    (N : Model p E b B) {y : B} (hy : evalAt p E (algebraMap R B a) y = 0) :
    W.residue a = W.residue b := by
  by_contra hne
  let π := red R B
  have hn := (W.generator_nil N).map π
  have hl := W.reduced_live N hb hj
  have hr : At (π N.x) E (p:Reduced (tr R B)) := by
    obtain ⟨u,hu,h⟩ := W.ramification N
    refine ⟨π u,hu.map π,?_⟩
    simpa only [map_mul,map_pow,map_natCast] using congrArg π h
  have hd : IsUnit (π (algebraMap R B a) - π (algebraMap R B b)) := by
    have h : IsUnit (a-b) := W.unit_of_residue (by rw [map_sub]; exact sub_ne_zero.mpr hne)
    simpa only [map_sub] using (h.map (algebraMap R B)).map π
  have hfy := congrArg π hy
  simp only [evalAt,map_pow,map_add,map_mul,map_natCast,map_zero] at hfy
  have hdiv : π N.x ∣ π y := by
    rcases W.reduced_local N (π y) with h|h
    · have hd₁ : π N.x ∣ (p:Reduced (tr R B)) :=
        dvd_trans (dvd_pow_self _ (pow_pos (Fact.out : p.Prime).pos t).ne') hr.dvd
      have hd₂ : π N.x ∣ (↑E:Reduced (tr R B)) := dvd_trans hd₁ (Nat.cast_dvd_cast W.dvd)
      rw [add_assoc] at hfy
      have hd₃ : π N.x ∣ (π y)^E := by
        rw [eq_neg_of_add_eq_zero_left hfy]
        exact dvd_neg.mpr (dvd_add (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd₂ _) _) hd₁)
      have hu := isUnit_of_dvd_unit hd₃ (h.pow _)
      obtain ⟨k,hk⟩ := hn
      have hzero : (1 : Reduced (tr R B)) = 0 :=
        (hu.pow k).mul_right_inj.mp (by rw [mul_one,mul_zero]; exact hk)
      exact False.elim (hl (by rw [← mul_one ((π N.x)^_),hzero,mul_zero]))
    · exact h
  apply obstruction Fact.out W.large W.pos hn (W.reduced_local N) hr hl hdiv hd _ hfy
  simpa only [map_add,map_mul,map_pow,map_natCast,map_zero] using congrArg π (Digit.root N)

theorem integral_root_iff (hp : 3 < p) (ht : 0 < t) (a b : ℤ_[p]ˣ) :
    (∃ y : whole t b, evalAt p E (algebraMap Z (whole t b) (a:Z)) y = 0) ↔ label a = label b := by
  refine ⟨?_,approximate hp ht⟩
  rintro ⟨y,hy⟩
  let n := 2*t+2
  have hs : 0 < n := by omega
  have pr := (Fact.out : p.Prime)
  have : Fact (1 < p^n) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  have W : Digit p t (t+1) n := ⟨hp,ht,by dsimp [n]; omega⟩
  have h := congrArg (reduce t n b) hy
  simp only [evalAt,map_pow,map_add,map_mul,map_natCast,map_zero,reduce_constant] at h
  have hr := root_label W (by omega) _ _ (b.isUnit.map (PadicInt.toZModPow n))
    (standard p _ (pow_pos pr.pos t)) h
  change residue p n hs (PadicInt.toZModPow n (a:Z)) =
    residue p n hs (PadicInt.toZModPow n (b:Z)) at hr
  rw [digit_label,digit_label] at hr
  exact Units.ext hr

end WildTrace
