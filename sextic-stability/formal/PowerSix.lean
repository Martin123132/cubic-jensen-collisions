import StripSix
import SmallGap

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K]

theorem uniformPower {k m : ℕ} (roots : ∀ x : K, ∃ y, y^3 = x)
    (reg : Regime K k m) : PowerBound K k m := by
  intro M
  by_contra! bad
  choose p q hp hq bp bq h using fun n : ℕ => bad ((n:ℝ)+1) (by positivity)
  have mn : m ≠ 0 := by have := reg.powers;omega
  have pos (n : ℕ) : 0 < dst (p n) (q n) := by
    by_contra! he
    have e := le_antisymm he (dstNN ..)
    have hh := h n
    rw [e,zero_pow mn] at hh
    exact hh.not_ge (mul_nonneg (by positivity) (noiseNN ..))
  let x (n : ℕ) : K := ↑(dst (p n) (q n))
  have xn (n : ℕ) : ‖x n‖ = dst (p n) (q n) := by simp [x,abs_of_pos (pos n)]
  have xp (n : ℕ) : 0 < ‖x n‖ := (xn n).symm ▸ pos n
  let δ : FiniteG K := ⟨_,bddMem x (C:=M+M) (Eventually.of_forall fun n =>
    (xn n).le.trans (gapUpper (bp n) (bq n)))⟩
  have hx : emb K δ = gg K x := rfl
  have dn : δ ≠ 0 := by
    intro e
    rw [e,map_zero] at hx
    have ev : x =ᶠ[U] 0 := Germ.coe_eq.mp hx.symm
    obtain ⟨n,hn⟩ := ev.exists
    exact (norm_pos_iff.mp (xp n)) hn
  obtain ⟨u,a,b,c,d,P,_,R⟩ := makeFits hp bp
  obtain ⟨v,A,B,G,D,Q,Q',S⟩ := makeFits hq bq
  have error (j : ℕ) (_ : 1 ≤ j) (hj : j ≤ k) :
      Tiny (residue K) (δ^m) ((out u a b c d).coeff (15-j) - (out v A B G D).coeff (15-j)) := by
    refine makeTiny (x:=x^m) (y:=fun n => (record (p n)).coeff (15-j) - (record (q n)).coeff (15-j)) ?_ ?_ ?_
    · rw [map_pow,hx,map_pow]
    · rw [map_sub,R,S,←map_sub];rfl
    intro n
    rw [Pi.pow_apply,norm_pow,xn]
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (noiseAt (p n) (q n) hj) (by positivity)) (h n)
  rcases chartTransfer (residue K) roots scaleBoth reg dn error with left|right
  · obtain ⟨n,hn⟩ := (smallGap P Q hx xp left).exists
    rw [xn] at hn
    exact hn.not_ge (min_le_left ..)
  obtain ⟨n,hn⟩ := (smallGap P Q' hx xp right).exists
  rw [xn] at hn
  exact hn.not_ge (min_le_right ..)

theorem powerToStable {k l m : ℕ} (h : PowerBound K k m) (mn : m ≠ 0)
    (hl : k ≤ l) (P : K[X] → Prop) : Stable l ((m:ℝ)⁻¹) P := by
  intro M
  obtain ⟨C,hC,hh⟩ := h M
  refine ⟨C^((m:ℝ)⁻¹), by positivity,?_⟩
  intro p q hp hq _ _ bp bq
  have u := Real.rpow_le_rpow (pow_nonneg (dstNN p q) m) ((hh p q hp hq bp bq).trans
    (mul_le_mul_of_nonneg_left (noiseMono p q hl) hC.le)) (by positivity : 0 ≤ ((m:ℝ)⁻¹))
  rwa [Real.pow_rpow_inv_natCast (dstNN ..) mn, Real.mul_rpow hC.le (noiseNN ..)] at u

theorem realNine : PowerBound ℝ 10 9 :=
  uniformPower real_cube ⟨by decide,by decide,Or.inr rfl,Or.inl rfl,
    Or.inl (by rintro ⟨v,hv⟩;nlinarith [sq_nonneg v])⟩
theorem realFive : PowerBound ℝ 11 5 :=
  uniformPower real_cube ⟨by decide,by decide,Or.inl rfl,Or.inr le_rfl,
    Or.inl (by rintro ⟨v,hv⟩;nlinarith [sq_nonneg v])⟩
theorem complexFive : PowerBound ℂ 12 5 :=
  uniformPower complex_cube ⟨by decide,by decide,Or.inl rfl,Or.inr (by decide),Or.inr ⟨rfl,le_rfl⟩⟩

end S4
