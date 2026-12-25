import PowerSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial
variable {K : Type} [RCLike K] {P : K[X] → Prop} {k : ℕ} {α β : ℝ}

lemma Stable.down (h : Stable k β P) (ha : 0 < α) (hα : α ≤ β) : Stable k α P := by
  intro M
  obtain ⟨C,hC,b⟩ := h M
  refine ⟨max C (M+M),lt_of_lt_of_le hC (le_max_left ..),?_⟩
  intro p q hp hq ep eq bp bq
  have hn := noiseNN k p q
  rcases le_total (noise k p q) 1 with low|high
  · exact (b p q hp hq ep eq bp bq).trans
      (mul_le_mul (le_max_left ..) (Real.rpow_le_rpow_of_exponent_ge' hn low ha.le hα)
        (Real.rpow_nonneg hn _) (le_trans hC.le (le_max_left ..)))
  exact (gapUpper bp bq).trans ((le_max_right C _).trans
    (le_mul_of_one_le_right (le_trans hC.le (le_max_left ..)) (Real.one_le_rpow high ha.le)))

lemma gapZero {p q : K[X]} (hp : Sext p) (hq : Sext q) (h : gap p q ≤ 0) : q=p := by
  have l (i : ℕ) (hi : i ≤ 6) : q.coeff i = p.coeff i := by
    have u := (sizeAt (p-q) hi).trans h
    rw [coeff_sub,norm_le_zero_iff,sub_eq_zero] at u
    exact u.symm
  apply (Sextic.expand q hq).trans
  rw [l 4 (by decide),l 3 (by decide),l 2 (by decide),
    l 1 (by decide),l 0 (by decide)]
  exact (Sextic.expand p hp).symm

theorem Stable.identifies (h : Stable k α P) (ha : 0 < α) : Identifies P k := by
  intro p q hp hq ep eq hm
  have e : noise k p q = 0 := by
    refine le_antisymm ?_ (noiseNN ..)
    unfold noise
    apply boxLe
    intro i hi
    by_cases g : i = 0
    · subst i
      have top (a : K[X]) (sa : Sext a) : (record a).coeff 15 = 1 := by
        obtain ⟨_,_,_,_,_,rfl⟩ := exists_F sa
        exact heat_top ..
      simp [top p hp,top q hq]
    simp [hm i (by omega) hi]
  obtain ⟨C,_,bound⟩ := h (max (size p) (size q))
  have b := bound p q hp hq ep eq (le_max_left ..) (le_max_right ..)
  rw [e,Real.zero_rpow ha.ne',mul_zero,dst,min_le_iff] at b
  rcases b with u|u
  · exact Or.inl (gapZero hp hq u)
  right
  obtain ⟨t,a,b,c,d,rfl⟩ := exists_F hq
  rw [Sextic.flip] at u
  rw [← gapZero hp (sext_F ..) u,Sextic.flip,neg_neg,neg_neg]
end S4
