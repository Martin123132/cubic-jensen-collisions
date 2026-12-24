import ValuationOne

section

/-! Relative block expansion *before* the small-location estimate.
No L5 Window hypothesis: Y and V may be nonintegral. -/
namespace CubicHeat.Place
open CubicHeat.Mid CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}

variable {h k t d : ℕ} {π r Y V : K}

structure Zoom (c : Chart K) (π x u r : K) : Prop where
  cube : π^3 = (c.p:K)
  ix : ‖x‖ ≤ 1
  iu : ‖u‖ ≤ 1
  ir : ‖r‖ ≤ 1
  yl : ‖r * loc c x π‖ ≤ 1
  vl : ‖r^2 * heat c u π‖ ≤ 1

namespace Zoom

variable (w : Zoom c π x u r)
include w

omit [IsUltrametricDist K] [CharZero K] in
lemma ampSize (a z : Ix) (eq : k = t + wt z) :
    ‖r^k * amp c x u π t a z‖ ≤ ‖r*π‖^t := by
  have id : r^k * amp c x u π t a z =
      (-(r*π))^t * (mon x u a * (mon (r*loc c x π) (r^2*heat c u π) z * (r^3)^z.2.2)) := by
    rw [eq]
    simp only [amp,mon,wt,pow_add,pow_mul,mul_pow,← mul_neg]
    ring
  rw [id,mul_comm]
  apply leftBound (leftBound (monoNorm w.ix w.iu a)
    (leftBound (monoNorm w.yl w.vl z) (powBound (powBound w.ir _) _)))
  rw [norm_pow,norm_neg]

omit [IsUltrametricDist K] [CharZero K] in
lemma radius : ‖r*π‖ ≤ c.q^c.p := by
  exact leftBound w.ir (scaleOfCube w.cube).le

/-- Keep either one or two initial bands. The tail estimate includes
the discarded digit errors, not just the displayed quotient polynomial. -/
lemma scaledBands (hh : h < c.p) (hk : k < c.p) (ht : t ≤ k) (d : ℕ)
    {cut : ℕ} (cc : cut ≤ 3) {R : ℝ} (ep : ‖(c.p:K)‖ ≤ R)
    (et : ‖r*π‖^cut ≤ R) :
    ‖r^k * (band c h k d t x u / π^(2*k)) -
      (if t < cut then r^k * mainBand c h k d t x u π else 0)‖ ≤ R := by
  have lp : ‖r*π‖ ≤ 1 := w.radius.trans (c.small c.prime.pos).le
  rw [← modelSum ht,band,div_eq_mul_inv]
  simp only [Finset.sum_mul,Finset.mul_sum]
  have distribute (s : Finset Ix) (F : Ix → K) :
      (if t < cut then ∑ a ∈ s, F a else 0) =
      ∑ a ∈ s, if t < cut then F a else 0 := by
    by_cases e : t < cut <;> simp [e]
  simp_rw [distribute]
  apply sumError _ _ _ _ ((norm_nonneg _).trans ep)
  intro a ha
  apply sumError _ _ _ _ ((norm_nonneg _).trans ep)
  intro z hz
  have e := memAtoms.mp hz
  have eq : k = t + wt z := by omega
  have low : Low c.p z := by unfold wt at e; unfold Low; omega
  have s := gSame hh hk (memDigits.mp ha).2 low
  have b := w.ampSize a z eq
  rw [← div_eq_mul_inv,scaleCell w.cube eq]
  by_cases a0 : t < cut
  · rw [ite_eq_left a0,model,ite_eq_left (by omega),← mul_sub,← mul_sub,← mul_assoc]
    exact (leftBound (b.trans (pow_le_one₀ (norm_nonneg _) lp)) s.err).trans ep
  · rw [ite_eq_right a0,sub_zero,← mul_assoc,mul_comm]
    exact leftBound s.left.le (b.trans ((pow_le_pow_of_le_one (norm_nonneg _) lp
      (le_of_not_gt a0)).trans et))

lemma truncate (hh : h < c.p) (hk : k < c.p) (d : ℕ) (hit : extract (k*c.p+h) d x u = 0)
    {cut : ℕ} (cc : cut ≤ 3) (ck : cut ≤ k+1) {R : ℝ} (ep : ‖(c.p:K)‖ ≤ R)
    (et : ‖r*π‖^cut ≤ R) :
    ‖∑ t ∈ Finset.range cut, r^k * mainBand c h k d t x u π‖ ≤ R := by
  let F := fun t => r^k * mainBand c h k d t x u π
  have e := sumError (Finset.range (k+1))
    (fun t => r^k * (band c h k d t x u / π^(2*k)))
    (fun t => if t < cut then F t else 0) _ ((norm_nonneg _).trans ep)
    (fun t ht => w.scaledBands hh hk (by simpa using ht : t ≤ k) d cc ep et)
  have m : (∑ i ∈ Finset.range (k+1), if i < cut then F i else 0) =
      ∑ i ∈ Finset.range cut, F i := by
    rw [← Finset.sum_filter]
    have sub : (Finset.range (k+1)).filter (· < cut) = Finset.range cut := by
      ext i; simp; omega
    rw [sub]
  rw [m,← Finset.mul_sum] at e
  simp only [div_eq_mul_inv,← Finset.sum_mul,← splitExtract hh,hit,zero_mul,mul_zero,
    zero_sub,norm_neg] at e
  exact e

omit w [CharZero K] [IsUltrametricDist K] in
lemma seedZero (hh : h < c.p) (d : ℕ) (x u π : K) :
    seed c h d 0 x u π = extract h d x u := by
  have eq : digits c.p h 0 d = atoms h d := by
    ext a; rw [memDigits,memAtoms]; unfold Low wt; omega
  simp only [seed,eq,pow_zero,one_mul,extract,term,div_eq_mul_inv]
  refine Finset.sum_congr rfl fun _ _ => ?_
  ring

lemma nearRows (hh : h < c.p) (hk : k < c.p) (d : ℕ)
    (hit : extract (k*c.p+h) d x u = 0)
    (unit : ‖r^k * value k (loc c x π) (heat c u π)‖ = 1) :
    ‖extract h d x u‖ ≤ c.q^c.p := by
  have ep : ‖(c.p:K)‖ ≤ c.q^c.p := by rw [c.charNorm]; exact c.drop (by omega)
  have e := w.truncate hh hk d hit (by decide : 1 ≤ 3) (by omega) ep
    (by simpa only [pow_one] using w.radius)
  rw [Finset.sum_range_one,mainBand,ite_eq_left (by decide : 0 < 3),extract0,seedZero hh,
    mul_comm (extract h d x u),← mul_assoc,norm_mul,unit,one_mul] at e
  exact e

end Zoom

omit [CharZero K] in
lemma topMonomial (hy : 1 < ‖Y‖) (hv : ‖V‖ < ‖Y‖^2) (j : ℕ) :
    ‖value j Y V‖ = ‖Y‖^j := by
  have pos := zero_lt_one.trans hy
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 | 1 => simp [value,appell]
    | 2 =>
      have l : ‖Y*Y‖ = ‖Y‖^2 := by rw [norm_mul,sq]
      change ‖Y*Y+V‖ = _
      apply Eq.trans _ l
      apply closeNorm
      rw [add_sub_cancel_left,l]
      exact hv
    | j+3 =>
      have l : ‖Y*value (j+2) Y V‖ = ‖Y‖^(j+3) := by
        rw [norm_mul,ih (j+2) (by omega),pow_succ' _ (j+2)]
      apply Eq.trans _ l
      apply closeNorm
      rw [valueRec,add_assoc,add_sub_cancel_left,l]
      refine (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt ?_ ?_)
      · have b : ‖(j:K)+2‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (j+2)
        rw [mul_assoc]
        refine lt_of_le_of_lt (leftBound b le_rfl) ?_
        rw [norm_mul,ih (j+1) (by omega),show j+3=2+(j+1) by omega,pow_add _ 2 (j+1)]
        exact mul_lt_mul_of_pos_right hv (pow_pos pos _)
      · have b : ‖(j:K)+2‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (j+2)
        have a : ‖(j:K)+1‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (j+1)
        refine lt_of_le_of_lt (leftBound (leftBound b a) le_rfl) ?_
        rw [ih j (by omega)]
        exact pow_lt_pow_right₀ hy (by omega)

end CubicHeat.Place
end
section

/-! The location floor, including the heat-dominant alternative. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}

open CubicHeat.Mid
variable {π : K} {h k : ℕ}

omit [CharZero K] in
theorem lowRows (hh : h < c.p) (cov : Covers c.U) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ 1)
    (a : ‖value h x u‖ ≤ c.q^c.p) (b : ‖slope h x u‖ ≤ c.q^c.p) : ‖x‖ ≤ c.q^2 := by
  have hp := c.large
  have lt := c.small c.prime.pos
  have two : 2 ≤ h := by
    by_contra! e
    rcases (by omega : h = 0 ∨ h = 1) with z|z
    · exact lt.not_ge (by simpa [z,value,appell] using a)
    · exact lt.not_ge (by simpa [z,slope,appell] using b)
  have jc := (unitJet hx.le hu two hh).resolve_left (a.trans_lt lt).ne
  have jet : SmallJet h x u (c.q^2) := by
    refine ⟨hx.le,hu,jc.resolve_left (b.trans_lt lt).ne,?_,b.trans (c.drop (by omega)),c.small (by decide)⟩
    rw [← pow_mul]
    exact a.trans (c.drop (by omega))
  obtain ⟨v,mv,dv⟩ := cov u hu
  have rep : Reps c x u 0 v := ⟨c.U.zero_mem,mv,by simpa using hx,dv⟩
  have se := seedAt jet rep
  have i : ‖value h (x + -x) (u+(v-u))‖ ≤ (c.q^2)^2 := by
    rw [add_neg_cancel,add_sub_cancel,← pow_mul]
    exact se.val.trans (by rw [c.charNorm]; exact c.drop (by omega))
  have j : ‖slope h (x + -x) (u+(v-u))‖ ≤ c.q^2 := by
    rw [add_neg_cancel,add_sub_cancel]
    exact se.sl.trans (by rw [c.charNorm]; exact c.drop (by omega))
  simpa using (jet.localize (c:=c) (by simpa using hx : ‖-x‖ < 1) dv i j).1

theorem oversized (hh : h < c.p) (hk : k < c.p) (cov : Covers c.U)
    (cube : π^3 = (c.p:K)) (a : Hit (k*c.p+h) x u) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ 1)
    (yy : 1 < ‖loc c x π‖) (vv : ‖heat c u π‖ < ‖loc c x π‖^2) :
    ‖x‖ ≤ c.q^2 := by
  let Y := loc c x π
  let V := heat c u π
  have pos : 0 < ‖Y‖ := zero_lt_one.trans yy
  have w : Zoom c π x u Y⁻¹ := by
    refine ⟨cube,hx.le,hu,?_,?_,?_⟩
    · rw [norm_inv]; exact (inv_lt_one_of_one_lt₀ yy).le
    · change ‖Y⁻¹ * Y‖ ≤ 1
      rw [inv_mul_cancel₀ (norm_pos_iff.mp pos),norm_one]
    · rw [norm_mul,norm_pow,norm_inv,inv_pow,inv_mul_le_iff₀ (pow_pos pos _),mul_one]
      exact vv.le
  have unit : ‖(Y⁻¹)^k * value k Y V‖ = 1 := by
    rw [norm_mul,norm_pow,norm_inv,inv_pow,topMonomial yy vv,inv_mul_cancel₀ (pow_pos pos _).ne']
  apply lowRows hh cov hx hu
  · rw [← extract0]
    exact w.nearRows hh hk _ (by rw [extract0]; exact a.1) unit
  · rw [← extract1]
    exact w.nearRows hh hk _ (by rw [extract1]; exact a.2) unit

/-- Section 1's spatial estimate in both regimes. For large heat
the second alternative gives 2 v(x) >= 1/p + v(u). -/
theorem locationFloor (hh : h < c.p) (hk : k < c.p) (cov : Covers c.U)
    (cube : π^3 = (c.p:K)) (a : Hit (k*c.p+h) x u) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ 1) :
    ‖x‖ ≤ c.q^2 ∨ ‖x‖^2 ≤ c.q^3 * ‖u‖ := by
  rw [or_iff_not_imp_left]
  intro ng
  have sc := scaleOfCube cube
  have pos : 0 < ‖π‖ := sc.trans_gt (pow_pos c.pos _)
  have yy : 1 < ‖loc c x π‖ := by
    rw [loc,norm_div,norm_pow,norm_pow,one_lt_div (pow_pos pos _),sc,← pow_mul,
      Nat.mul_comm c.p,pow_mul]
    exact pow_lt_pow_left₀ (lt_of_not_ge ng) (by positivity) c.prime.ne_zero
  have l : ‖loc c x π‖^2 ≤ ‖heat c u π‖ :=
    le_of_not_gt fun e => ng (oversized hh hk cov cube a hx hu yy e)
  rw [loc,heat,norm_div,norm_div,norm_neg,norm_pow,norm_pow,norm_pow,div_pow,
    ← pow_mul,← pow_mul,show (2:ℕ)*2 = 3+1 by decide,pow_succ,
    div_le_div_iff₀ (mul_pos (pow_pos pos 3) pos) pos,← mul_assoc,
    mul_le_mul_iff_left₀ pos] at l
  apply (pow_le_pow_iff_left₀ (by positivity : 0 ≤ ‖x‖^2)
    (mul_nonneg (pow_pos c.pos _).le (norm_nonneg u)) c.prime.ne_zero).mp
  rw [mul_pow,← pow_mul,Nat.mul_comm 2,← pow_mul,Nat.mul_comm 3,
    pow_mul _ c.p 3,← sc,mul_comm (‖π‖^3)]
  exact l

theorem spatial (hh : h < c.p) (hk : k < c.p) (cov : Covers c.U)
    (cube : π^3 = (c.p:K)) (a : Hit (k*c.p+h) x u) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ c.q) :
    ‖x‖ ≤ c.q^2 := by
  rcases locationFloor hh hk cov cube a hx (hu.trans c.lt.le) with e|e
  · exact e
  have f := e.trans (mul_le_mul_of_nonneg_left hu (pow_pos c.pos 3).le)
  rw [← pow_succ,show (3:ℕ)+1 = 2*2 by decide,pow_mul] at f
  exact (pow_le_pow_iff_left₀ (norm_nonneg x) (pow_pos c.pos 2).le (by decide : (2:ℕ) ≠ 0)).mp f

end CubicHeat.Place
end
section

/-! Heat-dominant scaling. A unit heat after rescaling guarantees
a unit in two consecutive quotient rows, without assuming separability. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}
open CubicHeat.Mid CubicHeat.Band
variable {h k t d : ℕ} {π r Y V : K}

noncomputable def A (r Y V : K) (j : ℕ) := r^j * value j Y V

omit [IsUltrametricDist K] [CharZero K] in
lemma Astep (r Y V : K) (j : ℕ) :
    A r Y V (j+2) = r*Y*A r Y V (j+1) +
      (((j+1:ℕ):K)*(r^2*V))*A r Y V j +
      (((j+1:ℕ):K)*(j:K)*r^3)*A r Y V (j-1) := by
  cases j with
  | zero => simp [A,value,appell]; ring
  | succ j =>
    simp only [A,valueRec,Nat.add_sub_cancel]
    push_cast
    ring

omit [CharZero K] in
lemma Ale (hr : ‖r‖ < 1) (hy : ‖r*Y‖ ≤ 1) (hv : ‖r^2*V‖ = 1) (j : ℕ) :
    ‖A r Y V j‖ ≤ 1 := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [A,value,appell]
    | 1 => simpa [A,value,appell] using hy
    | j+2 =>
      rw [Astep]
      have a := IsUltrametricDist.norm_natCast_le_one K (j+1)
      have b := IsUltrametricDist.norm_natCast_le_one K j
      exact addBound (addBound (leftBound hy (ih _ (by omega)))
        (leftBound (leftBound a hv.le) (ih _ (by omega))))
        (leftBound (leftBound (leftBound a b) (powBound hr.le _)) (ih _ (by omega)))

omit [CharZero K] in
lemma adjacent (hr : ‖r‖ < 1) (hy : ‖r*Y‖ ≤ 1) (hv : ‖r^2*V‖ = 1)
    (j : ℕ) (hj : j < c.p) : ‖A r Y V (j+1)‖ = 1 ∨ ‖A r Y V j‖ = 1 := by
  induction j with
  | zero => exact Or.inr (by simp [A,value,appell])
  | succ j ih =>
    by_cases e : ‖A r Y V (j+1)‖ = 1
    · exact Or.inr e
    have g := (ih (by omega)).resolve_left e
    have m : ‖(((j+1:ℕ):K)*(r^2*V))*A r Y V j‖ = 1 := by
      rw [norm_mul,norm_mul,natUnit (by omega) hj,hv,g,one_mul,one_mul]
    have a : ‖r*Y*A r Y V (j+1)‖ < 1 :=
      (leftBound hy le_rfl).trans_lt ((Ale hr hy hv _).lt_of_ne e)
    have b : ‖(((j+1:ℕ):K)*(j:K)*r^3)*A r Y V (j-1)‖ < 1 := by
      rw [mul_comm]
      apply (leftBound (Ale hr hy hv _) le_rfl).trans_lt
      apply (leftBound (leftBound (IsUltrametricDist.norm_natCast_le_one K _)
        (IsUltrametricDist.norm_natCast_le_one K _)) le_rfl).trans_lt
      rw [norm_pow]
      exact pow_lt_one₀ (norm_nonneg _) hr (by decide)
    left
    apply Eq.trans _ m
    apply closeNorm
    rw [m,Astep,add_right_comm,add_sub_cancel_right]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt a b)

omit [IsUltrametricDist K] [CharZero K] in
lemma hotNorm (cube : π^3 = (c.p:K)) (hot : c.q < ‖u‖) : 1 < ‖heat c u π‖ := by
  rw [heat,norm_div,norm_neg,norm_pow,scaleOfCube cube,one_lt_div (pow_pos c.pos _)]
  exact pow_lt_pow_left₀ hot c.pos.le c.prime.ne_zero

omit [IsUltrametricDist K] [CharZero K] in
lemma rootNorm (v : 1 < ‖V‖) (hv : ‖r^2*V‖ = 1) : ‖r‖ < 1 := by
  by_contra! h
  rw [norm_mul,norm_pow] at hv
  exact (v.trans_le (le_mul_of_one_le_left (norm_nonneg V)
    (one_le_pow₀ h : 1 ≤ ‖r‖^2))).ne hv.symm

omit [IsUltrametricDist K] [CharZero K] in
lemma radiusLow (cube : π^3 = (c.p:K)) (hu : ‖u‖ ≤ 1)
    (hv : ‖r^2*heat c u π‖ = 1) :
    ‖(c.p:K)‖ ≤ ‖r*π‖^2 := by
  have pos : 0 < ‖π‖ := (scaleOfCube cube).trans_gt (pow_pos c.pos _)
  rw [norm_mul,heat,norm_div,norm_neg,← mul_div_assoc,div_eq_iff pos.ne',one_mul] at hv
  rw [← cube,norm_pow,norm_mul,mul_pow,pow_succ' _ 2]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  rw [← norm_pow]
  exact hv.ge.trans (mul_le_of_le_one_right (norm_nonneg _) (powBound hu _))

theorem heatZoom (hh : h < c.p) (hk : k < c.p) (cov : Covers c.U)
    (cube : π^3 = (c.p:K)) (a : Hit (k*c.p+h) x u) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ 1)
    (hot : c.q < ‖u‖) (hv : ‖r^2*heat c u π‖ = 1) : Zoom c π x u r := by
  have hh' := hotNorm cube hot
  have e : ‖loc c x π‖^2 ≤ ‖heat c u π‖ := by
    by_contra! ng
    have ly : 1 < ‖loc c x π‖ := by
      by_contra! t
      exact (hh'.trans ng).not_ge (pow_le_one₀ (norm_nonneg _) t)
    have z := oversized hh hk cov cube a hx hu ly ng
    have g := pow_le_pow_left₀ (norm_nonneg x) z c.p
    rw [← pow_mul,Nat.mul_comm,pow_mul] at g
    rw [loc,norm_div,norm_pow,norm_pow,scaleOfCube cube,one_lt_div (pow_pos (pow_pos c.pos _) _)] at ly
    exact ly.not_ge g
  refine ⟨cube,hx.le,hu,(rootNorm hh' hv).le,?_,hv.le⟩
  apply (pow_le_pow_iff_left₀ (norm_nonneg _) zero_le_one (by decide : (2:ℕ) ≠ 0)).mp
  rw [norm_mul,mul_pow,one_pow]
  rw [norm_mul,norm_pow] at hv
  exact (mul_le_mul_of_nonneg_left e (sq_nonneg _)).trans hv.le

end CubicHeat.Place
end
section

/-! Relative two-band equations for either contact at a hot place.
The result is a determinant bound also at unit heat. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}
open CubicHeat.Mid CubicHeat.Band
variable {h k t d : ℕ} {π r Y V : K}

noncomputable def chip (K : Type*) [NormedField K] (h : ℕ) (a : Ix) :=
  fac K h / bot K a

noncomputable def tile (c : Chart K) (h t d : ℕ) (x u : K) :=
  ∑ a ∈ digits c.p h t d, chip K h a * mon x u a

noncomputable def minor (c : Chart K) (h : ℕ) (x u : K) :=
  tile c h 0 0 x u * tile c h 1 1 x u - tile c h 0 1 x u * tile c h 1 0 x u

omit [CharZero K] in
lemma chipUnit (hh : h < c.p) {a : Ix} (ha : Low c.p a) : ‖chip K h a‖ = 1 := by
  rw [chip,norm_div,factSmall c hh,botUnit ha,div_one]

omit [CharZero K] in
lemma tileBound (hh : h < c.p) (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (t d : ℕ) :
    ‖tile c h t d x u‖ ≤ 1 := by
  have g := sumError (digits c.p h t d) (fun a => chip K h a * mon x u a) (fun _ => 0)
    1 zero_le_one fun a ha => by
      rw [sub_zero,unitStrip (chipUnit hh (memDigits.mp ha).2)]
      exact monoNorm hx hu a
  simpa [tile] using g

omit [IsUltrametricDist K] [CharZero K] in
lemma splitSeed (c : Chart K) (h t d : ℕ) (x u π : K) :
    seed c h d t x u π = (-π)^t * tile c h t d x u := by
  simp only [seed,tile,chip,Finset.mul_sum,mul_assoc]

noncomputable def B (r Y V π : K) (k : ℕ) :=
  -(r*π) * (k:K) * A r Y V (k-1)

lemma twoBands (w : Zoom c π x u r) (hh : h < c.p) (lo : 1 ≤ k) (hk : k < c.p)
    (hv : ‖r^2*heat c u π‖ = 1) (hit : extract (k*c.p+h) d x u = 0) :
    ‖A r (loc c x π) (heat c u π) k * tile c h 0 d x u +
      B r (loc c x π) (heat c u π) π k * tile c h 1 d x u‖ ≤ ‖r*π‖^2 := by
  have e := w.truncate hh hk d hit (by decide : 2 ≤ 3) (by omega)
    (radiusLow w.cube w.iu hv) le_rfl
  simp only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add,mainBand,
    show (0:ℕ) < 3 by decide,show (1:ℕ) < 3 by decide,ite_true,
    splitSeed,pow_zero,one_mul,pow_one,extract0,extract1] at e
  convert e using 2
  change r^k * _ * _ + _ = _
  unfold B A slope value
  have id : r^k = r * r^(k-1) := by rw [← pow_succ', Nat.sub_add_cancel lo]
  rw [id]
  ring

omit [CharZero K] in
lemma eliminateBands {a b : K} {R : ℝ} (hh : h < c.p)
    (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ab : R ≤ ‖a‖ ∨ R ≤ ‖b‖) (pos : 0 < R)
    (e : ‖a * tile c h 0 0 x u + b * tile c h 1 0 x u‖ ≤ R^2)
    (f : ‖a * tile c h 0 1 x u + b * tile c h 1 1 x u‖ ≤ R^2) :
    ‖minor c h x u‖ ≤ R := by
  apply le_of_mul_le_mul_left _ pos
  rw [← sq]
  rcases ab with r|r
  · apply (mul_le_mul_of_nonneg_right r (norm_nonneg _)).trans
    rw [← norm_mul]
    convert subBound (leftBound (tileBound hh hx hu 1 1) e)
      (leftBound (tileBound hh hx hu 1 0) f) using 2
    · rfl
    · unfold minor; ring
  · apply (mul_le_mul_of_nonneg_right r (norm_nonneg _)).trans
    rw [← norm_mul]
    convert subBound (leftBound (tileBound hh hx hu 0 0) f)
      (leftBound (tileBound hh hx hu 0 1) e) using 2
    · rfl
    · unfold minor; ring

theorem hotMinor [IsAlgClosed K] (hh : h < c.p) (lo : 1 ≤ k) (hk : k < c.p)
    (cov : Covers c.U) (cube : π^3 = (c.p:K))
    (a : Hit (k*c.p+h) x u) (hx : ‖x‖ < 1) (hu : ‖u‖ ≤ 1) (hot : c.q < ‖u‖) :
    ‖minor c h x u‖ < c.q^c.p := by
  let V := heat c u π
  let Y := loc c x π
  have g : 1 < ‖V‖ := hotNorm cube hot
  obtain ⟨r,er⟩ := IsAlgClosed.exists_pow_nat_eq V⁻¹ (by decide : 0 < 2)
  have hv : ‖r^2*V‖ = 1 := by
    rw [er,inv_mul_cancel₀ (norm_pos_iff.mp (zero_lt_one.trans g)),norm_one]
  have w := heatZoom hh hk cov cube a hx hu hot hv
  have l := rootNorm g hv
  have less : ‖r*π‖ < c.q^c.p := by
    rw [norm_mul,scaleOfCube cube]
    exact mul_lt_of_lt_one_left (pow_pos c.pos _) l
  have pos : 0 < ‖r*π‖ := by
    have v := (primePos c).trans_le (radiusLow cube hu hv)
    exact lt_of_le_of_ne (norm_nonneg _) (by intro t; rw [← t] at v; norm_num at v)
  refine lt_of_le_of_lt (eliminateBands (a:=A r Y V k) (b:=B r Y V π k)
    hh hx.le hu ?_ pos (twoBands w hh lo hk hv (by rw [extract0]; exact a.1))
    (twoBands w hh lo hk hv (by rw [extract1]; exact a.2))) less
  have u0 := adjacent l w.yl hv (k-1) (by omega : k-1 < c.p)
  rw [Nat.sub_add_cancel lo] at u0
  rcases u0 with e|e
  · left; rw [e]; exact less.le.trans (c.small c.prime.pos).le
  · right
    change ‖A r Y V (k-1)‖ = 1 at e
    simpa only [B,norm_mul,norm_neg,natUnit lo hk,e,mul_one] using le_refl (‖r‖ * ‖π‖)

end CubicHeat.Place
end
section

/-! First low-digit terms. Throughout this file 0 < norm(u) < 1
and norm(x) <= norm(u)^2; no lower cutoff for u is needed. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}
open CubicHeat.Mid CubicHeat.Band
variable {h k t d : ℕ} {π r Y V : K}


omit [CharZero K] in
lemma isolate {ι : Type*} (s : Finset ι) (f : ι → K) {i : ι}
    (hi : i ∈ s) (pos : 0 < ‖f i‖) (small : ∀ j ∈ s, j ≠ i → ‖f j‖ < ‖f i‖) :
    ‖∑ j ∈ s, f j‖ = ‖f i‖ := by
  classical
  apply closeNorm
  rw [← Finset.sum_erase_eq_sub hi]
  have step (t : Finset ι) (b : ∀ j ∈ t, ‖f j‖ < ‖f i‖) :
      ‖∑ j ∈ t, f j‖ < ‖f i‖ := by
    induction t using Finset.induction_on with
    | empty => simpa using pos
    | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (b _ (by simp)) (ih fun j hj => b j (by simp [hj])))
  exact step _ fun j hj => small j (Finset.mem_of_mem_erase hj) (Finset.ne_of_mem_erase hj)

omit [IsUltrametricDist K] [CharZero K] in
lemma digitAt (hh : h < c.p) (ht : t ≤ 1) {i j : ℕ} (l : i ≤ 1) (m : j ≤ 1)
    (eq : (h+t*c.p)%3 = i+2*j+d) :
    (i,j,(h+t*c.p)/3) ∈ digits c.p h t d := by
  have hp := c.large
  rw [memDigits]
  unfold wt Low
  have ht' : t*c.p ≤ c.p := by simpa using Nat.mul_le_mul_right c.p ht
  dsimp
  omega

omit [CharZero K] in
lemma smallMon {a : Ix} (hh : h < c.p) (ha : Low c.p a) (hx : ‖x‖ ≤ ‖u‖^2)
    : ‖chip K h a * mon x u a‖ ≤ ‖u‖^(2*a.1+a.2.1) := by
  rw [unitStrip (chipUnit hh ha),mon,norm_mul,norm_pow,norm_pow,pow_add,pow_mul]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _) hx _) (by positivity)

omit [CharZero K] in
lemma constantTile (hh : h < c.p) (ht : t ≤ 1) (hx : ‖x‖ ≤ ‖u‖^2)
    (hu : ‖u‖ < 1) (eq : (h+t*c.p)%3 = d) : ‖tile c h t d x u‖ = 1 := by
  let a : Ix := (0,0,(h+t*c.p)/3)
  have ha : a ∈ digits c.p h t d := digitAt hh ht (by decide) (by decide) (by simpa using eq)
  have e : ‖chip K h a * mon x u a‖ = 1 := by
    rw [unitStrip (chipUnit hh (memDigits.mp ha).2)]
    simp [mon,a]
  refine Eq.trans (isolate _ _ ha (e.trans_gt zero_lt_one) ?_) e
  intro b hb ne
  rw [e]
  have m : 0 < 2*b.1+b.2.1 := by
    rcases b with ⟨i,j,l⟩
    simp only [memDigits,wt] at hb
    simp only [a,ne_eq,Prod.mk.injEq] at ne
    dsimp
    omega
  exact (smallMon hh (memDigits.mp hb).2 hx).trans_lt
    (pow_lt_one₀ (norm_nonneg _) hu m.ne')

omit [CharZero K] in
lemma smallTile (hh : h < c.p) (hx : ‖x‖ ≤ ‖u‖^2) (hu : ‖u‖ < 1)
    (ne : (h+t*c.p)%3 ≠ d) (ld : d ≤ 1) : ‖tile c h t d x u‖ ≤ ‖u‖ := by
  have b := sumError (digits c.p h t d) (fun a => chip K h a * mon x u a) (fun _ => 0)
    _ (norm_nonneg u) fun a ha => by
      rw [sub_zero]
      refine (smallMon hh (memDigits.mp ha).2 hx).trans ?_
      have m : 1 ≤ 2*a.1+a.2.1 := by
        rw [memDigits,wt] at ha
        omega
      simpa using pow_le_pow_of_le_one (norm_nonneg u) hu.le m
  simpa [tile] using b

omit [CharZero K] in
lemma heatTile (hh : h < c.p) (ht : t ≤ 1) (hx : ‖x‖ ≤ ‖u‖^2)
    (hu : ‖u‖ < 1) (pos : 0 < ‖u‖) (eq : (h+t*c.p)%3 = 2) :
    ‖tile c h t 0 x u‖ = ‖u‖ := by
  let a : Ix := (0,1,(h+t*c.p)/3)
  have ha : a ∈ digits c.p h t 0 := digitAt hh ht (by decide) (by decide) (by simpa using eq)
  have e : ‖chip K h a * mon x u a‖ = ‖u‖ := by
    rw [unitStrip (chipUnit hh (memDigits.mp ha).2)]
    simp [mon,a]
  refine Eq.trans (isolate _ _ ha (e.trans_gt pos) ?_) e
  intro b hb ne
  rw [e]
  have m : 1 < 2*b.1+b.2.1 := by
    rcases b with ⟨i,j,l⟩
    simp only [memDigits,wt] at hb
    simp only [a,ne_eq,Prod.mk.injEq] at ne
    dsimp
    omega
  refine (smallMon hh (memDigits.mp hb).2 hx).trans_lt ?_
  exact (pow_le_pow_of_le_one pos.le hu.le (show 2 ≤ 2*b.1+b.2.1 by omega)).trans_lt
    (by rw [sq]; exact mul_lt_of_lt_one_right pos hu)

end CubicHeat.Place
end
section

/-! Keep the exact spatial gap. Only one monomial in the column
with residue two has a unit spatial divided difference. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}
open CubicHeat.Mid CubicHeat.Band
variable {h k t d : ℕ} {π r Y V : K}


omit [CharZero K] in
lemma powers (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (ne : x ≠ y) (i : ℕ) :
    ‖x^i-y^i‖ ≤ ‖x-y‖ ∧ (i ≠ 1 → ‖x^i-y^i‖ < ‖x-y‖) := by
  have p := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  induction i with
  | zero => simp [p,p.le]
  | succ i ih =>
    by_cases e : i = 0
    · simp [e]
    have u : ‖x^(i+1)-y^(i+1)‖ < ‖x-y‖ := by
      rw [show x^(i+1)-y^(i+1) = x*(x^i-y^i)+y^i*(x-y) by ring]
      apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      rw [norm_mul,norm_mul,norm_pow]
      exact max_lt ((mul_le_mul_of_nonneg_left ih.1 (norm_nonneg x)).trans_lt
        (mul_lt_of_lt_one_left p hx))
        (mul_lt_of_lt_one_left p (pow_lt_one₀ (norm_nonneg _) hy e))
    exact ⟨u.le,fun _ => u⟩

omit [CharZero K] in
lemma increment {a : Ix} (hh : h < c.p) (ha : Low c.p a) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hu : ‖u‖ < 1) (ne : x ≠ y) :
    let D := chip K h a * mon x u a - chip K h a * mon y u a
    ‖D‖ ≤ ‖x-y‖ ∧ (a.1 ≠ 1 ∨ a.2.1 ≠ 0 → ‖D‖ < ‖x-y‖) := by
  dsimp only [mon]
  rw [← mul_sub,unitStrip (chipUnit hh ha),← sub_mul,norm_mul,norm_pow]
  have a0 := powers hx hy ne a.1
  have m : ‖u‖^a.2.1 ≤ 1 := pow_le_one₀ (norm_nonneg u) hu.le
  refine ⟨(mul_le_of_le_one_right (norm_nonneg _) m).trans a0.1,?_⟩
  rintro (l|r)
  · exact (mul_le_of_le_one_right (norm_nonneg _) m).trans_lt (a0.2 l)
  · exact (mul_le_mul_of_nonneg_right a0.1 (by positivity)).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr ne))
        (pow_lt_one₀ (norm_nonneg _) hu r))

omit [CharZero K] in
lemma tileMove (hh : h < c.p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < 1)
    (ne : x ≠ y) (t d : ℕ) :
    ‖tile c h t d x u - tile c h t d y u‖ ≤ ‖x-y‖ :=
  sumError _ _ _ _ (norm_nonneg _) fun _ ha =>
    (increment hh (memDigits.mp ha).2 hx hy hu ne).1

omit [CharZero K] in
lemma exactMove (hh : h < c.p) (ht : t ≤ 1) (hx : ‖x‖ < 1)
    (hy : ‖y‖ < 1) (hu : ‖u‖ < 1) (ne : x ≠ y) (eq : (h+t*c.p)%3 = 2) :
    ‖tile c h t 1 x u - tile c h t 1 y u‖ = ‖x-y‖ := by
  let a : Ix := (1,0,(h+t*c.p)/3)
  have ha : a ∈ digits c.p h t 1 := digitAt hh ht (by decide) (by decide) (by simpa using eq)
  let F := fun b => chip K h b * mon x u b - chip K h b * mon y u b
  have e : ‖F a‖ = ‖x-y‖ := by
    unfold F
    rw [← mul_sub,unitStrip (chipUnit hh (memDigits.mp ha).2)]
    simp [mon,a]
  rw [tile,tile,← Finset.sum_sub_distrib]
  refine Eq.trans (isolate _ F ha (e.trans_gt (norm_pos_iff.mpr (sub_ne_zero.mpr ne))) ?_) e
  intro b hb nb
  rw [e]
  apply (increment hh (memDigits.mp hb).2 hx hy hu ne).2
  rcases b with ⟨i,j,l⟩
  simp only [memDigits,wt] at hb
  simp only [a,ne_eq,Prod.mk.injEq] at nb
  dsimp
  omega

end CubicHeat.Place
end
section

/-! Six residue assignments reduce by alternation to three minors.
Only the (0,2) case needs the spatial difference. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}
open CubicHeat.Mid CubicHeat.Band
variable {h k t d : ℕ} {π r Y V : K}

variable {s : ℕ}

noncomputable def cross (c : Chart K) (h s t : ℕ) (x u : K) :=
  tile c h s 0 x u * tile c h t 1 x u - tile c h s 1 x u * tile c h t 0 x u

omit [CharZero K] in
lemma movingCross (hh : h < c.p) (hs : s ≤ 1) (ht : t ≤ 1)
    (i : (h+s*c.p)%3 = 0) (j : (h+t*c.p)%3 = 2)
    (hu : ‖u‖ < 1) (hx : ‖x‖ ≤ ‖u‖^2) (hy : ‖y‖ ≤ ‖u‖^2) (ne : x ≠ y) :
    ‖cross c h s t x u - cross c h s t y u‖ = ‖x-y‖ := by
  have l := pow_lt_one₀ (norm_nonneg u) hu (by decide : (2:ℕ) ≠ 0)
  have ex := hx.trans_lt l
  have ey := hy.trans_lt l
  have mv := tileMove hh ex ey hu ne
  have m := exactMove hh ht ex ey hu ne j
  have small {a z : K} (ha : ‖a‖ ≤ ‖x-y‖) (hz : ‖z‖ ≤ ‖u‖) :
      ‖a*z‖ < ‖x-y‖ := by
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_right ha (norm_nonneg _)).trans_lt
      (mul_lt_of_lt_one_right (norm_pos_iff.mpr (sub_ne_zero.mpr ne)) (hz.trans_lt hu))
  have e : ‖tile c h s 0 x u * (tile c h t 1 x u - tile c h t 1 y u)‖ = ‖x-y‖ := by
    rw [unitStrip (constantTile hh hs hx hu i),m]
  apply Eq.trans _ e
  apply closeNorm
  rw [e]
  have v := small (mv s 0) (smallTile (t:=t) (d:=1) hh hy hu (by omega) (by decide))
  have w := small (mv s 1) (smallTile (t:=t) (d:=0) hh hx hu (by omega) (by decide))
  have z := small (mv t 0) (smallTile (t:=s) (d:=1) hh hy hu (by omega) (by decide))
  have sub {a b : K} (ha : ‖a‖ < ‖x-y‖) (hb : ‖b‖ < ‖x-y‖) :
      ‖a-b‖ < ‖x-y‖ := (subBound (le_max_left _ _) (le_max_right _ _)).trans_lt (max_lt ha hb)
  convert sub (sub v w) z using 2
  unfold cross
  ring

omit [CharZero K] in
lemma ordered (hh : h < c.p) (hs : s ≤ 1) (ht : t ≤ 1)
    (lt : (h+s*c.p)%3 < (h+t*c.p)%3)
    (hu : ‖u‖ < 1) (hot : c.q < ‖u‖)
    (hx : ‖x‖ ≤ ‖u‖^2) (hy : ‖y‖ ≤ ‖u‖^2) (g : Gap c x y)
    (a : ‖cross c h s t x u‖ < c.q^c.p) (b : ‖cross c h s t y u‖ < c.q^c.p) :
    False := by
  have hp := c.large
  have pos := c.pos.trans hot
  have lo : c.q^c.p < ‖u‖ := (by simpa using c.drop (show 1 ≤ c.p by omega) : c.q^c.p ≤ c.q).trans_lt hot
  have pair : ((h+s*c.p)%3 = 0 ∧ (h+t*c.p)%3 = 1) ∨
      ((h+s*c.p)%3 = 0 ∧ (h+t*c.p)%3 = 2) ∨
      ((h+s*c.p)%3 = 1 ∧ (h+t*c.p)%3 = 2) := by omega
  rcases pair with ⟨i,j⟩|⟨i,j⟩|⟨i,j⟩
  · have sm := leftBound (tileBound hh ((hx.trans (sqLe pos.le hu.le)).trans hu.le) hu.le s 1)
      (smallTile (t:=t) (d:=0) hh hx hu (by omega) (by decide))
    have e := addBound (a.trans lo).le sm
    unfold cross at e
    rw [sub_add_cancel,norm_mul,constantTile hh hs hx hu i,constantTile hh ht hx hu j,one_mul] at e
    exact hu.not_ge e
  · have e := subBound a.le b.le
    rw [movingCross hh hs ht i j hu hx hy g.ne] at e
    exact g.strict.not_ge (e.trans (c.drop (by omega)))
  · have sm : ‖tile c h s 0 x u * tile c h t 1 x u‖ ≤ ‖u‖^2 := by
      rw [sq]
      exact times (smallTile hh hx hu (by omega) (by decide))
        (smallTile hh hx hu (by omega) (by decide))
    have e := (subBound (le_max_left _ _) (le_max_right _ _)).trans_lt
      (max_lt (sm.trans_lt (by rw [sq]; exact mul_lt_of_lt_one_right pos hu)) (a.trans lo))
    unfold cross at e
    rw [sub_sub_cancel,norm_mul,constantTile hh hs hx hu i,heatTile hh ht hx hu pos j,one_mul] at e
    exact lt_irrefl _ e

omit [CharZero K] in
theorem noMinorPair (hh : h < c.p) (hu : ‖u‖ < 1) (hot : c.q < ‖u‖)
    (hx : ‖x‖ ≤ ‖u‖^2) (hy : ‖y‖ ≤ ‖u‖^2) (g : Gap c x y)
    (a : ‖minor c h x u‖ < c.q^c.p) (b : ‖minor c h y u‖ < c.q^c.p) :
    False := by
  have ne : (h+0*c.p)%3 ≠ (h+1*c.p)%3 :=
    fun e => (by decide : (0:Fin 3) ≠ 1) (different c h (Fin.ext e))
  rcases lt_or_gt_of_ne ne with l|l
  · exact ordered hh (by decide) (by decide) l hu hot hx hy g a b
  · have flip (z : K) : ‖cross c h 1 0 z u‖ = ‖minor c h z u‖ := by
      rw [cross,minor,norm_sub_rev,mul_comm (tile c h 1 1 z u),mul_comm (tile c h 1 0 z u)]
    exact ordered hh (by decide) (by decide) l hu hot hx hy g
      ((flip x).trans_lt a) ((flip y).trans_lt b)

omit [CharZero K] [IsUltrametricDist K] in
lemma quadraticScale (c : Chart K) (hot : c.q < ‖u‖)
    (e : ‖x‖ ≤ c.q^2 ∨ ‖x‖^2 ≤ c.q^3 * ‖u‖) : ‖x‖ ≤ ‖u‖^2 := by
  rcases e with e|e
  · exact e.trans (pow_le_pow_left₀ c.pos.le hot.le _)
  · apply (pow_le_pow_iff_left₀ (norm_nonneg x) (sq_nonneg ‖u‖) (by decide : (2:ℕ) ≠ 0)).mp
    rw [← pow_mul,show (2:ℕ)*2 = 3+1 by decide,pow_succ]
    exact e.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ c.pos.le hot.le _) (norm_nonneg u))

theorem heatFloor [IsAlgClosed K] (hh : h < c.p) (lo : 1 ≤ k) (hk : k < c.p)
    (cov : Covers c.U) (cube : π^3 = (c.p:K))
    (a : Hit (k*c.p+h) x u) (b : Hit (k*c.p+h) y u)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < 1) (g : Gap c x y) :
    ‖u‖ ≤ c.q := by
  by_contra! hot
  exact noMinorPair hh hu hot
    (quadraticScale c hot (locationFloor hh hk cov cube a hx hu.le))
    (quadraticScale c hot (locationFloor hh hk cov cube b hy hu.le)) g
    (hotMinor hh lo hk cov cube a hx hu.le hot) (hotMinor hh lo hk cov cube b hy hu.le hot)

end CubicHeat.Place
end
section

/-! Transport actual polynomial contacts, with formal spatial derivatives,
from a common field of definition into a chosen local field. -/
namespace CubicHeat.Place
open Polynomial CubicHeat.LiftBridge CubicHeat.Contact
variable {F : Type*} [Field F] {K : Type*} [NormedField K]
variable {n : ℕ} {a u : F}

noncomputable def poly (u : F) : ℕ → F[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 + C u
  | j+3 => X * poly u (j+2) + C (((j:F)+2)*u) * poly u (j+1) +
            C (((j:F)+2)*(j+1)) * poly u j

def Contact (n : ℕ) (a u : F) : Prop :=
  (poly u n).IsRoot a ∧ (derivative (poly u n)).IsRoot a

lemma polyDerivative (u : F) (n : ℕ) :
    derivative (poly u (n+1)) = C ((n:F)+1) * poly u n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 =>
      simp [poly,derivative_mul,derivative_pow,map_ofNat]
      <;> ring
    | j+3 =>
      rw [poly,derivative_add,derivative_add,derivative_mul,derivative_X,
        derivative_C_mul,derivative_C_mul,ih (j+2) (by omega),ih (j+1) (by omega),
        ih j (by omega),poly]
      push_cast
      simp only [map_add,map_one,map_mul,map_ofNat,map_natCast]
      ring

lemma mapped (f : F →+* K) (a u : F) (n : ℕ) :
    f ((poly u n).eval a) = value n (f a) (f u) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [poly,value,appell,sq]
    | j+3 =>
      rw [poly,valueRec]
      simp only [eval_add,eval_mul,eval_X,eval_C]
      simp only [map_mul,map_add,map_ofNat,map_natCast,
        map_one,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

lemma mappedSlope (f : F →+* K) (a u : F) (n : ℕ) :
    f ((derivative (poly u n)).eval a) = slope n (f a) (f u) := by
  cases n with
  | zero => simp [poly,slope]
  | succ n =>
    rw [polyDerivative,eval_mul,eval_C,map_mul,mapped,map_add,map_one,map_natCast]
    simp [value,slope]

lemma mappedSecond (f : F →+* K) (a u : F) (n : ℕ) :
    f ((derivative (derivative (poly u n))).eval a) = curvature n (f a) (f u) := by
  cases n with
  | zero => simp [poly,curvature]
  | succ n =>
    rw [polyDerivative,derivative_C_mul,eval_mul,eval_C,map_mul,mappedSlope,map_add,
      map_one,map_natCast]
    simp [curvature]

theorem transport (f : F →+* K) : Contact n a u ↔ Hit n (f a) (f u) := by
  rw [Hit,← mapped,← mappedSlope,map_eq_zero_iff _ f.injective,map_eq_zero_iff _ f.injective]
  rfl

/-- A single embedding is used for both locations and their common heat. -/
theorem placeExists (F : Type*) [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (p : ℕ) [Fact p.Prime] : Nonempty (F →ₐ[ℚ] PadicAlgCl p) :=
  ⟨IsAlgClosed.lift⟩

end CubicHeat.Place
end
section

/-! Degree-level statements, with no assumed value-group gap, residue
lifts, calibration, contact gap or initial fractional size estimates. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}

open CubicHeat.Band

theorem rawFacts (c : Chart K) (two : 2 ≤ n) (a : Hit n x u) :
    ‖x‖ ≤ 1 ∧ ‖u‖ ≤ 1 ∧ 0 < ‖fac K n‖ ∧
    ‖fac K n‖ ≤ ‖curvature n x u‖ ∧ ‖curvature n x u‖ ≤ 1 := by
  obtain ⟨j,e⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  subst n
  exact ⟨(integralHit a).1,(integralHit a).2,weight c a⟩

theorem rawGap (c : Chart K) (two : 2 ≤ n) (hi : n/c.p < c.p)
    (a : Hit n x u) (b : Hit n y u) (ne : x ≠ y) : Gap c x y := by
  obtain ⟨j,e⟩ : ∃ j, n = j+2 := ⟨n-2,by omega⟩
  subst n
  exact contactGap c hi a b ne

theorem recoverInputs [IsAlgClosed K] (c : Chart K) (cover : Covers c.U) (cube : c.scale^3 = (c.p:K))
    (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (a : Hit n x u) (b : Hit n y u) (ne : x ≠ y)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < 1) :
    Gap c x y ∧ ‖u‖ ≤ c.q ∧ ‖x‖ ≤ c.q^2 ∧ ‖y‖ ≤ c.q^2 := by
  have two := lo.trans (Nat.div_le_self n c.p)
  have gap := rawGap c two hi a b ne
  have hh := Nat.mod_lt n c.prime.pos
  have dec : n/c.p*c.p+n%c.p = n := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have ex : Hit (n/c.p*c.p+n%c.p) x u := by rwa [dec]
  have ey : Hit (n/c.p*c.p+n%c.p) y u := by rwa [dec]
  have su := heatFloor hh (by omega) hi cover cube ex ey hx hy hu gap
  exact ⟨gap,su,spatial hh hi cover cube ex hx su,spatial hh hi cover cube ey hy su⟩

/-- What the same argument does force for a unit heat. This is a
necessary determinant condition, not an exclusion of the unit case. -/
theorem unitObstruction [IsAlgClosed K] (c : Chart K) (cover : Covers c.U)
    (cube : c.scale^3 = (c.p:K)) (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (a : Hit n x u) (hx : ‖x‖ < 1) (hu : ‖u‖ = 1) :
    ‖x‖^2 ≤ c.q^3 ∧ ‖minor c (n%c.p) x u‖ < c.q^c.p := by
  have hh := Nat.mod_lt n c.prime.pos
  have ex : Hit (n/c.p*c.p+n%c.p) x u := by
    rwa [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  refine ⟨?_,hotMinor hh (by omega) hi cover cube ex hx hu.le (c.lt.trans_eq hu.symm)⟩
  rcases locationFloor hh hi cover cube ex hx hu.le with t|t
  · have m := pow_le_pow_left₀ (norm_nonneg x) t 2
    rw [← pow_mul] at m
    exact m.trans (c.drop (by decide))
  · simpa only [hu,mul_one] using t

variable {F : Type*} [Field F] {a b v : F} (p : ℕ) [Fact p.Prime]

/-- Integrality, exact doubleness and the factorial charge, at any
embedding of the given field. The slope is the polynomial derivative. -/
theorem atContact (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (two : 2 ≤ n) (hit : Contact n a v) :
    let J := f ((Polynomial.derivative (Polynomial.derivative (poly v n))).eval a)
    ‖f a‖ ≤ 1 ∧ ‖f v‖ ≤ 1 ∧ 0 < ‖(n.factorial : PadicAlgCl p)‖ ∧
    ‖(n.factorial : PadicAlgCl p)‖ ≤ ‖J‖ ∧ ‖J‖ ≤ 1 := by
  obtain ⟨chart,_,_,_⟩ := localField p large
  dsimp only
  rw [mappedSecond]
  exact rawFacts chart two ((transport f).mp hit)

theorem atPair (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (two : 2 ≤ n) (hi : n/p < p) (ha : Contact n a v) (hb : Contact n b v) (ne : a ≠ b) :
    (p:ℝ)⁻¹ ≤ ‖f a - f b‖^(p-1) := by
  obtain ⟨chart,e,_,_⟩ := localField p large
  have g := rawGap chart two (by rwa [e]) ((transport f).mp ha) ((transport f).mp hb)
    (f.injective.ne ne)
  rwa [Gap,e,baseNorm] at g

/-- All three initial strict-ball tests here are unquantified. -/
theorem localInputs (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p)
    (ha : Contact n a v) (hb : Contact n b v) (ne : a ≠ b)
    (hx : ‖f a‖ < 1) (hy : ‖f b‖ < 1) (hu : ‖f v‖ < 1) :
    (p:ℝ)⁻¹ ≤ ‖f a - f b‖^(p-1) ∧ ‖f v‖^(3*p) ≤ (p:ℝ)⁻¹ ∧
    ‖f a‖^(3*p) ≤ ((p:ℝ)⁻¹)^2 ∧ ‖f b‖^(3*p) ≤ ((p:ℝ)⁻¹)^2 := by
  obtain ⟨chart,e,cover,ec⟩ := localField p large
  have cube : chart.scale^3 = (chart.p:PadicAlgCl p) := by rwa [e]
  obtain ⟨gap,t,s,w⟩ := recoverInputs chart cover cube (by rwa [e]) (by rwa [e])
    ((transport f).mp ha) ((transport f).mp hb) (f.injective.ne ne) hx hy hu
  have sc : chart.q^(3*p) = (p:ℝ)⁻¹ := by
    have g := chart.charNorm
    rwa [e,baseNorm,eq_comm] at g
  have sp {z : PadicAlgCl p} (h : ‖z‖ ≤ chart.q^2) :
      ‖z‖^(3*p) ≤ ((p:ℝ)⁻¹)^2 := by
    refine (pow_le_pow_left₀ (norm_nonneg z) h (3*p)).trans ?_
    rw [← pow_mul,Nat.mul_comm 2,pow_mul _ (3*p),sc]
  rw [Gap,e,baseNorm] at gap
  exact ⟨gap,(pow_le_pow_left₀ (norm_nonneg _) t _).trans sc.le,sp s,sp w⟩

/-- Equation (1) for actual contacts of one polynomial, allowing zero
heat. No assumptions about the quotient roots or the spatial gap. -/
theorem nonunitLaw (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p) (nh : ¬ p ∣ 2*n+1)
    (ha : Contact n a v) (hb : Contact n b v) (ne : a ≠ b)
    (hx : ‖f a‖ < 1) (hy : ‖f b‖ < 1) (hu : ‖f v‖ < 1) :
    ‖f v‖^(p*(p-1)) ≤ ((p:ℝ)⁻¹)^(p-3) := by
  obtain ⟨chart,e,cover,ec⟩ := localField p large
  have cube : chart.scale^3 = (chart.p:PadicAlgCl p) := by rwa [e]
  have ex := (transport f).mp ha
  have ey := (transport f).mp hb
  obtain ⟨gap,t,s,w⟩ := recoverInputs chart cover cube (by rwa [e]) (by rwa [e])
    ex ey (f.injective.ne ne) hx hy hu
  have g := equationOneNorm n (by rwa [e]) (by rwa [e]) cube (by rwa [e])
    cover t s w gap ex ey
  rwa [e,baseNorm] at g

/-- Exact remaining branch: integrality removes the possibility of poles. -/
theorem heatAlternative (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p) (nh : ¬ p ∣ 2*n+1)
    (ha : Contact n a v) (hb : Contact n b v) (ne : a ≠ b)
    (hx : ‖f a‖ < 1) (hy : ‖f b‖ < 1) (nv : v ≠ 0) :
    ‖f v‖ = 1 ∨ (1-2/((p:ℝ)-1))/(p:ℝ) ≤ Real.log ‖f v‖ / Real.log ((p:ℝ)⁻¹) := by
  obtain ⟨chart,e,cover,ec⟩ := localField p large
  have cube : chart.scale^3 = (chart.p:PadicAlgCl p) := by rwa [e]
  rcases (atContact p large f (lo.trans (Nat.div_le_self n p)) ha).2.1.eq_or_lt with h|h
  · exact Or.inl h
  right
  have ex := (transport f).mp ha
  have ey := (transport f).mp hb
  obtain ⟨gap,t,s,w⟩ := recoverInputs chart cover cube (by rwa [e]) (by rwa [e])
    ex ey (f.injective.ne ne) hx hy h
  have g := equationOne n (by rwa [e]) (by rwa [e]) cube (by rwa [e])
    cover t s w gap ex ey ((map_ne_zero_iff f f.injective).mpr nv)
  rwa [vp,e,baseNorm] at g

end CubicHeat.Place
end
