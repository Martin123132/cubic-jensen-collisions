import IntegralOps
import Mathlib.Tactic.IntervalCases
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.SpecialFunctions.Log.Basic

section

/-! Integral coordinates and the factorial-normalised second derivative
at an actual double contact. No size hypotheses on the coordinates. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}

def Hit (n : ℕ) (x u : K) : Prop := value n x u = 0 ∧ slope n x u = 0

omit [IsUltrametricDist K] in
lemma ends (h : Hit (n+2) x u) : H x u (n+1) = 0 ∧ H x u (n+2) = 0 := by
  obtain ⟨a,b⟩ := h
  change ((n+2:ℕ):K)*value (n+1) x u = 0 at b
  have t : ((n+2:ℕ):K) ≠ 0 := by exact_mod_cast (by omega : n+2 ≠ 0)
  rw [formula] at a b
  exact ⟨(mul_eq_zero.mp ((mul_eq_zero.mp b).resolve_left t)).resolve_left (facNe _),
    (mul_eq_zero.mp a).resolve_left (facNe _)⟩

omit [IsUltrametricDist K] [CharZero K] in
lemma hZero (x u : K) : H x u 0 = 1 := by simp [H,atom0,term,mon,bot,fac]

omit [IsUltrametricDist K] [CharZero K] in
lemma hOne (x u : K) : H x u 1 = x := by simp [H,atom1,term,mon,bot,fac]

omit [IsUltrametricDist K] in
lemma hTwo (x u : K) : 2 * H x u 2 = x*H x u 1 + u*H x u 0 := by
  rw [hZero,hOne]
  norm_num [H,atom2,term,mon,bot,fac,Nat.factorial]
  ring

omit [IsUltrametricDist K] in
lemma hBack (x u : K) (j : ℕ) : H x u j =
    ((j+3:ℕ):K)*H x u (j+3) - x*H x u (j+2) - u*H x u (j+1) := by
  push_cast
  rw [hstep]
  ring

lemma backBound {M : ℝ} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (j : ℕ)
    (b : ‖H x u (j+1)‖ ≤ M) (d : ‖H x u (j+2)‖ ≤ M) (e : ‖H x u (j+3)‖ ≤ M) :
    ‖H x u j‖ ≤ M := by
  rw [hBack x u j]
  exact subBound (subBound (leftBound (IsUltrametricDist.norm_natCast_le_one K _) e)
    (leftBound hx d)) (leftBound hu b)

lemma backAll {M : ℝ} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (i : ℕ)
    (a : ‖H x u i‖ ≤ M) (b : ‖H x u (i+1)‖ ≤ M) (d : ‖H x u (i+2)‖ ≤ M) :
    ∀ j ≤ i+2, ‖H x u j‖ ≤ M := by
  induction i with
  | zero =>
    intro j hj
    interval_cases j
    · exact a
    · exact b
    · exact d
  | succ i ih =>
    intro j hj
    by_cases h : j = i+1+2
    · exact h.symm ▸ d
    exact ih (backBound hx hu i a b d) a b j (by omega)

lemma hMax (h : Hit (n+2) x u) (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) :
    ∀ j ≤ n+2, ‖H x u j‖ ≤ ‖H x u n‖ := by
  obtain ⟨a,b⟩ := ends h
  exact backAll hx hu n le_rfl (by rw [a,norm_zero]; exact norm_nonneg _)
    (by rw [b,norm_zero]; exact norm_nonneg _)

omit [CharZero K] in
/-- A root with nonintegral x must have strictly larger heat norm. -/
lemma dominant (hx : 1 < ‖x‖) (hu : ‖u‖ ≤ ‖x‖) (j : ℕ) :
    ‖value j x u‖ = ‖x‖^j := by
  have pos := (by norm_num : (0:ℝ) < 1).trans hx
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [value,appell]
    | 1 => simp [value,appell]
    | 2 =>
      have l : ‖x*x‖ = ‖x‖^2 := by rw [norm_mul,sq]
      change ‖x*x+u‖ = _
      apply Eq.trans _ l
      apply closeNorm
      rw [add_sub_cancel_left,l,sq]
      exact hu.trans_lt (lt_mul_of_one_lt_right pos hx)
    | j+3 =>
      have l : ‖x*value (j+2) x u‖ = ‖x‖^(j+3) := by
        rw [norm_mul,ih (j+2) (by omega),pow_succ' _ (j+2)]
      have a : ‖u*value (j+1) x u‖ ≤ ‖x‖^(j+2) := by
        rw [norm_mul,ih (j+1) (by omega),pow_succ' _ (j+1)]
        exact mul_le_mul_of_nonneg_right hu (by positivity)
      have b : ‖value j x u‖ ≤ ‖x‖^(j+2) := by
        rw [ih j (by omega)]
        exact pow_le_pow_right₀ hx.le (by omega)
      apply Eq.trans _ l
      apply closeNorm
      rw [valueRec,add_assoc,add_sub_cancel_left,l]
      refine lt_of_le_of_lt ?_ (pow_lt_pow_right₀ hx (show j+2 < j+3 by omega))
      simp only [mul_assoc]
      have two : ‖(j:K)+2‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (j+2)
      have one : ‖(j:K)+1‖ ≤ 1 := by simpa using IsUltrametricDist.norm_natCast_le_one K (j+1)
      exact addBound (leftBound two a) (leftBound two (leftBound one b))

/-- When heat dominates x and 1, the equation two rows above a
largest coefficient cannot hold, including for a maximum at zero. -/
lemma noHot (h : Hit (n+2) x u) (hu : 1 < ‖u‖) (hx : ‖x‖ < ‖u‖) : False := by
  obtain ⟨j,hj,m⟩ := Finset.exists_max_image (Finset.range (n+3)) (fun i => ‖H x u i‖)
    ⟨0,Finset.mem_range.mpr (by omega)⟩
  let M := ‖H x u j‖
  have mx (i : ℕ) (hi : i ≤ n+2) : ‖H x u i‖ ≤ M :=
    m i (Finset.mem_range.mpr (by omega))
  have pos : 0 < M := lt_of_lt_of_le (by rw [hZero,norm_one]; norm_num) (mx 0 (by omega))
  obtain ⟨a,b⟩ := ends h
  have lo : j ≤ n := by
    have r := Finset.mem_range.mp hj
    by_contra! f
    change 0 < ‖H x u j‖ at pos
    rcases (by omega : j = n+1 ∨ j = n+2) with e|e <;> simp [e,a,b] at pos
  have r : u*H x u j = ((j+2:ℕ):K)*H x u (j+2) - x*H x u (j+1) -
      (if j = 0 then 0 else H x u (j-1)) := by
    cases j with
    | zero => simp only [ite_true,Nat.zero_add,Nat.cast_ofNat,hTwo]; ring
    | succ l =>
      simp only [Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
      rw [hBack x u l]
      ring
  have z : ‖(if j = 0 then 0 else H x u (j-1))‖ ≤ M := by
    split
    · simpa using pos.le
    · exact mx _ (by omega)
  have t : ‖u*H x u j‖ ≤ max 1 ‖x‖ * M := by
    have d : M ≤ max 1 ‖x‖ * M := le_mul_of_one_le_left pos.le (le_max_left _ _)
    rw [r]
    refine subBound (subBound ?_ ?_) (z.trans d)
    · exact leftBound (IsUltrametricDist.norm_natCast_le_one K _) ((mx _ (by omega)).trans d)
    · rw [norm_mul]
      exact mul_le_mul (le_max_right _ _) (mx _ (by omega)) (norm_nonneg _) (by positivity)
  rw [norm_mul] at t
  exact (mul_lt_mul_of_pos_right (max_lt hu hx) pos).not_ge t

theorem integralHit (h : Hit (n+2) x u) : ‖x‖ ≤ 1 ∧ ‖u‖ ≤ 1 := by
  have bx : ‖u‖ ≤ ‖x‖ → ‖x‖ ≤ 1 := by
    intro le
    by_contra! gt
    have e := dominant gt le (n+2)
    rw [h.1,norm_zero] at e
    exact (pow_pos (zero_lt_one.trans gt) (n+2)).ne e
  rcases le_or_gt ‖u‖ ‖x‖ with l|g
  · exact ⟨bx l,l.trans (bx l)⟩
  · have a := le_of_not_gt (fun f => noHot h f g)
    exact ⟨g.le.trans a,a⟩

omit [IsUltrametricDist K] in
lemma jFactor (x u : K) (n : ℕ) :
    curvature (n+2) x u = fac K (n+2) * H x u n := by
  change ((n+2:ℕ):K)*(((n+1:ℕ):K)*value n x u) = _
  rw [formula,facStep (n+1),facStep n]
  push_cast
  ring

theorem weight (c : Chart K) (h : Hit (n+2) x u) :
    0 < ‖fac K (n+2)‖ ∧ ‖fac K (n+2)‖ ≤ ‖curvature (n+2) x u‖ ∧
    ‖curvature (n+2) x u‖ ≤ 1 := by
  obtain ⟨hx,hu⟩ := integralHit h
  have a := hMax h hx hu 0 (by omega)
  rw [hZero,norm_one] at a
  refine ⟨norm_pos_iff.mpr (facNe _),?_,?_⟩
  · rw [jFactor,norm_mul]
    exact le_mul_of_one_le_right (norm_nonneg _) a
  · exact (curvatureStable c (n+2)).integral hx hu

end CubicHeat.Place
end
section

/-! Exact translation and the strict Taylor comparison at two contacts. -/
namespace CubicHeat.Place
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {n : ℕ} {x y u : K} {c : Chart K}

omit [IsUltrametricDist K] in
lemma translated (x u d : K) (n : ℕ) : H (x+d) u n =
    ∑ i ∈ Finset.range (n+1), d^i / fac K i * H x u (n-i) := by
  let F (z : Ix) (i : ℕ) :=
    d^i * x^(z.1-i) * (z.1.choose i:K) * u^z.2.1 / bot K z
  have exp (z : Ix) (hz : z ∈ atoms n 0) :
      term (x+d) u z = ∑ i ∈ Finset.range (n+1), F z i := by
    rw [term,mon,add_comm x d,add_pow,Finset.sum_mul,div_eq_mul_inv,Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have sub : Finset.range (z.1+1) ⊆ Finset.range (n+1) := by
      apply Finset.range_mono
      rw [memAtoms,wt] at hz
      omega
    apply Finset.sum_subset sub
    intro i _ hi
    simp [Nat.choose_eq_zero_of_lt (by simp at hi; omega : z.1 < i)]
  rw [H,Finset.sum_congr rfl exp,Finset.sum_comm]
  refine Finset.sum_congr rfl fun i hi => ?_
  have le : i ≤ n := Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  rw [H,Finset.mul_sum]
  let a := fun z => F z i
  let b := fun z => d^i / fac K i * term x u z
  have e : ∑ z ∈ atoms (n-i+i) 0, a z = ∑ z ∈ atoms (n-i) 0, b z := by
    apply move (n-i) i (fun z => (z.1+i,z.2))
    · rintro ⟨l,r⟩ ⟨j,s⟩; simp
    · intro z; unfold wt; dsimp; omega
    · rintro ⟨l,r⟩ ne
      by_cases h : i ≤ l
      · exact ⟨(l-i,r),by simp [Nat.sub_add_cancel h]⟩
      · exact False.elim (ne (by simp [a,F,Nat.choose_eq_zero_of_lt (lt_of_not_ge h)]))
    · rintro ⟨l,v,w⟩
      have h : (((l+i).choose i):K)*fac K l*fac K i = fac K (l+i) := by
        unfold fac
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial l i
      have e₁ := facNe (K:=K) i
      have e₂ := facNe (K:=K) l
      have e₃ := facNe (K:=K) (l+i)
      simp only [a,b,F,term,mon,bot,Nat.add_sub_cancel]
      rw [mul_assoc (fac K (l+i)),mul_assoc (fac K l)]
      generalize 2^v * fac K v * (3^w * fac K w) = Z
      by_cases t : Z = 0
      · simp [t]
      field_simp
      linear_combination d^i*x^l*u^v*h
  rw [Nat.sub_add_cancel le] at e
  exact e

omit [CharZero K] in
lemma smallPower (hi : n/c.p < c.p) {d : K} (bad : ‖d‖^(c.p-1) < ‖(c.p:K)‖)
    (j : ℕ) (lo : 2 ≤ j) (hj : j ≤ n) : ‖d‖^(j-1) < ‖fac K j‖ := by
  have hp := c.large
  have e : ‖fac K j‖ = ‖(c.p:K)‖^(j/c.p) := by
    simpa only [Nat.mul_comm (j/c.p),Nat.mod_add_div] using
      factNorm c (j/c.p) (j%c.p) ((Nat.div_le_div_right hj).trans_lt hi) (Nat.mod_lt _ c.prime.pos)
  rw [e]
  have lt : ‖d‖ < 1 := by
    by_contra! ge
    exact bad.not_ge ((IsUltrametricDist.norm_natCast_le_one K _).trans (one_le_pow₀ ge))
  by_cases z : j/c.p = 0
  · rw [z,pow_zero]
    exact pow_lt_one₀ (norm_nonneg _) lt (by omega)
  have m : (c.p-1)*(j/c.p) ≤ j-1 := by
    have l := Nat.mul_div_le j c.p
    rw [Nat.sub_mul,one_mul]
    exact (Nat.sub_le_sub_right l _).trans (Nat.sub_le_sub_left (Nat.one_le_iff_ne_zero.mpr z) _)
  refine lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) lt.le m) ?_
  rw [pow_mul]
  exact pow_lt_pow_left₀ bad (by positivity) z

omit [CharZero K] in
lemma sumStrict {R : ℝ} (pos : 0 < R) (s : Finset ℕ) (f : ℕ → K)
    (h : ∀ i ∈ s, ‖f i‖ < R) : ‖∑ i ∈ s, f i‖ < R := by
  induction s using Finset.induction_on with
  | empty => simpa using pos
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt (h _ (by simp)) (ih fun j hj => h j (by simp [hj])))

theorem contactGap (c : Chart K) (hi : (n+2)/c.p < c.p)
    (a : Hit (n+2) x u) (b : Hit (n+2) y u) (ne : x ≠ y) :
    ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1) := by
  rw [norm_sub_rev]
  by_contra! bad
  let d := y-x
  have pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have mx := hMax a (integralHit a).1 (integralHit a).2
  have big : 0 < ‖H x u n‖ := by
    have e := mx 0 (by omega)
    rw [hZero,norm_one] at e
    exact zero_lt_one.trans_le e
  let F (i : ℕ) := d^i / fac K i * H x u (n+1-i)
  have rem : ‖∑ i ∈ Finset.range n, F (i+2)‖ < ‖d * H x u n‖ := by
    rw [norm_mul]
    apply sumStrict (mul_pos pos big)
    intro i hi'
    have l := Finset.mem_range.mp hi'
    have e : ‖d‖^(i+1) < ‖fac K (i+2)‖ :=
      smallPower hi bad (i+2) (by omega) (by omega)
    have sm : ‖d^(i+2)/fac K (i+2)‖ < ‖d‖ := by
      rw [norm_div,norm_pow,div_lt_iff₀ (norm_pos_iff.mpr (facNe _)),pow_succ' _ (i+1)]
      exact mul_lt_mul_of_pos_left e pos
    rw [show F (i+2) = _ from rfl,norm_mul]
    exact (mul_le_mul_of_nonneg_left (mx _ (by omega)) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right sm big)
  have t : (∑ i ∈ Finset.range (n+1+1), F i) = 0 := by
    change (∑ i ∈ Finset.range (n+1+1), d^i / fac K i * H x u (n+1-i)) = 0
    rw [← translated,show x+d=y by unfold d; ring]
    exact (ends b).1
  have f0 : F 0 = 0 := by simp [F,(ends a).1]
  have f1 : F 1 = d * H x u n := by simp [F,fac]
  rw [Finset.sum_range_succ',Finset.sum_range_succ',f0,add_zero,f1] at t
  have eq : (∑ i ∈ Finset.range n, F (i+2)) = -(d * H x u n) := eq_neg_of_add_eq_zero_left t
  rw [eq,norm_neg] at rem
  exact lt_irrefl _ rem

end CubicHeat.Place
end
section

/-! Split the three indices into low digits and quotients. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]

def Low (p : ℕ) (z : Ix) : Prop := z.1 < p ∧ z.2.1 < p ∧ z.2.2 < p
instance (p : ℕ) (z : Ix) : Decidable (Low p z) := by unfold Low; infer_instance
def digits (p h t d : ℕ) := (atoms (h+t*p) d).filter (Low p)
def pack (p : ℕ) (a z : Ix) : Ix :=
  (a.1+z.1*p, a.2.1+z.2.1*p, a.2.2+z.2.2*p)
def rems (p : ℕ) (w : Ix) : Ix := (w.1%p,w.2.1%p,w.2.2%p)
def highs (p : ℕ) (w : Ix) : Ix := (w.1/p,w.2.1/p,w.2.2/p)

lemma memDigits {p h t d : ℕ} {a : Ix} :
    a ∈ digits p h t d ↔ wt a + d = h+t*p ∧ Low p a := by
  simp only [digits,Finset.mem_filter,memAtoms]

lemma wtPack (p : ℕ) (a z : Ix) : wt (pack p a z) = wt a + wt z*p := by
  unfold wt pack; dsimp; ring

lemma unpack (p : ℕ) (w : Ix) : pack p (rems p w) (highs p w) = w := by
  simp only [pack,rems,highs,Nat.mul_comm _ p,Nat.mod_add_div]

lemma recover {p : ℕ} {a : Ix} (z : Ix) (h : Low p a) :
    rems p (pack p a z) = a ∧ highs p (pack p a z) = z := by
  have hp : 0 < p := Nat.zero_lt_of_lt h.1
  simp [rems,highs,pack,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt h.1,
    Nat.mod_eq_of_lt h.2.1,Nat.mod_eq_of_lt h.2.2,Nat.add_mul_div_right _ _ hp,
    Nat.div_eq_of_lt h.1,Nat.div_eq_of_lt h.2.1,Nat.div_eq_of_lt h.2.2]

lemma digitSum {p h : ℕ} (hh : h < p) (k d : ℕ) (F : Ix → K) :
    ∑ z ∈ atoms (k*p+h) d, F z =
      ∑ t ∈ Finset.range (k+1), ∑ a ∈ digits p h t d,
        ∑ z ∈ atoms (k-t) 0, F (pack p a z) := by
  have hp : 0 < p := by omega
  symm
  let S (t : ℕ) := digits p h t d ×ˢ atoms (k-t) 0
  let G (z : Σ _ : ℕ, Ix × Ix) := F (pack p z.2.1 z.2.2)
  trans ∑ z ∈ (Finset.range (k+1)).sigma S, G z
  · rw [Finset.sum_sigma]
    simp only [S,G,Finset.sum_product]
  apply Finset.sum_bij (fun z _ => pack p z.2.1 z.2.2)
  · rintro ⟨t,a,z⟩ hz
    simp only [S,Finset.mem_sigma,Finset.mem_range,Finset.mem_product,memDigits,
      memAtoms,Nat.add_zero] at hz
    rw [memAtoms]
    change wt (pack p a z) + d = _
    rw [wtPack,hz.2.2,Nat.sub_mul]
    have le := Nat.mul_le_mul_right p (show t ≤ k by omega)
    omega
  · rintro ⟨t,a,z⟩ ha ⟨u,b,w⟩ hb e
    simp only [S,Finset.mem_sigma,Finset.mem_range,Finset.mem_product,memDigits,
      memAtoms,Nat.add_zero] at ha hb
    change pack p a z = pack p b w at e
    have r := recover z ha.2.1.2
    have s := recover w hb.2.1.2
    rw [e] at r
    have ea := r.1.symm.trans s.1
    have ez := r.2.symm.trans s.2
    subst b w
    have et : t=u := by omega
    subst u
    rfl
  · intro w hw
    rw [memAtoms] at hw
    let z := highs p w
    let a := rems p w
    have eq : wt a + wt z*p + d = k*p+h := by
      rw [← wtPack,show pack p a z = w from unpack p w,hw]
    have hz : wt z ≤ k := by
      by_contra! bad
      have g := Nat.mul_le_mul_right p (show k+1 ≤ wt z by omega)
      rw [Nat.succ_mul] at g
      omega
    have le := Nat.mul_le_mul_right p hz
    refine ⟨⟨k-wt z,a,z⟩,?_,unpack p w⟩
    simp only [S,Finset.mem_sigma,Finset.mem_range,Finset.mem_product,memDigits,
      memAtoms,Nat.add_zero,Nat.sub_mul]
    exact ⟨by omega,⟨by omega,⟨Nat.mod_lt _ hp,Nat.mod_lt _ hp,Nat.mod_lt _ hp⟩⟩,by omega⟩
  · intros; rfl

end CubicHeat.Block
end
section

/-! Unit factorial parts. A minus sign per whole block absorbs Wilson. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]
variable [IsUltrametricDist K] {c : Chart K}

structure Same (c : Chart K) (a b : K) : Prop where
  unit : ‖b‖ = 1
  err : ‖a-b‖ ≤ ‖(c.p:K)‖

namespace Same
variable {a b d e : K}

omit [IsUltrametricDist K] in
lemma refl (c : Chart K) (h : ‖a‖ = 1) : Same c a a :=
  ⟨h, by rw [sub_self,norm_zero]; exact norm_nonneg _⟩

lemma left (h : Same c a b) : ‖a‖ = 1 := by
  have hp := c.large
  exact closeUnit h.unit (c.charNorm.trans_lt (c.small (by omega))) h.err

lemma trans (s : Same c a b) (t : Same c b d) : Same c a d :=
  ⟨t.unit,closeChain s.err t.err⟩

lemma mul (s : Same c a b) (t : Same c d e) : Same c (a*d) (b*e) := by
  refine ⟨by rw [unitStrip s.unit,t.unit],?_⟩
  convert addBound (leftBound s.left.le t.err) (leftBound t.unit.le s.err) using 2
  ring

lemma div (s : Same c a b) (t : Same c d e) : Same c (a/d) (b/e) := by
  have nd := unitNe t.left
  have ne := unitNe t.unit
  refine ⟨by rw [norm_div,s.unit,t.unit,div_one],?_⟩
  rw [← unitStrip (y:=a/d-b/e) t.left,← unitStrip t.unit]
  have g : e*(d*(a/d-b/e)) = e*(a-b)-b*(d-e) := by field_simp; ring
  rw [g]
  exact subBound (leftBound t.unit.le s.err) (leftBound s.unit.le t.err)

lemma pow (s : Same c a b) (n : ℕ) : Same c (a^n) (b^n) := by
  induction n with
  | zero => simpa using refl c (norm_one (α:=K))
  | succ n ih => rw [pow_succ,pow_succ]; exact ih.mul s

end Same

lemma wilson (c : Chart K) : Same c (fac K (c.p-1)) (-1) := by
  let _ : Fact c.p.Prime := ⟨c.prime⟩
  have dvd : c.p ∣ ((c.p-1).factorial + 1) := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [ZMod.wilsons_lemma]
    simp
  obtain ⟨m,e⟩ := dvd
  refine ⟨by simp,?_⟩
  rw [sub_neg_eq_add,fac,← Nat.cast_one (R:=K),← Nat.cast_add,e,Nat.cast_mul,mul_comm]
  exact leftBound (IsUltrametricDist.norm_natCast_le_one K _) le_rfl

lemma baseFrob (c : Chart K) {a : ℕ} (lo : 0 < a) (hi : a < c.p) :
    Same c ((a:K)^c.p) (a:K) := by
  have u := natUnit lo hi
  have e : ∀ n : ℕ, ‖(n:K)^c.p - (n:K)‖ ≤ ‖(c.p:K)‖ := by
    intro n
    induction n with
    | zero =>
      rw [Nat.cast_zero,zero_pow c.prime.ne_zero,sub_self,norm_zero]; exact norm_nonneg _
    | succ n ih =>
      rw [Nat.cast_succ]
      have z := mixedTerms c.prime (IsUltrametricDist.norm_natCast_le_one K n)
        (show ‖(1:K)‖ ≤ 1 by simp)
      rw [one_pow] at z
      convert addBound z ih using 2
      ring
  exact ⟨u,e a⟩

noncomputable def strip (c : Chart K) (i a : ℕ) :=
  fac K (i+a*c.p) / ((-(c.p:K))^a * fac K a)

variable [CharZero K]

omit [IsUltrametricDist K] [CharZero K] in
lemma nextStrip (c : Chart K) (i a : ℕ) :
    strip c (i+1) a = ((i:K)+1+a*c.p)*strip c i a := by
  rw [strip,strip,show i+1+a*c.p=i+a*c.p+1 by omega,facStep]
  push_cast
  ring

omit [IsUltrametricDist K] in
lemma stripBlock (c : Chart K) (a : ℕ) :
    strip c 0 (a+1) = -strip c (c.p-1) a := by
  have hp := c.large
  have n : c.p-1+a*c.p+1 = (a+1)*c.p := by rw [Nat.succ_mul]; omega
  rw [strip,strip,zero_add,← n,facStep (c.p-1+a*c.p),facStep a,pow_succ]
  have e : ((c.p-1+a*c.p:ℕ):K)+1 = ((a:K)+1)*c.p := by
    simpa using congrArg (fun x : ℕ => (x:K)) n
  rw [e]
  have np : (c.p:K) ≠ 0 := by exact_mod_cast c.prime.ne_zero
  have na : (a:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero a
  field_simp

theorem stripSame (c : Chart K) {i : ℕ} (hi : i < c.p) (a : ℕ) :
    Same c (strip c i a) (fac K i) := by
  have hp := c.large
  have step (b : ℕ) (h : Same c (strip c 0 b) (fac K 0)) :
      ∀ j < c.p, Same c (strip c j b) (fac K j) := by
    intro j hj
    induction j with
    | zero => exact h
    | succ j ih =>
      rw [nextStrip,facStep]
      apply Same.mul _ (ih (by omega))
      refine ⟨by simpa using natUnit (by omega) hj,?_⟩
      rw [add_sub_cancel_left]
      exact leftBound (IsUltrametricDist.norm_natCast_le_one K _) le_rfl
  have initial : Same c (strip c 0 a) (fac K 0) := by
    induction a with
    | zero =>
      rw [show strip c 0 0 = fac K 0 by simp [strip,fac]]
      exact Same.refl c (factSmall c (by omega))
    | succ b ih =>
      have e := (step b ih (c.p-1) (by omega)).trans (wilson c)
      rw [stripBlock,show fac K 0 = 1 by simp [fac]]
      refine ⟨norm_one,?_⟩
      rw [← norm_neg,neg_sub,sub_neg_eq_add,add_comm]
      simpa [sub_eq_add_neg] using e.err
  exact step a initial i hi


noncomputable def trimmed (c : Chart K) (a z : Ix) :=
  (strip c a.1 z.1 * fac K z.1) *
    ((2:K)^a.2.1 * (2^c.p)^z.2.1 * (strip c a.2.1 z.2.1 * fac K z.2.1)) *
    ((3:K)^a.2.2 * (3^c.p)^z.2.2 * (strip c a.2.2 z.2.2 * fac K z.2.2))

noncomputable def g (c : Chart K) (h k : ℕ) (a z : Ix) :=
  fac K k * strip c h k / trimmed c a z

noncomputable def refG (K : Type*) [NormedField K] (h k : ℕ) (a z : Ix) :=
  fac K k * fac K h / (bot K a * bot K z)

omit [IsUltrametricDist K] in
lemma facSplit (c : Chart K) (i a : ℕ) :
    fac K (i+a*c.p) = (-(c.p:K))^a * (strip c i a * fac K a) := by
  have np : (c.p:K) ≠ 0 := by exact_mod_cast c.prime.ne_zero
  have nf := facNe (K:=K) a
  unfold strip
  field_simp
  exact (mul_div_cancel_right₀ _ (pow_ne_zero a (neg_ne_zero.mpr np))).symm

omit [IsUltrametricDist K] in
lemma botSplit (c : Chart K) (a z : Ix) :
    bot K (pack c.p a z) = (-(c.p:K))^(z.1+z.2.1+z.2.2)*trimmed c a z := by
  simp only [bot, pack, trimmed, facSplit c, pow_add]
  rw [Nat.mul_comm z.2.1 c.p,Nat.mul_comm z.2.2 c.p,pow_mul,pow_mul]
  ring

omit [CharZero K] in
lemma botUnit {a : Ix} (ha : Low c.p a) : ‖bot K a‖ = 1 := by
  have hp := c.large
  have t := natUnit (by decide : 0 < 3) (by omega : 3 < c.p)
  rw [Nat.cast_ofNat] at t
  simp only [bot,norm_mul,norm_pow,factSmall c ha.1, factSmall c ha.2.1, factSmall c ha.2.2,
    c.two,t,one_pow,one_mul]

lemma gSame {h k : ℕ} {a z : Ix} (hh : h < c.p) (hk : k < c.p)
    (ha : Low c.p a) (hz : Low c.p z) : Same c (g c h k a z) (refG K h k a z) := by
  have hp := c.large
  have t₂ := baseFrob c (by decide : 0 < 2) (by omega)
  have t₃ := baseFrob c (by decide : 0 < 3) (by omega)
  rw [Nat.cast_ofNat] at t₂ t₃
  let f := fun (i : ℕ) (hi : i < c.p) => Same.refl c (factSmall c hi)
  have l := (stripSame c ha.1 z.1).mul (f _ hz.1)
  have b := ((Same.refl c t₂.unit).pow a.2.1).mul (t₂.pow z.2.1)
  have r := ((Same.refl c t₃.unit).pow a.2.2).mul (t₃.pow z.2.2)
  have m := b.mul ((stripSame c ha.2.1 z.2.1).mul (f _ hz.2.1))
  have n := r.mul ((stripSame c ha.2.2 z.2.2).mul (f _ hz.2.2))
  unfold g refG
  apply Same.div ((f _ hk).mul (stripSame c hh k))
  convert (l.mul m).mul n using 1
  · rfl
  · unfold bot
    ring

noncomputable def coef (c : Chart K) (h k : ℕ) (a z : Ix) :=
  fac K (k*c.p+h) / bot K (pack c.p a z)

omit [IsUltrametricDist K] in
theorem coefSplit {k t : ℕ} (c : Chart K) (h : ℕ) (a z : Ix)
    (eq : k = t + wt z) :
    coef c h k a z = (-(c.p:K))^(t+z.2.1+2*z.2.2)*g c h k a z := by
  have np : (c.p:K) ≠ 0 := by exact_mod_cast c.prime.ne_zero
  have e : k = t+z.2.1+2*z.2.2+(z.1+z.2.1+z.2.2) := by unfold wt at eq; omega
  rw [coef,Nat.add_comm (k*c.p) h,facSplit c,botSplit c,g]
  have pow : (-(c.p:K))^k = (-(c.p:K))^(t+z.2.1+2*z.2.2) *
      (-(c.p:K))^(z.1+z.2.1+z.2.2) := by rw [← pow_add,e]
  rw [pow]
  have nt : trimmed c a z ≠ 0 := by
    have h0 := botNe (K:=K) (pack c.p a z)
    rw [botSplit c] at h0
    exact right_ne_zero_of_mul h0
  field_simp
  rw [div_eq_iff (pow_ne_zero _ (neg_ne_zero.mpr np))]
  ring

end CubicHeat.Block
end
section

/-! Coefficient differences needed for the two divided columns. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]
variable [IsUltrametricDist K] {c : Chart K}

variable [CharZero K] {h k d : ℕ} {a z : Ix}

omit [IsUltrametricDist K] [CharZero K] in
lemma coefMem (c : Chart K) (h k : ℕ) (a z : Ix) : coef c h k a z ∈ c.U := by
  have two : (2:K) ∈ c.U := by simp
  have three : (3:K) ∈ c.U := by simp
  unfold coef bot fac
  exact c.U.div_mem (natCast_mem _ _) (c.U.mul_mem (c.U.mul_mem (natCast_mem _ _)
    (c.U.mul_mem (c.U.pow_mem two _) (natCast_mem _ _)))
      (c.U.mul_mem (c.U.pow_mem three _) (natCast_mem _ _)))

omit [IsUltrametricDist K] [CharZero K] in
lemma coef0 (c : Chart K) (h : ℕ) (a : Ix) : coef c h 0 a (0,0,0) = fac K h / bot K a := by
  simp [coef,pack]

lemma gZero {t : ℕ} (hh : h < c.p) (ht : t < c.p) (ha : Low c.p a) :
    Same c (g c h t a (0,0,0)) (fac K t * (fac K h / bot K a)) := by
  have hp := c.large
  have e := gSame hh ht ha (show Low c.p (0,0,0) by simp [Low]; omega)
  simpa [refG,bot,fac,mul_div_assoc] using e

lemma coefZero {t : ℕ} (hh : h < c.p) (ht : t < c.p) (ha : Low c.p a) :
    ‖coef c h t a (0,0,0)‖ = ‖(c.p:K)‖^t := by
  rw [coefSplit (t:=t) c h a (0,0,0) (by simp [wt]), norm_mul,
    (gZero hh ht ha).left,norm_pow,norm_neg]
  simp

lemma coefX (hh : h < c.p) (ha : Low c.p a) :
    ‖coef c h 1 a (1,0,0) - coef c h 0 a (0,0,0)‖ ≤ ‖(c.p:K)‖ := by
  have hp := c.large
  have e := gSame hh (by omega : 1 < c.p) ha (show Low c.p (1,0,0) by simp [Low]; omega)
  rw [coefSplit (k:=1) (t:=0) c h a (1,0,0) rfl,coef0]
  simpa [refG,bot,fac,Nat.factorial] using e.err

lemma coefU (hh : h < c.p) (ha : Low c.p a) :
    ‖coef c h 2 a (0,1,0) + (c.p:K)*coef c h 0 a (0,0,0)‖ ≤ ‖(c.p:K)‖^2 := by
  have hp := c.large
  have e := gSame hh (by omega : 2 < c.p) ha (show Low c.p (0,1,0) by simp [Low]; omega)
  have t : refG K h 2 a (0,1,0) = fac K h / bot K a := by
    have a0 : bot K (0,1,0) = 2 := by norm_num [bot,fac,Nat.factorial]
    rw [refG,a0,show fac K 2=2 by norm_num [fac,Nat.factorial]]
    ring
  rw [coefSplit (k:=2) (t:=0) c h a (0,1,0) rfl,coef0,sq]
  have y := times (le_refl ‖(c.p:K)‖) e.err
  rw [t] at y
  rw [← norm_neg]
  convert y using 2
  · rfl
  ring

lemma coefCross (hh : h < c.p) (ha : Low c.p a) :
    ‖coef c h 2 a (1,0,0) - 2*coef c h 1 a (0,0,0)‖ ≤ ‖(c.p:K)‖^2 := by
  have hp := c.large
  have e := gSame hh (by omega : 2 < c.p) ha (show Low c.p (1,0,0) by simp [Low]; omega)
  have s := gZero hh (by omega : 1 < c.p) ha
  have z : ‖g c h 2 a (1,0,0)-2*g c h 1 a (0,0,0)‖ ≤ ‖(c.p:K)‖ := by
    have b : bot K (1,0,0) = 1 := by norm_num [bot,fac,Nat.factorial]
    have y := subBound e.err (leftBound c.two.le s.err)
    rw [refG,b,show fac K 2=2 by norm_num [fac,Nat.factorial],show fac K 1=1 by simp [fac]] at y
    convert y using 2
    ring
  rw [coefSplit (k:=2) (t:=1) c h a (1,0,0) rfl,coefSplit (k:=1) (t:=1) c h a (0,0,0) rfl,sq]
  rw [← norm_neg]
  convert times (le_refl ‖(c.p:K)‖) z using 2
  · rfl
  ring

omit [IsUltrametricDist K] [CharZero K] in
lemma coefSucc (c : Chart K) (h k : ℕ) (a z : Ix) :
    coef c (h+1) k a z = ((k:K)*c.p+h+1)*coef c h k a z := by
  rw [coef,coef,← Nat.add_assoc,facStep]
  push_cast
  ring

omit [IsUltrametricDist K] in
lemma diag (c : Chart K) (a : Ix) (k : ℕ) :
    coef c a.1 k a (k,0,0) =
      1/((2^a.2.1*fac K a.2.1)*(3^a.2.2*fac K a.2.2)) := by
  simp only [coef,bot,pack,zero_mul,add_zero,Nat.add_comm (k*c.p) a.1]
  rw [mul_assoc,div_mul_eq_div_div,div_self (facNe _)]

theorem coefXX (hh : h < c.p) (ha : Low c.p a) (lo : a.1 ≤ h) :
    ‖coef c h 2 a (2,0,0)-2*coef c h 1 a (1,0,0)+coef c h 0 a (0,0,0)‖ ≤
      ‖(c.p:K)‖^2 := by
  induction h, lo using Nat.le_induction with
  | base =>
    rw [diag,diag,diag]
    ring_nf
    simp
  | succ h _ ih =>
    have e := ih (by omega)
    have s := coefX (by omega : h < c.p) ha
    have u := times (le_refl ‖(c.p:K)‖) s
    rw [← sq] at u
    have v := IsUltrametricDist.norm_natCast_le_one K (2*c.p+h+1)
    push_cast at v
    rw [coefSucc,coefSucc,coefSucc]
    convert addBound (leftBound v e) (leftBound c.two.le u) using 2
    push_cast
    ring

end CubicHeat.Block
end
section

/-! The exact low-degree bands and integral-polynomial certificates. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]
variable [IsUltrametricDist K] {c : Chart K}

variable {h k d t : ℕ}

noncomputable def cell (c : Chart K) (h k : ℕ) (a z : Ix) (x u : K) :=
  coef c h k a z * mon x u (pack c.p a z)

noncomputable def band (c : Chart K) (h k d t : ℕ) (x u : K) :=
  ∑ a ∈ digits c.p h t d, ∑ z ∈ atoms (k-t) 0, cell c h k a z x u

omit [IsUltrametricDist K] in
lemma splitExtract (hh : h < c.p) (k d : ℕ) (x u : K) :
    extract (k*c.p+h) d x u = ∑ t ∈ Finset.range (k+1), band c h k d t x u := by
  unfold extract
  rw [digitSum hh]
  simp only [band,cell,coef,term,div_eq_mul_inv,mul_assoc,mul_comm,mul_left_comm]

omit [IsUltrametricDist K] in
lemma monPack (a z : Ix) (p : ℕ) (x u : K) :
    mon x u (pack p a z) = mon x u a * mon (x^p) (u^p) z := by
  simp only [pack,mon,pow_add,pow_mul,Nat.mul_comm z.1 p,Nat.mul_comm z.2.1 p]
  ring

noncomputable def piece (c : Chart K) (h d t k : ℕ) (z : Ix) (x u : K) :=
  ∑ a ∈ digits c.p h t d, coef c h k a z * mon x u a

omit [IsUltrametricDist K] in
lemma bandPiece (c : Chart K) (h k d t : ℕ) (x u : K) :
    band c h k d t x u = ∑ z ∈ atoms (k-t) 0,
      mon (x^c.p) (u^c.p) z * piece c h d t k z x u := by
  unfold band
  rw [Finset.sum_comm]
  simp only [piece,Finset.mul_sum,cell,monPack,mul_assoc,mul_comm]

omit [IsUltrametricDist K] in
lemma firstBands (hh : h < c.p) (d : ℕ) (x u : K) :
    extract h d x u = piece c h d 0 0 (0,0,0) x u ∧
    extract (h+c.p) d x u = piece c h d 1 1 (0,0,0) x u +
      x^c.p * piece c h d 0 1 (1,0,0) x u ∧
    extract (h+2*c.p) d x u = piece c h d 2 2 (0,0,0) x u +
      x^c.p * piece c h d 1 2 (1,0,0) x u +
      (x^c.p)^2 * piece c h d 0 2 (2,0,0) x u +
      u^c.p * piece c h d 0 2 (0,1,0) x u := by
  have e := And.intro (splitExtract hh 0 d x u)
    (And.intro (splitExtract hh 1 d x u) (splitExtract hh 2 d x u))
  simp [Finset.sum_range_succ,bandPiece,atom0,atom1,atom2,mon] at e
  rw [e.1,Nat.add_comm h c.p,e.2.1,Nat.add_comm h (2*c.p),e.2.2]
  exact ⟨rfl,by ring,by ring⟩

omit [IsUltrametricDist K] in
lemma ipow {A : K → K → K} (a : Integral c A) (j : ℕ) :
    Integral c (fun x u => A x u ^ j) := by
  induction j with
  | zero => simp only [pow_zero]; exact .const (by simp) (by simp)
  | succ j ih => simp only [pow_succ]; exact ih.mul a

omit [IsUltrametricDist K] in
lemma isum (s : Finset Ix) (A : Ix → K → K → K)
    (a : ∀ i ∈ s, Integral c (A i)) :
    Integral c (fun x u => ∑ i ∈ s, A i x u) := by
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty]; exact .const (by simp) (by simp)
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (a i (by simp)).add (ih fun l hl => a l (by simp [hl]))

variable [CharZero K]
omit [IsUltrametricDist K] in
lemma polyDiv (c : Chart K) (h d t j : ℕ) (D : Ix → K)
    (b : ∀ a ∈ digits c.p h t d, D a ∈ c.U ∧ ‖D a‖ ≤ ‖(c.p:K)‖^j) :
    Integral c (fun x u =>
      (∑ a ∈ digits c.p h t d, D a * mon x u a)/(c.p:K)^j) := by
  have hp : (c.p:K) ≠ 0 := by exact_mod_cast (show c.p ≠ 0 by have := c.large; omega)
  have split : ∀ x u : K, (∑ a ∈ digits c.p h t d, D a * mon x u a)/(c.p:K)^j =
      ∑ a ∈ digits c.p h t d, (D a / (c.p:K)^j) * mon x u a := by
    intro x u
    simp only [div_eq_mul_inv,Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    ring
  simp only [split]
  apply isum _ (fun a x u => (D a / (c.p:K)^j) * mon x u a)
  intro a ha
  have b₁ := c.U.div_mem (b a ha).1 (c.U.pow_mem (natCast_mem _ c.p) j)
  have b₂ : ‖D a / (c.p:K)^j‖ ≤ 1 := by
    rw [norm_div,norm_pow,div_le_one (by positivity)]
    exact (b a ha).2
  exact (Integral.const b₁ b₂).mul ((ipow .x a.1).mul (ipow .u a.2.1))


lemma diagPoly (hh : h < c.p) (d : ℕ) (ht : t < c.p) :
    Integral c (fun x u => piece c h d t t (0,0,0) x u / (c.p:K)^t) := by
  apply polyDiv
  exact fun a ha => ⟨coefMem .., (coefZero hh ht (memDigits.mp ha).2).le⟩

lemma xPoly (hh : h < c.p) (d : ℕ) :
    Integral c (fun x u => (piece c h d 0 1 (1,0,0) x u -
      piece c h d 0 0 (0,0,0) x u)/(c.p:K)) := by
  have t := polyDiv c h d 0 1 (fun a => coef c h 1 a (1,0,0) - coef c h 0 a (0,0,0))
    fun a ha => ⟨c.U.sub_mem (coefMem ..) (coefMem ..),by
      rw [pow_one]; exact coefX hh (memDigits.mp ha).2⟩
  simpa only [piece,sub_mul,Finset.sum_sub_distrib,pow_one] using t

lemma uPoly (hh : h < c.p) (d : ℕ) :
    Integral c (fun x u => (piece c h d 0 2 (0,1,0) x u +
      (c.p:K)*piece c h d 0 0 (0,0,0) x u)/(c.p:K)^2) := by
  have t := polyDiv c h d 0 2 (fun a => coef c h 2 a (0,1,0) + (c.p:K)*coef c h 0 a (0,0,0))
    fun a ha => ⟨c.U.add_mem (coefMem ..) (c.U.mul_mem (natCast_mem _ _) (coefMem ..)),
      coefU hh (memDigits.mp ha).2⟩
  simpa only [piece,add_mul,mul_assoc,Finset.sum_add_distrib,Finset.mul_sum] using t

lemma crossPoly (hh : h < c.p) (d : ℕ) :
    Integral c (fun x u => (piece c h d 1 2 (1,0,0) x u -
      2*piece c h d 1 1 (0,0,0) x u)/(c.p:K)^2) := by
  have two : (2:K) ∈ c.U := by simp
  have t := polyDiv c h d 1 2 (fun a => coef c h 2 a (1,0,0) - 2*coef c h 1 a (0,0,0))
    fun a ha => ⟨c.U.sub_mem (coefMem ..) (c.U.mul_mem two (coefMem ..)),
      coefCross hh (memDigits.mp ha).2⟩
  simpa only [piece,sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum] using t

lemma xxPoly (hh : h < c.p) (d : ℕ) :
    Integral c (fun x u => (piece c h d 0 2 (2,0,0) x u -
      2*piece c h d 0 1 (1,0,0) x u + piece c h d 0 0 (0,0,0) x u)/(c.p:K)^2) := by
  have two : (2:K) ∈ c.U := by simp
  have t := polyDiv c h d 0 2 (fun a => coef c h 2 a (2,0,0) - 2*coef c h 1 a (1,0,0) +
    coef c h 0 a (0,0,0)) fun a ha =>
    ⟨c.U.add_mem (c.U.sub_mem (coefMem ..) (c.U.mul_mem two (coefMem ..))) (coefMem ..),
    coefXX hh (memDigits.mp ha).2 (by have e := (memDigits.mp ha).1; simp [wt] at e; omega)⟩
  simpa only [piece,sub_mul,add_mul,mul_assoc,Finset.sum_sub_distrib,
    Finset.sum_add_distrib,Finset.mul_sum] using t


noncomputable abbrev row (K : Type*) [NormedField K] (d : ℕ) : Jet K := fun n => extract n d

theorem entries (hh : h < c.p) (d : ℕ) (i : Fin 3) :
    Integral c (entry c h (row K d) i) := by
  have hp := c.large
  have X := ipow (Integral.x (c:=c)) c.p
  have U := ipow (Integral.u (c:=c)) c.p
  fin_cases i
  · convert diagPoly hh d (by omega : 0 < c.p) using 1
    funext x u
    simp [entry,row,(firstBands hh d x u).1]
  · convert (diagPoly hh d (by omega : 1 < c.p)).add (X.mul (xPoly hh d)) using 1
    funext x u
    obtain ⟨f,g,_⟩ := firstBands hh d x u
    simp [entry,row,f,g]
    ring
  · have half : Integral c (fun _ _ => (1:K)/2) :=
      .const (c.U.div_mem (by simp) (by simp)) (by rw [norm_div,norm_one,c.two,div_one])
    have s := (((diagPoly hh d (by omega : 2 < c.p)).add (X.mul (crossPoly hh d))).add
      ((ipow X 2).mul (xxPoly hh d))).add (U.mul (uPoly hh d))
    convert half.mul s using 1
    funext x u
    obtain ⟨f,g,z⟩ := firstBands hh d x u
    simp [entry,row,f,g,z]
    rw [Nat.mul_comm 2 c.p,pow_mul]
    ring

omit [IsUltrametricDist K] in
lemma row0 : row K 0 = value := by funext n x u; exact extract0 n x u
omit [IsUltrametricDist K] in
lemma row1 : row K 1 = slope := by funext n x u; exact extract1 n x u
omit [IsUltrametricDist K] in
lemma row2 : row K 2 = curvature := by funext n x u; exact extract2 n x u

theorem integralColumns (hh : h < c.p) (i : Fin 3) :
    Integral c (entry c h value i) ∧ Integral c (entry c h slope i) ∧
    Integral c (entry c h curvature i) := by
  rw [← row0,← row1,← row2]
  exact ⟨entries hh 0 i,entries hh 1 i,entries hh 2 i⟩

theorem divided (hh : h < c.p) : Divided c h :=
  fun i _ => ⟨(integralColumns hh i).1,(integralColumns hh i).2.1⟩

end CubicHeat.Block
end
section

/-! Scaled digit extraction. Use the same window for all calibration degrees. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]
variable [IsUltrametricDist K] {c : Chart K}

variable {h k m d t : ℕ} {x u π : K} {a z : Ix}

lemma sumError {ι : Type*} (s : Finset ι) (F G : ι → K) (R : ℝ) (pos : 0 ≤ R)
    (b : ∀ i ∈ s, ‖F i - G i‖ ≤ R) :
    ‖(∑ i ∈ s, F i) - (∑ i ∈ s, G i)‖ ≤ R := by
  classical
  rw [← Finset.sum_sub_distrib]
  induction s using Finset.induction_on with
  | empty => simpa using pos
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact addBound (b i (by simp)) (ih fun j hj => b j (by simp [hj]))

omit [IsUltrametricDist K] in
lemma monoNorm (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (a : Ix) : ‖mon x u a‖ ≤ 1 :=
  leftBound (powBound hx _) (powBound hu _)

omit [IsUltrametricDist K] in
lemma powScale (π Y V : K) (t : ℕ) (z : Ix) :
    (-π^3)^(t+z.2.1+2*z.2.2) * mon (Y*π^2) (V*(-π)) z =
    π^(2*(t+wt z)) * (-π)^t * mon Y V z := by
  unfold mon wt
  rw [pow_add,pow_add,mul_pow,mul_pow,
    show 2*(t+(z.1+2*z.2.1+3*z.2.2)) = 2*t+2*z.1+4*z.2.1+6*z.2.2 by ring,
    pow_add π _ (6*z.2.2),pow_add π _ (4*z.2.1),pow_add π _ (2*z.1),
    pow_mul π 6,pow_mul π 4,pow_mul π 2,pow_mul π 2,pow_mul (-π^3) 2,
    show π^6 = (-π^3)^2 by ring,show π^4 = (-π^3)*(-π) by ring,mul_pow,
    show -π^3 = π^2*(-π) by ring, mul_pow (π^2) (-π) t]
  ring

noncomputable def amp (c : Chart K) (x u π : K) (t : ℕ) (a z : Ix) :=
  (-π)^t * (mon x u a * mon (loc c x π) (heat c u π) z)

variable [CharZero K]

omit [IsUltrametricDist K] in
theorem scaleCell (cube : π^3 = (c.p:K)) (eq : k = t + wt z) (x u : K) (a : Ix) :
    cell c h k a z x u / π^(2*k) = amp c x u π t a z * g c h k a z := by
  have np : π ≠ 0 := by
    intro e
    have nz : (c.p:K) ≠ 0 := by exact_mod_cast c.prime.ne_zero
    exact nz (cube.symm.trans (by simp [e]))
  have xp : x^c.p = loc c x π * π^2 := (div_mul_cancel₀ _ (pow_ne_zero _ np)).symm
  have up : u^c.p = heat c u π * (-π) := by rw [heat,mul_neg,div_mul_cancel₀ _ np,neg_neg]
  rw [cell,coefSplit c h a z eq,monPack,xp,up,← cube,div_eq_iff (pow_ne_zero _ np)]
  have e := powScale π (loc c x π) (heat c u π) t z
  rw [← eq] at e
  unfold amp
  linear_combination g c h k a z * mon x u a * e

omit [CharZero K] [IsUltrametricDist K] in
lemma ampBound (w : Window c h m x u π) (t : ℕ) (a z : Ix) :
    ‖amp c x u π t a z‖ ≤ ‖π‖^t := by
  have b := monoNorm (w.xs.trans (c.small (by decide)).le) (w.us.trans c.lt.le) a
  rw [amp,mul_comm]
  exact leftBound (leftBound b (monoNorm w.xBound w.uBound z)) (by rw [norm_pow,norm_neg])


noncomputable def model (c : Chart K) (h k t : ℕ) (a z : Ix) (x u π : K) :=
  if t < 3 then amp c x u π t a z * refG K h k a z else 0

theorem cellError (w : Window c h m x u π) (cube : π^3 = (c.p:K)) (hk : k < c.p)
    (ht : t ≤ k) (ha : Low c.p a) (hz : z ∈ atoms (k-t) 0) :
    ‖cell c h k a z x u / π^(2*k) - model c h k t a z x u π‖ ≤ ‖(c.p:K)‖ := by
  have e := memAtoms.mp hz
  have eq : k = t + wt z := by omega
  have low : Low c.p z := by unfold wt at e; unfold Low; omega
  have s := gSame w.rem hk ha low
  have b := ampBound w t a z
  have p1 := w.scale.trans_lt (c.small (show 0 < c.p by omega))
  rw [scaleCell cube eq,model]
  split
  · rw [← mul_sub]
    exact leftBound (b.trans (pow_le_one₀ (norm_nonneg _) p1.le)) s.err
  · rw [sub_zero,mul_comm]
    apply leftBound s.left.le
    rw [← cube,norm_pow]
    exact b.trans (pow_le_pow_of_le_one (norm_nonneg _) p1.le (by omega))

noncomputable def seed (c : Chart K) (h d t : ℕ) (x u π : K) :=
  ∑ a ∈ digits c.p h t d, (-π)^t * (fac K h / bot K a) * mon x u a

noncomputable def mainBand (c : Chart K) (h k d t : ℕ) (x u π : K) :=
  if t < 3 then seed c h d t x u π * extract k t (loc c x π) (heat c u π) else 0

omit [CharZero K] [IsUltrametricDist K] in
lemma modelSum (ht : t ≤ k) (c : Chart K) (h d : ℕ) (x u π : K) :
    (∑ a ∈ digits c.p h t d, ∑ z ∈ atoms (k-t) 0, model c h k t a z x u π) =
      mainBand c h k d t x u π := by
  have e : atoms k t = atoms (k-t) 0 := by ext; simp [memAtoms]; omega
  by_cases b : t < 3
  · simp only [mainBand,model,ite_eq_left b,extract,e,seed,Finset.sum_mul,Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    apply Finset.sum_congr rfl
    intro z _
    unfold amp refG term
    rw [div_mul_eq_div_div]
    ring
  · simp [mainBand,model,b]

theorem bandError (w : Window c h m x u π) (cube : π^3 = (c.p:K))
    (hk : k < c.p) (ht : t ≤ k) (d : ℕ) :
    ‖band c h k d t x u / π^(2*k) - mainBand c h k d t x u π‖ ≤ ‖(c.p:K)‖ := by
  rw [← modelSum ht,band,div_eq_mul_inv]
  simp only [Finset.sum_mul]
  apply sumError _ _ _ _ (norm_nonneg _)
  intro a ha
  apply sumError _ _ _ _ (norm_nonneg _)
  intro z hz
  simpa only [div_eq_mul_inv] using cellError w cube hk ht (memDigits.mp ha).2 hz

omit [CharZero K] [IsUltrametricDist K] in
lemma padBands (c : Chart K) (h k d : ℕ) (x u π : K) :
    (∑ t ∈ Finset.range (k+1), mainBand c h k d t x u π) =
    (∑ t ∈ Finset.range 3, mainBand c h k d t x u π) := by
  rcases le_total (k+1) 3 with le|le
  · apply Finset.sum_subset (Finset.range_mono le)
    intro t _ ht
    simp only [Finset.mem_range] at ht
    have e : atoms k t = ∅ := by ext; simp [memAtoms]; omega
    simp [mainBand,extract,e]
  · symm
    apply Finset.sum_subset (Finset.range_mono le)
    intro t _ ht
    simp only [Finset.mem_range] at ht
    simp [mainBand,ht]

noncomputable def scaled (c : Chart K) (h k d : ℕ) (x u π : K) :=
  extract (k*c.p+h) d x u / π^(2*k)

noncomputable def combine (k : ℕ) (Y V b₀ b₁ b₂ : K) :=
  value k Y V * b₀ + slope k Y V * b₁ + curvature k Y V * b₂

theorem threeBands (w : Window c h m x u π) (cube : π^3 = (c.p:K))
    (hk : k < c.p) (d : ℕ) :
    ‖scaled c h k d x u π - combine k (loc c x π) (heat c u π)
      (seed c h d 0 x u π) (seed c h d 1 x u π) (seed c h d 2 x u π)‖ ≤ ‖(c.p:K)‖ := by
  have e := sumError (Finset.range (k+1))
    (fun t => band c h k d t x u / π^(2*k)) (fun t => mainBand c h k d t x u π)
    _ (norm_nonneg (c.p:K)) fun t ht => bandError w cube hk (by simpa using ht : t ≤ k) d
  rw [padBands] at e
  simp [Finset.sum_range_succ,mainBand,extract0,extract1,extract2] at e
  rw [scaled,splitExtract w.rem,div_eq_mul_inv,Finset.sum_mul,Finset.sum_range_succ]
  simp only [div_eq_mul_inv] at e
  unfold combine
  convert e using 2
  ring

end CubicHeat.Block
end
section

/-! The calibration matrix is triangular with diagonal 1,1,2.
It is invertible integrally without any condition on the contact minors. -/
namespace CubicHeat.Block
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot
variable {K : Type*} [NormedField K]
variable [IsUltrametricDist K] {c : Chart K}

variable {h k m d : ℕ} {x u π Y V : K}

lemma recoverColumns {b₀ b₁ b₂ a₀ a₁ a₂ : K} {R : ℝ}
    (two : ‖(2:K)‖ = 1) (hy : ‖Y‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (e₀ : ‖combine 0 Y V a₀ a₁ a₂ - combine 0 Y V b₀ b₁ b₂‖ ≤ R)
    (e₁ : ‖combine 1 Y V a₀ a₁ a₂ - combine 1 Y V b₀ b₁ b₂‖ ≤ R)
    (e₂ : ‖combine 2 Y V a₀ a₁ a₂ - combine 2 Y V b₀ b₁ b₂‖ ≤ R) :
    ‖a₀-b₀‖ ≤ R ∧ ‖a₁-b₁‖ ≤ R ∧ ‖a₂-b₂‖ ≤ R := by
  norm_num [combine,curvature,value,slope,appell] at e₀ e₁ e₂
  have f : ‖a₁-b₁‖ ≤ R := by
    convert subBound e₁ (leftBound hy e₀) using 2
    ring
  have s := leftBound (addBound (leftBound hy hy) hv) e₀
  have t := leftBound (leftBound two.le hy) f
  have g : ‖2*(a₂-b₂)‖ ≤ R := by
    convert subBound (subBound e₂ s) t using 2
    ring
  rw [norm_mul,two,one_mul] at g
  exact ⟨e₀,f,g⟩

lemma combineBound {b₀ b₁ b₂ a₀ a₁ a₂ : K} {R : ℝ}
    (c : Chart K) (k : ℕ) (hy : ‖Y‖ ≤ 1) (hv : ‖V‖ ≤ 1)
    (b : ‖a₀-b₀‖ ≤ R ∧ ‖a₁-b₁‖ ≤ R ∧ ‖a₂-b₂‖ ≤ R) :
    ‖combine k Y V a₀ a₁ a₂ - combine k Y V b₀ b₁ b₂‖ ≤ R := by
  have s := leftBound ((valueStable c k).integral hy hv) b.1
  have t := leftBound ((slopeStable c k).integral hy hv) b.2.1
  have y := leftBound ((curvatureStable c k).integral hy hv) b.2.2
  unfold combine
  convert addBound (addBound s t) y using 2
  ring

noncomputable def approx (c : Chart K) (h k : ℕ) (J : Jet K) (x u π : K) :=
  combine k (loc c x π) (heat c u π)
    (entry c h J 0 x u) (π * entry c h J 1 x u) (π^2 * entry c h J 2 x u)

omit [IsUltrametricDist K] in
theorem calibrate [CharZero K] (np : π ≠ 0) (cube : π^3 = (c.p:K)) (h d : ℕ) (x u : K) :
    scaled c h 0 d x u π = approx c h 0 (row K d) x u π ∧
    scaled c h 1 d x u π = approx c h 1 (row K d) x u π ∧
    scaled c h 2 d x u π = approx c h 2 (row K d) x u π := by
  have e : x^(2*c.p) = (x^c.p)^2 := by rw [Nat.mul_comm,pow_mul]
  norm_num [scaled,approx,combine,value,slope,curvature,appell,entry,row,loc,heat,
    show (2 : Fin 3) ≠ 0 by decide,show (2 : Fin 3) ≠ 1 by decide,
    Nat.add_comm c.p h,Nat.add_comm (2*c.p) h,e,← cube]
  constructor
  all_goals field_simp
  all_goals ring

def Estimate (c : Chart K) (h k : ℕ) (J : Jet K) (x u π : K) : Prop :=
  ‖J (k*c.p+h) x u / π^(2*k) - approx c h k J x u π‖ ≤ c.q^(3*c.p)

variable [CharZero K]

theorem extraction (w : Window c h m x u π) (cube : π^3 = (c.p:K)) (hk : k < c.p)
    (d : ℕ) : Estimate c h k (row K d) x u π := by
  have hp := c.large
  have np := norm_pos_iff.mp (w.scale.trans_gt (pow_pos c.pos _))
  obtain ⟨z,o,t⟩ := calibrate np cube h d x u
  have b₀ := threeBands w cube (by omega : 0 < c.p) d
  have b₁ := threeBands w cube (by omega : 1 < c.p) d
  have b₂ := threeBands w cube (by omega : 2 < c.p) d
  rw [z,approx] at b₀
  rw [o,approx] at b₁
  rw [t,approx] at b₂
  have r := recoverColumns c.two w.xBound w.uBound b₀ b₁ b₂
  have v := subBound (threeBands w cube hk d) (combineBound c k w.xBound w.uBound r)
  rw [sub_sub_sub_cancel_right,c.charNorm] at v
  exact v


/-- Equation (2) for the full three-row jet, before imposing a contact. -/
theorem fullEquationTwo (w : Window c h k x u π) (cube : π^3 = (c.p:K)) :
    Estimate c h k value x u π ∧ Estimate c h k slope x u π ∧
    Estimate c h k curvature x u π := by
  rw [← row0,← row1,← row2]
  exact ⟨extraction w cube w.hi 0,extraction w cube w.hi 1,extraction w cube w.hi 2⟩

omit [CharZero K] [IsUltrametricDist K] in
lemma expandApprox (c : Chart K) (h k : ℕ) (J : Jet K) (x u π : K) :
    (∑ i, coeff c k x u π i * entry c h J i x u) = approx c h k J x u π := by
  simp [Fin.sum_univ_three,coeff,approx,combine,show (2 : Fin 3) ≠ 0 by decide,
    show (2 : Fin 3) ≠ 1 by decide]
  ring

theorem equationTwo (w : Window c h k x u π) (cube : π^3 = (c.p:K)) :
    EquationTwo c h k x u π := by
  have e := fullEquationTwo w cube
  simp only [EquationTwo,mix,columns,expandApprox]
  exact ⟨e.1,e.2.1⟩

theorem directThree (w : Window c h k x u π) (cube : π^3 = (c.p:K))
    (e : ContactAt c h k x u) : EquationThree c h k x u π :=
  equationThree w (divided w.rem) e (equationTwo w cube)

variable {f : Frame c} {a b : Point f}

/-- The L5 pole application with neither expansion input left as a premise. -/
theorem directExclusion (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : f.pi^3 = (c.p:K)) (q : (h+2*c.p)%3 = 1) (s : Separated a b)
    (ma : Matches h a) (mb : Matches h b)
    (ea : ContactAt c h k a.x c.u) (eb : ContactAt c h k b.x c.u)
    (ra : ∃ X Y, Reps c a.Y f.V X Y) (rb : ∃ X Y, Reps c b.Y f.V X Y) : False := by
  have wa : Window c h k a.x c.u f.pi := ⟨hh,lo,hi,a.small,c.uNorm.le,f.piNorm⟩
  have wb : Window c h k b.x c.u f.pi := ⟨hh,lo,hi,b.small,c.uNorm.le,f.piNorm⟩
  exact noPairFromTwo hh lo hi (divided hh) q s ma mb ea eb
    (equationTwo wa cube) (equationTwo wb cube) ra rb

end CubicHeat.Block
end
section

/-! A cost estimate includes the difference at every two points.
The heat is frozen before forming a function of the spatial variable. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

noncomputable def X (x : K) := x
noncomputable def con (v : K) (_ : K) := v
noncomputable def distQ (c : Chart K) (x y : K) := ‖x-y‖ / c.q^2

structure W (c : Chart K) (n : ℕ) (F : K → K) : Prop where
  size : ∀ {x}, ‖x‖ ≤ c.q^2 → ‖F x‖ ≤ c.q^n
  diff : ∀ {x y}, ‖x‖ ≤ c.q^2 → ‖y‖ ≤ c.q^2 →
    ‖F x - F y‖ ≤ c.q^n * distQ c x y

lemma dpos (c : Chart K) (x y : K) : 0 ≤ distQ c x y :=
  div_nonneg (norm_nonneg _) (sq_nonneg _)

lemma dnorm (c : Chart K) (x y : K) : c.q^2 * distQ c x y = ‖x-y‖ :=
  mul_div_cancel₀ _ (pow_pos c.pos 2).ne'

lemma xW (c : Chart K) : W c 2 X :=
  ⟨fun e => e, fun _ _ => (dnorm c _ _).ge⟩

lemma cW (h : ‖u‖ ≤ c.q^n) : W c n (con u) := by
  refine ⟨fun _ => h,fun {x y} _ _ => ?_⟩
  rw [con,con,sub_self,norm_zero]
  exact mul_nonneg (pow_pos c.pos _).le (dpos c x y)

lemma unitW (h : ‖u‖ ≤ 1) : W c 0 (con u) := cW (by simpa using h)

lemma heatW (h : ‖u‖ ≤ c.q) : W c 1 (con u) := cW (by simpa using h)

lemma zeroW (c : Chart K) (n : ℕ) : W c n 0 :=
  cW (by rw [norm_zero]; exact (pow_pos c.pos _).le : ‖(0:K)‖ ≤ c.q^n)

namespace W

lemma drop (a : W c n F) (le : m ≤ n) : W c m F :=
  ⟨fun h => (a.size h).trans (c.drop le), fun hx hy => (a.diff hx hy).trans
    (mul_le_mul_of_nonneg_right (c.drop le) (dpos c _ _))⟩

lemma neg (a : W c n F) : W c n (-F) := by
  constructor
  · intro x hx
    simpa using a.size hx
  · intro x y hx hy
    simp only [Pi.neg_apply,neg_sub_neg]
    rw [norm_sub_rev]
    exact a.diff hx hy

variable [IsUltrametricDist K]

lemma add (a : W c n F) (b : W c n G) : W c n (F+G) := by
  refine ⟨fun h => addBound (a.size h) (b.size h),?_⟩
  intro x y hx hy
  simp only [Pi.add_apply,add_sub_add_comm]
  exact addBound (a.diff hx hy) (b.diff hx hy)

lemma sub (a : W c n F) (b : W c n G) : W c n (F-G) := by
  rw [sub_eq_add_neg]
  exact a.add b.neg

lemma mul (a : W c n F) (b : W c m G) : W c (n+m) (F*G) := by
  constructor
  · intro x hx
    rw [pow_add]
    exact times (a.size hx) (b.size hx)
  · intro x y hx hy
    have l := times (a.size hx) (b.diff hx hy)
    have r := times (b.size hy) (a.diff hx hy)
    rw [← mul_assoc,← pow_add] at l
    rw [← mul_assoc,← pow_add,Nat.add_comm m n] at r
    simp only [Pi.mul_apply]
    convert addBound l r using 2
    ring

lemma scale (a : W c n F) (b : ‖u‖ ≤ 1) : W c n (con u * F) :=
  ((unitW b).mul a).drop (by omega)

lemma pow (a : W c n F) (l : ℕ) : W c (n*l) (F^l) := by
  induction l with
  | zero =>
    rw [Nat.mul_zero,pow_zero]
    exact unitW (norm_one.le : ‖(1:K)‖ ≤ 1)
  | succ l ih =>
    rw [Nat.mul_succ,pow_succ]
    exact ih.mul a

omit [IsUltrametricDist K] in
lemma inv (a : W c 0 F) (e : ∀ x, ‖x‖ ≤ c.q^2 → ‖F x‖ = 1) : W c 0 F⁻¹ := by
  constructor
  · intro x hx
    simp [e _ hx]
  · intro x y hx hy
    have ax := unitNe (e _ hx)
    have ay := unitNe (e _ hy)
    simp only [Pi.inv_apply]
    rw [show (F x)⁻¹-(F y)⁻¹ = (F y-F x)/(F x*F y) by field_simp,
      norm_div,norm_mul,e _ hx,e _ hy,one_mul,div_one,norm_sub_rev]
    exact a.diff hx hy

lemma sum {ι : Type*} (s : Finset ι) (f : ι → K → K) (a : ∀ i ∈ s, W c n (f i)) :
    W c n (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rw [Finset.sum_empty]; exact zeroW ..
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (a i (by simp)).add (ih fun j hj => a j (by simp [hj]))

omit [IsUltrametricDist K] in
lemma quot (a : W c (n+2) F) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (ne : x ≠ y) :
    ‖(F x - F y)/(x-y)‖ ≤ c.q^n := by
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr (sub_ne_zero.mpr ne))]
  simpa only [pow_add,mul_assoc,dnorm] using a.diff hx hy

end W

lemma stableW {A : K → K → K} (a : Stable c A) (hu : ‖u‖ ≤ c.q) :
    W c 0 (fun x => A x u) := by
  have s := (c.small (by decide : 0 < 2)).le
  have b := hu.trans c.lt.le
  constructor
  · intro x hx
    rw [pow_zero]
    exact a.integral (hx.trans s) b
  · intro x y hx hy
    rw [pow_zero,one_mul]
    apply a.near (dpos c x y) (hx.trans s) b (hy.trans s) b
    · exact (dnorm c x y).ge.trans (mul_le_of_le_one_left (dpos c x y) s)
    · simpa using dpos c x y

end CubicHeat.Four
end
section

/-! Remove only monomials carrying an explicit p-th power. The
remaining finite sum keeps its factorial coefficient exactly. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

noncomputable def basic (n : ℕ) (u : K) (a : Ix) : K → K :=
  fun x => den K (n/3) * term x u a

noncomputable def lowPart (c : Chart K) (n d : ℕ) (u : K) :=
  ∑ a ∈ (atoms n d).filter (Low c.p), basic n u a

noncomputable def rawRow (c : Chart K) (h d : ℕ) (i : Fin 3) (u : K) :=
  fun x => entry c h (row K d) i x u / units c h i

variable [CharZero K]

lemma diagonal (c : Chart K) (h i d : ℕ) (x u : K) :
    lowPart c (h+i*c.p) d u x =
    piece c h d i i (0,0,0) x u / ((c.p:K)^i * fac K i) / ell c h i := by
  have np : (c.p:K) ≠ 0 := by exact_mod_cast c.prime.ne_zero
  have nn : den K ((h+i*c.p)/3) ≠ 0 := by
    unfold den
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (facNe _)
  have ne := facNe (K:=K) (h+i*c.p)
  have ni := facNe (K:=K) i
  simp only [lowPart,Finset.sum_apply,basic,piece,digits,ell,div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  simp only [coef,pack,zero_mul,add_zero,Nat.add_comm (i*c.p) h,term]
  have na := botNe (K:=K) a
  field_simp

variable [IsUltrametricDist K]

lemma normedTail (hh : h < c.p) (i : Fin 3) (d : ℕ) (hu : ‖u‖ ≤ c.q) :
    W c 7 (rawRow c h d i u - lowPart c (h+i.val*c.p) d u) := by
  have hp := c.large
  have a := ((xW c).pow c.p).drop (by omega : 7 ≤ 2*c.p)
  have b := ((heatW hu).pow c.p).drop (by omega : 7 ≤ 1*c.p)
  have v := unitNorm hh i
  have e : ‖(ell c h i.val)⁻¹‖ ≤ 1 := by
    unfold units at v
    rw [norm_inv,v,inv_one]
  fin_cases i
  · convert zeroW c 7 using 1
    funext x
    rw [Pi.sub_apply,diagonal]
    have z := (firstBands hh d x u).1
    simp [rawRow,entry,units,row,z,fac]
  · have s := (a.mul (stableW (xPoly hh d).stable hu)).scale e
    convert s using 1
    funext x
    rw [Pi.sub_apply,diagonal]
    obtain ⟨f,g,_⟩ := firstBands hh d x u
    simp [rawRow,entry,units,row,f,g,fac,X,con]
    ring
  · have y := a.mul (stableW (crossPoly hh d).stable hu)
    have z := ((a.pow 2).mul (stableW (xxPoly hh d).stable hu)).drop (by decide : 7 ≤ 7*2+0)
    have w := b.mul (stableW (uPoly hh d).stable hu)
    have two : ‖(2:K)⁻¹‖ ≤ 1 := by rw [norm_inv,c.two,inv_one]
    have s := (((y.add z).add w).scale two).scale e
    convert s using 1
    funext x
    rw [Pi.sub_apply,diagonal]
    obtain ⟨f,g,j⟩ := firstBands hh d x u
    have r : x^(2*c.p) = (x^c.p)^2 := by rw [Nat.mul_comm,pow_mul]
    norm_num [rawRow,entry,units,row,f,g,j,fac,Nat.factorial,X,con,r,
      show (2:Fin 3) ≠ 0 by decide, show (2:Fin 3) ≠ 1 by decide]
    ring

def cost (a : Ix) := 2*a.1+a.2.1
def tiles (p n d k : ℕ) := ((atoms n d).filter (Low p)).filter (fun a => cost a < k)

lemma cut (hn : n/3 < c.p) (hu : ‖u‖ ≤ c.q) (d k : ℕ) :
    W c k (lowPart c n d u - ∑ a ∈ tiles c.p n d k, basic n u a) := by
  rw [lowPart,tiles,← Finset.sum_filter_add_sum_filter_not
    ((atoms n d).filter (Low c.p)) (fun a => cost a < k),add_sub_cancel_left]
  apply W.sum
  intro a ha
  have l := (Finset.mem_filter.mp ha)
  have lo := (Finset.mem_filter.mp l.1).2
  have hp := c.large
  have v : ‖den K (n/3) / bot K a‖ ≤ 1 := by
    have t := natUnit (by decide : 0 < 3) (by omega : 3 < c.p)
    rw [Nat.cast_ofNat] at t
    rw [norm_div,botUnit lo,den,norm_mul,norm_pow,t,one_pow,factSmall c hn,one_mul,div_one]
  have b := (((xW c).pow a.1).mul ((heatW hu).pow a.2.1)).scale v
  have s : k ≤ 2*a.1+1*a.2.1 := by simpa [cost] using l.2
  convert b.drop s using 1
  funext x
  simp [basic,term,mon,con,X]
  ring

end CubicHeat.Four
end
section

/-! Exact small-cost supports. A missing term is an empty set, not
a factorial evaluated at a negative index. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

def tile (r i j t : ℕ) : Finset Ix :=
  if t ≤ r then {(i,j,r-t)} else ∅

lemma memTile (r i j t A B C : ℕ) :
    (A,B,C) ∈ tile r i j t ↔ A=i ∧ B=j ∧ C+t=r := by
  unfold tile
  split <;> simp <;> omega

noncomputable def falling (K : Type*) [NormedField K] (r t : ℕ) : K :=
  if t ≤ r then den K r / den K (r-t) else 0

variable [CharZero K]

lemma denNZ (K : Type*) [NormedField K] [CharZero K] (j : ℕ) : den K j ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ (by norm_num)) (facNe _)

lemma fall0 (K : Type*) [NormedField K] [CharZero K] (r : ℕ) :
    falling K r 0 = 1 := by simp [falling,denNZ]

lemma fall1 (K : Type*) [NormedField K] [CharZero K] (r : ℕ) :
    falling K r 1 = 3*(r:K) := by
  cases r with
  | zero => simp [falling]
  | succ r =>
    rw [falling,ite_eq_left (by omega),Nat.add_sub_cancel,Nat.cast_succ,denStep]
    field_simp [denNZ]

lemma fall2 (K : Type*) [NormedField K] [CharZero K] (r : ℕ) :
    falling K r 2 = 3*(r:K)*(3*r-3) := by
  match r with
  | 0 | 1 => norm_num [falling]
  | r+2 =>
    rw [falling,ite_eq_left (by omega),Nat.add_sub_cancel,
      show r+2=r+1+1 by rfl,denStep,denStep]
    push_cast
    field_simp [denNZ]
    ring

lemma tileSum (n i j t : ℕ) (x u : K) :
    (∑ a ∈ tile (n/3) i j t, basic n u a) x =
    falling K (n/3) t / (fac K i * (2^j*fac K j)) * (x^i*u^j) := by
  unfold tile falling
  split
  · rw [Finset.sum_singleton]
    simp only [basic,term,mon,bot,den]
    ring
  · simp

omit [CharZero K] in
lemma supportF0 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 0) :
    tiles p n 0 6 = tile (n/3) 0 0 0 ∪ tile (n/3) 1 1 1 ∪ tile (n/3) 0 3 2 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,Finset.mem_union,memTile]
  omega

lemma evalF0 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 0) (x u : K) :
    (∑ a ∈ tiles p n 0 6, basic n u a) x = 1 + (n:K)/2*x*u + ((n:K)*(n-3)/48)*u^3 := by
  have d0 : Disjoint (tile (n/3) 0 0 0) (tile (n/3) 1 1 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [memTile]
    omega
  have d1 : Disjoint (tile (n/3) 0 0 0 ∪ tile (n/3) 1 1 1) (tile (n/3) 0 3 2) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [Finset.mem_union,memTile]
    omega
  rw [supportF0 hp hn r,Finset.sum_union d1,Finset.sum_union d0]
  have a : (n:K) = 3*((n/3:ℕ):K)+0 := by
    exact_mod_cast (show n=3*(n/3)+0 by omega)
  simp only [Pi.add_apply,tileSum,fall0,fall1,fall2]
  norm_num [fac,Nat.factorial]
  rw [a]
  ring

omit [CharZero K] in
lemma supportG0 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 0) :
    tiles p n 1 4 = tile (n/3) 0 1 1 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,memTile]
  omega

lemma evalG0 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 0) (x u : K) :
    (∑ a ∈ tiles p n 1 4, basic n u a) x = (n:K)/2*u := by
  rw [supportG0 hp hn r]
  have a : (n:K) = 3*((n/3:ℕ):K)+0 := by
    exact_mod_cast (show n=3*(n/3)+0 by omega)
  simp only [tileSum,fall1]
  norm_num [fac]
  rw [a]
  left; ring

omit [CharZero K] in
lemma supportF1 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 1) :
    tiles p n 0 5 = tile (n/3) 1 0 0 ∪ tile (n/3) 0 2 1 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,Finset.mem_union,memTile]
  omega

lemma evalF1 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 1) (x u : K) :
    (∑ a ∈ tiles p n 0 5, basic n u a) x = x + ((n:K)-1)/8*u^2 := by
  have d0 : Disjoint (tile (n/3) 1 0 0) (tile (n/3) 0 2 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [memTile]
    omega
  rw [supportF1 hp hn r,Finset.sum_union d0]
  have a : (n:K) = 3*((n/3:ℕ):K)+1 := by
    exact_mod_cast (show n=3*(n/3)+1 by omega)
  simp only [Pi.add_apply,tileSum,fall0,fall1]
  norm_num [fac,Nat.factorial]
  rw [a]
  left; ring

omit [CharZero K] in
lemma supportG1 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 1) :
    tiles p n 1 3 = tile (n/3) 0 0 0 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,memTile]
  omega

lemma evalG1 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 1) (x u : K) :
    (∑ a ∈ tiles p n 1 3, basic n u a) x = 1 := by
  rw [supportG1 hp hn r]
  simp only [tileSum,fall0]
  norm_num [fac]

omit [CharZero K] in
lemma supportF2 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 2) :
    tiles p n 0 7 = tile (n/3) 0 1 0 ∪ tile (n/3) 2 0 0 ∪ tile (n/3) 1 2 1 ∪ tile (n/3) 0 4 2 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,Finset.mem_union,memTile]
  omega

lemma evalF2 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 2) (x u : K) :
    (∑ a ∈ tiles p n 0 7, basic n u a) x = u/2 + x^2/2 + ((n:K)-2)/8*x*u^2 + (((n:K)-2)*(n-5)/384)*u^4 := by
  have d0 : Disjoint (tile (n/3) 0 1 0) (tile (n/3) 2 0 0) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [memTile]
    omega
  have d1 : Disjoint (tile (n/3) 0 1 0 ∪ tile (n/3) 2 0 0) (tile (n/3) 1 2 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [Finset.mem_union,memTile]
    omega
  have d2 : Disjoint (tile (n/3) 0 1 0 ∪ tile (n/3) 2 0 0 ∪ tile (n/3) 1 2 1) (tile (n/3) 0 4 2) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [Finset.mem_union,memTile]
    omega
  rw [supportF2 hp hn r,Finset.sum_union d2,Finset.sum_union d1,Finset.sum_union d0]
  have a : (n:K) = 3*((n/3:ℕ):K)+2 := by
    exact_mod_cast (show n=3*(n/3)+2 by omega)
  simp only [Pi.add_apply,tileSum,fall0,fall1,fall2]
  norm_num [fac,Nat.factorial]
  rw [a]
  ring

omit [CharZero K] in
lemma supportG2 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 2) :
    tiles p n 1 5 = tile (n/3) 1 0 0 ∪ tile (n/3) 0 2 1 := by
  ext ⟨A,B,C⟩
  rw [tiles,Finset.mem_filter,Finset.mem_filter,memAtoms]
  simp only [wt,Low,cost,Finset.mem_union,memTile]
  omega

lemma evalG2 {p : ℕ} (hp : 41 ≤ p) (hn : n/3 < p) (r : n%3 = 2) (x u : K) :
    (∑ a ∈ tiles p n 1 5, basic n u a) x = x + ((n:K)-2)/8*u^2 := by
  have d0 : Disjoint (tile (n/3) 1 0 0) (tile (n/3) 0 2 1) := by
    rw [Finset.disjoint_left]
    rintro ⟨A,B,C⟩
    simp only [memTile]
    omega
  rw [supportG2 hp hn r,Finset.sum_union d0]
  have a : (n:K) = 3*((n/3:ℕ):K)+2 := by
    exact_mod_cast (show n=3*(n/3)+2 by omega)
  simp only [Pi.add_apply,tileSum,fall0,fall1]
  norm_num [fac,Nat.factorial]
  rw [a]
  left; ring

end CubicHeat.Four
end
section

/-! Low rows of the actual reordered basis. Capital letters denote
functions of x with u fixed. The row labels refer to residues, not i. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

variable [IsUltrametricDist K]

noncomputable def T (c : Chart K) (h : ℕ) (u : K) (j : Fin 3) :=
  fun x => (basis c h x u j).1

noncomputable def S (c : Chart K) (h : ℕ) (u : K) (j : Fin 3) :=
  fun x => (basis c h x u j).2

noncomputable def A (s u : K) :=
  con (s/2*u) * X + con (s*(s-3)/48*u^3)

noncomputable def B (s u : K) :=
  X + con ((s-1)/8*u^2)

noncomputable def E (s u : K) :=
  con (1/2:K) * X^2 + con ((s-2)/8*u^2) * X + con ((s-2)*(s-5)/384*u^4)

noncomputable def J (s u : K) :=
  X + con ((s-2)/8*u^2)

structure Starts (c : Chart K) (h : ℕ) (u : K) : Prop where
  t0 : W c 6 (T c h u 0 - (1 + A (h:K) u))
  s0 : W c 4 (S c h u 0 - con ((h:K)/2*u))
  t1 : W c 5 (T c h u 1 - B (h:K) u)
  s1 : W c 3 (S c h u 1 - 1)
  t2 : W c 7 (T c h u 2 - (con (u/2) + E (h:K) u))
  s2 : W c 5 (S c h u 2 - J (h:K) u)

lemma halfNorm (c : Chart K) : ‖(1:K)/2‖ ≤ 1 := by rw [norm_div,norm_one,c.two,div_one]

lemma den8 (c : Chart K) : ‖(8:K)‖ = 1 := by
  have hp := c.large
  simpa using natUnit (c:=c) (by decide : 0 < 8) (by omega)

lemma den48 (c : Chart K) : ‖(48:K)‖ = 1 := by
  have hp := c.large
  have t : ‖(3:K)‖ = 1 := by simpa using natUnit (c:=c) (by decide : 0 < 3) (by omega)
  rw [show (48:K)=3*2^4 by ring,norm_mul,norm_pow,t,c.two,one_pow,one_mul]

lemma den384 (c : Chart K) : ‖(384:K)‖ = 1 := by
  rw [show (384:K)=48*8 by ring,norm_mul,den48 c,den8 c,one_mul]

lemma nn (n : ℕ) : ‖(n:K)‖ ≤ 1 := IsUltrametricDist.norm_natCast_le_one K _

lemma nsub (h j : ℕ) : ‖(h:K)-j‖ ≤ 1 := subBound (nn h) (nn j)

omit [IsUltrametricDist K] in
lemma byUnit {a b : K} (e : ‖a‖ ≤ 1) (z : ‖b‖ = 1) : ‖a/b‖ ≤ 1 := by
  rw [norm_div,z,div_one]; exact e

lemma shiftW (c : Chart K) (h i : ℕ) :
    W c 7 (con (((h+i*c.p:ℕ):K)-h)) := by
  apply cW
  push_cast
  rw [add_sub_cancel_left]
  have hp := c.large
  exact leftBound (nn i) (c.charNorm.trans_le (c.drop (by omega)))

lemma offsetW (hu : ‖u‖ ≤ c.q) (s h : ℕ) (r : W c 7 (con ((s:K)-h))) :
    W c 7 (A (s:K) u - A (h:K) u) ∧ W c 7 (con ((s:K)/2*u) - con ((h:K)/2*u)) ∧
    W c 7 (B (s:K) u - B (h:K) u) ∧ W c 7 (E (s:K) u - E (h:K) u) ∧ W c 7 (J (s:K) u - J (h:K) u) := by
  have v := hu.trans c.lt.le
  have x0 := (xW c).drop (by decide : 0 ≤ 2)
  have half := r.mul (unitW (byUnit v c.two))
  have eighth := r.mul (unitW (byUnit (powBound v 2) (den8 c)))
  have e : ‖(s:K)+h-3‖ ≤ 1 := subBound (addBound (nn s) (nn h)) (by simpa using nn (K:=K) 3)
  have g : ‖(s:K)+h-7‖ ≤ 1 := subBound (addBound (nn s) (nn h)) (by simpa using nn (K:=K) 7)
  have f := r.mul (unitW (byUnit (leftBound e (powBound v 3)) (den48 c)))
  have l := r.mul (unitW (byUnit (leftBound g (powBound v 4)) (den384 c)))
  refine ⟨?_,?_,?_,?_,?_⟩
  · convert (half.mul x0).add f using 1
    funext x
    simp only [A,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,con,X]
    ring
  · convert half using 1
    funext x
    simp only [Pi.sub_apply,Pi.mul_apply,con]
    ring
  · convert eighth using 1
    funext x
    simp only [B,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,con]
    ring
  · convert (eighth.mul x0).add l using 1
    funext x
    simp only [E,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,con]
    ring
  · convert eighth using 1
    funext x
    simp only [J,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,con]
    ring

lemma W.chain {H : K → K} (a : W c n (F-G)) (b : W c n (G-H)) : W c n (F-H) := by
  simpa only [sub_add_sub_cancel] using a.add b

variable [CharZero K]

omit [IsUltrametricDist K] in
lemma first (c : Chart K) (h : ℕ) (j : Fin 3) (u : K) :
    T c h u j = rawRow c h 0 ((order c h).symm j) u ∧
    S c h u j = rawRow c h 1 ((order c h).symm j) u := by
  unfold rawRow
  rw [row0,row1]
  exact ⟨rfl,rfl⟩

omit [CharZero K] [IsUltrametricDist K] in
lemma residue (c : Chart K) (h : ℕ) (j : Fin 3) :
    (h+((order c h).symm j).val*c.p)%3 = j.val :=
  congrArg Fin.val ((order c h).apply_symm_apply j)

lemma trim (hh : h < c.p) (hu : ‖u‖ ≤ c.q) (i : Fin 3) (d : ℕ) (hk : k ≤ 7) :
    W c k (rawRow c h d i u -
      ∑ a ∈ tiles c.p (h+i.val*c.p) d k, basic (h+i.val*c.p) u a) :=
  ((normedTail hh i d hu).drop hk).chain (cut (low c hh i.isLt) hu d k)

theorem starts (hh : h < c.p) (hu : ‖u‖ ≤ c.q) : Starts c h u := by
  have hp := c.large
  constructor
  · let i := (order c h).symm 0
    let s := h+i.val*c.p
    have rs : s%3 = 0 := residue c h 0
    have a := trim hh hu i 0 (by decide : 6 ≤ 7)
    have e := funext (fun x => evalF0 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 0 u).1]
    have r := (offsetW hu s h (shiftW c h i.val)).1
    refine W.chain a ?_
    convert r.drop (by decide : 6 ≤ 7) using 1
    funext x
    simp only [A,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.one_apply,con,X]
    ring
  · let i := (order c h).symm 0
    let s := h+i.val*c.p
    have rs : s%3 = 0 := residue c h 0
    have a := trim hh hu i 1 (by decide : 4 ≤ 7)
    have e := funext (fun x => evalG0 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 0 u).2]
    have r := (offsetW hu s h (shiftW c h i.val)).2.1
    refine W.chain a ?_
    convert r.drop (by decide : 4 ≤ 7) using 1
    funext x
    simp only [Pi.sub_apply,con]
    ring
  · let i := (order c h).symm 1
    let s := h+i.val*c.p
    have rs : s%3 = 1 := residue c h 1
    have a := trim hh hu i 0 (by decide : 5 ≤ 7)
    have e := funext (fun x => evalF1 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 1 u).1]
    have r := (offsetW hu s h (shiftW c h i.val)).2.2.1
    refine W.chain a ?_
    convert r.drop (by decide : 5 ≤ 7) using 1
    funext x
    simp only [B,Pi.sub_apply,Pi.add_apply,con,X]
    ring
  · let i := (order c h).symm 1
    let s := h+i.val*c.p
    have rs : s%3 = 1 := residue c h 1
    have a := trim hh hu i 1 (by decide : 3 ≤ 7)
    have e := funext (fun x => evalG1 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 1 u).2]
    exact a
  · let i := (order c h).symm 2
    let s := h+i.val*c.p
    have rs : s%3 = 2 := residue c h 2
    have a := trim hh hu i 0 (by decide : 7 ≤ 7)
    have e := funext (fun x => evalF2 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 2 u).1]
    have r := (offsetW hu s h (shiftW c h i.val)).2.2.2.1
    refine W.chain a ?_
    convert r.drop (by decide : 7 ≤ 7) using 1
    funext x
    simp only [E,Pi.sub_apply,Pi.add_apply,Pi.mul_apply,Pi.pow_apply,con,X]
    ring
  · let i := (order c h).symm 2
    let s := h+i.val*c.p
    have rs : s%3 = 2 := residue c h 2
    have a := trim hh hu i 1 (by decide : 5 ≤ 7)
    have e := funext (fun x => evalG2 hp (low c hh i.isLt) rs x u)
    rw [e] at a
    rw [(first c h 2 u).2]
    have r := (offsetW hu s h (shiftW c h i.val)).2.2.2.2
    refine W.chain a ?_
    convert r.drop (by decide : 5 ≤ 7) using 1
    funext x
    simp only [J,Pi.sub_apply,Pi.add_apply,con,X]
    ring

end CubicHeat.Four
end
section

/-! Test a polynomial pair against the actual two kernel rows.
The separate residual orders are needed in Cramer's rule. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

noncomputable def cc (K : Type*) [NormedField K] (h : ℕ) : K := ((h:K)+2)/8
noncomputable def dd (K : Type*) [NormedField K] (h : ℕ) : K := ((h:K)-1)/8
noncomputable def ee (K : Type*) [NormedField K] (h : ℕ) : K :=
  (2-11*(h:K)-3*(h:K)^2)/384

noncomputable def part (h : ℕ) (u : K) :=
  con (1/2:K) * X^2 + con (dd K h*u^2) * X + con (ee K h*u^4)

noncomputable def testP (h : ℕ) (u : K) := -con (u/2) + part h u
noncomputable def testQ (h : ℕ) (u : K) := -X + con (cc K h*u^2)

noncomputable def R (c : Chart K) (h : ℕ) (u : K) :=
  testP h u * T c h u 0 + testQ h u * T c h u 1 + T c h u 2
noncomputable def Z (c : Chart K) (h : ℕ) (u : K) :=
  testP h u * S c h u 0 + testQ h u * S c h u 1 + S c h u 2

variable [IsUltrametricDist K]

lemma ccBound (c : Chart K) (h : ℕ) : ‖cc K h‖ ≤ 1 :=
  byUnit (addBound (nn h) c.two.le) (den8 c)

lemma ddBound (c : Chart K) (h : ℕ) : ‖dd K h‖ ≤ 1 :=
  byUnit (subBound (nn h) norm_one.le) (den8 c)

lemma eeBound (c : Chart K) (h : ℕ) : ‖ee K h‖ ≤ 1 := by
  have b : ‖(11:K)‖ ≤ 1 := by simpa using nn (K:=K) 11
  have t : ‖(3:K)‖ ≤ 1 := by simpa using nn (K:=K) 3
  exact byUnit (subBound (subBound c.two.le (leftBound b (nn h)))
    (leftBound t (powBound (nn h) 2))) (den384 c)

lemma Aweight (h : ℕ) (hu : ‖u‖ ≤ c.q) : W c 3 (A (h:K) u) := by
  have a := leftBound (byUnit (nn h) c.two) hu
  have b : ‖(h:K)*(h-3)/48‖ ≤ 1 := by
    exact byUnit (leftBound (nn h) (subBound (nn h) (by simpa using nn (K:=K) 3))) (den48 c)
  exact ((heatW a).mul (xW c)).add (((heatW hu).pow 3).scale b)

lemma Bweight (h : ℕ) (hu : ‖u‖ ≤ c.q) : W c 2 (B (h:K) u) :=
  (xW c).add (((heatW hu).pow 2).scale (ddBound c h))

lemma fourth (h : ℕ) (hu : ‖u‖ ≤ c.q) : W c 4 (part h u) := by
  have a := ((xW c).pow 2).scale (halfNorm c)
  have b := (((heatW hu).pow 2).scale (ddBound c h)).mul (xW c)
  exact (a.add b).add (((heatW hu).pow 4).scale (eeBound c h))

lemma halfW (hu : ‖u‖ ≤ c.q) : W c 1 (con (u/2)) := by
  apply heatW
  rw [norm_div,c.two,div_one]
  exact hu

lemma pWeight (h : ℕ) (hu : ‖u‖ ≤ c.q) : W c 1 (testP h u) :=
  (halfW hu).neg.add ((fourth h hu).drop (by decide))

lemma qWeight (h : ℕ) (hu : ‖u‖ ≤ c.q) : W c 2 (testQ h u) :=
  (xW c).neg.add (((heatW hu).pow 2).scale (ccBound c h))

variable [CharZero K]

omit [IsUltrametricDist K] in
lemma cancelTop (h : ℕ) (u : K) :
    part h u - con (u/2) * A (h:K) u + testQ h u * B (h:K) u + E (h:K) u = 0 := by
  funext x
  simp [part,A,B,E,testQ,cc,dd,ee,con,X]
  ring

omit [IsUltrametricDist K] in
lemma cancelBottom (h : ℕ) (u : K) :
    -con (u/2) * con ((h:K)/2*u) + testQ h u + J (h:K) u = 0 := by
  funext x
  simp [testQ,J,cc,con,X]
  ring

theorem residuals (hu : ‖u‖ ≤ c.q) (a : Starts c h u) :
    W c 7 (R c h u) ∧ W c 5 (Z c h u) := by
  have p := pWeight h hu
  have q := qWeight h hu
  have f := fourth h hu
  constructor
  · have y := (((p.mul a.t0).add (q.mul a.t1)).add a.t2).add (f.mul (Aweight h hu))
    convert y using 1
    unfold R
    have e := cancelTop h u
    unfold testP
    linear_combination e
  · have b := heatW (leftBound (byUnit (nn h) c.two) hu)
    have y := (((p.mul a.s0).add (q.mul a.s1)).add a.s2).add (f.mul b)
    convert y using 1
    unfold Z testP
    linear_combination cancelBottom h u

end CubicHeat.Four
end
section

/-! Invert only the unit determinant. The norm of the inverse alone
would not suffice: its two-point variation is controlled as well. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

variable [CharZero K] [IsUltrametricDist K]

noncomputable def pFun (c : Chart K) (h : ℕ) (u : K) (x : K) := P (basis c h x u)
noncomputable def qFun (c : Chart K) (h : ℕ) (u : K) (x : K) := Q (basis c h x u)
noncomputable def determinant (c : Chart K) (h : ℕ) (u : K) (x : K) := det (basis c h x u)

lemma rowBounds (hh : h < c.p) (hu : ‖u‖ ≤ c.q) (j : Fin 3) :
    W c 0 (T c h u j) ∧ W c 0 (S c h u j) := by
  let i := (order c h).symm j
  have e := (divided hh).stable i
  have b : ‖(units c h i)⁻¹‖ ≤ 1 := by rw [norm_inv,unitNorm hh,inv_one]
  constructor
  · convert (stableW e.1 hu).scale b using 1
    funext x
    change entry c h value i x u / units c h i = _
    simp [div_eq_mul_inv,con,mul_comm]
  · convert (stableW e.2 hu).scale b using 1
    funext x
    change entry c h slope i x u / units c h i = _
    simp [div_eq_mul_inv,con,mul_comm]

lemma inverseBound (hh : h < c.p) (hu : ‖u‖ ≤ c.q) : W c 0 (determinant c h u)⁻¹ := by
  have a := rowBounds hh hu 0
  have b := rowBounds hh hu 1
  apply W.inv ((a.1.mul b.2).sub (a.2.mul b.1))
  intro x hx
  exact (unitPivot hh (divided hh) (hx.trans_lt (c.small (by decide))) (hu.trans_lt c.lt)).unit

omit [CharZero K] [IsUltrametricDist K] in
lemma cramer (c : Chart K) (h : ℕ) (u : K) (x : K)
    (ne : determinant c h u x ≠ 0) :
    pFun c h u x - testP h u x =
      (T c h u 1 x * Z c h u x - S c h u 1 x * R c h u x) * (determinant c h u x)⁻¹ ∧
    qFun c h u x - testQ h u x =
      (S c h u 0 x * R c h u x - T c h u 0 x * Z c h u x) * (determinant c h u x)⁻¹ := by
  unfold determinant at ne
  unfold pFun qFun determinant P Q R Z T S
  simp only [Pi.add_apply,Pi.mul_apply]
  constructor <;> field_simp <;> unfold det wedge <;> ring

omit [CharZero K] [IsUltrametricDist K] in
lemma W.localEq (a : W c n F) (e : ∀ x, ‖x‖ ≤ c.q^2 → G x = F x) : W c n G := by
  constructor
  · intro x hx
    rw [e x hx]
    exact a.size hx
  · intro x y hx hy
    rw [e x hx,e y hy]
    exact a.diff hx hy

/-- The two error functions, with a uniform bound on differences.
No assumption that either location is a contact. -/
theorem kernelWeights (hh : h < c.p) (hu : ‖u‖ ≤ c.q) :
    W c 7 (pFun c h u - testP h u) ∧ W c 5 (qFun c h u - testQ h u) := by
  have f := starts hh hu
  have r := residuals hu f
  have v := inverseBound hh hu
  have t : W c 2 (T c h u 1) := by
    simpa only [sub_add_cancel] using
      ((f.t1.drop (by decide : 2 ≤ 5)).add (Bweight h hu))
  have e (x : K) (hx : ‖x‖ ≤ c.q^2) := cramer c h u x
    (unitNe (unitPivot hh (divided hh) (hx.trans_lt (c.small (by decide)))
      (hu.trans_lt c.lt)).unit)
  constructor
  · have s := (rowBounds hh hu 1).2
    exact (((t.mul r.2).sub (s.mul r.1)).mul v).localEq fun x hx => (e x hx).1
  · have b := rowBounds hh hu 0
    have y := (b.2.mul r.1).drop (by decide : 5 ≤ 0+7)
    exact ((y.sub (b.1.mul r.2)).mul v).localEq fun x hx => (e x hx).2

end CubicHeat.Four
end
section

/-! The pointwise statement and the actual divided differences. -/
namespace CubicHeat.Four
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k d n m : ℕ} {x y u : K} {F G : K → K}

variable [CharZero K] [IsUltrametricDist K]

structure FourAt (c : Chart K) (h : ℕ) (x u : K) : Prop where
  p : ‖P (basis c h x u) -
    (-u/2 + x^2/2 + dd K h*x*u^2 + ee K h*u^4)‖ ≤ c.q^7
  q : ‖Q (basis c h x u) - (-x + cc K h*u^2)‖ ≤ c.q^5

structure DifferenceAt (c : Chart K) (h : ℕ) (x y u : K) : Prop where
  dp : ‖(P (basis c h x u) - P (basis c h y u))/(x-y) -
    ((x+y)/2 + dd K h*u^2)‖ ≤ c.q^5
  dq : ‖(Q (basis c h x u) - Q (basis c h y u))/(x-y) - (-1)‖ ≤ c.q^3
  slope : ‖P (basis c h x u) - P (basis c h y u)‖ ≤ c.q^2 * ‖x-y‖
  iso : ‖Q (basis c h x u) - Q (basis c h y u)‖ = ‖x-y‖

omit [CharZero K] [IsUltrametricDist K] in
lemma ccMem (c : Chart K) (h : ℕ) : cc K h ∈ c.U :=
  c.U.div_mem (c.U.add_mem (natCast_mem _ _) (by simp)) (by simp)

omit [CharZero K] [IsUltrametricDist K] in
lemma ddMem (c : Chart K) (h : ℕ) : dd K h ∈ c.U :=
  c.U.div_mem (c.U.sub_mem (natCast_mem _ _) (by simp)) (by simp)

omit [CharZero K] [IsUltrametricDist K] in
lemma eeMem (c : Chart K) (h : ℕ) : ee K h ∈ c.U :=
  c.U.div_mem (c.U.sub_mem (c.U.sub_mem (by simp)
    (c.U.mul_mem (by simp) (natCast_mem _ _)))
    (c.U.mul_mem (by simp) (c.U.pow_mem (natCast_mem _ _) _))) (by simp)

theorem equationFour (hh : h < c.p) (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2) :
    FourAt c h x u := by
  have e := kernelWeights hh hu
  constructor
  · convert e.1.size hx using 2
    simp [pFun,testP,part,X,con]
    ring
  · exact e.2.size hx

theorem differences (hh : h < c.p) (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2)
    (hy : ‖y‖ ≤ c.q^2) (ne : x ≠ y) : DifferenceAt c h x y u := by
  have e := kernelWeights hh hu
  have nz := sub_ne_zero.mpr ne
  have dp : ‖(P (basis c h x u) - P (basis c h y u))/(x-y) -
      ((x+y)/2 + dd K h*u^2)‖ ≤ c.q^5 := by
    convert W.quot (n:=5) e.1 hx hy ne using 2
    simp only [Pi.sub_apply,pFun,testP,part,Pi.add_apply,Pi.neg_apply,Pi.mul_apply,
      Pi.pow_apply,con,X]
    field_simp
    ring
  have dq : ‖(Q (basis c h x u) - Q (basis c h y u))/(x-y) - (-1)‖ ≤ c.q^3 := by
    convert W.quot (n:=3) e.2 hx hy ne using 2
    simp only [Pi.sub_apply,qFun,testQ,Pi.add_apply,Pi.neg_apply,con,X]
    field_simp
    ring
  refine ⟨dp,dq,?_,?_⟩
  · have a : ‖(x+y)/2‖ ≤ c.q^2 := by
      rw [norm_div,c.two,div_one]; exact addBound hx hy
    have b := leftBound (ddBound c h) (show ‖u^2‖ ≤ c.q^2 by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) hu _)
    have g := addBound (dp.trans (c.drop (by decide : 2 ≤ 5))) (addBound a b)
    rw [sub_add_cancel,norm_div,div_le_iff₀ (norm_pos_iff.mpr nz)] at g
    exact g
  · have g := closeUnit (show ‖(-1:K)‖ = 1 by simp) (c.small (by decide : 0 < 3)) dq
    rw [norm_div,div_eq_iff (norm_ne_zero_iff.mpr nz),one_mul] at g
    exact g


/-- The displayed coefficient is determined modulo p in the chart
subfield. One value at the origin in x and at full heat size suffices. -/
theorem fourthUnique (hh : h < c.p) {e : K} (mem : e ∈ c.U)
    (fit : ‖P (basis c h 0 c.u) - (-c.u/2 + e*c.u^4)‖ ≤ c.q^7) :
    ‖e - ee K h‖ ≤ ‖(c.p:K)‖ := by
  have z : ‖(0:K)‖ ≤ c.q^2 := by rw [norm_zero]; exact sq_nonneg _
  have a := (equationFour hh c.uNorm.le z).p
  have b : ‖(e-ee K h)*c.u^4‖ ≤ c.q^7 := by
    convert subBound a fit using 2
    ring
  rw [norm_mul,norm_pow,c.uNorm,show c.q^7=c.q^3*c.q^4 by ring] at b
  exact c.gap _ (c.U.sub_mem mem (eeMem c h))
    ((le_of_mul_le_mul_right b (pow_pos c.pos 4)).trans_lt (c.small (by decide)))

variable {π : K}

noncomputable def mkFrame (h : ℕ) (sc : ‖π‖ = c.q^c.p) : Frame c :=
  ⟨π,sc,cc K h,ccMem c h,ccBound c h⟩

noncomputable def mkPoint (hh : h < c.p) (sc : ‖π‖ = c.q^c.p)
    (hx : ‖x‖ ≤ c.q^2) : Point (mkFrame h sc) where
  x := x
  P := pFun c h c.u x
  Q := qFun c h c.u x
  small := hx
  Pjet := by
    have a := (kernelWeights hh c.uNorm.le).1
    have b := addBound ((a.drop (by decide : 4 ≤ 7)).size hx) ((fourth h c.uNorm.le).size hx)
    convert b using 2
    simp only [Pi.sub_apply,testP,Pi.add_apply,Pi.neg_apply,con]
    ring
  Qjet := by
    change ‖qFun c h c.u x - (cc K h*c.u^2 - x)‖ ≤ c.q^5
    rw [sub_eq_neg_add (cc K h*c.u^2)]
    exact (kernelWeights hh c.uNorm.le).2.size hx

theorem actualSeparation (hh : h < c.p) (sc : ‖π‖ = c.q^c.p)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖) :
    Separated (mkPoint hh sc hx) (mkPoint hh sc hy) := by
  have ne := sub_ne_zero.mp (norm_pos_iff.mp ((pow_pos c.pos 4).trans gap))
  have d := differences hh c.uNorm.le hx hy ne
  exact ⟨gap,d.iso,d.slope⟩

/-- The two singular permutations. Neither point, jet, difference,
expansion nor kernel comparison is supplied by the caller. -/
theorem noQPair (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (sc : ‖π‖ = c.q^c.p) (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 1)
    (alpha : c.α = ratio c h 0) (beta : c.β = ratio c h 1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False :=
  directExclusion hh lo hi cube q (actualSeparation hh sc hx hy gap)
    ⟨alpha,beta,rfl,rfl⟩ ⟨alpha,beta,rfl,rfl⟩ ea eb ra rb

end CubicHeat.Four
end
section

/-! Critical heat, denominator P. Work at unit scale with
H=P/u, z=Q/u^2, t=x/u^2 from the earlier chart. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}

inductive Kind where
  | qOne
  | oneQ

structure Weights (c : Chart K) where
  A : K
  B : K
  d : K
  am : A ∈ c.U
  bm : B ∈ c.U
  dm : d ∈ c.U
  au : ‖A‖ = 1
  bu : ‖B‖ = 1
  di : ‖d‖ ≤ 1

noncomputable def top (r : Kind) (a : Point f) : K :=
  match r with | .qOne => a.Q | .oneQ => 1

noncomputable def mid (r : Kind) (a : Point f) : K :=
  match r with | .qOne => 1 | .oneQ => a.Q

noncomputable def shift (w : Weights c) (r : Kind) (a : Point f) :=
  w.B * mid r a / a.P

noncomputable def psi (w : Weights c) (r : Kind) (a : Point f) :=
  2 * (w.A * top r a) / a.P - (shift w r a)^2

noncomputable def mu (a b : Point f) := (a.t+b.t)/2
noncomputable def dp (a b : Point f) := ((a.P-b.P)/(a.x-b.x))/c.u^2
noncomputable def dq (a b : Point f) := (a.Q-b.Q)/(a.x-b.x)

structure Pair (w : Weights c) (a b : Point f) : Prop where
  gap : c.q^4 < ‖a.x-b.x‖
  p : ‖dp a b - (mu a b + w.d)‖ ≤ c.q^3
  q : ‖dq a b - (-1)‖ ≤ c.q^3

/-- Only residue representatives, not assumed to be exact contacts. -/
structure Lifted (w : Weights c) (r : Kind) (a : Point f) (X V : K) : Prop where
  mx : X ∈ c.U
  mv : V ∈ c.U
  loc : ‖a.Y - (X + f.pi*shift w r a)‖ ≤ c.q^(2*c.p-2)
  heat : ‖f.V - (V + f.pi^2*psi w r a)‖ ≤ c.q^(3*c.p-3)

variable {w : Weights c} {r : Kind} [IsUltrametricDist K]

omit [IsUltrametricDist K] in
lemma Pair.ne (s : Pair w a b) : a.x-b.x ≠ 0 :=
  norm_pos_iff.mp ((pow_pos c.pos _).trans s.gap)

lemma pNe (a : Point f) : a.P ≠ 0 := norm_pos_iff.mp (a.Pnorm.trans_gt c.pos)

lemma topInt (w : Weights c) (r : Kind) (a : Point f) : ‖w.A * top r a‖ ≤ 1 := by
  rw [unitStrip w.au]
  cases r
  · exact a.Qint.trans (c.small (by decide)).le
  · exact norm_one.le

lemma midInt (w : Weights c) (r : Kind) (a : Point f) : ‖w.B * mid r a‖ ≤ 1 := by
  rw [unitStrip w.bu]
  cases r
  · exact norm_one.le
  · exact a.Qint.trans (c.small (by decide)).le

lemma muInt (a b : Point f) : ‖mu a b‖ ≤ 1 := by
  rw [mu,norm_div,c.two,div_one]
  exact addBound a.tInt b.tInt

lemma Pair.dpInt (s : Pair w a b) : ‖dp a b‖ ≤ 1 := by
  simpa only [sub_add_cancel] using addBound (s.p.trans (c.small (by decide)).le)
    (addBound (muInt a b) w.di)

lemma Pair.dqUnit (s : Pair w a b) : ‖dq a b‖ = 1 :=
  closeUnit (by simp) (c.small (by decide)) s.q

lemma zSum (a b : Point f) : ‖(a.z+b.z)-2*(f.C-mu a b)‖ ≤ c.q^3 := by
  have two := unitNe c.two
  convert addBound a.znear b.znear using 2
  unfold mu
  field_simp
  ring

omit [IsUltrametricDist K] in
lemma Weights.sqUnit (w : Weights c) : ‖w.B^2‖ = 1 := by
  rw [norm_pow,w.bu,one_pow]

omit [IsUltrametricDist K] in
lemma piThin (f : Frame c) : ‖f.pi‖ < c.q := by
  have hp := c.large
  rw [f.piNorm]
  simpa using decrease c (by omega : 1 < c.p)

lemma unitPair (a : Point f) : ‖a.H⁻¹‖ ≤ 1 := by
  rw [norm_inv,a.Hunit,inv_one]

/-- Uniform congruence cost with multiplicative transport on integral inputs. -/
def Near (c : Chart K) (x y : K) : Prop := ‖x-y‖ ≤ c.q^3

namespace Near

omit [IsUltrametricDist K] in
lemma refl (c : Chart K) (x : K) : Near c x x := by
  rw [Near,sub_self,norm_zero]
  exact (pow_pos c.pos _).le

lemma add (l : Near c x y) (r : Near c u v) : Near c (x+u) (y+v) := by
  unfold Near
  rw [add_sub_add_comm]
  exact addBound l r

lemma sub (l : Near c x y) (r : Near c u v) : Near c (x-u) (y-v) := by
  unfold Near
  rw [sub_sub_sub_comm]
  exact subBound l r

lemma mul (l : Near c x y) (r : Near c u v) (ix : ‖x‖ ≤ 1) (iv : ‖v‖ ≤ 1) :
    Near c (x*u) (y*v) := by
  have e := leftBound ix (show ‖u-v‖ ≤ c.q^3 from r)
  have g := leftBound iv (show ‖x-y‖ ≤ c.q^3 from l)
  unfold Near
  convert addBound e g using 2
  ring

omit [IsUltrametricDist K] in
lemma scale (l : Near c x y) (iu : ‖u‖ ≤ 1) : Near c (u*x) (u*y) := by
  rw [Near,← mul_sub]
  exact leftBound iu l

omit [IsUltrametricDist K] in
lemma right (l : Near c x y) (iu : ‖u‖ ≤ 1) : Near c (x*u) (y*u) := by
  rw [mul_comm x,mul_comm y]
  exact l.scale iu

lemma small (l : Near c x y) (b : ‖x‖ ≤ c.q^3) : ‖y‖ ≤ c.q^3 := by
  simpa only [sub_sub_cancel] using subBound b (show ‖x-y‖ ≤ c.q^3 from l)

end Near

end CubicHeat.Mid
end
section

/-! Compare separate approximating centres, without equating them. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Kind} [IsUltrametricDist K]

lemma shiftSize (w : Weights c) (r : Kind) (a : Point f) :
    c.q * ‖shift w r a‖ ≤ 1 := by
  rw [shift,norm_div,a.Pnorm,mul_div_cancel₀ _ c.pos.ne']
  exact midInt w r a

lemma psiSize (w : Weights c) (r : Kind) (a : Point f) :
    c.q^2 * ‖psi w r a‖ ≤ 1 := by
  have n := pNe a
  have eq : a.P^2 * psi w r a =
      2*(w.A*top r a)*a.P-(w.B*mid r a)^2 := by
    unfold psi shift
    field_simp
  rw [← a.Pnorm,← norm_pow,← norm_mul,eq]
  exact subBound (leftBound (leftBound c.two.le (topInt w r a)) (a.Pnorm.trans_le c.lt.le))
    (powBound (midInt w r a) 2)

lemma shiftCorr (w : Weights c) (r : Kind) (a : Point f) :
    ‖f.pi * shift w r a‖ ≤ c.q^(c.p-1) := by
  have hp := c.large
  rw [norm_mul,f.piNorm,show c.q^c.p=c.q^(c.p-1)*c.q by rw [← pow_succ,Nat.sub_add_cancel (by omega)],
    mul_assoc]
  exact mul_le_of_le_one_right (pow_pos c.pos _).le (shiftSize w r a)

lemma heatCorr (w : Weights c) (r : Kind) (a : Point f) :
    ‖f.pi^2 * psi w r a‖ ≤ c.q^(2*c.p-2) := by
  have hp := c.large
  have e := pow_add c.q (2*c.p-2) 2
  rw [show 2*c.p-2+2=c.p*2 by omega] at e
  rw [norm_mul,norm_pow,f.piNorm,← pow_mul,e,mul_assoc]
  exact mul_le_of_le_one_right (pow_pos c.pos _).le (psiSize w r a)

lemma radiusP (a : Point f) : Rows.rad f.pi a.P = c.q^(c.p-1) := by
  have hp := c.large
  rw [Rows.rad,f.piNorm,a.Pnorm,div_eq_iff c.pos.ne',← pow_succ,Nat.sub_add_cancel (by omega)]

theorem fromRows {m : K}
    (g : Rows k a.Y f.V f.pi (w.A*top r a) (w.B*mid r a) a.P m)
    (lo : 2 ≤ k) (hi : k < c.p) (rep : Reps c a.Y f.V x y) :
    Lifted w r a x y := by
  have hp := c.large
  have thin := (piThin f).trans_eq a.Pnorm.symm
  have e := fiveForReps g lo hi (by rw [cubeNorm,c.charNorm]) thin rep
  have el := e.loc
  have eh := e.heat
  rw [radiusP,← pow_mul,show (c.p-1)*2=2*c.p-2 by omega] at el
  rw [radiusP,← pow_mul,show (c.p-1)*3=3*c.p-3 by omega] at eh
  exact ⟨rep.mx,rep.my,el,eh⟩

namespace Lifted

lemma nearV (e : Lifted w r a x y) : ‖f.V-y‖ ≤ c.q^(2*c.p-2) := by
  have hp := c.large
  convert addBound (e.heat.trans (c.drop (by omega : 2*c.p-2 ≤ 3*c.p-3)))
    (heatCorr w r a) using 2
  ring

lemma nearY (e : Lifted w r a x y) : ‖a.Y-x‖ ≤ c.q^(c.p-1) := by
  have hp := c.large
  convert addBound (e.loc.trans (c.drop (by omega : c.p-1 ≤ 2*c.p-2)))
    (shiftCorr w r a) using 2
  ring

lemma vUnit (e : Lifted w r a x y) : ‖y‖ = 1 := by
  have hp := c.large
  apply closeUnit f.normV (c.small (by omega : 0 < 2*c.p-2))
  rw [norm_sub_rev]
  exact e.nearV

theorem psiNear (ea : Lifted w r a x y) (eb : Lifted w r b u v) :
    ‖psi w r a - psi w r b‖ ≤ c.q^(c.p-3) := by
  have hp := c.large
  have h : ‖y-v‖ ≤ c.q^(2*c.p-2) := by
    convert subBound eb.nearV ea.nearV using 2
    ring
  have g := c.gap _ (c.U.sub_mem ea.mv eb.mv) (h.trans_lt (c.small (by omega)))
  rw [c.charNorm] at g
  have z : ‖f.pi^2*(psi w r a-psi w r b)‖ ≤ c.q^(3*c.p-3) := by
    convert subBound (subBound eb.heat ea.heat)
      (g.trans (c.drop (by omega : 3*c.p-3 ≤ 3*c.p))) using 2
    ring
  rw [norm_mul,norm_pow,f.piNorm,← pow_mul,show 3*c.p-3=c.p*2+(c.p-3) by omega,
    pow_add] at z
  exact le_of_mul_le_mul_left z (pow_pos c.pos _)

lemma dividedPsi (ea : Lifted w r a x y) (eb : Lifted w r b u v)
    (s : Pair w a b) : ‖(psi w r a-psi w r b)/(a.x-b.x)‖ ≤ c.q^3 := by
  have hp := c.large
  rw [norm_div,div_le_iff₀ (norm_pos_iff.mpr s.ne)]
  exact (ea.psiNear eb).trans ((c.drop (by omega : 3+4 ≤ c.p-3)).trans
    (by rw [pow_add]; exact mul_le_mul_of_nonneg_left s.gap.le (pow_pos c.pos _).le))

end Lifted
end CubicHeat.Mid
end
section

/-! Raise the normalized sum to the p-th power. Discard the constant
part only after proving its positive order in the coefficient field. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Kind} [IsUltrametricDist K]

def RationalSum (a b : Point f) : Prop :=
  ∃ L ∈ c.U, ‖L‖ ≤ 1 ∧ Near c (a.t+b.t) L

theorem powerSum {L : K} (li : ‖L‖ ≤ 1) (s : Near c (a.t+b.t) L) :
    ‖(a.Y+b.Y)-L^c.p*f.V^2‖ ≤ c.q^(3*c.p) := by
  let e := a.t+b.t-L
  have he : ‖e‖ ≤ c.q^3 := s
  have p : ‖e^c.p‖ ≤ c.q^(3*c.p) := by
    rw [norm_pow,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) he _
  have one := mixedTerms c.prime a.tInt b.tInt
  have two := mixedTerms c.prime (he.trans (c.small (by decide)).le) li
  rw [c.charNorm] at one two
  rw [show e+L=a.t+b.t from sub_add_cancel _ _] at two
  have m : ‖a.t^c.p+b.t^c.p-L^c.p‖ ≤ c.q^(3*c.p) := by
    convert addBound (subBound two one) p using 2
    ring
  rw [a.Yratio,b.Yratio] at m
  have nv := unitNe f.normV
  convert leftBound (powBound f.normV.le 2) m using 2
  field_simp

theorem shiftSum (ea : Lifted w r a x y) (eb : Lifted w r b u v)
    (s : RationalSum a b) : ‖shift w r a+shift w r b‖ ≤ c.q^(c.p-2) := by
  obtain ⟨L,mem,li,rel⟩ := s
  have hp := c.large
  have p := (powerSum li rel).trans (c.drop (by omega : 2*c.p-2 ≤ 3*c.p))
  have vs := leftBound (powBound li c.p) (sqChange f.normV ea.vUnit ea.nearV)
  have anchor : ‖(a.Y+b.Y)-L^c.p*y^2‖ ≤ c.q^(2*c.p-2) := by
    convert addBound p vs using 2
    ring
  have pos : ‖x+u-L^c.p*y^2‖ ≤ c.q^(c.p-1) := by
    convert subBound (anchor.trans (c.drop (by omega : c.p-1 ≤ 2*c.p-2)))
      (addBound ea.nearY eb.nearY) using 2
    ring
  have z := c.gap _ (c.U.sub_mem (c.U.add_mem ea.mx eb.mx)
    (c.U.mul_mem (c.U.pow_mem mem c.p) (c.U.pow_mem ea.mv 2))) (pos.trans_lt (c.small (by omega)))
  rw [c.charNorm] at z
  have fine : ‖(a.Y+b.Y)-(x+u)‖ ≤ c.q^(2*c.p-2) := by
    convert subBound anchor (z.trans (c.drop (by omega : 2*c.p-2 ≤ 3*c.p))) using 2
    ring
  have g : ‖f.pi*(shift w r a+shift w r b)‖ ≤ c.q^(2*c.p-2) := by
    convert subBound fine (addBound ea.loc eb.loc) using 2
    ring
  rw [norm_mul,f.piNorm,show 2*c.p-2=c.p+(c.p-2) by omega,pow_add] at g
  exact le_of_mul_le_mul_left g (pow_pos c.pos _)

end CubicHeat.Mid
end
section

/-! The two divided equations of Section 6 at unit scale. Retain all
terms until after clearing P at both sites. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Kind} [IsUltrametricDist K]

noncomputable def Dpsi (w : Weights c) (r : Kind) (a b : Point f) :=
  (psi w r a - psi w r b)/(a.x-b.x)

noncomputable def mainA (w : Weights c) (a b : Point f) :=
  2*w.A * ((dq a b*b.H - c.u^3*(b.z*dp a b))*(a.H*b.H)) +
  w.B^2 * (dp a b*(a.H+b.H))

noncomputable def mainB (w : Weights c) (a b : Point f) :=
  -2*w.A*dp a b - w.B^2 * (dq a b*(a.z+b.z) -
      c.u^3*(dp a b*(a.z^2/a.H + b.z^2/b.H)))

lemma clearA (s : Pair w a b) :
    mainA w a b = (a.P^2*b.P^2/c.u^3) * Dpsi w .qOne a b := by
  have pa := pNe a
  have pb := pNe b
  have hu := c.une
  have ab := s.ne
  simp only [mainA,dp,dq,Point.H,Point.z,Dpsi,psi,shift,mid,top]
  field_simp
  ring

lemma clearB (s : Pair w a b) :
    mainB w a b = (a.P*b.P/c.u^2) * Dpsi w .oneQ a b := by
  have pa := pNe a
  have pb := pNe b
  have hu := c.une
  have ab := s.ne
  simp only [mainB,dp,dq,Point.H,Point.z,Dpsi,psi,shift,mid,top]
  field_simp
  ring

lemma smallA (s : Pair w a b) (e : ‖Dpsi w .qOne a b‖ ≤ c.q^3) :
    ‖mainA w a b‖ ≤ c.q^3 := by
  rw [clearA s]
  apply leftBound _ e
  rw [norm_div,norm_mul,norm_pow,norm_pow,norm_pow,a.Pnorm,b.Pnorm,c.uNorm,
    div_le_one (pow_pos c.pos _),← pow_add]
  exact c.drop (by decide)

lemma smallB (s : Pair w a b) (e : ‖Dpsi w .oneQ a b‖ ≤ c.q^3) :
    ‖mainB w a b‖ ≤ c.q^3 := by
  rw [clearB s]
  apply leftBound _ e
  rw [norm_div,norm_mul,norm_pow,a.Pnorm,b.Pnorm,c.uNorm,div_le_one (pow_pos c.pos _),sq]

lemma halfUnit (c : Chart K) : ‖(-1:K)/2‖ = 1 := by
  rw [norm_div,norm_neg,norm_one,c.two,div_one]

omit [IsUltrametricDist K] in
lemma cubicTail (b : ‖x‖ ≤ 1) : Near c (c.u^3*x) 0 := by
  rw [Near,sub_zero,norm_mul,norm_pow,c.uNorm]
  exact mul_le_of_le_one_right (pow_pos c.pos _).le b

variable [CharZero K]

theorem firstEquation (s : Pair w a b) (e : ‖Dpsi w .qOne a b‖ ≤ c.q^3) :
    ‖w.A/4-w.B^2*(mu a b+w.d)‖ ≤ c.q^3 := by
  have p : Near c (dp a b) (mu a b+w.d) := s.p
  have q : Near c (dq a b) (-1) := s.q
  have A : Near c a.H (-1/2) := a.Hnear
  have B : Near c b.H (-1/2) := b.Hnear
  have hh := A.mul B a.Hunit.le (halfUnit c).le
  have j := q.mul B s.dqUnit.le (halfUnit c).le
  have z := j.sub (cubicTail (c:=c) (leftBound b.zInt s.dpInt))
  have iz := subBound (leftBound s.dqUnit.le b.Hunit.le)
    (leftBound (powBound (c.uNorm.trans_le c.lt.le) 3) (leftBound b.zInt s.dpInt))
  have t := (z.mul hh iz (leftBound (halfUnit c).le (halfUnit c).le)).scale
    (leftBound c.two.le w.au.le)
  have g := (p.mul (A.add B) s.dpInt (addBound (halfUnit c).le (halfUnit c).le)).scale w.sqUnit.le
  convert (t.add g).small (smallA s e) using 2
  ring

omit [CharZero K] in
theorem secondEquation (s : Pair w a b) (e : ‖Dpsi w .oneQ a b‖ ≤ c.q^3) :
    ‖(w.A+w.B^2)*mu a b + (w.A*w.d-w.B^2*f.C)‖ ≤ c.q^3 := by
  have p : Near c (dp a b) (mu a b+w.d) := s.p
  have q : Near c (dq a b) (-1) := s.q
  have z : Near c (a.z+b.z) (2*(f.C-mu a b)) := zSum a b
  have t := q.mul z s.dqUnit.le (leftBound c.two.le (subBound f.Cint (muInt a b)))
  have j (x : Point f) : ‖x.z^2/x.H‖ ≤ 1 := by
    rw [norm_div,x.Hunit,div_one]
    exact powBound x.zInt _
  have l := cubicTail (c:=c) (leftBound s.dpInt (addBound (j a) (j b)))
  have v := (t.sub l).scale w.sqUnit.le
  have m := p.scale (leftBound (show ‖-(2:K)‖ ≤ 1 by rw [norm_neg,c.two]) w.au.le)
  have y := (m.sub v).small (smallB s e)
  have h : ‖(-2:K)*((w.A+w.B^2)*mu a b+(w.A*w.d-w.B^2*f.C))‖ ≤ c.q^3 := by
    convert y using 2
    ring
  rwa [norm_mul,norm_neg,c.two,one_mul] at h

end CubicHeat.Mid
end
section

/-! Solve the two normalized midpoint equations in the coefficient
field. In the second row a single product forces two units. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Kind} [IsUltrametricDist K]


theorem solveLinear {L G : K} (ml : L ∈ c.U) (mg : G ∈ c.U)
    (lu : ‖L‖ = 1) (e : ‖L*mu a b - G‖ ≤ c.q^3) : RationalSum a b := by
  have two := unitNe c.two
  have nl := unitNe lu
  have ig : ‖G‖ ≤ 1 := by
    have z := subBound (leftBound lu.le (muInt a b)) (e.trans (c.small (by decide)).le)
    rwa [sub_sub_cancel] at z
  refine ⟨2*G/L, c.U.div_mem (c.U.mul_mem (by simp) mg) ml,
    byUnit (leftBound c.two.le ig) lu, ?_⟩
  have eq : a.t+b.t-2*G/L=2*(L*mu a b-G)/L := by
    unfold mu
    field_simp
  rw [Near,eq,norm_div,lu,div_one,unitStrip c.two]
  exact e

lemma firstSum (w : Weights c) (e : ‖w.A/4-w.B^2*(mu a b+w.d)‖ ≤ c.q^3) :
    RationalSum a b := by
  have t := c.U.pow_mem w.bm 2
  apply solveLinear t (c.U.sub_mem (c.U.div_mem w.am (by simp : (4:K) ∈ c.U))
    (c.U.mul_mem t w.dm)) w.sqUnit
  have h : ‖w.B^2*mu a b - (w.A/4 - w.B^2*w.d)‖ ≤ c.q^3 := by
    rw [norm_sub_rev,sub_sub,← mul_add,add_comm w.d]
    exact e
  exact h

/-- Do not invert A+B^2 first. The unit product proof also gives
the size of the forbidden displacement from C. -/
theorem secondUnits (w : Weights c) (avoid : ‖f.C+w.d‖ = 1)
    (e : ‖(w.A+w.B^2)*mu a b + (w.A*w.d-w.B^2*f.C)‖ ≤ c.q^3) :
    ‖w.A+w.B^2‖ = 1 ∧ ‖mu a b-f.C‖ = 1 := by
  have v : ‖-(w.A*(f.C+w.d))‖ = 1 := by rw [norm_neg,unitStrip w.au,avoid]
  have prod : ‖(w.A+w.B^2)*(mu a b-f.C)‖ = 1 := by
    apply closeUnit v (c.small (by decide : 0 < 3))
    convert e using 2
    ring
  have l := addBound w.au.le w.sqUnit.le
  have r := subBound (muInt a b) f.Cint
  rw [norm_mul] at prod
  exact ⟨le_antisymm l (prod.symm.trans_le (mul_le_of_le_one_right (norm_nonneg _) r)),
    le_antisymm r (prod.symm.trans_le (mul_le_of_le_one_left (norm_nonneg _) l))⟩

theorem secondSum (w : Weights c) (avoid : ‖f.C+w.d‖ = 1)
    (e : ‖(w.A+w.B^2)*mu a b + (w.A*w.d-w.B^2*f.C)‖ ≤ c.q^3) :
    RationalSum a b := by
  have b2 := c.U.pow_mem w.bm 2
  apply solveLinear (c.U.add_mem w.am b2)
    (c.U.sub_mem (c.U.mul_mem b2 f.Cmem) (c.U.mul_mem w.am w.dm))
    (secondUnits w avoid e).1
  convert e using 2
  ring

/-- The obstruction is the literal divisibility condition of the note. -/
lemma natResidue (c : Chart K) (n : ℕ) (hn : ¬ c.p ∣ n) : ‖(n:K)‖ = 1 := by
  have hp := c.large
  have ht := Nat.mod_lt n c.prime.pos
  have z : 0 < n % c.p := Nat.pos_of_ne_zero fun he => hn (Nat.dvd_of_mod_eq_zero he)
  have eq : (n:K) = ((n%c.p:ℕ):K)+(c.p:K)*((n/c.p:ℕ):K) := by
    rw [← Nat.cast_mul,← Nat.cast_add,Nat.mod_add_div]
  apply closeUnit (natUnit z ht) (c.small (by omega : 0 < 3*c.p))
  rw [eq,add_sub_cancel_left,mul_comm,← c.charNorm]
  exact leftBound (nn _) le_rfl

lemma nonresonance [CharZero K] (c : Chart K) (nh : ¬ c.p ∣ 2*h+1) :
    ‖cc K h + dd K h‖ = 1 := by
  have e : cc K h + dd K h = ((2*h+1:ℕ):K)/8 := by
    unfold cc dd
    push_cast
    ring
  rw [e,norm_div,natResidue c _ nh,den8 c,div_one]

end CubicHeat.Mid
end
section

/-! Close both midpoint rows by the common location transfer. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Kind} [IsUltrametricDist K]

/-- In the first row the two inverse P terms reinforce. -/
lemma reciprocalSum (a b : Point f) (w : Weights c) :
    ‖c.u*(shift w .qOne a+shift w .qOne b)‖ = 1 := by
  have two := unitNe c.two
  have hh : ‖a.H+b.H‖ = 1 := by
    apply closeUnit (show ‖(-1:K)‖ = 1 by simp) (c.small (by decide : 0 < 3))
    convert addBound a.Hnear b.Hnear using 2
    field_simp
    ring
  have pa := pNe a
  have pb := pNe b
  have hu := c.une
  have e : c.u*(shift w .qOne a+shift w .qOne b) = w.B*(a.H+b.H)/(a.H*b.H) := by
    simp only [shift,mid,Point.H]
    field_simp
    ring
  rw [e,norm_div,unitStrip w.bu,hh,norm_mul,a.Hunit,b.Hunit,one_mul,div_one]

lemma quotientNear (a : Point f) : Near c (a.z/a.H) (-2*a.z) := by
  have u := unitNe a.Hunit
  have two := unitNe c.two
  have i : ‖2*a.z/a.H‖ ≤ 1 := by
    rw [norm_div,a.Hunit,div_one,unitStrip c.two]
    exact a.zInt
  unfold Near
  convert leftBound i a.Hnear using 2
  field_simp
  ring

/-- Signed expansion, before the transfer forces the left side small. -/
theorem signedShift (w : Weights c) (a b : Point f) :
    ‖(shift w .oneQ a+shift w .oneQ b) -
      c.u * (w.B * (-2 * (2 * (f.C-mu a b))))‖ ≤ c.q^4 := by
  have pa := pNe a
  have pb := pNe b
  have hu := c.une
  have eq : (shift w .oneQ a+shift w .oneQ b)/c.u =
      w.B*(a.z/a.H+b.z/b.H) := by
    simp only [shift,mid,Point.H,Point.z]
    field_simp
  have j := (quotientNear a).add (quotientNear b)
  rw [← mul_add] at j
  have l : Near c (a.z+b.z) (2*(f.C-mu a b)) := zSum a b
  have t := l.scale (show ‖(-2:K)‖ ≤ 1 by rw [norm_neg,c.two])
  have e : Near c (a.z/a.H+b.z/b.H) (-2*(2*(f.C-mu a b))) := by
    unfold Near at j t ⊢
    simpa only [sub_add_sub_cancel] using addBound j t
  have d := e.scale w.bu.le
  rw [Near,← eq] at d
  rw [show 4=1+3 by decide,pow_add,pow_one]
  have g := mul_le_mul_of_nonneg_left d c.pos.le
  rwa [← c.uNorm,← norm_mul,mul_sub,mul_div_cancel₀ _ hu,c.uNorm] at g

/-- With (6) and nonresonance the second sum has exact order one. -/
theorem secondSize (w : Weights c) (unit : ‖mu a b-f.C‖ = 1) :
    ‖shift w .oneQ a+shift w .oneQ b‖ = c.q := by
  have z := signedShift w a b
  have size : ‖c.u * (w.B * (-2 * (2 * (f.C-mu a b))))‖ = c.q := by
    rw [norm_mul,c.uNorm,unitStrip w.bu,norm_mul,norm_neg,c.two,one_mul,
      unitStrip c.two,norm_sub_rev,unit,mul_one]
  let m := c.u * (w.B * (-2 * (2 * (f.C-mu a b))))
  have unitm : ‖m/c.u‖ = 1 := by rw [norm_div,size,c.uNorm,div_self c.pos.ne']
  have fact : ‖(shift w .oneQ a+shift w .oneQ b)/c.u‖ = 1 := by
    apply closeUnit unitm (c.small (by decide : 0 < 3))
    rw [← sub_div,norm_div,c.uNorm,div_le_iff₀ c.pos,← pow_succ]
    exact z
  rwa [norm_div,c.uNorm,div_eq_iff c.pos.ne',one_mul] at fact

theorem noFirst [CharZero K] (s : Pair w a b)
    (ea : Lifted w .qOne a x y) (eb : Lifted w .qOne b u v) : False := by
  have hp := c.large
  have z := shiftSum ea eb (firstSum w (firstEquation s (ea.dividedPsi eb s)))
  have l := leftBound (c.uNorm.trans_le c.lt.le) z
  rw [reciprocalSum] at l
  exact (c.small (by omega : 0 < c.p-2)).not_ge l

theorem noSecond (s : Pair w a b)
    (ea : Lifted w .oneQ a x y) (eb : Lifted w .oneQ b u v)
    (avoid : ‖f.C+w.d‖ = 1) : False := by
  have e := secondEquation s (ea.dividedPsi eb s)
  have hp := c.large
  have h := shiftSum ea eb (secondSum w avoid e)
  rw [secondSize w (secondUnits w avoid e).2] at h
  have strict : c.q^(c.p-2) < c.q := by simpa using decrease c (by omega : 1 < c.p-2)
  exact strict.not_ge h


omit [IsUltrametricDist K] in
lemma unscale (a b : Point f) : c.u^2 * mu a b = (a.x+b.x)/2 := by
  have hu := c.une
  unfold mu Point.t
  rw [← add_div,← mul_div_assoc,mul_div_cancel₀ _ (pow_ne_zero _ hu)]

omit [IsUltrametricDist K] in
lemma costFive (small : ‖x‖ ≤ c.q^3) : ‖c.u^2*x‖ ≤ c.q^5 := by
  rw [norm_mul,norm_pow,c.uNorm,show 5=2+3 by decide,pow_add]
  exact mul_le_mul_of_nonneg_left small (pow_pos c.pos _).le

theorem firstMidpoint [CharZero K] (s : Pair w a b) (e : ‖Dpsi w .qOne a b‖ ≤ c.q^3) :
    ‖(a.x+b.x)/2 - (w.A/(4*w.B^2)-w.d)*c.u^2‖ ≤ c.q^5 := by
  have nb := unitNe w.bu
  rw [← unscale a b, norm_sub_rev,← unitStrip w.sqUnit]
  convert costFive (firstEquation s e) using 2
  field_simp
  ring

theorem equationSix (s : Pair w a b) (e : ‖Dpsi w .oneQ a b‖ ≤ c.q^3) :
    ‖(w.A+w.B^2)*((a.x+b.x)/2)+(w.A*w.d-w.B^2*f.C)*c.u^2‖ ≤ c.q^5 := by
  rw [← unscale a b]
  convert costFive (secondEquation s e) using 2
  ring

end CubicHeat.Mid
end
section

/-! Discharge the abstract data directly from the two contact rows. -/
namespace CubicHeat.Mid
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}

variable {π : K} [CharZero K] [IsUltrametricDist K]

noncomputable def ratios (hh : h < c.p) : Weights c :=
  ⟨ratio c h 0,ratio c h 1,dd K h,ratioMem c h _,ratioMem c h _,ddMem c h,
    ratioUnit hh _,ratioUnit hh _,ddBound c h⟩

def which (p : ℕ) : Kind := if p%3=1 then .qOne else .oneQ

omit [CharZero K] [IsUltrametricDist K] in
lemma pOrder (c : Chart K) (h : ℕ) (q : (h+2*c.p)%3 = 0) :
    order c h 2 = 0 ∧
    ((c.p%3 = 1 ∧ order c h 0 = 1 ∧ order c h 1 = 2) ∨
     (c.p%3 ≠ 1 ∧ order c h 0 = 2 ∧ order c h 1 = 1)) := by
  have hp := c.large
  have ne : c.p%3 ≠ 0 := by
    intro e
    have v := (Nat.dvd_prime c.prime).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  change slot c.p h 2 = 0 ∧
    ((c.p%3 = 1 ∧ slot c.p h 0 = 1 ∧ slot c.p h 1 = 2) ∨
     (c.p%3 ≠ 1 ∧ slot c.p h 0 = 2 ∧ slot c.p h 1 = 1))
  refine ⟨Fin.ext q, ?_⟩
  by_cases one : c.p%3=1
  · left
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=1
      omega
    · change (h+1*c.p)%3=2
      omega
  · right
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=2
      omega
    · change (h+1*c.p)%3=1
      omega

lemma actualSlots (hh : h < c.p) (sc : ‖π‖ = c.q^c.p) (hx : ‖x‖ ≤ c.q^2)
    (q : (h+2*c.p)%3 = 0) :
    slotD c h x c.u 0 = top (which c.p) (mkPoint hh sc hx) ∧
    slotD c h x c.u 1 = mid (which c.p) (mkPoint hh sc hx) ∧
    slotD c h x c.u 2 = (mkPoint hh sc hx).P := by
  obtain ⟨e,z⟩ := pOrder c h q
  unfold slotD
  rcases z with ⟨t,i,j⟩ | ⟨t,i,j⟩
  · rw [i,j,e,which,ite_eq_left t]
    exact ⟨rfl,rfl,rfl⟩
  · rw [i,j,e,which,ite_eq_right t]
    exact ⟨rfl,rfl,rfl⟩

theorem actualLift (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (sc : ‖π‖ = c.q^c.p) (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 0)
    (hx : ‖x‖ ≤ c.q^2) (ea : ContactAt c h k x c.u)
    (rep : Reps c (loc c x π) (heat c c.u π) u v) :
    Lifted (ratios hh) (which c.p) (mkPoint hh sc hx) u v := by
  have win : Window c h k x c.u π := ⟨hh,lo,hi,hx,c.uNorm.le,sc⟩
  have g := win.rows (divided hh) ea (equationTwo win cube)
  obtain ⟨i,j,l⟩ := actualSlots hh sc hx q
  rw [i,j,l] at g
  exact fromRows (w:=ratios hh) (r:=which c.p) (a:=mkPoint hh sc hx) g lo hi rep

theorem actualPair (hh : h < c.p) (sc : ‖π‖ = c.q^c.p)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖) :
    Pair (ratios hh) (mkPoint hh sc hx) (mkPoint hh sc hy) := by
  have ne := sub_ne_zero.mp (norm_pos_iff.mp ((pow_pos c.pos 4).trans gap))
  have d := differences hh c.uNorm.le hx hy ne
  refine ⟨gap,?_,d.dq⟩
  have j := unscale (mkPoint hh sc hx) (mkPoint hh sc hy)
  apply le_of_mul_le_mul_left _ (pow_pos c.pos 2)
  rw [← pow_add,← c.uNorm,← norm_pow,← norm_mul,mul_sub,dp,
    mul_div_cancel₀ _ (pow_ne_zero 2 c.une),mul_add,j,mul_comm (c.u^2) (ratios hh).d]
  rw [c.uNorm]
  exact d.dp

/-- Critical heat: both P-denominator permutations, with no first-row
nonresonance requirement. The two unramified witnesses may differ. -/
theorem noPPair (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (sc : ‖π‖ = c.q^c.p) (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 0)
    (nh : c.p%3 ≠ 1 → ¬ c.p ∣ 2*h+1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False := by
  obtain ⟨_,_,ra⟩ := ra
  obtain ⟨_,_,rb⟩ := rb
  have l := actualLift hh lo hi sc cube q hx ea ra
  have r := actualLift hh lo hi sc cube q hy eb rb
  have s := actualPair hh sc hx hy gap
  by_cases one : c.p%3 = 1
  · rw [which,ite_eq_left one] at l r
    exact noFirst s l r
  · rw [which,ite_eq_right one] at l r
    exact noSecond s l r (nonresonance c (nh one))


omit [CharZero K] [IsUltrametricDist K] in
lemma scaleOfCube (cube : π^3 = (c.p:K)) : ‖π‖ = c.q^c.p := by
  have g : ‖π‖^3 = (c.q^c.p)^3 := by
    rw [← norm_pow,cube,c.charNorm,← pow_mul,Nat.mul_comm]
  exact (pow_left_inj₀ (norm_nonneg _) (pow_pos c.pos _).le (by decide : (3:ℕ) ≠ 0)).mp g

/-- Degree form: a cube root fixes its scale, and a prime avoiding
2n+1 automatically avoids the second-row resonance. -/
theorem noPPairDegree (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 0)
    (nh : ¬ c.p ∣ 2*(k*c.p+h)+1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False := by
  apply noPPair hh lo hi (scaleOfCube cube) cube q _ hx hy gap ea eb ra rb
  intro _ bad
  apply nh
  rw [show 2*(k*c.p+h)+1 = 2*k*c.p+(2*h+1) by ring]
  exact dvd_add (dvd_mul_left _ _) bad

end CubicHeat.Mid
end
section

/-! The two rows with W=1 at critical heat. Track the full orders
2p and 3p in (5), with separate representatives at each point. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}

inductive Shape where
  | qp
  | pq

noncomputable def first (r : Shape) (a : Point f) :=
  match r with | .qp => a.Q | .pq => a.P

noncomputable def middle (r : Shape) (a : Point f) :=
  match r with | .qp => a.P | .pq => a.Q

noncomputable def R (w : Weights c) (r : Shape) (a : Point f) :=
  w.B * middle r a

noncomputable def phi (w : Weights c) (r : Shape) (a : Point f) :=
  2 * (w.A * first r a) - (R w r a)^2

noncomputable def Dphi (w : Weights c) (r : Shape) (a b : Point f) :=
  (phi w r a - phi w r b)/(a.x-b.x)

structure AtOne (w : Weights c) (r : Shape) (a : Point f) (X V : K) : Prop where
  rep : Reps c a.Y f.V X V
  integral : ‖phi w r a‖ ≤ 1
  loc : ‖a.Y - (X + f.pi*R w r a)‖ ≤ c.q^(2*c.p)
  heat : ‖f.V - (V + f.pi^2*phi w r a)‖ ≤ c.q^(3*c.p)

variable {w : Weights c} {r : Shape} [IsUltrametricDist K]

theorem atOneOfRows {m : K}
    (g : Rows k a.Y f.V f.pi (w.A*first r a) (w.B*middle r a) 1 m)
    (lo : 2 ≤ k) (hi : k < c.p) (rep : Reps c a.Y f.V x y) :
    AtOne w r a x y := by
  have e := fiveForReps g lo hi (by rw [cubeNorm,c.charNorm])
    (by rw [norm_one]; exact g.small) rep
  have el := e.loc
  have eh := e.heat
  simp only [div_one,Rows.rad,norm_one,f.piNorm,← pow_mul] at el eh
  rw [Nat.mul_comm c.p 2] at el
  rw [Nat.mul_comm c.p 3] at eh
  exact ⟨rep,subBound (leftBound c.two.le g.ia) (powBound g.ib 2),el,eh⟩

namespace AtOne

lemma nearHeat (z : AtOne w r a x y) : ‖f.V-y‖ ≤ c.q^(2*c.p) := by
  have e : ‖f.pi^2 * phi w r a‖ ≤ c.q^(2*c.p) := by
    rw [norm_mul,norm_pow,f.piNorm,← pow_mul,Nat.mul_comm c.p 2]
    exact mul_le_of_le_one_right (pow_pos c.pos _).le z.integral
  convert addBound (z.heat.trans (c.drop (by omega : 2*c.p ≤ 3*c.p))) e using 2
  ring

lemma unitHeat (z : AtOne w r a x y) : ‖y‖ = 1 :=
  closeNorm (z.rep.hy.trans_eq f.normV.symm) |>.trans f.normV

theorem commonHeat (ea : AtOne w r a x y) (eb : AtOne w r b u v) :
    ‖phi w r a - phi w r b‖ ≤ c.q^c.p := by
  have hv : ‖y-v‖ < 1 := by
    have m := (IsUltrametricDist.norm_add_le_max (y-f.V) (f.V-v)).trans_lt
      (max_lt ea.rep.hy (by rw [norm_sub_rev]; exact eb.rep.hy))
    rwa [sub_add_sub_cancel] at m
  have g := c.gap _ (c.U.sub_mem ea.rep.my eb.rep.my) hv
  rw [c.charNorm] at g
  have d : ‖f.pi^2*(phi w r a - phi w r b)‖ ≤ c.q^(3*c.p) := by
    convert subBound (subBound eb.heat ea.heat) g using 2
    ring
  rw [norm_mul,norm_pow,f.piNorm,← pow_mul,show 3*c.p=c.p*2+c.p by omega,
    pow_add] at d
  exact le_of_mul_le_mul_left d (pow_pos c.pos _)

lemma dividedHeat (ea : AtOne w r a x y) (eb : AtOne w r b u v)
    (s : Pair w a b) : ‖Dphi w r a b‖ ≤ c.q^5 := by
  have hp := c.large
  rw [Dphi,norm_div,div_le_iff₀ (norm_pos_iff.mpr s.ne)]
  exact (ea.commonHeat eb).trans ((c.drop (by omega : 5+4 ≤ c.p)).trans
    (by rw [pow_add]; exact mul_le_mul_of_nonneg_left s.gap.le (pow_pos c.pos _).le))

end AtOne

end CubicHeat.Flat
end
section

/-! Keep the entire unit-denominator radius. Only the first heat
representative is used for the location comparison. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Shape} [IsUltrametricDist K]

theorem locationSum (ea : AtOne w r a x y) (eb : AtOne w r b u v)
    (s : RationalSum a b) : ‖R w r a + R w r b‖ ≤ c.q^c.p := by
  obtain ⟨L,mem,li,rel⟩ := s
  have hp := c.large
  have p := (powerSum li rel).trans (c.drop (by omega : 2*c.p ≤ 3*c.p))
  have vs := leftBound (powBound li c.p) (sqChange f.normV ea.unitHeat ea.nearHeat)
  have anchor : ‖(a.Y+b.Y)-L^c.p*y^2‖ ≤ c.q^(2*c.p) := by
    convert addBound p vs using 2
    ring
  have pos : ‖x+u-L^c.p*y^2‖ < 1 := by
    have r₁ := (IsUltrametricDist.norm_add_le_max (x-a.Y) (u-b.Y)).trans_lt
      (max_lt ea.rep.hx eb.rep.hx)
    have r₂ := anchor.trans_lt (c.small (by omega))
    have e : x+u-L^c.p*y^2 = ((x-a.Y)+(u-b.Y)) + ((a.Y+b.Y)-L^c.p*y^2) := by ring
    rw [e]
    exact (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt r₁ r₂)
  have z := c.gap _ (c.U.sub_mem (c.U.add_mem ea.rep.mx eb.rep.mx)
    (c.U.mul_mem (c.U.pow_mem mem c.p) (c.U.pow_mem ea.rep.my 2))) pos
  rw [c.charNorm] at z
  have fine : ‖(a.Y+b.Y)-(x+u)‖ ≤ c.q^(2*c.p) := by
    convert subBound anchor (z.trans (c.drop (by omega : 2*c.p ≤ 3*c.p))) using 2
    ring
  have g : ‖f.pi*(R w r a+R w r b)‖ ≤ c.q^(2*c.p) := by
    convert subBound fine (addBound ea.loc eb.loc) using 2
    ring
  rw [norm_mul,f.piNorm,two_mul,pow_add] at g
  exact le_of_mul_le_mul_left g (pow_pos c.pos _)

end CubicHeat.Flat
end
section

/-! Differentiate neither error term. Clear the actual differences
and then use L7's bounds through Mid.Pair. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Shape} [IsUltrametricDist K]

omit [IsUltrametricDist K] in
lemma qpIdentity (s : Pair w a b) :
    Dphi w .qp a b =
      2*w.A*dq a b - w.B^2*(a.P+b.P)*(c.u^2*dp a b) := by
  have h := s.ne
  have u := c.une
  simp only [Dphi,phi,R,first,middle,dq,dp]
  field_simp
  ring

theorem qpUnit (s : Pair w a b) : ‖Dphi w .qp a b‖ = 1 := by
  have j : ‖2*w.A*dq a b‖ = 1 := by
    rw [unitStrip (show ‖2*w.A‖ = 1 by rw [unitStrip c.two,w.au]),s.dqUnit]
  apply closeUnit j (c.small (by decide : 0 < 3))
  rw [qpIdentity s,sub_right_comm,sub_self,zero_sub,norm_neg,mul_assoc,unitStrip w.sqUnit]
  have l := addBound a.Pnorm.le b.Pnorm.le
  have t : ‖c.u^2*dp a b‖ ≤ c.q^2 := by
    rw [norm_mul,norm_pow,c.uNorm]
    exact mul_le_of_le_one_right (pow_pos c.pos _).le s.dpInt
  rw [norm_mul,show 3=1+2 by decide,pow_add,pow_one]
  exact mul_le_mul l t (norm_nonneg _) c.pos.le

omit [IsUltrametricDist K] in
lemma pqIdentity (s : Pair w a b) :
    Dphi w .pq a b / c.u^2 =
      2*w.A*dp a b - w.B^2*(dq a b*(a.z+b.z)) := by
  have h := s.ne
  have u := c.une
  simp only [Dphi,phi,R,first,middle,dq,dp,Point.z]
  field_simp
  ring

/-- Normalized third midpoint equation. -/
theorem pqMid (s : Pair w a b) (e : ‖Dphi w .pq a b‖ ≤ c.q^5) :
    ‖(w.A-w.B^2)*mu a b + (w.A*w.d+w.B^2*f.C)‖ ≤ c.q^3 := by
  have p : Near c (dp a b) (mu a b+w.d) := s.p
  have q : Near c (dq a b) (-1) := s.q
  have z : Near c (a.z+b.z) (2*(f.C-mu a b)) := zSum a b
  have t := (q.mul z s.dqUnit.le (leftBound c.two.le (subBound f.Cint (muInt a b)))).scale
    w.sqUnit.le
  have m := p.scale (leftBound c.two.le w.au.le)
  have l : ‖Dphi w .pq a b/c.u^2‖ ≤ c.q^3 := by
    rw [norm_div,norm_pow,c.uNorm,div_le_iff₀ (pow_pos c.pos _),← pow_add]
    exact e
  rw [pqIdentity s] at l
  rw [← unitStrip c.two]
  convert (m.sub t).small l using 2
  ring

/-- Section 6, third row in the original coordinates. -/
theorem thirdMidpoint (s : Pair w a b) (e : ‖Dphi w .pq a b‖ ≤ c.q^5) :
    ‖(w.A-w.B^2)*((a.x+b.x)/2)+(w.A*w.d+w.B^2*f.C)*c.u^2‖ ≤ c.q^5 := by
  rw [← unscale a b]
  convert costFive (pqMid s e) using 2
  ring

end CubicHeat.Flat
end
section

/-! Only the first weight is negated: the product argument is the
one from L8, with no division by A-B^2 until its norm is proved. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {w : Weights c} {r : Shape} [IsUltrametricDist K]

noncomputable def flipA (w : Weights c) : Weights c :=
  ⟨-w.A,w.B,w.d,c.U.neg_mem w.am,w.bm,w.dm,by rw [norm_neg,w.au],w.bu,w.di⟩

theorem thirdSolve (w : Weights c) (avoid : ‖f.C+w.d‖ = 1)
    (e : ‖(w.A-w.B^2)*mu a b + (w.A*w.d+w.B^2*f.C)‖ ≤ c.q^3) :
    ‖w.A-w.B^2‖ = 1 ∧ ‖mu a b-f.C‖ = 1 ∧ RationalSum a b := by
  have neg : ‖((flipA w).A+(flipA w).B^2)*mu a b +
      ((flipA w).A*(flipA w).d-(flipA w).B^2*f.C)‖ ≤ c.q^3 := by
    change ‖(-w.A+w.B^2)*mu a b + (-w.A*w.d-w.B^2*f.C)‖ ≤ c.q^3
    rw [show (-w.A+w.B^2)*mu a b + (-w.A*w.d-w.B^2*f.C) =
      -((w.A-w.B^2)*mu a b + (w.A*w.d+w.B^2*f.C)) by ring,norm_neg]
    exact e
  obtain ⟨den,dist⟩ := secondUnits (flipA w) avoid neg
  refine ⟨?_,dist,secondSum (flipA w) avoid neg⟩
  rw [← norm_neg,neg_sub,sub_eq_neg_add]
  exact den

theorem thirdSize (w : Weights c) (unit : ‖mu a b-f.C‖ = 1) :
    ‖R w .pq a + R w .pq b‖ = c.q^2 := by
  have v : ‖2*(f.C-mu a b)‖ = 1 := by rw [unitStrip c.two,norm_sub_rev,unit]
  have z := closeUnit v (c.small (by decide : 0 < 3)) (zSum a b)
  rw [Point.z,Point.z,← add_div,norm_div,norm_pow,c.uNorm,
    div_eq_iff (pow_pos c.pos 2).ne',one_mul] at z
  change ‖w.B*a.Q+w.B*b.Q‖ = c.q^2
  rwa [← mul_add,unitStrip w.bu]

/-- W=1, (I,J)=(Q,P). The derivative is a unit before any midpoint step. -/
theorem noQP (s : Pair w a b)
    (ea : AtOne w .qp a x y) (eb : AtOne w .qp b u v) : False := by
  have h := ea.dividedHeat eb s
  rw [qpUnit s] at h
  exact (c.small (by decide : 0 < 5)).not_ge h

/-- W=1, (I,J)=(P,Q). The location sum cannot have both orders 2 and >=p. -/
theorem noPQ (s : Pair w a b)
    (ea : AtOne w .pq a x y) (eb : AtOne w .pq b u v)
    (avoid : ‖f.C+w.d‖ = 1) : False := by
  have hp := c.large
  obtain ⟨_,dist,rat⟩ := thirdSolve w avoid (pqMid s (ea.dividedHeat eb s))
  have h := locationSum ea eb rat
  rw [thirdSize w dist] at h
  exact (decrease c (by omega : 2 < c.p)).not_ge h

end CubicHeat.Flat
end
section

/-! Pin the row from h and p and recover (5) from actual contacts. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {π : K} [CharZero K] [IsUltrametricDist K]

def oneShape (p : ℕ) : Shape := if p%3=1 then .pq else .qp

omit [CharZero K] [IsUltrametricDist K] in
lemma oneOrder (c : Chart K) (h : ℕ) (q : (h+2*c.p)%3 = 2) :
    order c h 2 = 2 ∧
    ((c.p%3 = 1 ∧ order c h 0 = 0 ∧ order c h 1 = 1) ∨
     (c.p%3 ≠ 1 ∧ order c h 0 = 1 ∧ order c h 1 = 0)) := by
  have hp := c.large
  have ne : c.p%3 ≠ 0 := by
    intro e
    have v := (Nat.dvd_prime c.prime).mp (Nat.dvd_of_mod_eq_zero e)
    omega
  change slot c.p h 2 = 2 ∧
    ((c.p%3 = 1 ∧ slot c.p h 0 = 0 ∧ slot c.p h 1 = 1) ∨
     (c.p%3 ≠ 1 ∧ slot c.p h 0 = 1 ∧ slot c.p h 1 = 0))
  refine ⟨Fin.ext q, ?_⟩
  by_cases one : c.p%3=1
  · left
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=0
      omega
    · change (h+1*c.p)%3=1
      omega
  · right
    refine ⟨one, Fin.ext ?_, Fin.ext ?_⟩
    · change (h+0*c.p)%3=1
      omega
    · change (h+1*c.p)%3=0
      omega

lemma oneSlots (hh : h < c.p) (sc : ‖π‖ = c.q^c.p) (hx : ‖x‖ ≤ c.q^2)
    (q : (h+2*c.p)%3 = 2) :
    slotD c h x c.u 0 = first (oneShape c.p) (mkPoint hh sc hx) ∧
    slotD c h x c.u 1 = middle (oneShape c.p) (mkPoint hh sc hx) ∧
    slotD c h x c.u 2 = 1 := by
  obtain ⟨e,z⟩ := oneOrder c h q
  unfold slotD
  rcases z with ⟨t,i,j⟩ | ⟨t,i,j⟩
  · rw [i,j,e,oneShape,ite_eq_left t]
    exact ⟨rfl,rfl,rfl⟩
  · rw [i,j,e,oneShape,ite_eq_right t]
    exact ⟨rfl,rfl,rfl⟩

theorem oneLift (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (sc : ‖π‖ = c.q^c.p) (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 2)
    (hx : ‖x‖ ≤ c.q^2) (ea : ContactAt c h k x c.u)
    (rep : Reps c (loc c x π) (heat c c.u π) u v) :
    AtOne (ratios hh) (oneShape c.p) (mkPoint hh sc hx) u v := by
  have win : Window c h k x c.u π := ⟨hh,lo,hi,hx,c.uNorm.le,sc⟩
  have g := win.rows (divided hh) ea (equationTwo win cube)
  obtain ⟨i,j,l⟩ := oneSlots hh sc hx q
  rw [i,j,l] at g
  exact atOneOfRows (w:=ratios hh) (r:=oneShape c.p) (a:=mkPoint hh sc hx) g lo hi rep

/-- The full W=1 case. Only the midpoint row needs nonresonance. -/
theorem noOnePair (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (sc : ‖π‖ = c.q^c.p) (cube : π^3 = (c.p:K)) (q : (h+2*c.p)%3 = 2)
    (nh : c.p%3 = 1 → ¬ c.p ∣ 2*h+1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False := by
  obtain ⟨_,_,ra⟩ := ra
  obtain ⟨_,_,rb⟩ := rb
  have l := oneLift hh lo hi sc cube q hx ea ra
  have r := oneLift hh lo hi sc cube q hy eb rb
  have s := actualPair hh sc hx hy gap
  by_cases one : c.p%3 = 1
  · rw [oneShape,ite_eq_left one] at l r
    exact noPQ s l r (nonresonance c (nh one))
  · rw [oneShape,ite_eq_right one] at l r
    exact noQP s l r

end CubicHeat.Flat
end
section

/-! Dispatch all six critical-heat cases. The first theorem accepts
local witnesses; the degree version derives them from residue coverage. -/
namespace CubicHeat.Flat
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid
variable {K : Type*} [NormedField K] {c : Chart K} {f : Frame c}
variable {a b : Point f} {h k : ℕ} {x y u v : K}
variable {π : K} [IsUltrametricDist K]

/-- Specialize the auxiliary coefficients for L7. All other chart data
are unchanged. In particular loc, heat and ContactAt are unchanged. -/
noncomputable def withRatios (hh : h < c.p) : Chart K :=
  { c with
    α := ratio c h 0
    β := ratio c h 1
    memα := ratioMem c h _
    memβ := ratioMem c h _
    normα := ratioUnit hh _
    normβ := ratioUnit hh _ }

lemma sameReps (hh : h < c.p) (r : ∃ X Y, Reps c x y X Y) :
    ∃ X Y, Reps (withRatios hh) x y X Y := by
  obtain ⟨X,Y,t⟩ := r
  exact ⟨X,Y,t.mx,t.my,t.hx,t.hy⟩

variable [CharZero K]

lemma qPair (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K))
    (q : (h+2*c.p)%3 = 1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False := by
  exact noQPair (c:=withRatios hh) (h:=h) (k:=k) (x:=x) (y:=y) (π:=π)
    hh lo hi (scaleOfCube cube) cube q rfl rfl hx hy gap ea eb
    (sameReps hh ra) (sameReps hh rb)

/-- No choice of column order, coefficient ratios, heat lifts or midpoint
is required. The only extra local data are residue representatives. -/
theorem allSix (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K))
    (nh : ¬ c.p ∣ 2*(k*c.p+h)+1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (gap : c.q^4 < ‖x-y‖)
    (ea : ContactAt c h k x c.u) (eb : ContactAt c h k y c.u)
    (ra : ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y)
    (rb : ∃ X Y, Reps c (loc c y π) (heat c c.u π) X Y) : False := by
  have sc := scaleOfCube cube
  have ok : ¬ c.p ∣ 2*h+1 := by
    intro bad
    apply nh
    rw [show 2*(k*c.p+h)+1 = 2*k*c.p+(2*h+1) by ring]
    exact dvd_add (dvd_mul_left _ _) bad
  have cases3 : (h+2*c.p)%3 = 0 ∨ (h+2*c.p)%3 = 1 ∨ (h+2*c.p)%3 = 2 := by omega
  rcases cases3 with q | q | q
  · exact noPPair hh lo hi sc cube q (fun _ => ok) hx hy gap ea eb ra rb
  · exact qPair hh lo hi cube q hx hy gap ea eb ra rb
  · exact noOnePair hh lo hi sc cube q (fun _ => ok) hx hy gap ea eb ra rb

omit [CharZero K] [IsUltrametricDist K] in
lemma fromCoverage (win : Window c h k x c.u π)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1) :
    ∃ X Y, Reps c (loc c x π) (heat c c.u π) X Y := by
  obtain ⟨X,mX,dX⟩ := cover _ win.xBound
  obtain ⟨Y,mY,dY⟩ := cover _ win.uBound
  exact ⟨X,Y,mX,mY,dX,dY⟩

/-- Actual degree n. If U covers the residue field, two small contacts
at critical heat must have gap of order at least four. -/
theorem criticalGap (n : ℕ) (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*n+1)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2)
    (ex : value n x c.u = 0 ∧ slope n x c.u = 0)
    (ey : value n y c.u = 0 ∧ slope n y c.u = 0) :
    ‖x-y‖ ≤ c.q^4 := by
  have hh := Nat.mod_lt n c.prime.pos
  have dec : n/c.p*c.p+n%c.p = n := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have win {t : K} (ht : ‖t‖ ≤ c.q^2) : Window c (n%c.p) (n/c.p) t c.u π :=
    ⟨hh,lo,hi,ht,c.uNorm.le,scaleOfCube cube⟩
  apply le_of_not_gt
  intro gap
  refine allSix hh lo hi cube ?_ hx hy gap ?_ ?_
    (fromCoverage (win hx) cover) (fromCoverage (win hy) cover)
  · rwa [dec]
  · rwa [ContactAt,dec]
  · rwa [ContactAt,dec]

end CubicHeat.Flat
end
section

/-! Multiplicative form of equation (1), including zero heat.
No real powers, division by u or rounding of fractional orders. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}

/-- The gap bound supplied by the local input v(x-y) <= 1/(p-1). -/
def Gap (c : Chart K) (x y : K) : Prop :=
  ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1)

/-- Equivalent to t >= (1-2/(p-1))/p at nonzero heat. -/
def Target (c : Chart K) (u : K) : Prop :=
  ‖u‖^(c.p*(c.p-1)) ≤ ‖(c.p:K)‖^(c.p-3)

lemma primePos (c : Chart K) : 0 < ‖(c.p:K)‖ := by
  rw [c.charNorm]
  exact pow_pos c.pos _

lemma primeSmall (c : Chart K) : ‖(c.p:K)‖ < 1 := by
  have hp := c.large
  rw [c.charNorm]
  exact c.small (by omega)

lemma Gap.strict (g : Gap c x y) : c.q^4 < ‖x-y‖ := by
  have hp := c.large
  by_contra! le
  have b := pow_le_pow_left₀ (norm_nonneg _) le (c.p-1)
  rw [← pow_mul] at b
  unfold Gap at g
  rw [c.charNorm] at g
  exact (decrease c (by omega : 3*c.p < 4*(c.p-1))).not_ge (g.trans b)

lemma Gap.ne (g : Gap c x y) : x ≠ y :=
  sub_ne_zero.mp (norm_pos_iff.mp ((pow_pos c.pos 4).trans g.strict))

/-- W=P gives the stronger denominator p+2. -/
lemma targetOfP (hu : ‖u‖ ≤ 1) (step : ‖u‖^(c.p+2) ≤ ‖(c.p:K)‖) :
    Target c u := by
  have hp := c.large
  have e : (c.p+2)*(c.p-3) ≤ c.p*(c.p-1) := by
    rw [Nat.add_mul,show c.p-1 = c.p-3+2 by omega,Nat.mul_add]
    omega
  have b := pow_le_pow_left₀ (pow_nonneg (norm_nonneg _) _) step (c.p-3)
  rw [← pow_mul] at b
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu e).trans b

/-- W=1 or deep heat. -/
lemma targetOfOne (hu : ‖u‖ ≤ 1) (step : ‖u‖^c.p ≤ ‖(c.p:K)‖) :
    Target c u := by
  apply targetOfP hu
  exact (pow_le_pow_of_le_one (norm_nonneg _) hu (by omega : c.p ≤ c.p+2)).trans step

lemma deepPower (deep : ‖u‖ ≤ c.q^4) : ‖u‖^c.p ≤ ‖(c.p:K)‖ := by
  rw [c.charNorm]
  have b := pow_le_pow_left₀ (norm_nonneg _) deep c.p
  rw [← pow_mul] at b
  exact b.trans (c.drop (by omega))

/-- W=Q. Pay the exact gap penalty twice on the same location. -/
lemma targetOfQ {z : K} (g : Gap c x y) (large : ‖x-y‖ ≤ ‖z‖)
    (step : ‖u‖^c.p * ‖z‖^2 ≤ ‖(c.p:K)‖) : Target c u := by
  have hp := c.large
  have kz : ‖(c.p:K)‖ ≤ ‖z‖^(c.p-1) :=
    le_trans g (pow_le_pow_left₀ (norm_nonneg _) large _)
  have b := pow_le_pow_left₀ (norm_nonneg _) kz 2
  rw [← pow_mul,Nat.mul_comm (c.p-1) 2,pow_mul] at b
  unfold Target
  apply le_of_mul_le_mul_right _ (pow_pos (primePos c) 2)
  rw [← pow_add,show c.p-3+2=c.p-1 by omega,pow_mul]
  refine (mul_le_mul_of_nonneg_left b (by positivity)).trans ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (by positivity) step _

end CubicHeat.Band
end
section

/-! Strict heat. Use zero itself as heat representative.
Only the branch norm(pi) < norm(W) ever divides by W. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}
variable {A B D m : K} [IsUltrametricDist K]

omit [IsUltrametricDist K] in
lemma heatSmall (sc : ‖π‖ = c.q^c.p) (hu : ‖u‖ < c.q) :
    ‖heat c u π‖ < 1 := by
  rw [heat,norm_div,norm_neg,norm_pow,sc,div_lt_one (pow_pos c.pos _)]
  exact pow_lt_pow_left₀ hu (norm_nonneg _) c.prime.ne_zero

lemma scaledCorrection (g : Rows k x y π A B D m) (ok : ‖π‖ < ‖D‖) :
    ‖π^2*(2*A/D - (B/D)^2)‖ ≤ (Rows.rad π D)^2 := by
  have pos := g.pos.trans ok
  have ne := norm_pos_iff.mp pos
  have id : D^2 * (2*A/D - (B/D)^2) = 2*A*D - B^2 := by
    field_simp
  have step : ‖2*A*D - B^2‖ ≤ 1 := by
    have two : ‖(2:K)‖ ≤ 1 := by
      simpa using IsUltrametricDist.norm_natCast_le_one K 2
    exact subBound (leftBound (leftBound two g.ia) g.iw) (powBound g.ib _)
  rw [← id,norm_mul,norm_pow] at step
  rw [Rows.rad,div_pow ‖π‖ ‖D‖,norm_mul,norm_pow]
  rw [le_div_iff₀ (pow_pos pos 2),mul_assoc,mul_comm _ (‖D‖^2)]
  exact mul_le_of_le_one_right (sq_nonneg _) step

/-- The O(rad^3) error and the leading term are both at most rad^2. -/
theorem controlledHeat (g : Rows k x y π A B D m)
    (lo : 2 ≤ k) (hi : k < c.p) (cube : π^3 = (c.p:K)) (ok : ‖π‖ < ‖D‖)
    (rep : ∃ z ∈ c.U, ‖z-x‖ < 1) (small : ‖y‖ < 1) :
    ‖y‖ ≤ (Rows.rad π D)^2 := by
  obtain ⟨z,mz,near⟩ := rep
  have r : Reps c x y z 0 := ⟨mz,c.U.zero_mem,near,by simpa using small⟩
  have sc : ‖(c.p:K)‖ ≤ ‖π‖^3 := by rw [← cube,norm_pow]
  have l := (fiveForReps g lo hi sc ok r).heat
  rw [zero_add] at l
  have t : (Rows.rad π D)^3 ≤ (Rows.rad π D)^2 := by
    rw [pow_succ]
    exact mul_le_of_le_one_right (sq_nonneg _) (g.radius ok).2.1.le
  simpa only [sub_add_cancel] using addBound (l.trans t) (scaledCorrection g ok)

/-- Division-free heat inequality, also valid at D=0. -/
theorem heatProduct (g : Rows k x (heat c u π) π A B D m)
    (lo : 2 ≤ k) (hi : k < c.p) (cube : π^3 = (c.p:K))
    (rep : ∃ z ∈ c.U, ‖z-x‖ < 1) (hu : ‖u‖ < c.q) :
    ‖u‖^c.p * ‖D‖^2 ≤ ‖(c.p:K)‖ := by
  have h := heatSmall (scaleOfCube cube) hu
  have l : ‖heat c u π‖ * ‖D‖^2 ≤ ‖π‖^2 := by
    rcases lt_or_ge ‖π‖ ‖D‖ with ok | tiny
    · have q := controlledHeat g lo hi cube ok rep h
      rwa [Rows.rad,div_pow,le_div_iff₀ (pow_pos (g.pos.trans ok) 2)] at q
    · exact (mul_le_of_le_one_left (sq_nonneg _) h.le).trans
        (pow_le_pow_left₀ (norm_nonneg _) tiny 2)
  rw [heat,norm_div,norm_neg,norm_pow,div_mul_eq_mul_div,div_le_iff₀ g.pos,← pow_succ,
    ← norm_pow π,cube] at l
  exact l

end CubicHeat.Band
end
section

/-! Choose the third kernel coordinate at the actual degree.
The Q choice is a disjunction, not a claim at both points. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}
variable [CharZero K] [IsUltrametricDist K]

/-- No information about P at the equality endpoint is required. -/
lemma pSize (hh : h < c.p) (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q)
    (shallow : c.q^4 < ‖u‖) : ‖P (basis c h x u)‖ = ‖u‖ := by
  have a := (kernelWeights hh hu).1
  have b := addBound ((a.drop (by decide : 4 ≤ 7)).size hx) ((fourth h hu).size hx)
  have e : ‖P (basis c h x u) - (-(u/2))‖ ≤ c.q^4 := by
    convert b using 2
    simp only [pFun,Pi.sub_apply,testP,Pi.add_apply,Pi.neg_apply,con]
    ring
  have t : ‖-(u/2)‖ = ‖u‖ := by rw [norm_neg,norm_div,c.two,div_one]
  exact (closeNorm (e.trans_lt (shallow.trans_eq t.symm))).trans t

lemma qChoice (hh : h < c.p) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2)
    (hu : ‖u‖ ≤ c.q) (ne : x ≠ y) :
    ‖x-y‖ ≤ ‖Q (basis c h x u)‖ ∨ ‖x-y‖ ≤ ‖Q (basis c h y u)‖ := by
  have e := (differences hh hu hx hy ne).iso
  rw [← e]
  exact le_max_iff.mp (subBound (le_max_left _ _) (le_max_right _ _))

/-- The denominator charge is attached to the same location as the
two vanishing Appell rows, with no assumption on the size of D. -/
theorem slotProduct (win : Window c h k x u π) (cube : π^3 = (c.p:K))
    (hu : ‖u‖ < c.q) (ea : ContactAt c h k x u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) :
    ‖u‖^c.p * ‖slotD c h x u 2‖^2 ≤ ‖(c.p:K)‖ := by
  have g := win.rows (divided win.rem) ea (equationTwo win cube)
  exact heatProduct g win.lo win.hi cube rx hu

/-- Both orders of the first two columns are covered in each alternative. -/
theorem kernelProducts (win : Window c h k x u π) (cube : π^3 = (c.p:K))
    (hu : ‖u‖ < c.q) (ea : ContactAt c h k x u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) :
    (order c h 2 = 0 → ‖u‖^c.p * ‖P (basis c h x u)‖^2 ≤ ‖(c.p:K)‖) ∧
    (order c h 2 = 1 → ‖u‖^c.p * ‖Q (basis c h x u)‖^2 ≤ ‖(c.p:K)‖) ∧
    (order c h 2 = 2 → ‖u‖^c.p ≤ ‖(c.p:K)‖) := by
  have d := slotProduct win cube hu ea rx
  unfold slotD at d
  refine ⟨fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [i] at d
    exact d
  · rw [i] at d
    exact d
  · rw [i] at d
    change ‖u‖^c.p * ‖(1:K)‖^2 ≤ ‖(c.p:K)‖ at d
    simpa using d

end CubicHeat.Band
end
section

/-! Strict heat, including the deep endpoint. This argument needs
no nonresonance condition, and only spatial residue representatives. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}
variable [CharZero K] [IsUltrametricDist K]

theorem pGain (win : Window c h k x u π) (cube : π^3 = (c.p:K))
    (hu : ‖u‖ < c.q) (ea : ContactAt c h k x u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) (i : order c h 2 = 0) :
    ‖u‖^(c.p+2) ≤ ‖(c.p:K)‖ := by
  rcases le_or_gt ‖u‖ (c.q^4) with deep | shallow
  · exact (pow_le_pow_of_le_one (norm_nonneg _) (hu.trans c.lt).le
      (by omega : c.p ≤ c.p+2)).trans (deepPower deep)
  · have b := (kernelProducts win cube hu ea rx).1 i
    rwa [pSize win.rem win.xs hu.le shallow,← pow_add] at b

theorem qGain (wx : Window c h k x u π) (wy : Window c h k y u π)
    (cube : π^3 = (c.p:K)) (hu : ‖u‖ < c.q) (g : Gap c x y)
    (ea : ContactAt c h k x u) (eb : ContactAt c h k y u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) (ry : ∃ z ∈ c.U, ‖z-loc c y π‖ < 1)
    (i : order c h 2 = 1) : Target c u := by
  rcases qChoice wx.rem wx.xs wy.xs hu.le g.ne with a | b
  · exact targetOfQ g a ((kernelProducts wx cube hu ea rx).2.1 i)
  · exact targetOfQ g b ((kernelProducts wy cube hu eb ry).2.1 i)

/-- All six strict-heat rows with their exact common gap bound.
There is no hypothesis that t or either location has discrete order. -/
theorem intermediate (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K)) (hu : ‖u‖ < c.q)
    (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (g : Gap c x y)
    (ea : ContactAt c h k x u) (eb : ContactAt c h k y u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) (ry : ∃ z ∈ c.U, ‖z-loc c y π‖ < 1) :
    Target c u := by
  have sc := scaleOfCube cube
  have wx : Window c h k x u π := ⟨hh,lo,hi,hx,hu.le,sc⟩
  have wy : Window c h k y u π := ⟨hh,lo,hi,hy,hu.le,sc⟩
  have tr := (hu.trans c.lt).le
  have cases3 (z : Fin 3) : z = 0 ∨ z = 1 ∨ z = 2 := by
    fin_cases z <;> decide
  rcases cases3 (order c h 2) with i | i | i
  · exact targetOfP tr (pGain wx cube hu ea rx i)
  · exact qGain wx wy cube hu g ea eb rx ry i
  · exact targetOfOne tr ((kernelProducts wx cube hu ea rx).2.2 i)

end CubicHeat.Band
end
section

/-! The field of representatives is unchanged when setting the
chart's auxiliary heat to the actual one at equality. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}

noncomputable def resetHeat (eq : ‖u‖ = c.q) : Chart K :=
  { c with u := u, uNorm := eq }

lemma keepReps (eq : ‖u‖ = c.q) (r : ∃ X Y, Reps c x y X Y) :
    ∃ X Y, Reps (resetHeat eq) x y X Y := by
  obtain ⟨X,Y,t⟩ := r
  exact ⟨X,Y,t.mx,t.my,t.hx,t.hy⟩

variable [CharZero K] [IsUltrametricDist K]

/-- At equality L9 contradicts the strict order-four bound.
The heat u in this statement is independent of the calibration c.u. -/
theorem belowCritical (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*(k*c.p+h)+1)
    (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (g : Gap c x y)
    (ea : ContactAt c h k x u) (eb : ContactAt c h k y u)
    (rx : ∃ X Y, Reps c (loc c x π) (heat c u π) X Y)
    (ry : ∃ X Y, Reps c (loc c y π) (heat c u π) X Y) : ‖u‖ < c.q := by
  apply lt_of_le_of_ne hu
  intro eq
  exact allSix (c:=resetHeat eq) (h:=h) (k:=k) (π:=π) (x:=x) (y:=y)
    hh lo hi cube nh hx hy g.strict ea eb (keepReps eq rx) (keepReps eq ry)

/-- Local form with witnesses just for the two points. -/
theorem localTarget (hh : h < c.p) (lo : 2 ≤ k) (hi : k < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*(k*c.p+h)+1)
    (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2) (g : Gap c x y)
    (ea : ContactAt c h k x u) (eb : ContactAt c h k y u)
    (rx : ∃ X Y, Reps c (loc c x π) (heat c u π) X Y)
    (ry : ∃ X Y, Reps c (loc c y π) (heat c u π) X Y) : Target c u := by
  have lt := belowCritical hh lo hi cube nh hu hx hy g ea eb rx ry
  obtain ⟨X,_,r⟩ := rx
  obtain ⟨Y,_,s⟩ := ry
  exact intermediate hh lo hi cube lt hx hy g ea eb ⟨X,r.mx,r.hx⟩ ⟨Y,s.mx,s.hx⟩

omit [CharZero K] [IsUltrametricDist K] in
lemma representatives (win : Window c h k x u π)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1) :
    ∃ X Y, Reps c (loc c x π) (heat c u π) X Y := by
  obtain ⟨X,mX,dX⟩ := cover _ win.xBound
  obtain ⟨Y,mY,dY⟩ := cover _ win.uBound
  exact ⟨X,Y,mX,mY,dX,dY⟩

/-- Equation (1) without division; also valid at u=0. -/
theorem equationOneNorm (n : ℕ) (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*n+1)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1)
    (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2)
    (g : ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1))
    (ex : value n x u = 0 ∧ slope n x u = 0)
    (ey : value n y u = 0 ∧ slope n y u = 0) :
    ‖u‖^(c.p*(c.p-1)) ≤ ‖(c.p:K)‖^(c.p-3) := by
  have hh := Nat.mod_lt n c.prime.pos
  have dec : n/c.p*c.p+n%c.p = n := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have win {t : K} (ht : ‖t‖ ≤ c.q^2) : Window c (n%c.p) (n/c.p) t u π :=
    ⟨hh,lo,hi,ht,hu,scaleOfCube cube⟩
  refine localTarget hh lo hi cube ?_ hu hx hy g ?_ ?_
    (representatives (win hx) cover) (representatives (win hy) cover)
  · rwa [dec]
  · rwa [ContactAt,dec]
  · rwa [ContactAt,dec]

end CubicHeat.Band
end
section

/-! A literal statement of (1). Use log ratios only for nonzero
arguments; equationOneNorm includes the zero-heat case. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}

/-- Normalized additive order on nonzero elements. No convention
for the order of zero is used in the logarithmic statements. -/
noncomputable def vp (c : Chart K) (x : K) : ℝ :=
  Real.log ‖x‖ / Real.log ‖(c.p:K)‖

lemma logPrime (c : Chart K) : Real.log ‖(c.p:K)‖ < 0 :=
  Real.log_neg (primePos c) (primeSmall c)

lemma vpPrime (c : Chart K) : vp c (c.p:K) = 1 :=
  div_self (logPrime c).ne

lemma lowerIff (c : Chart K) (nx : x ≠ 0) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    (j:ℝ)/(d:ℝ) ≤ vp c x ↔ ‖x‖^d ≤ ‖(c.p:K)‖^j := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [vp,le_div_iff_of_neg (logPrime c),div_mul_eq_mul_div,le_div_iff₀ pos,
    ← Real.log_le_log_iff (pow_pos (norm_pos_iff.mpr nx) d) (pow_pos (primePos c) j),
    Real.log_pow,Real.log_pow,mul_comm (Real.log ‖x‖)]

lemma upperIff (c : Chart K) (nx : x ≠ 0) {d : ℕ} (hd : 0 < d) (j : ℕ) :
    vp c x ≤ (j:ℝ)/(d:ℝ) ↔ ‖(c.p:K)‖^j ≤ ‖x‖^d := by
  have pos : 0 < (d:ℝ) := by exact_mod_cast hd
  rw [vp,div_le_iff_of_neg (logPrime c),div_mul_eq_mul_div,div_le_iff₀ pos,
    ← Real.log_le_log_iff (pow_pos (primePos c) j) (pow_pos (norm_pos_iff.mpr nx) d),
    Real.log_pow,Real.log_pow,mul_comm (Real.log ‖x‖)]

lemma targetIff (c : Chart K) (nu : u ≠ 0) :
    Target c u ↔ (1 - 2/((c.p:ℝ)-1))/(c.p:ℝ) ≤ vp c u := by
  have hp := c.large
  have pos : 0 < c.p*(c.p-1) := Nat.mul_pos c.prime.pos (by omega)
  have ratio : ((c.p-3:ℕ):ℝ)/((c.p*(c.p-1):ℕ):ℝ) =
      (1 - 2/((c.p:ℝ)-1))/(c.p:ℝ) := by
    have a : (1:ℝ) < c.p := by exact_mod_cast c.prime.one_lt
    have b : 0 < (c.p:ℝ) := by exact_mod_cast c.prime.pos
    have d := sub_pos.mpr a
    rw [Nat.cast_mul,Nat.cast_sub (by omega : 3 ≤ c.p),
      Nat.cast_sub (by omega : 1 ≤ c.p),Nat.cast_one,Nat.cast_ofNat]
    field_simp
    ring
  rw [← ratio]
  exact (lowerIff c nu pos (c.p-3)).symm

variable [CharZero K] [IsUltrametricDist K]

/-- Equation (1) at the given heat u. The working size and gap
assumptions are written without a logarithm. -/
theorem equationOne (n : ℕ) (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*n+1)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1)
    (hu : ‖u‖ ≤ c.q) (hx : ‖x‖ ≤ c.q^2) (hy : ‖y‖ ≤ c.q^2)
    (g : ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1))
    (ex : value n x u = 0 ∧ slope n x u = 0)
    (ey : value n y u = 0 ∧ slope n y u = 0) (nu : u ≠ 0) :
    (1 - 2/((c.p:ℝ)-1))/(c.p:ℝ) ≤ vp c u :=
  (targetIff c nu).mp (equationOneNorm n lo hi cube nh cover hu hx hy g ex ey)

/-- The stronger intermediate P estimate in additive notation. -/
theorem pValuation (win : Window c h k x u π) (cube : π^3 = (c.p:K))
    (hu : ‖u‖ < c.q) (nu : u ≠ 0) (ea : ContactAt c h k x u)
    (rx : ∃ z ∈ c.U, ‖z-loc c x π‖ < 1) (i : order c h 2 = 0) :
    1/((c.p:ℝ)+2) ≤ vp c u := by
  have t := pGain win cube hu ea rx i
  have e := (lowerIff c nu (by omega : 0 < c.p+2) 1).mpr (by simpa only [pow_one] using t)
  simpa using e

end CubicHeat.Band
end
section

/-! Express the local inputs and the output in the same additive
valuation. AtLeast treats zero as having infinite order. -/
namespace CubicHeat.Band
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Four CubicHeat.Mid CubicHeat.Flat
variable {K : Type*} [NormedField K] {c : Chart K}
variable {h k : ℕ} {x y u π : K}

def AtLeast (c : Chart K) (z : K) (t : ℝ) : Prop :=
  z = 0 ∨ t ≤ vp c z

lemma orderIff (c : Chart K) (j : ℕ) :
    AtLeast c x ((j:ℝ)/(3*(c.p:ℝ))) ↔ ‖x‖ ≤ c.q^j := by
  by_cases nx : x = 0
  · rw [nx,AtLeast,norm_zero]
    exact iff_of_true (Or.inl rfl) (pow_pos c.pos _).le
  have hp := c.large
  have pos : 0 < 3*c.p := by omega
  have eq : ((3*c.p:ℕ):ℝ) = 3*(c.p:ℝ) := by rw [Nat.cast_mul,Nat.cast_ofNat]
  rw [AtLeast,or_iff_right nx,← eq,lowerIff c nx pos,c.charNorm,
    ← pow_mul,Nat.mul_comm (3*c.p) j,pow_mul c.q j]
  exact pow_le_pow_iff_left₀ (norm_nonneg x) (pow_pos c.pos j).le pos.ne'

lemma gapIff (c : Chart K) (ne : x ≠ y) :
    vp c (x-y) ≤ 1/((c.p:ℝ)-1) ↔ Gap c x y := by
  have hp := c.large
  have e := upperIff c (sub_ne_zero.mpr ne) (by omega : 0 < c.p-1) 1
  rw [Nat.cast_one,Nat.cast_sub (by omega : 1 ≤ c.p),Nat.cast_one,pow_one] at e
  exact e

variable [CharZero K] [IsUltrametricDist K]

/-- The local assertion (1), with the small-location and gap inputs
from Section 1 explicit, not just an assumption of positive order. -/
theorem equationOneOrders (n : ℕ) (lo : 2 ≤ n/c.p) (hi : n/c.p < c.p)
    (cube : π^3 = (c.p:K)) (nh : ¬ c.p ∣ 2*n+1)
    (cover : ∀ t : K, ‖t‖ ≤ 1 → ∃ z ∈ c.U, ‖z-t‖ < 1)
    (hu : AtLeast c u (1/(3*(c.p:ℝ))))
    (hx : AtLeast c x (2/(3*(c.p:ℝ))))
    (hy : AtLeast c y (2/(3*(c.p:ℝ))))
    (ne : x ≠ y) (g : vp c (x-y) ≤ 1/((c.p:ℝ)-1))
    (ex : value n x u = 0 ∧ slope n x u = 0)
    (ey : value n y u = 0 ∧ slope n y u = 0) :
    AtLeast c u ((1 - 2/((c.p:ℝ)-1))/(c.p:ℝ)) := by
  by_cases nu : u = 0
  · exact Or.inl nu
  have su : ‖u‖ ≤ c.q := by simpa using (orderIff (x:=u) c 1).mp (by simpa using hu)
  have sx := (orderIff (x:=x) c 2).mp (by simpa using hx)
  have sy := (orderIff (x:=y) c 2).mp (by simpa using hy)
  exact Or.inr (equationOne n lo hi cube nh cover su sx sy ((gapIff c ne).mp g) ex ey nu)

end CubicHeat.Band
end
