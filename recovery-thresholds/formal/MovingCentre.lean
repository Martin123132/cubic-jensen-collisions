/- Private I2, after I1. The transition to actual heat-record rows is explicit
   in Jets; no Appell discriminant or formalized theorem of Jin is imported. -/
import Mathlib.Analysis.Calculus.ImplicitFunction.ProdDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Ring
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination
open Filter
open scoped Topology
noncomputable section
namespace InverseI2

/- Formal series at the highest spatial degree in I1 (7). -/
open PowerSeries

def cat : PowerSeries ℂ := PowerSeries.map (Nat.castRingHom ℂ) catalanSeries

theorem cat_coeff (q : ℕ) : coeff q cat = (catalan q : ℂ) := by
  simp [cat, coeff_map]

theorem cat_eq : cat = 1 + X * cat^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℂ)) catalanSeries_sq_mul_X_add_one
  simpa [cat, PowerSeries.map_X, add_comm, mul_comm] using h.symm

theorem cat_nz (q : ℕ) : coeff q cat ≠ 0 := by
  rw [cat_coeff]
  have h : catalan q ≠ 0 := fun h0 => by
    have h1 := succ_mul_catalan_eq_centralBinom q
    rw [h0, mul_zero] at h1
    exact (Nat.ne_of_gt (Nat.centralBinom_pos q)) h1.symm
  exact_mod_cast h

def den : PowerSeries ℂ := 1 - 2 * X * cat

def marked (b : ℕ) : PowerSeries ℂ := cat^b * den⁻¹

theorem marked_eq (b : ℕ) : den * marked b = cat^b := by
  have hd : constantCoeff den ≠ 0 := by simp [den]
  unfold marked
  rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem marked_zero : marked 0 = 1 + X * (marked 1 + marked 1) := by
  have h := marked_eq 0
  rw [pow_zero] at h
  have h1 : marked 1 = cat * marked 0 := by simp [marked]
  rw [h1, ← h]
  unfold den
  ring

theorem marked_step (b : ℕ) : marked (b+1) = marked b + X * marked (b+2) := by
  have h := congrArg (fun y => cat^b * y * den⁻¹) cat_eq
  unfold marked
  rw [pow_succ, h]
  ring

theorem marked_coeff (q b : ℕ) :
    coeff q (marked b) = ((2*q+b).choose q : ℂ) := by
  induction q generalizing b with
  | zero =>
    have hc : constantCoeff cat = 1 := by
      rw [← coeff_zero_eq_constantCoeff_apply, cat_coeff, catalan_zero, Nat.cast_one]
    have h := congrArg constantCoeff (marked_eq b)
    simpa [coeff_zero_eq_constantCoeff_apply, den, hc] using h
  | succ q ih =>
    induction b with
    | zero =>
      rw [marked_zero, map_add, coeff_one, ite_eq_right (Nat.succ_ne_zero q), zero_add,
        coeff_succ_X_mul, map_add, ih, Nat.add_zero]
      have hs := Nat.choose_symm (n := 2*q+1) (k := q) (by omega)
      rw [show 2*q+1-q=q+1 by omega] at hs
      rw [show 2 * q.succ = (2*q+1).succ by omega, Nat.choose_succ_succ, hs, Nat.cast_add]
    | succ b hb =>
      rw [marked_step, map_add, hb, coeff_succ_X_mul, ih,
        show 2*q.succ+b.succ = (2*q.succ+b).succ by omega,
        Nat.choose_succ_succ, Nat.cast_add, show 2*q+(b+2)=2*q.succ+b by omega, add_comm]

def pivot (a : ℂ) (q : ℕ) := coeff q cat * a^q

def mixed (a : ℂ) (i q : ℕ) := (-1 : ℂ)^(i-1) * coeff q (marked (i-1)) * a^q

theorem mixed_nz {a : ℂ} (ha : a ≠ 0) (i q : ℕ) : mixed a i q ≠ 0 := by
  unfold mixed
  rw [marked_coeff]
  have h : (2*q+(i-1)).choose q ≠ 0 := Nat.ne_of_gt (Nat.choose_pos (by omega))
  have h' : (((2*q+(i-1)).choose q : ℕ) : ℂ) ≠ 0 := by exact_mod_cast h
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) h')
    (pow_ne_zero _ ha)


/-- The top equation Y=-x-z Y^2, after writing Y=-x S(zx). -/
theorem top_unique (S : PowerSeries ℂ) (h : S = 1 + X * S^2) : S = cat := by
  have eq : (S-cat)*(1-X*(S+cat)) = 0 := by
    linear_combination h - cat_eq
  have hunit : (1 - X*(S+cat)) ≠ 0 := by
    intro he
    have hh := congrArg constantCoeff he
    simp at hh
  exact (mul_eq_zero.mp eq).resolve_right hunit |> sub_eq_zero.mp

/-- Normalized variation of one marked term of exponent b. -/
theorem marked_unique (S W : PowerSeries ℂ) (b : ℕ)
    (h : S = 1 + X * S^2) (hw : W = S^b + 2 * X * S * W) : W = marked b := by
  rw [top_unique S h] at hw
  have he : den * W = cat^b := by
    unfold den
    linear_combination hw
  have hd : den ≠ 0 := by
    intro he'
    have hh := congrArg constantCoeff he'
    simp [den] at hh
  exact mul_left_cancel₀ hd (he.trans (marked_eq b).symm)

theorem top_response (S : PowerSeries ℂ) (h : S = 1 + X * S^2) (a : ℂ) (q : ℕ) :
    coeff q S * a^q = (catalan q : ℂ) * a^q := by
  rw [top_unique S h, cat_coeff]

theorem marked_response (S W : PowerSeries ℂ) (a : ℂ) (i q : ℕ)
    (h : S = 1 + X * S^2) (hw : W = S^(i-1) + 2 * X * S * W) :
    (-1:ℂ)^(i-1) * coeff q W * a^q =
      (-1:ℂ)^(i-1) * ((2*q+(i-1)).choose q : ℂ) * a^q := by
  rw [marked_unique S W (i-1) h hw, marked_coeff]

/-- I1 (12) in the reversed indexing i=n-q, with n=m+3. -/
theorem mixed_closed (a : ℂ) (m : ℕ) (q : Fin m) :
    mixed a (m+3-q.val) q.val =
      (-1:ℂ)^(m+2-q.val) * ((m+2+q.val).choose q.val : ℂ) * a^q.val := by
  unfold mixed
  rw [marked_coeff, show m+3-q.val-1=m+2-q.val by omega,
    show 2*q.val+(m+2-q.val)=m+2+q.val by omega]


abbrev Vec (m : ℕ) := Fin m → ℂ

variable {m : ℕ}

def entry (L : Vec m →L[ℂ] Vec m) (i j : Fin m) : ℂ := L (Pi.single j 1) i

theorem expand (L : Vec m →L[ℂ] Vec m) (x : Vec m) (i : Fin m) :
    L x i = ∑ j, x j * entry L i j := by
  have eq : ∑ j, x j • (Pi.single j (1 : ℂ) : Vec m) = x := by
    ext k
    rw [Finset.sum_apply, Finset.sum_eq_single k]
    · simp
    · intro j _ h
      simp [Pi.single_eq_of_ne (Ne.symm h)]
    · simp
  calc L x i = L (∑ j, x j • (Pi.single j (1 : ℂ) : Vec m)) i := by rw [eq]
       _ = _ := by simp [map_sum, Finset.sum_apply, entry]

theorem triangle (L : Vec m →L[ℂ] Vec m)
    (above : ∀ i j, i < j → entry L i j = 0)
    (diag : ∀ i, entry L i i ≠ 0) : L.IsInvertible := by
  have h : Function.Injective L.toLinearMap := by
    apply (injective_iff_map_eq_zero _).2
    intro x hx
    change L x = 0 at hx
    ext i
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have e := expand L x i
      rw [hx, Pi.zero_apply, Finset.sum_eq_single i] at e
      · exact (mul_eq_zero.mp e.symm).resolve_right (diag i)
      · intro j _ hj
        rcases lt_or_gt_of_ne hj with h | h
        · simp [show x j = 0 from ih j h]
        · simp [above i j h]
      · simp
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap
    ⟨h, LinearMap.injective_iff_surjective.mp h⟩).toContinuousLinearEquiv, rfl⟩

theorem odd_inverse {a : ℂ} (ha : a ≠ 0) (F : Vec m → Vec m) (p : Vec m)
    (smooth : ContDiffAt ℂ 1 F p)
    (above : ∀ i j, i < j → entry (fderiv ℂ F p) i j = 0)
    (diag : ∀ i, entry (fderiv ℂ F p) i i = pivot a i.val) :
    ∃ U ∈ 𝓝 p, Set.InjOn F U := by
  have hi := triangle _ above (fun i => by
    rw [diag i]
    exact mul_ne_zero (cat_nz _) (pow_ne_zero _ ha))
  have hF := smooth.hasStrictFDerivAt one_ne_zero
  obtain ⟨e, he⟩ := hi
  rw [← he] at hF
  let φ := hF.toOpenPartialHomeomorph F
  exact ⟨φ.source, φ.open_source.mem_nhds hF.mem_toOpenPartialHomeomorph_source, φ.injOn⟩


/-- Local graph through the origin, from the partial Jacobian alone. -/
theorem solve_zero (E : ℂ × Vec m → Vec m) (h : ContDiffAt ℂ 1 E 0)
    (hz : E 0 = 0)
    (hi : (fderiv ℂ (fun y => E (0,y)) 0).IsInvertible) :
    ∃ g : ℂ → Vec m, g 0 = 0 ∧ ContinuousAt g 0 ∧
      (∀ᶠ d in 𝓝 (0 : ℂ), E (d,g d) = 0) ∧
      (∀ᶠ p in 𝓝 (0 : ℂ × Vec m), E p = 0 → g p.1 = p.2) := by
  have hE := h.hasStrictFDerivAt one_ne_zero
  let R := ContinuousLinearMap.inr ℂ ℂ (Vec m)
  have heq : fderiv ℂ (fun y => E (0,y)) 0 = (fderiv ℂ E 0).comp R :=
    (hE.comp 0 R.hasStrictFDerivAt).hasFDerivAt.fderiv
  rw [heq] at hi
  refine ⟨hE.implicitFunctionOfProdDomain hi, ?_,
    (hE.hasStrictFDerivAt_implicitFunctionOfProdDomain hi).continuousAt, ?_, ?_⟩
  · exact (hE.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi).self_of_nhds.mp rfl
  · simpa only [hz, Prod.fst_zero] using hE.eventually_apply_implicitFunctionOfProdDomain hi
  · filter_upwards [hE.eventually_apply_eq_iff_implicitFunctionOfProdDomain hi]
      with p hEq hp
    exact hEq.mp (hp.trans hz.symm)

/-- Normalized odd part. The remainder need not vanish at the centre. -/
def gate (L : Vec m → Vec m) (T : ℂ × Vec m → Vec m) (p : ℂ × Vec m) :=
  L p.2 + p.1^2 • T p

theorem gate_solution {a : ℂ} (ha : a ≠ 0)
    (L : Vec m → Vec m) (T : ℂ × Vec m → Vec m)
    (hl : ContDiff ℂ 1 L) (ht : ContDiff ℂ 1 T)
    (hz : L 0 = 0)
    (hu : ∀ i j, i < j → entry (fderiv ℂ L 0) i j = 0)
    (hd : ∀ i, entry (fderiv ℂ L 0) i i = mixed a (m+3-i.val) i.val) :
    ∃ g : ℂ → Vec m, g 0 = 0 ∧ ContinuousAt g 0 ∧
      ∀ᶠ d in 𝓝 (0 : ℂ), gate L T (d,g d) = 0 := by
  have h : ContDiff ℂ 1 (gate L T) :=
    (hl.comp contDiff_snd).add ((contDiff_fst.pow 2).smul ht)
  have eq : (fun y => gate L T (0,y)) = L := by ext; simp [gate]
  have hi := triangle _ hu (fun i => by rw [hd]; exact mixed_nz ha _ _)
  obtain ⟨g, hg, hc, hg0, _⟩ := solve_zero (gate L T) h.contDiffAt
    (by simp [gate,hz]) (by rw [eq]; exact hi)
  exact ⟨g,hg,hc,hg0⟩


/-- n=m+3. The variable y has coordinates kappa_n,...,kappa_4.
R r (d,y) is a record row after adding d to the ordinary constant.
These hypotheses are the analytic interface; no discriminant is postulated
to have a particular inverse, or to possess a pair of aliases. -/
structure Response (m : ℕ) (a : ℂ) where
  R : ℕ → ℂ × Vec m → ℂ
  L : Vec m → Vec m
  T : ℂ × Vec m → Vec m
  next : ℂ × Vec m → ℂ
  smoothL : ContDiff ℂ 1 L
  smoothT : ContDiff ℂ 1 T
  zeroL : L 0 = 0
  above : ∀ i j, i < j → entry (fderiv ℂ L 0) i j = 0
  diag : ∀ i, entry (fderiv ℂ L 0) i i = mixed a (m+3-i.val) i.val
  low : ∀ r, r < m+3 → ∀ d y, R r (d,y) = R r (-d,y)
  between : ∀ (i : Fin m) d y,
    R (m+3+i.val) (d,y) - R (m+3+i.val) (-d,y) = 2*d * gate L T (d,y) i
  last : ∀ d y, R (2*m+3) (d,y) - R (2*m+3) (-d,y) = 2*d * next (d,y)
  nextCont : ContinuousAt next 0
  nextZero : next 0 = pivot a (m+1)

theorem sharp_pairs {a : ℂ} (ha : a ≠ 0) (B : Response m a)
    (U : Set (ℂ × Vec m)) (hU : U ∈ 𝓝 0) :
    ∃ (d : ℂ) (y : Vec m), d ≠ 0 ∧ (d,y) ∈ U ∧ (-d,y) ∈ U ∧
      (∀ r, r < 2*m+3 → B.R r (d,y) = B.R r (-d,y)) ∧
      B.R (2*m+3) (d,y) ≠ B.R (2*m+3) (-d,y) := by
  obtain ⟨g, h0, hg, he⟩ := gate_solution ha B.L B.T B.smoothL B.smoothT
    B.zeroL B.above B.diag
  have ht : Tendsto g (𝓝 0) (𝓝 0) := by simpa only [h0] using hg.tendsto
  have plus : Tendsto (fun d => (d,g d)) (𝓝 0) (𝓝 0) :=
    tendsto_id.prodMk_nhds ht
  have neg : Tendsto (fun d : ℂ => -d) (𝓝 0) (𝓝 0) := by
    simpa using (tendsto_id : Tendsto (fun x : ℂ => x) (𝓝 0) (𝓝 0)).neg
  have minus : Tendsto (fun d => (-d,g d)) (𝓝 0) (𝓝 0) := neg.prodMk_nhds ht
  have hn : B.next 0 ≠ 0 := by
    rw [B.nextZero]
    exact mul_ne_zero (cat_nz _) (pow_ne_zero _ ha)
  have nz : ∀ᶠ d in 𝓝 (0:ℂ), B.next (d,g d) ≠ 0 :=
    (B.nextCont.tendsto.comp plus).eventually_ne hn
  have ev : ∀ᶠ d in 𝓝[≠] (0:ℂ), d ≠ 0 ∧ (d,g d) ∈ U ∧ (-d,g d) ∈ U ∧
      gate B.L B.T (d,g d) = 0 ∧ B.next (d,g d) ≠ 0 := by
    have hn' : ∀ᶠ d in 𝓝[≠] (0:ℂ), d ≠ 0 := self_mem_nhdsWithin
    exact hn'.and <| Filter.Eventually.filter_mono nhdsWithin_le_nhds <|
      (show ∀ᶠ d in 𝓝 (0:ℂ), (d,g d) ∈ U from plus hU).and <|
      (show ∀ᶠ d in 𝓝 (0:ℂ), (-d,g d) ∈ U from minus hU).and (he.and nz)
  obtain ⟨d, hd, hp, hm, hg0, hn0⟩ := ev.exists
  refine ⟨d,g d,hd,hp,hm,?_,?_⟩
  · intro r hr
    by_cases lo : r < m+3
    · exact B.low r lo d (g d)
    let i : Fin m := ⟨r-(m+3),by omega⟩
    have e : m+3+i.val = r := by dsimp [i]; omega
    have h := B.between i d (g d)
    rw [e,hg0,Pi.zero_apply,mul_zero] at h
    exact sub_eq_zero.mp h
  · rw [← sub_ne_zero, B.last]
    exact mul_ne_zero (mul_ne_zero two_ne_zero hd) hn0

theorem shorter_fails {a : ℂ} (ha : a ≠ 0) (B : Response m a)
    (U : Set (ℂ × Vec m)) (hU : U ∈ 𝓝 0) :
    ¬ Set.InjOn (fun p => fun i : Fin (2*m+3) => B.R i.val p) U := by
  intro h
  obtain ⟨d,y,_,hp,hm,he,hn⟩ := sharp_pairs ha B U hU
  exact hn (congrArg (B.R (2*m+3)) (h hp hm (funext fun i => he i.val i.isLt)))


/-- Power d^k has coefficient c k y. D+3 terms, with zero padding allowed. -/
def row (D : ℕ) (c : ℕ → Vec m → ℂ) (p : ℂ × Vec m) : ℂ :=
  ∑ k ∈ Finset.range (D+3), p.1^k * c k p.2

def rest (D : ℕ) (c : ℕ → Vec m → ℂ) (p : ℂ × Vec m) : ℂ :=
  ∑ k ∈ Finset.range D, ((1 + (-1:ℂ)^k)/2) * p.1^k * c (k+3) p.2

theorem row_difference (D : ℕ) (c : ℕ → Vec m → ℂ) (d : ℂ) (y : Vec m) :
    row D c (d,y) - row D c (-d,y) =
    2*d * (c 1 y + d^2 * rest D c (d,y)) := by
  unfold row rest
  simp only [Finset.sum_range_succ', pow_zero, pow_one, one_mul, Nat.zero_add]
  have ht :
      (∑ k ∈ Finset.range D, d^(k+3) * c (k+3) y) -
      (∑ k ∈ Finset.range D, (-d)^(k+3) * c (k+3) y) =
      2*d*d^2 * (∑ k ∈ Finset.range D, ((1+(-1:ℂ)^k)/2) * d^k * c (k+3) y) := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    rw [pow_add,pow_add,neg_pow]
    ring
  linear_combination ht

theorem rest_C1 (D : ℕ) (c : ℕ → Vec m → ℂ) (h : ∀ k, ContDiff ℂ 1 (c k)) :
    ContDiff ℂ 1 (rest D c) := by
  unfold rest
  apply ContDiff.sum
  intro k _
  exact (contDiff_const.mul (contDiff_fst.pow k)).mul ((h (k+3)).comp contDiff_snd)

def slope (C : ℕ → ℕ → Vec m → ℂ) (y : Vec m) : Vec m :=
  fun i => C (m+3+i.val) 1 y

/-- Interface in ordinary constant-shift coefficients, before any division. -/
structure Jets (m : ℕ) (a : ℂ) (C : ℕ → ℕ → Vec m → ℂ) : Prop where
  smooth : ∀ r k, ContDiff ℂ 1 (C r k)
  before : ∀ r, r < m+3 → ∀ k, 0 < k → ∀ y, C r k y = 0
  flat : ∀ r, r < 2*m+3 → C r 1 0 = 0
  upper : ∀ i j, i < j → entry (fderiv ℂ (slope C) 0) i j = 0
  signed : ∀ i, entry (fderiv ℂ (slope C) 0) i i = mixed a (m+3-i.val) i.val
  last : C (2*m+3) 1 0 = pivot a (m+1)

def Jets.data {a : ℂ} {C : ℕ → ℕ → Vec m → ℂ} (h : Jets m a C) (D : ℕ) :
    Response m a where
  R r := row D (C r)
  L := slope C
  T p i := rest D (C (m+3+i.val)) p
  next p := C (2*m+3) 1 p.2 + p.1^2 * rest D (C (2*m+3)) p
  smoothL := contDiff_pi.mpr fun _ => h.smooth _ _
  smoothT := contDiff_pi.mpr fun i => rest_C1 D _ (h.smooth _)
  zeroL := funext fun i => h.flat (m+3+i.val) (by omega)
  above := h.upper
  diag := h.signed
  low := by
    intro r hr d y
    apply Finset.sum_congr rfl
    intro k _
    by_cases hk : k = 0
    · simp [hk]
    · simp [h.before r hr k (Nat.pos_of_ne_zero hk) y]
  between := fun i => row_difference D (C (m+3+i.val))
  last := row_difference D _
  nextCont := (((h.smooth _ _).comp contDiff_snd).add
    ((contDiff_fst.pow 2).mul (rest_C1 D _ (h.smooth _)))).continuous.continuousAt
  nextZero := by simp [h.last]

theorem first_difference {a : ℂ} (ha : a ≠ 0) (D : ℕ)
    (C : ℕ → ℕ → Vec m → ℂ) (h : Jets m a C)
    (U : Set (ℂ × Vec m)) (hU : U ∈ 𝓝 0) :
    ∃ (d : ℂ) (y : Vec m), d ≠ 0 ∧ (d,y) ∈ U ∧ (-d,y) ∈ U ∧
      (∀ r, r < 2*m+3 → row D (C r) (d,y) = row D (C r) (-d,y)) ∧
      row D (C (2*m+3)) (d,y) ≠ row D (C (2*m+3)) (-d,y) :=
  sharp_pairs ha (h.data D) U hU

#print axioms cat_coeff
#print axioms cat_eq
#print axioms cat_nz
#print axioms marked_eq
#print axioms marked_zero
#print axioms marked_step
#print axioms marked_coeff
#print axioms mixed_nz
#print axioms top_unique
#print axioms marked_unique
#print axioms top_response
#print axioms marked_response
#print axioms mixed_closed
#print axioms expand
#print axioms triangle
#print axioms odd_inverse
#print axioms solve_zero
#print axioms gate_solution
#print axioms sharp_pairs
#print axioms shorter_fails
#print axioms row_difference
#print axioms rest_C1
#print axioms Jets.data
#print axioms first_difference

end InverseI2
