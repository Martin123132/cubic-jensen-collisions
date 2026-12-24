import Discriminant
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.SqrtDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Tactic.FieldSimp
import Mathlib.Topology.Connected.TotallyDisconnected
import Mathlib.Analysis.Calculus.LocalExtr.Rolle

section

/- A6 | Martin Ollett | Private formalization by OpenAI Codex.
   Exact two-variable division before any local inversion. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Event

theorem heat_factor (G : (ℂ[X])[X]) (q a : ℂ) :
    ∃ S : ℂ × ℂ → ℂ, AnalyticAt ℂ S (q,a) ∧ ∀ t z : ℂ,
      (G.eval (C z)).eval t = (G.eval (C z)).eval q + (t-q)*S (t,z) := by
  induction G using Polynomial.induction_on' with
  | add G H ih ik =>
    obtain ⟨U,hu,eu⟩ := ih
    obtain ⟨V,hv,ev⟩ := ik
    refine ⟨U+V,hu.add hv,fun t z => ?_⟩
    simp only [eval_add,Pi.add_apply,eu t z,ev t z]
    ring
  | monomial i p =>
    have hd : X - C q ∣ p - C (p.eval q) := dvd_iff_isRoot.mpr (by simp [IsRoot])
    obtain ⟨h,he⟩ := hd
    refine ⟨fun v => h.eval v.1 * v.2^i,?_,fun t z => ?_⟩
    · have h1 : AnalyticAt ℂ (fun v : ℂ × ℂ => h.eval v.1) (q,a) := by
        simpa only [coe_aeval_eq_eval] using
          (analyticAt_fst (𝕜 := ℂ) (p := (q,a))).aeval_polynomial h
      exact h1.mul (analyticAt_snd.pow i)
    · have hval := congrArg (eval t) he
      simp only [eval_mul,eval_sub,eval_C,eval_X] at hval
      simp only [eval_monomial,eval_mul,eval_pow,eval_C]
      rw [sub_eq_iff_eq_add.mp hval]
      ring

theorem location_factor (p : ℂ[X]) (a : ℂ) (hz : p.eval a = 0)
    (hd : p.derivative.eval a = 0) :
    ∃ r : ℂ[X], p = (X-C a)*((X-C a)*r) ∧
      p.derivative.derivative.eval a = 2*r.eval a := by
  obtain ⟨h,e⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from hz)
  have hh : h.IsRoot a := by
    rw [e] at hd
    simpa [IsRoot,derivative_mul] using hd
  obtain ⟨r,er⟩ := dvd_iff_isRoot.mpr hh
  refine ⟨r,by rw [e,er],?_⟩
  rw [e,er]
  simp [derivative_mul]
  ring

theorem division (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ (r : ℂ[X]) (S : ℂ × ℂ → ℂ), AnalyticAt ℂ S (q,a) ∧ S (q,a) ≠ 0 ∧
      S (q,a) = 2*r.eval a ∧ ∀ t z : ℂ,
      cubic t (n+2) z = (z-a)^2 * r.eval z + (t-q)*S (t,z) := by
  rw [cubic_as_eval] at hz
  rw [cubic_deriv] at hd
  obtain ⟨r,hr,hr2⟩ := location_factor (P q (n+2)) a hz hd
  obtain ⟨S,hS,he⟩ := heat_factor (F (n+2)) q a
  have hsa : S (q,a) = (P q (n+2)).derivative.derivative.eval a := by
    have hder : DifferentiableAt ℂ (fun t => S (t,a)) q :=
      hS.differentiableAt.comp q (differentiableAt_id.prodMk (differentiableAt_const a))
    have h := (hasDerivAt_const q (((F (n+2)).eval (C a)).eval q)).add
      (((hasDerivAt_id' q).sub_const q).mul hder.hasDerivAt)
    have hh := h.congr_of_eventuallyEq (Filter.Eventually.of_forall (fun t => he t a))
    have hh' := hh.unique (((F (n+2)).eval (C a)).hasDerivAt q)
    simpa [heat] using hh'
  refine ⟨r,S,hS, hsa.symm ▸ noTriple q a n hz hd, hsa.trans hr2,fun t z => ?_⟩
  have H := he t z
  rw [spec_eval,spec_eval,hr] at H
  rw [cubic_as_eval]
  simpa only [eval_mul,eval_sub,eval_X,eval_C,pow_two,mul_assoc] using H

#print axioms division
end CubicAppell.Split
end
end
section

/- The coordinate map has identity derivative, even when the multiplier varies. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

abbrev Plane := ℂ × ℂ
abbrev unitMap := ContinuousLinearEquiv.refl ℂ Plane

def coord (a : ℂ) (H : Plane → ℂ) (p : Plane) : ℂ :=
  (p.2-a)*Complex.sqrt (H p)

def chart (a : ℂ) (H : Plane → ℂ) (p : Plane) : Plane :=
  (p.1,coord a H p)

theorem coord_sq (a : ℂ) (H : Plane → ℂ) (p : Plane) :
    coord a H p ^ 2 = (p.2-a)^2 * H p := by
  unfold coord
  rw [mul_pow]
  by_cases h : H p = 0
  · simp [h]
  · rw [sqrt_eq_exp h,pow_two (Complex.exp _),← Complex.exp_add,
      add_halves,Complex.exp_log h]

theorem chart_deriv {q a : ℂ} {H : Plane → ℂ} (h : AnalyticAt ℂ H (q,a))
    (e : H (q,a) = 1) :
    HasStrictFDerivAt (chart a H) (unitMap : Plane →L[ℂ] Plane) (q,a) := by
  have hs := (Complex.hasStrictDerivAt_sqrt (z := H (q,a))
    (by rw [e]; exact Complex.one_mem_slitPlane)).comp_hasStrictFDerivAt (q,a)
    h.hasStrictFDerivAt
  have h2 : HasStrictFDerivAt (coord a H) (ContinuousLinearMap.snd ℂ ℂ ℂ) (q,a) := by
    have k := ((hasStrictFDerivAt_snd (𝕜 := ℂ) (p := (q,a))).sub_const a).mul hs
    simp only [Function.comp_apply, e, Complex.sqrt_one, sub_self, one_smul] at k
    change HasStrictFDerivAt (coord a H)
      ((0:ℂ) • (((1:ℂ) ^ (-1 / 2 : ℂ) / 2) • fderiv ℂ H (q,a)) +
        ContinuousLinearMap.snd ℂ ℂ ℂ) (q,a) at k
    have aux (D : Plane →L[ℂ] ℂ) :
        (0:ℂ) • D + ContinuousLinearMap.snd ℂ ℂ ℂ = ContinuousLinearMap.snd ℂ ℂ ℂ := by
      apply ContinuousLinearMap.ext
      intro y
      simp
    rw [aux] at k
    exact k
  exact hasStrictFDerivAt_fst.prodMk h2

def time (q s : ℂ) : ℂ := q - s^2/2

theorem time_zero (q : ℂ) : time q 0 = q := by simp [time]

theorem time_neg (q s : ℂ) : time q (-s) = time q s := by simp [time]

theorem time_deriv (q : ℂ) : HasDerivAt (time q) 0 0 := by
  have h := (hasDerivAt_const (0:ℂ) q).sub
    (((hasDerivAt_id' (0:ℂ)).pow 2).div_const 2)
  simp at h
  exact h

/-- Lift the parabola and keep an inverse on a full neighbourhood. -/
theorem inverse_curve {q a : ℂ} {H : Plane → ℂ} (h : AnalyticAt ℂ H (q,a))
    (e : H (q,a) = 1) :
    ∃ b : ℂ → ℂ, b 0 = a ∧ HasDerivAt b 1 0 ∧
      (∀ᶠ s in 𝓝 0, coord a H (time q s,b s) = s) ∧
      (∀ᶠ p : Plane in 𝓝 (q,a), p.1 = time q (coord a H p) → p.2 = b (coord a H p)) := by
  have hd := chart_deriv h e
  let g := hd.localInverse _ unitMap _
  let path := fun s => (time q s,s)
  have hp : HasDerivAt path (0,1) 0 := (time_deriv q).prodMk (hasDerivAt_id' 0)
  have hz : path 0 = chart a H (q,a) := by simp [chart,path,time,coord]
  have hg : HasStrictFDerivAt g (unitMap : Plane →L[ℂ] Plane) (path 0) := by
    rw [hz]
    exact hd.to_localInverse
  refine ⟨fun s => (g (path s)).2,?_,?_,?_,?_⟩
  · change (g (path 0)).2 = a
    rw [hz]
    exact congrArg Prod.snd hd.localInverse_apply_image
  · exact hg.snd.hasFDerivAt.comp_hasDerivAt 0 hp
  · have ht := hp.continuousAt.tendsto
    rw [hz] at ht
    filter_upwards [ht.eventually hd.eventually_right_inverse] with s hs
    have f : (g (path s)).1 = time q s := congrArg Prod.fst hs
    have k : coord a H (g (path s)) = s := congrArg Prod.snd hs
    rw [← f]
    exact k
  · filter_upwards [hd.eventually_left_inverse] with p hp'
    intro he
    have k : path (coord a H p) = chart a H p := Prod.ext he.symm rfl
    rw [k]
    exact congrArg Prod.snd hp'.symm

#print axioms inverse_curve
end CubicAppell.Split
end
end
section

/- Complex local normal form. The ball is fixed before s varies. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Filter Topology Metric

theorem normal_form (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ H : Plane → ℂ, AnalyticAt ℂ H (q,a) ∧ H (q,a) = 1 ∧
      ∀ᶠ p : Plane in 𝓝 (q,a), cubic p.1 (n+2) p.2 = 0 ↔
        p.1 = time q (coord a H p) := by
  obtain ⟨r,S,hS,hn,he,h⟩ := division q a n hz hd
  let H := fun p : Plane => 2*r.eval p.2 / S p
  have hR : AnalyticAt ℂ (fun p : Plane => r.eval p.2) (q,a) := by
    simpa only [coe_aeval_eq_eval] using
      (analyticAt_snd (𝕜 := ℂ) (p := (q,a))).aeval_polynomial r
  have hc : AnalyticAt ℂ (fun _ : Plane => (2:ℂ)) (q,a) := analyticAt_const
  refine ⟨H,(hc.mul hR).div hS hn,?_,?_⟩
  · exact (div_eq_one_iff_eq hn).mpr he.symm
  · filter_upwards [hS.continuousAt.eventually_ne hn] with p hp
    have hf : cubic p.1 (n+2) p.2 = (p.1 - time q (coord a H p))*S p := by
      rw [h,time,coord_sq]
      dsimp only [H]
      field_simp
      ring
    rw [hf,mul_eq_zero,or_iff_left hp,sub_eq_zero]

def LocalPair (q a : ℂ) (m : ℕ) (b : ℂ → ℂ) (r : ℝ) (s : ℂ) : Prop :=
  dist (b s) a < r ∧ dist (b (-s)) a < r ∧
  (s ≠ 0 → b s ≠ b (-s)) ∧
  ∀ z : ℂ, dist z a < r → (cubic (time q s) m z = 0 ↔ z = b s ∨ z = b (-s))

theorem parametrization (q a : ℂ) (n : ℕ)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∃ (b : ℂ → ℂ) (r : ℝ), 0 < r ∧ b 0 = a ∧ HasDerivAt b 1 0 ∧
      ∀ᶠ s in 𝓝 0, LocalPair q a (n+2) b r s := by
  obtain ⟨H,hH,h1,hn⟩ := normal_form q a n hz hd
  obtain ⟨b,hb,db,hr,hl⟩ := inverse_curve hH h1
  obtain ⟨U,hU,V,hV,inside⟩ := mem_nhds_prod_iff.mp (hn.and hl)
  obtain ⟨r,hpos,hball⟩ := Metric.mem_nhds_iff.mp hV
  have ht : Tendsto (time q) (𝓝 0) (𝓝 q) := by
    simpa only [time_zero] using (time_deriv q).continuousAt.tendsto
  have hb' : Tendsto b (𝓝 0) (𝓝 a) := by
    simpa only [hb] using db.continuousAt.tendsto
  have neg : Tendsto (fun s : ℂ => -s) (𝓝 0) (𝓝 0) := by
    simpa using (continuous_neg.tendsto (0:ℂ))
  have he : ∀ᶠ s in 𝓝 (0:ℂ), dist (b s) a < r ∧ coord a H (time q s,b s) = s :=
    (hb'.eventually (ball_mem_nhds _ hpos)).and hr
  refine ⟨b,r,hpos,hb,db,?_⟩
  filter_upwards [he,neg.eventually he,ht.eventually hU] with s hplus hminus hs
  change dist (b (-s)) a < r ∧ coord a H (time q (-s),b (-s)) = -s at hminus
  rw [time_neg] at hminus
  refine ⟨hplus.1,hminus.1,?_,?_⟩
  · intro hne heq
    have eq := hplus.2
    rw [heq,hminus.2] at eq
    exact hne (by linear_combination -eq/2)
  · intro z hz'
    let p := (time q s,z)
    have hp : p ∈ U ×ˢ V := ⟨hs,hball hz'⟩
    obtain ⟨iff',back⟩ := inside hp
    change cubic (time q s) (n+2) z = 0 ↔ time q s = time q (coord a H (time q s,z)) at iff'
    rw [iff']
    constructor
    · intro htime
      have e : coord a H (time q s,z) ^ 2 = s^2 := by
        unfold time at htime ⊢
        linear_combination 2*htime
      have hx : z = b (coord a H (time q s,z)) := back htime
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with u|u
      · exact Or.inl (hx.trans (congrArg b u))
      · exact Or.inr (hx.trans (congrArg b u))
    · rintro (rfl|rfl)
      · rw [hplus.2]
      · rw [hminus.2,time_neg]

#print axioms normal_form
#print axioms parametrization
end CubicAppell.Split
end
end
section

/- Complex conjugation and the isolation of the real event. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Filter Topology
open scoped ComplexConjugate

theorem reality (t : ℝ) (m : ℕ) (z : ℂ) :
    conj (cubic t m z) = cubic t m (conj z) := by
  simp only [cubic_as_eval]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [P]
    | 1 => simp [P]
    | 2 => simp [P,map_ofNat,eval_ofNat]
    | j+3 =>
      rw [P.eq_4]
      simp only [eval_add,eval_mul,eval_C,eval_X,map_add,map_mul,map_div₀,
        eval_natCast,eval_ofNat,map_natCast,map_ofNat,map_one,Complex.conj_ofReal,
        ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]

def SimpleAt (m : ℕ) (t : ℂ) : Prop :=
  ∀ z : ℂ, cubic t m z = 0 → deriv (cubic t m) z ≠ 0

theorem isolated (q : ℝ) (n : ℕ) (h : (P (q:ℂ) (n+2)).discr = 0) :
    ∀ᶠ t : ℂ in 𝓝 (q:ℂ), t ≠ q → SimpleAt (n+2) t := by
  obtain ⟨a,hz,hd⟩ := (discr_contact _ n).mp h
  have h0 := (Event.clock_zero (q:ℂ) n).mpr ⟨a,hz,hd⟩
  have hn := Event.clock_simple q n a hz hd
  have ht := ((Event.clock n).hasDerivAt (q:ℂ)).tendsto_slope_zero
  have he := ht.eventually (eventually_ne_nhds hn)
  rw [eventually_nhdsWithin_iff] at he
  have hsub : Tendsto (fun t : ℂ => t - q) (𝓝 (q:ℂ)) (𝓝 0) := by
    simpa using (continuous_id.tendsto (q:ℂ)).sub_const (q:ℂ)
  filter_upwards [hsub.eventually he] with t ht'
  intro hne z hz' hd'
  have ht0 := (Event.clock_zero t n).mpr ⟨z,hz',hd'⟩
  apply ht' (sub_ne_zero.mpr hne)
  rw [add_sub_cancel,ht0,h0,sub_zero,smul_zero]

/-- Two specified roots exhaust the entire ball. Simplicity is global at this heat. -/
def PairAt (m : ℕ) (a r : ℝ) (t u v : ℂ) : Prop :=
  dist u (a:ℂ) < r ∧ dist v (a:ℂ) < r ∧ u ≠ v ∧ SimpleAt m t ∧
  ∀ z : ℂ, dist z (a:ℂ) < r → (cubic t m z = 0 ↔ z = u ∨ z = v)

variable {m : ℕ} {a r t : ℝ} {u v : ℂ}

theorem conjugate_of_root {z : ℂ} (hp : PairAt m a r t u v)
    (hd : dist z (a:ℂ) < r) (hz : z = u ∨ z = v) : conj z = u ∨ conj z = v := by
  have hc : dist (conj z) (a:ℂ) < r := by
    rw [Complex.dist_conj_comm,Complex.conj_ofReal]
    exact hd
  apply (hp.2.2.2.2 _ hc).mp
  rw [← reality,(hp.2.2.2.2 _ hd).mpr hz,map_zero]

theorem both_real (hp : PairAt m a r t u v) (hne : u.re ≠ v.re) :
    u.im = 0 ∧ v.im = 0 := by
  have hu := conjugate_of_root hp hp.1 (Or.inl rfl)
  have hv := conjugate_of_root hp hp.2.1 (Or.inr rfl)
  have ku : conj u = u := hu.resolve_right (fun e => hne (by rw [← e,Complex.conj_re]))
  have kv : conj v = v := hv.resolve_left (fun e => hne.symm (by rw [← e,Complex.conj_re]))
  have eu := congrArg Complex.im ku
  have ev := congrArg Complex.im kv
  rw [Complex.conj_im] at eu ev
  constructor <;> linarith

theorem conjugate_pair (hp : PairAt m a r t u v) (hu : 0 < u.im) :
    v = conj u ∧ v.im < 0 := by
  have e := conjugate_of_root hp hp.1 (Or.inl rfl)
  have ne : conj u ≠ u := by
    intro h
    have hi := congrArg Complex.im h
    rw [Complex.conj_im] at hi
    linarith
  have ev := (e.resolve_left ne).symm
  exact ⟨ev,by rw [ev,Complex.conj_im]; exact neg_neg_of_pos hu⟩

#print axioms isolated
#print axioms both_real
#print axioms conjugate_pair
end CubicAppell.Split
end
end
section

/- First-order directions of the inverse curve, without a chosen square root of heat. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology
variable {b : ℂ → ℂ} {a : ℂ}

theorem ray (d : ℂ) (hd : d ≠ 0) :
    Tendsto (fun s : ℝ => (s:ℂ)*d) (𝓝[>] 0) (𝓝[≠] 0) := by
  have hc : Continuous (fun s : ℝ => (s:ℂ)*d) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with s hs
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (ne_of_gt hs)) hd

theorem tangent (hb : b 0 = a) (db : HasDerivAt b 1 0) (d : ℂ) (hd : d ≠ 0) :
    Tendsto (fun s : ℝ => (b ((s:ℂ)*d)-a)/(s:ℂ)) (𝓝[>] 0) (𝓝 d) := by
  have h := (db.tendsto_slope_zero.comp (ray d hd)).mul_const d
  rw [one_mul] at h
  refine h.congr (fun s => ?_)
  simp only [Function.comp_apply,zero_add,hb,smul_eq_mul,mul_inv]
  rw [div_eq_mul_inv]
  field_simp

theorem horizontal (hb : b 0 = a) (db : HasDerivAt b 1 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, (b (-(s:ℂ))).re < a.re ∧ a.re < (b (s:ℂ)).re := by
  have hp := (Complex.continuous_re.tendsto _).comp (tangent hb db 1 one_ne_zero)
  have hm := (Complex.continuous_re.tendsto _).comp (tangent hb db (-1) (by norm_num))
  filter_upwards [self_mem_nhdsWithin,hp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < (1:ℂ).re)),
    hm.eventually (Iio_mem_nhds (by norm_num : (-1:ℂ).re < 0))] with s hs h1 h2
  have h : 0 < s := hs
  simp only [Function.comp_apply,mul_one,mul_neg,Complex.div_ofReal_re,Complex.sub_re] at h1 h2
  have hl := (div_lt_iff₀ h).mp h2
  rw [zero_mul] at hl
  exact ⟨sub_neg.mp hl,
    sub_pos.mp ((div_pos_iff_of_pos_right h).mp h1)⟩

theorem vertical (hb : b 0 = a) (db : HasDerivAt b 1 0) (ha : a.im = 0) :
    ∀ᶠ s : ℝ in 𝓝[>] 0, 0 < (b ((s:ℂ)*Complex.I)).im := by
  have hp := (Complex.continuous_im.tendsto _).comp (tangent hb db Complex.I Complex.I_ne_zero)
  filter_upwards [self_mem_nhdsWithin,
    hp.eventually (Ioi_mem_nhds (by norm_num : (0:ℝ) < Complex.I.im))] with s hs h1
  simp only [Function.comp_apply,Complex.div_ofReal_im,Complex.sub_im,ha,sub_zero] at h1
  exact (div_pos_iff_of_pos_right (show 0 < s from hs)).mp h1

theorem gap_rate (db : HasDerivAt b 1 0) :
    Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  have h := db.tendsto_slope_zero
  have hn : Tendsto (fun s : ℂ => -s) (𝓝[≠] 0) (𝓝[≠] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_,?_⟩
    · simpa using (continuous_neg.tendsto (0:ℂ)).mono_left
        (nhdsWithin_le_nhds (s := ({0} : Set ℂ)ᶜ))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact neg_ne_zero.mpr hs
  have k := ((h.add (h.comp hn)).pow 2).mul_const (-2)
  rw [show ((1:ℂ)+1)^2*(-2) = -8 by norm_num] at k
  refine k.congr (fun s => ?_)
  simp only [Function.comp_apply,smul_eq_mul,zero_add]
  by_cases hs : s = 0
  · simp [hs]
  · field_simp; ring

#print axioms tangent
#print axioms horizontal
#print axioms vertical
#print axioms gap_rate
end CubicAppell.Split
end
end
section

/- Parametrize all sufficiently small positive heat increments, not a subsequence. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology
open scoped ComplexConjugate

def step (h : ℝ) : ℂ := Real.sqrt (2*h)

theorem step_limit : Tendsto (fun h : ℝ => Real.sqrt (2*h)) (𝓝[>] 0) (𝓝[>] 0) := by
  have h : Continuous (fun t : ℝ => Real.sqrt (2*t)) := by fun_prop
  apply tendsto_nhdsWithin_iff.mpr
  refine ⟨?_,?_⟩
  · simpa using (h.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have hp : 0 < t := ht
    exact Real.sqrt_pos.mpr (by positivity)

theorem real_step : Tendsto step (𝓝[>] 0) (𝓝[≠] 0) := by
  change Tendsto (fun h : ℝ => ((Real.sqrt (2*h)):ℂ)) _ _
  simpa only [Function.comp_def,mul_one] using (ray 1 one_ne_zero).comp step_limit

theorem imag_step : Tendsto (fun h => step h * Complex.I) (𝓝[>] 0) (𝓝[≠] 0) :=
  (ray Complex.I Complex.I_ne_zero).comp step_limit

theorem times (q h : ℝ) (hp : 0 < h) :
    time q (step h) = ((q-h:ℝ):ℂ) ∧ time q (step h * Complex.I) = ((q+h:ℝ):ℂ) := by
  have hs : (step h)^2 = 2*(h:ℂ) := by
    rw [step,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  unfold time
  rw [mul_pow,Complex.I_sq,hs,Complex.ofReal_sub,Complex.ofReal_add]
  constructor <;> ring

def Straddles (a : ℝ) (x y : ℂ) : Prop :=
  x.im = 0 ∧ y.im = 0 ∧ y.re < a ∧ a < x.re

def OffLine (u v : ℂ) : Prop := 0 < u.im ∧ v = conj u ∧ v.im < 0

def Across (m : ℕ) (q a r : ℝ) (b : ℂ → ℂ) (h : ℝ) : Prop :=
  PairAt m a r ((q-h:ℝ):ℂ) (b (step h)) (b (-step h)) ∧
  Straddles a (b (step h)) (b (-step h)) ∧
  PairAt m a r ((q+h:ℝ):ℂ) (b (step h * Complex.I)) (b (-(step h * Complex.I))) ∧
  OffLine (b (step h * Complex.I)) (b (-(step h * Complex.I)))

theorem sides {q a r : ℝ} {n : ℕ} {b : ℂ → ℂ}
    (he : (P (q:ℂ) (n+2)).discr = 0)
    (hb : b 0 = (a:ℂ)) (db : HasDerivAt b 1 0)
    (hl : ∀ᶠ s in 𝓝 0, LocalPair q a (n+2) b r s) :
    ∀ᶠ h : ℝ in 𝓝[>] 0, Across (n+2) q a r b h := by
  have ht : Tendsto (time q) (𝓝 (0:ℂ)) (𝓝 (q:ℂ)) := by
    simpa only [time_zero] using (time_deriv q).continuousAt.tendsto
  have pairs : ∀ᶠ s : ℂ in 𝓝[≠] 0, PairAt (n+2) a r (time q s) (b s) (b (-s)) := by
    filter_upwards [self_mem_nhdsWithin,hl.filter_mono nhdsWithin_le_nhds,
      (ht.eventually (isolated q n he)).filter_mono nhdsWithin_le_nhds] with s hs hloc hi
    have hs' : s ≠ 0 := hs
    have hne : time q s ≠ (q:ℂ) := by
      intro heq
      unfold time at heq
      have hx : s^2 / 2 = 0 := by linear_combination -heq
      exact (div_ne_zero (pow_ne_zero 2 hs') (by norm_num : (2:ℂ) ≠ 0)) hx
    exact ⟨hloc.1,hloc.2.1,hloc.2.2.1 hs',hi hne,hloc.2.2.2⟩
  filter_upwards [self_mem_nhdsWithin,real_step.eventually pairs,imag_step.eventually pairs,
    step_limit.eventually (horizontal hb db),step_limit.eventually (vertical hb db rfl)]
    with h hp hm hu hx hy
  obtain ⟨tm,tp⟩ := times q h hp
  rw [tm] at hm
  rw [tp] at hu
  change (b (-step h)).re < a ∧ a < (b (step h)).re at hx
  have hr := both_real hm (hx.1.trans hx.2).ne'
  exact ⟨hm,⟨hr.1,hr.2,hx⟩,hu,⟨hy,conjugate_pair hu hy⟩⟩

#print axioms times
#print axioms sides
end CubicAppell.Split
end
end
section

/- A6: local splitting in the original heat variable, in a single fixed disk. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

def Rates (b : ℂ → ℂ) : Prop :=
  Tendsto (fun h : ℝ => (b (step h) - b (-step h))^2 / (h:ℂ))
    (𝓝[>] 0) (𝓝 8) ∧
  Tendsto (fun h : ℝ => (b (step h * Complex.I) - b (-(step h * Complex.I)))^2 / (h:ℂ))
    (𝓝[>] 0) (𝓝 (-8))

theorem rates {b : ℂ → ℂ} (db : HasDerivAt b 1 0) : Rates b := by
  have hs : ∀ᶠ h : ℝ in 𝓝[>] 0, (step h)^2 = 2*(h:ℂ) := by
    filter_upwards [self_mem_nhdsWithin] with h hp
    have hp' : 0 < h := hp
    rw [step,← Complex.ofReal_pow,Real.sq_sqrt (by positivity)]
    push_cast
    rfl
  constructor
  · have hl := ((gap_rate db).comp real_step).neg
    rw [neg_neg] at hl
    apply hl.congr'
    filter_upwards [hs] with h hh
    simp only [Function.comp_apply,hh]
    rw [show -(2*(h:ℂ))/2 = -(h:ℂ) by ring,div_neg_eq_neg_div,neg_neg]
  · apply ((gap_rate db).comp imag_step).congr'
    filter_upwards [hs] with h hh
    simp only [Function.comp_apply,mul_pow,Complex.I_sq,hh]
    rw [show -(2*(h:ℂ) * -1)/2 = (h:ℂ) by ring]

/-- The disk and the two-sided window are chosen before the heat increment.
    At the central heat the disk contains only the double root. -/
theorem real_splitting (q : ℝ) (n : ℕ) (he : (P (q:ℂ) (n+2)).discr = 0) :
    ∃ (a r δ : ℝ) (b : ℂ → ℂ), 0 < r ∧ 0 < δ ∧
      cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      (∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) ∧
      b 0 = (a:ℂ) ∧ HasDerivAt b 1 0 ∧
      (∀ h : ℝ, 0 < h → h < δ → Across (n+2) q a r b h) ∧ Rates b ∧
      Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  obtain ⟨_,z,hz,hd,ha,hdd,_⟩ := real_event q n he
  have eq : (z.re:ℂ) = z := Complex.ext rfl ha.symm
  rw [← eq] at hz hd hdd
  obtain ⟨b,r,hr,h0,h1,hp⟩ := parametrization _ _ n hz hd
  obtain ⟨δ,hδ,hw⟩ := Metric.mem_nhdsWithin_iff.mp (sides he h0 h1 hp)
  refine ⟨z.re,r,δ,b,hr,hδ,hz,hd,hdd,?_,h0,h1,?_,rates h1,gap_rate h1⟩
  · intro w hw'
    simpa only [time_zero,neg_zero,h0,or_self] using hp.self_of_nhds.2.2.2 w hw'
  · intro h hpos hh
    exact hw ⟨Metric.mem_ball.mpr (by simpa [Real.dist_eq,abs_of_pos hpos] using hh),hpos⟩

#print axioms rates
#print axioms real_splitting
end CubicAppell.Split
end
end
section

/- Compactify the exterior ray without assuming continuous labels for the roots. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Polynomial Filter Topology

def reversedAt (a t u : ℂ) : ℕ → ℂ
  | 0 => 1
  | 1 => 1+a*u
  | 2 => (1+a*u)^2 + 2*t*u^2
  | j+3 => (1+a*u)*reversedAt a t u (j+2) +
      2*t*((j:ℂ)+2)*u^2*reversedAt a t u (j+1) +
      (((j:ℂ)+2)*(j+1)/4)*u^3*reversedAt a t u j

theorem rev_zero (a t : ℂ) (m : ℕ) : reversedAt a t 0 m = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [reversedAt]
    | j+3 => simp [reversedAt,ih (j+2) (by omega)]

theorem rev_cont (a : ℂ) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => reversedAt a p.1 p.2 m) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp only [reversedAt]; fun_prop
    | j+3 =>
      have h2 := ih (j+2) (by omega)
      have h1 := ih (j+1) (by omega)
      have h0 := ih j (by omega)
      simp only [reversedAt.eq_4]
      fun_prop

theorem rev_eval (a t u : ℂ) (hu : u ≠ 0) (m : ℕ) :
    reversedAt a t u m = u^m * cubic t m (a + u⁻¹) := by
  simp only [cubic_as_eval]
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [reversedAt,P]
    | 1 | 2 => simp [reversedAt,P]; field_simp; ring
    | j+3 =>
      rw [reversedAt.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      simp only [eval_add,eval_mul,eval_C,eval_X,pow_add]
      field_simp
      ring

/-- A uniform exclusion on the whole closed ray, including its finite endpoint. -/
theorem clear_ray {q a r : ℝ} {n : ℕ} (hr : 0 < r)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0) :
    ∀ᶠ t : ℝ in 𝓝 q, ∀ x : ℝ, a+r ≤ x → cubic t (n+2) x ≠ 0 := by
  have h : ∀ᶠ t : ℝ in 𝓝 q, ∀ u ∈ Set.Icc (0:ℝ) r⁻¹,
      reversedAt a t u (n+2) ≠ 0 := by
    apply isCompact_Icc.eventually_forall_of_forall_eventually
      (P := fun t u : ℝ => reversedAt a t u (n+2) ≠ 0)
    intro u hu
    apply (rev_cont a (n+2)).continuousAt.eventually_ne
    change reversedAt a q u (n+2) ≠ 0
    by_cases h0 : u = 0
    · simp [h0,rev_zero]
    have hp := lt_of_le_of_ne hu.1 (Ne.symm h0)
    have hc := Complex.ofReal_ne_zero.mpr h0
    rw [rev_eval _ _ _ hc]
    apply mul_ne_zero (pow_ne_zero _ hc)
    intro hx
    have hne : (a:ℂ) + (u:ℂ)⁻¹ ≠ a := by
      intro he
      exact inv_ne_zero hc (add_left_cancel (he.trans (add_zero _).symm))
    have hlt := rightmost q n a hz hd _ hx (by simp) hne
    rw [← Complex.ofReal_inv,← Complex.ofReal_add,Complex.ofReal_re,Complex.ofReal_re] at hlt
    exact (not_lt_of_ge (le_add_of_nonneg_right (inv_pos.mpr hp).le)) hlt
  filter_upwards [h] with t ht
  intro x hx he
  have hx' : r ≤ x-a := by linarith
  have hp := hr.trans_le hx'
  have hu := ht (x-a)⁻¹ ⟨(inv_pos.mpr hp).le,by
    simpa only [one_div] using one_div_le_one_div_of_le hr hx'⟩
  apply hu
  rw [rev_eval _ _ _ (Complex.ofReal_ne_zero.mpr (inv_pos.mpr hp).ne'),
    Complex.ofReal_inv,inv_inv,Complex.ofReal_sub,add_sub_cancel,he,mul_zero]

#print axioms rev_eval
#print axioms clear_ray
end CubicAppell.Split
end
end
section

/- The isolated splitting really loses the top two real roots. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

theorem outside_left {a t r : ℝ} {m : ℕ} {u v : ℂ}
    (hp : PairAt m a r t u v)
    (hc : ∀ x : ℝ, a+r ≤ x → cubic t m x ≠ 0)
    (x : ℝ) (hx : cubic t m x = 0) :
    (x:ℂ) = u ∨ (x:ℂ) = v ∨ x ≤ a-r := by
  by_cases h : x ≤ a-r
  · exact Or.inr (Or.inr h)
  have hu : x < a+r := lt_of_not_ge (fun he => hc x he hx)
  have hball : dist (x:ℂ) (a:ℂ) < r := by
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact ((hp.2.2.2.2 _ hball).mp hx).imp_right Or.inl

def Top (m : ℕ) (q a r : ℝ) (b : ℂ → ℂ) (h : ℝ) : Prop :=
  Across m q a r b h ∧
  a-r < (b (-step h)).re ∧
  (∀ x : ℝ, cubic (q-h:ℝ) m x = 0 →
    (x:ℂ) = b (step h) ∨ (x:ℂ) = b (-step h) ∨ x ≤ a-r) ∧
  (∀ x : ℝ, cubic (q+h:ℝ) m x = 0 → x ≤ a-r)

theorem top_of_across {m : ℕ} {q a r h : ℝ} {b : ℂ → ℂ}
    (hp : Across m q a r b h)
    (hm : ∀ x : ℝ, a+r ≤ x → cubic (q-h:ℝ) m x ≠ 0)
    (hu : ∀ x : ℝ, a+r ≤ x → cubic (q+h:ℝ) m x ≠ 0) :
    Top m q a r b h := by
  obtain ⟨hl,hs,hr,ht⟩ := hp
  refine ⟨⟨hl,hs,hr,ht⟩,?_,outside_left hl hm,?_⟩
  · have hb := hl.2.1
    have he : ((b (-step h)).re:ℂ) = b (-step h) := Complex.ext rfl hs.2.1.symm
    rw [← he,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt] at hb
    linarith [hb.1]
  · intro x hx
    rcases outside_left hr hu x hx with h1 | h2 | h3
    · exact False.elim (ht.1.ne (congrArg Complex.im h1))
    · exact False.elim (ht.2.2.ne' (congrArg Complex.im h2))
    · exact h3

/-- Below the event the pair is the rightmost real pair, not just a real pair.
    Above the event all real roots lie to the left of the fixed disk. -/
theorem rightmost_split (q : ℝ) (n : ℕ) (he : (P (q:ℂ) (n+2)).discr = 0) :
    ∃ (a r δ : ℝ) (b : ℂ → ℂ), 0 < r ∧ 0 < δ ∧
      cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      (∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) ∧
      b 0 = (a:ℂ) ∧ HasDerivAt b 1 0 ∧
      (∀ h : ℝ, 0 < h → h < δ → Top (n+2) q a r b h) ∧ Rates b ∧
      Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  obtain ⟨a,r,d,b,hr,hd,hz,h1,h2,ha,h0,hb,hs,hg,hc⟩ := real_splitting q n he
  have hn := clear_ray hr hz h1
  obtain ⟨ε,hε,hw⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨a,r,min d ε,b,hr,lt_min hd hε,hz,h1,h2,ha,h0,hb,?_,hg,hc⟩
  intro h hp hh
  obtain ⟨hsmall,heps⟩ := lt_min_iff.mp hh
  apply top_of_across (hs h hp hsmall)
  · apply hw (a := q-h)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · apply hw (a := q+h)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

#check rightmost_split
#print axioms top_of_across
#print axioms rightmost_split
end CubicAppell.Split
end
end
section

/- Independent parameters q, k for the exponent z*w + q*w^2 + (k/3)*w^3. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial

def Q {R : Type*} [CommRing R] (q k : R) : ℕ → R[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 + C (2*q)
  | j+3 => X * Q q k (j+2) + C (2*q*(j+2))*Q q k (j+1) +
      C (k*((j:R)+2)*(j+1))*Q q k j

def power (m : ℕ) (l t : ℂ) := Q (-t/(2*m)) (-t*l/m^2) m

theorem at_quarter (q : ℂ) (m : ℕ) : Q q (1/4) m = P q m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [Q,P]
    | j+3 =>
      rw [Q.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [show (1/4:ℂ)*(j+2)*(j+1) = (j+2)*(j+1)/4 by ring]

theorem Q_diff (q k : ℂ) (n : ℕ) :
    (Q q k (n+1)).derivative = C ((n:ℂ)+1)*Q q k n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Q,pow_two,map_ofNat,derivative_mul] <;> ring
    | j+3 =>
      rw [Q.eq_4 q k (j+1)]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [Q.eq_4 q k j]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,map_ofNat]
      ring

theorem Q_map {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (q k : R) (n : ℕ) : (Q q k n).map φ = Q (φ q) (φ k) n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [Q,map_ofNat]
    | j+3 =>
      rw [Q.eq_4,Q.eq_4]
      simp only [Polynomial.map_add,Polynomial.map_mul,map_X,map_C,
        ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      simp only [map_mul,map_add,map_natCast,map_one,map_ofNat]

private theorem lower {R : Type*} [CommRing R] [Nontrivial R] {p b : R[X]} {n : ℕ}
    (hp : p.Monic ∧ p.natDegree = n) (hb : b.natDegree < n) :
    (p+b).Monic ∧ (p+b).natDegree = n := by
  have h : b.natDegree < p.natDegree := hp.2.symm ▸ hb
  exact ⟨hp.1.add_of_left (degree_lt_degree (by exact h)),
    (natDegree_add_eq_left_of_natDegree_lt h).trans hp.2⟩

theorem Q_shape {R : Type*} [CommRing R] [Nontrivial R] (q k : R) (m : ℕ) : (Q q k m).Monic ∧ (Q q k m).natDegree = m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 => simp [Q]
    | 1 => simp [Q]
    | 2 =>
      rw [Q.eq_3]
      exact lower ⟨monic_X_pow _,by simp⟩ (by rw [natDegree_C]; decide)
    | j+3 =>
      obtain ⟨h2,d2⟩ := ih (j+2) (by omega)
      have d1 := (ih (j+1) (by omega)).2
      have d0 := (ih j (by omega)).2
      rw [Q.eq_4]
      apply lower
      · apply lower
        · exact ⟨monic_X.mul h2,by rw [monic_X.natDegree_mul h2,natDegree_X,d2]; omega⟩
        · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)
      · exact lt_of_le_of_lt (natDegree_C_mul_le _ _) (by omega)


#print axioms at_quarter
#print axioms Q_diff
#print axioms Q_map
#print axioms Q_shape
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem Q_eval (q k b x : ℂ) (m : ℕ) :
    (Q (q*b^2) (k*b^3) m).eval (b*x) = b^m * (Q q k m).eval x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [Q] <;> ring
    | j+3 =>
      rw [Q.eq_4 _ _ j,Q.eq_4 q k j]
      simp only [eval_add,eval_mul,eval_X,eval_C,ih (j+2) (by omega),ih (j+1) (by omega),
        ih j (by omega),pow_add]
      ring

theorem Q_scale (q k b : ℂ) (hb : b ≠ 0) (m : ℕ) :
    Q (q*b^2) (k*b^3) m = (Q q k m).scaleRoots b := by
  apply Polynomial.funext
  intro y
  obtain ⟨x,rfl⟩ : ∃ x, y = b*x := ⟨y/b,(mul_div_cancel₀ _ hb).symm⟩
  rw [Q_eval]
  have h := scaleRoots_eval₂_mul (p := Q q k m) (RingHom.id ℂ) x b
  rw [(Q_shape q k m).2] at h
  exact h.symm

theorem res_Q (q k : ℂ) (n : ℕ) :
    (Q q k (n+1)).discr = ((-1:ℂ)^((n+1)*n/2))⁻¹ * (((n:ℂ)+1)^(n+1) *
      resultant (Q q k (n+1)) (Q q k n) (n+1) n) := by
  obtain ⟨hm,hdeg⟩ := Q_shape q k (n+1)
  have hp : 0 < (Q q k (n+1)).degree :=
    natDegree_pos_iff_degree_pos.mp (by rw [hdeg]; omega)
  have he := resultant_deriv hp
  rw [hdeg,hm.leadingCoeff,mul_one,Nat.add_sub_cancel,Q_diff,resultant_C_mul_right] at he
  rw [he,inv_mul_cancel_left₀ (pow_ne_zero _ (by norm_num : (-1:ℂ) ≠ 0))]

theorem disc_scale (q k b : ℂ) (hb : b ≠ 0) (m : ℕ) :
    (Q (q*b^2) (k*b^3) m).discr = b^(m*(m-1)) * (Q q k m).discr := by
  cases m with
  | zero =>
    have e := discr_C (1:ℂ)
    simp only [map_one] at e
    simp [Q,e]
  | succ n =>
    rw [res_Q,res_Q,Q_scale q k b hb,Q_scale q k b hb]
    have he := resultant_scaleRoots (Q q k (n+1)) (Q q k n) b
    rw [natDegree_scaleRoots,natDegree_scaleRoots,(Q_shape q k (n+1)).2,(Q_shape q k n).2] at he
    rw [he]
    simp only [Nat.add_sub_cancel]
    ring

def tick (m : ℕ) (l q : ℂ) : ℂ := -128*l^2/(m:ℂ)*q^3

theorem disc_clock (m : ℕ) (l q : ℂ) (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    (power m l (tick m l q)).discr =
      (8*l*q/m)^(m*(m-1)) * (P q m).discr := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*l*q/m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl) hq) hn
  rw [← at_quarter,← disc_scale _ _ _ hb,power,tick]
  congr 2 <;> field_simp <;> ring

#print axioms Q_scale
#print axioms res_Q
#print axioms disc_scale
#print axioms disc_clock
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def Jump (f : ℝ → ℤ) (x : ℝ) (d : ℤ) : Prop :=
  (∀ᶠ y in 𝓝[<] x, f y = f x) ∧ (∀ᶠ y in 𝓝[>] x, f y = f x + d)

def cut (S : Finset ℝ) (x : ℝ) : ℤ := ∑ y ∈ S, if y < x then 1 else 0

theorem cut_jump (S : Finset ℝ) (x : ℝ) :
    Jump (cut S) x (if x ∈ S then 1 else 0) := by
  have h : ∀ᶠ t in 𝓝 x, ∀ y ∈ S, y ≠ x → (y < t ↔ y < x) := by
    rw [eventually_all_finset]
    intro y _
    rcases lt_trichotomy y x with hl|he|hr
    · filter_upwards [Ioi_mem_nhds hl] with t ht
      exact fun _ => iff_of_true ht hl
    · exact Eventually.of_forall fun _ hy => (hy he).elim
    · filter_upwards [Iio_mem_nhds hr] with t ht
      exact fun _ => iff_of_false (not_lt.mpr (le_of_lt ht)) hr.not_gt
  constructor
  · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hh
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : y = x
    · have htx : t < x := ht
      simp [he,htx.not_gt]
    · simp only [hh y hy he]
  · filter_upwards [self_mem_nhdsWithin,h.filter_mono nhdsWithin_le_nhds] with t ht hh
    have e : (if x ∈ S then (1:ℤ) else 0) = ∑ y ∈ S, if y = x then 1 else 0 :=
      (Finset.sum_ite_eq' S x (fun _ => (1:ℤ))).symm
    unfold cut
    rw [e,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro y hy
    by_cases he : y = x
    · have htx : x < t := ht
      simp [he,htx]
    · simp only [hh y hy he,he,↓reduceIte,add_zero]

theorem cut_bot (S : Finset ℝ) : ∀ᶠ x in atBot, cut S x = 0 := by
  obtain ⟨b,hb⟩ := S.bddBelow
  filter_upwards [eventually_le_atBot b] with x hx
  exact Finset.sum_eq_zero fun y hy => by simp [not_lt.mpr (hx.trans (hb hy))]

theorem cut_top (S : Finset ℝ) : ∀ᶠ x in atTop, cut S x = S.card := by
  obtain ⟨b,hb⟩ := S.bddAbove
  filter_upwards [eventually_gt_atTop b] with x hx
  unfold cut
  rw [Finset.sum_boole, Finset.filter_true_of_mem (fun y hy => lt_of_le_of_lt (hb hy) hx)]

theorem cut_left (S : Finset ℝ) (h : ∀ x ∈ S, x < 0) :
    ∀ᶠ t in 𝓝[<] (0:ℝ), cut S t = S.card := by
  filter_upwards [(cut_jump S 0).1] with t ht
  rw [ht,cut,Finset.sum_boole,Finset.filter_true_of_mem h]

theorem flat {U : Set ℝ} (hU : IsPreconnected U) {f : ℝ → ℤ}
    (hf : ∀ x ∈ U, Jump f x 0) {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    f x = f y := by
  apply hU.constant _ hx hy
  intro z hz
  obtain ⟨hl,hr⟩ := hf z hz
  rw [eventually_nhdsWithin_iff] at hl hr
  have he : f =ᶠ[𝓝 z] fun _ => f z := by
    filter_upwards [hl,hr] with t h1 h2
    rcases lt_trichotomy t z with h|h|h
    · exact h1 h
    · exact congrArg f h
    · exact (h2 h).trans (add_zero _)
  exact (continuousAt_const.congr he.symm).continuousWithinAt

theorem balance {U : Set ℝ} (hU : IsPreconnected U) {f : ℝ → ℤ} {A B : Finset ℝ}
    (hf : ∀ x ∈ U, Jump f x ((if x ∈ B then 1 else 0) - (if x ∈ A then 1 else 0)))
    {x y : ℝ} (hx : x ∈ U) (hy : y ∈ U) :
    f x + cut A x - cut B x = f y + cut A y - cut B y := by
  apply flat hU (f := fun t => f t + cut A t - cut B t) _ hx hy
  intro t ht
  obtain ⟨hl,hr⟩ := hf t ht
  constructor
  · filter_upwards [hl,(cut_jump A t).1,(cut_jump B t).1] with u h i j
    simp only [h,i,j]
  · filter_upwards [hr,(cut_jump A t).2,(cut_jump B t).2] with u h i j
    rw [h,i,j]; ring

#print axioms cut_jump
#print axioms flat
#print axioms balance
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def flag (f g : ℝ → ℝ) (x : ℝ) : ℤ :=
  if f x = 0 ∨ f x*g x < 0 then 1 else 0

theorem flag_one {f g : ℝ → ℝ} {x : ℝ} (h : f x*g x < 0) : flag f g x = 1 := by
  simp [flag,h]

theorem flag_zero {f g : ℝ → ℝ} {x : ℝ} (h : 0 < f x*g x) : flag f g x = 0 := by
  have hn : f x ≠ 0 := left_ne_zero_of_mul h.ne'
  simp [flag,hn,h.not_gt]

theorem change_sign {f : ℝ → ℝ} {x c : ℝ} (hd : HasDerivAt f c x)
    (hz : f x = 0) (hc : 0 < c) :
    (∀ᶠ y in 𝓝[<] x, f y < 0) ∧ (∀ᶠ y in 𝓝[>] x, 0 < f y) := by
  have he := hd.tendsto_slope.eventually (Ioi_mem_nhds hc)
  rw [← nhdsLT_sup_nhdsGT,Filter.eventually_sup] at he
  simp only [slope_def_field,hz,sub_zero] at he
  constructor
  · filter_upwards [he.1,self_mem_nhdsWithin] with y h hy
    have hu : y-x < 0 := sub_neg.mpr hy
    have hv := mul_neg_of_pos_of_neg h hu
    rwa [div_mul_cancel₀ _ hu.ne] at hv
  · filter_upwards [he.2,self_mem_nhdsWithin] with y h hy
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hy)).mp h

theorem flag_jump {f g : ℝ → ℝ} {x a b : ℝ}
    (hf : HasDerivAt f a x) (hg : HasDerivAt g b x)
    (ha : f x = 0 → 0 < a*g x) (hb : g x = 0 → f x*b < 0) :
    Jump (flag f g) x ((if g x = 0 then 1 else 0) - (if f x = 0 then 1 else 0)) := by
  have hd := hf.mul hg
  by_cases hz : f x = 0
  · have hn := right_ne_zero_of_mul (ha hz).ne'
    obtain ⟨hl,hr⟩ := change_sign hd (by simp [hz]) (by simpa [hz] using ha hz)
    constructor
    · filter_upwards [hl] with y hy
      rw [flag_one hy]; simp [flag,hz]
    · filter_upwards [hr] with y hy
      rw [flag_zero hy]; simp [flag,hz,hn]
  by_cases hw : g x = 0
  · obtain ⟨hl,hr⟩ := change_sign hd.neg (by simp [hw]) (by simpa [hw] using hb hw)
    constructor
    · filter_upwards [hl] with y hy
      rw [flag_zero (neg_neg_iff_pos.mp hy)]; simp [flag,hz,hw]
    · filter_upwards [hr] with y hy
      rw [flag_one (neg_pos.mp hy)]; simp [flag,hz,hw]
  have he : ∀ᶠ y in 𝓝 x, flag f g y = flag f g x := by
    rcases lt_or_gt_of_ne (mul_ne_zero hz hw) with h|h
    · filter_upwards [hd.continuousAt.eventually (Iio_mem_nhds h)] with y hy
      exact (flag_one hy).trans (flag_one h).symm
    · filter_upwards [hd.continuousAt.eventually (Ioi_mem_nhds h)] with y hy
      exact (flag_zero hy).trans (flag_zero h).symm
  simp only [hw,hz,↓reduceIte,sub_self,Jump,add_zero]
  exact ⟨he.filter_mono nhdsWithin_le_nhds,he.filter_mono nhdsWithin_le_nhds⟩

#print axioms flag_jump
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- Twice the quadratic coefficient and twelve times the cubic coefficient. -/
def W (c d : ℝ) : ℕ → ℝ[X]
  | 0 => 1
  | 1 => X
  | 2 => X^2 + C c
  | j+3 => X * W c d (j+2) + C (c*(j+2))*W c d (j+1) +
      C (d*(((j:ℝ)+2)*(j+1)/4))*W c d j

abbrev val (c d : ℝ) (m : ℕ) (x : ℝ) := (W c d m).eval x

theorem W_heat (q : ℝ) (n : ℕ) : W (2*q) 1 n = P q n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [W,P]
    | j+3 =>
      rw [W.eq_4,P.eq_4,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega),one_mul]

theorem W_diff (c d : ℝ) (n : ℕ) :
    (W c d (n+1)).derivative = C ((n:ℝ)+1)*W c d n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [W,pow_two,map_ofNat,derivative_mul] <;> ring
    | j+3 =>
      rw [W.eq_4 c d (j+1)]
      simp only [map_add,derivative_mul,derivative_C,derivative_X,zero_mul,zero_add,
        one_mul,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [W.eq_4 c d j]
      simp only [Nat.cast_add,Nat.cast_one,Nat.cast_ofNat,map_add,map_mul,map_one,
        map_ofNat,div_eq_mul_inv]
      ring

theorem val_deriv (c d : ℝ) (n : ℕ) (x : ℝ) :
    HasDerivAt (val c d (n+1)) (((n:ℝ)+1)*val c d n x) x := by
  simpa only [W_diff,eval_mul,eval_C] using (W c d (n+1)).hasDerivAt x

theorem W_ne (c d : ℝ) (m : ℕ) : W c d m ≠ 0 := by
  induction m with
  | zero => simp [W]
  | succ n ih =>
    intro h
    have ht := W_diff c d n
    rw [h,map_zero] at ht
    have hc : C ((n:ℝ)+1) ≠ 0 := C_ne_zero.mpr (by positivity)
    exact mul_ne_zero hc ih ht.symm

def rootsR (c d : ℝ) (n : ℕ) := (W c d n).roots.toFinset

@[simp] theorem in_roots (c d : ℝ) (n : ℕ) (x : ℝ) :
    x ∈ rootsR c d n ↔ val c d n x = 0 := by
  rw [rootsR,Multiset.mem_toFinset,mem_roots (W_ne _ _ _)]
  rfl

theorem val_cont {E : Type*} [TopologicalSpace E] {c d x : E → ℝ}
    (hc : Continuous c) (hd : Continuous d) (hx : Continuous x) (m : ℕ) :
    Continuous (fun p => val (c p) (d p) m (x p)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp only [val,W,eval_add,eval_pow,eval_X,eval_C,eval_one]; fun_prop
    | j+3 =>
      have h2 := ih (j+2) (by omega)
      have h1 := ih (j+1) (by omega)
      have h0 := ih j (by omega)
      simp only [val,W.eq_4,eval_add,eval_mul,eval_X,eval_C]
      fun_prop

#print axioms W_heat
#print axioms W_diff
#print axioms in_roots
#print axioms val_cont
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem scale (c d b x : ℝ) (m : ℕ) :
    val (c*b^2) (d*b^3) m (b*x) = b^m * val c d m x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 | 2 => simp [val,W] <;> ring
    | j+3 =>
      unfold val at *
      rw [W.eq_4 _ _ j,W.eq_4 c d j]
      simp only [eval_add,eval_mul,eval_X,eval_C,ih (j+2) (by omega),ih (j+1) (by omega),
        ih j (by omega),pow_add]
      ring

theorem scale_card (c d b : ℝ) (hb : b ≠ 0) (m : ℕ) :
    (rootsR c d m).card = (rootsR (c*b^2) (d*b^3) m).card := by
  apply Finset.card_bij (fun x _ => b*x)
  · intro x hx
    rw [in_roots,scale,(in_roots _ _ _ _).mp hx,mul_zero]
  · intro x _ y _ h
    exact mul_left_cancel₀ hb h
  · intro y hy
    refine ⟨y/b,?_,mul_div_cancel₀ _ hb⟩
    rw [in_roots] at hy ⊢
    have e := scale c d b (y/b) m
    rw [mul_div_cancel₀ _ hb,hy] at e
    exact (mul_eq_zero.mp e.symm).resolve_left (pow_ne_zero m hb)

@[simp] theorem pure (n : ℕ) (x : ℝ) : val 0 0 n x = x^n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [val,W]
    | j+3 =>
      unfold val at *
      rw [W.eq_4]
      simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,ih (j+2) (by omega)]
      ring

theorem lead (c d : ℝ) (n : ℕ) {l : Filter ℝ}
    (h : Tendsto (fun x : ℝ => x⁻¹) l (𝓝 0)) (hne : ∀ᶠ x in l, x ≠ 0) :
    ∀ᶠ x in l, 0 < (x⁻¹)^n * val c d n x := by
  have hc : Continuous (fun u : ℝ => val (c*u^2) (d*u^3) n 1) :=
    val_cont (by fun_prop) (by fun_prop) continuous_const _
  have he : 0 < val (c*0^2) (d*0^3) n 1 := by simp
  filter_upwards [h.eventually (hc.continuousAt.eventually (Ioi_mem_nhds he)),hne] with x hx h0
  rw [← scale,inv_mul_cancel₀ h0]
  exact hx

theorem flag_bot (c d : ℝ) (n : ℕ) :
    ∀ᶠ x in atBot, flag (val c d (n+1)) (val c d n) x = 1 := by
  have hn : ∀ᶠ x : ℝ in atBot, x ≠ 0 := (eventually_lt_atBot 0).mono fun _ h => h.ne
  filter_upwards [lead c d (n+1) tendsto_inv_atBot_zero hn,
    lead c d n tendsto_inv_atBot_zero hn,eventually_lt_atBot 0] with x h1 h2 hx
  have e := mul_pos h1 h2
  rw [mul_mul_mul_comm,pow_succ,mul_right_comm ((x⁻¹)^n),← pow_two] at e
  have hl := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg ((x⁻¹)^n)) (inv_nonpos.mpr hx.le)
  apply flag_one
  by_contra! hge
  exact e.not_ge (mul_nonpos_of_nonpos_of_nonneg hl hge)

theorem flag_top (c d : ℝ) (n : ℕ) :
    ∀ᶠ x in atTop, flag (val c d (n+1)) (val c d n) x = 0 := by
  have hn : ∀ᶠ x : ℝ in atTop, x ≠ 0 := (eventually_gt_atTop 0).mono fun _ h => h.ne'
  filter_upwards [lead c d (n+1) tendsto_inv_atTop_zero hn,
    lead c d n tendsto_inv_atTop_zero hn,eventually_gt_atTop 0] with x h1 h2 hx
  have hp := inv_pos.mpr hx
  exact flag_zero (mul_pos (pos_of_mul_pos_right h1 (by positivity))
    (pos_of_mul_pos_right h2 (by positivity)))

#print axioms scale
#print axioms scale_card
#print axioms flag_bot
#print axioms flag_top
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def Opp (c d : ℝ) (n : ℕ) (x : ℝ) : Prop :=
  val c d n x = 0 → val c d (n+1) x * (W c d n).derivative.eval x < 0

theorem inter_step {c d x : ℝ} {n : ℕ} {S T : Finset ℝ}
    (h : Opp c d n x) (hs : x ∈ S ↔ val c d (n+1) x = 0)
    (ht : x ∈ T ↔ val c d n x = 0) :
    Jump (flag (val c d (n+1)) (val c d n)) x
      ((if x ∈ T then 1 else 0) - (if x ∈ S then 1 else 0)) := by
  simp only [hs,ht]
  apply flag_jump (val_deriv _ _ _ _) ((W c d n).hasDerivAt x) _ h
  intro hz
  have hn : val c d n x ≠ 0 := by
    intro he
    have hneg := h he
    simp [hz] at hneg
  rw [mul_assoc,← sq]
  exact mul_pos (by positivity) (sq_pos_of_ne_zero hn)

theorem herm_rec (c : ℝ) (n : ℕ) (x : ℝ) :
    val c 0 (n+2) x = x*val c 0 (n+1) x + c*((n:ℝ)+1)*val c 0 n x := by
  unfold val
  cases n with
  | zero => simp [W,pow_two]
  | succ j =>
    rw [W.eq_4]
    simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
    ring

theorem herm_adj (c x : ℝ) (hc : c ≠ 0) (n : ℕ) :
    val c 0 (n+1) x = 0 → val c 0 n x ≠ 0 := by
  induction n with
  | zero => simp [val,W]
  | succ n ih =>
    intro hz hw
    rw [herm_rec,hw,mul_zero,zero_add] at hz
    exact mul_ne_zero (mul_ne_zero hc (by positivity)) (ih hw) hz

theorem herm_simple (c x : ℝ) (hc : c ≠ 0) (m : ℕ) (h : val c 0 m x = 0) :
    (W c 0 m).derivative.eval x ≠ 0 := by
  cases m with
  | zero => simp [val,W] at h
  | succ n =>
    rw [W_diff,eval_mul,eval_C]
    exact mul_ne_zero (by positivity) (herm_adj c x hc n h)

theorem herm_opp (n : ℕ) (x : ℝ) : Opp (-1) 0 n x := by
  intro h
  cases n with
  | zero => simp [val,W] at h
  | succ n =>
    have hne := herm_simple (-1) x (by norm_num) _ h
    rw [herm_rec,h,mul_zero,zero_add,W_diff,eval_mul,eval_C]
    rw [W_diff,eval_mul,eval_C] at hne
    unfold val
    rw [neg_one_mul,neg_mul,neg_mul,← sq]
    exact neg_neg_of_pos (sq_pos_of_ne_zero hne)

theorem herm_neg (n : ℕ) : (rootsR (-1) 0 n).card = n := by
  induction n with
  | zero => simp [rootsR,W]
  | succ n ih =>
    let A := rootsR (-1) 0 (n+1)
    let B := rootsR (-1) 0 n
    obtain ⟨x,hx,h1,h2⟩ := ((flag_bot (-1) 0 n).and ((cut_bot A).and (cut_bot B))).exists
    obtain ⟨y,hy,h3,h4⟩ := ((flag_top (-1) 0 n).and ((cut_top A).and (cut_top B))).exists
    have e := balance isPreconnected_univ (A := A) (B := B)
      (fun u _ => inter_step (herm_opp n u) (in_roots _ _ _ _) (in_roots _ _ _ _))
      (Set.mem_univ x) (Set.mem_univ y)
    rw [hx,h1,h2,hy,h3,h4] at e
    change B.card = n at ih
    change A.card = _
    omega

#print axioms inter_step
#print axioms herm_simple
#print axioms herm_neg
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

abbrev cold (n : ℕ) (x : ℝ) := (P (0:ℝ) n).eval x

def Triple (a b c : ℝ) : Prop :=
  (0 ≤ b*c → c ≠ 0 → a*c < 0) ∧ (c = 0 → a*b < 0)

theorem shift {a b c x k : ℝ} (h : Triple a b c) (hx : x < 0) (hk : 0 < k) :
    Triple b c (x*c + k*a) := by
  by_cases hc : c = 0
  · have hba : k*(a*b) < 0 := mul_neg_of_pos_of_neg hk (h.2 hc)
    have hd : b*(x*c + k*a) < 0 := by rw [hc]; nlinarith
    exact ⟨fun _ _ => hd,fun he => (right_ne_zero_of_mul hd.ne he).elim⟩
  have hn : 0 ≤ c*(x*c + k*a) → b*c < 0 := by
    intro ht
    by_contra! he
    have hneg := mul_neg_of_pos_of_neg hk (h.1 he hc)
    have hneg' := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hc)
    linarith only [ht,hneg,hneg']
  constructor
  · intro hcd hd
    have hp : 0 < c*(x*c+k*a) := lt_of_le_of_ne hcd (mul_ne_zero hc hd).symm
    have hmul := mul_neg_of_neg_of_pos (hn hcd) hp
    apply lt_of_mul_lt_mul_right _ (sq_nonneg c)
    rw [zero_mul]
    convert hmul using 1
    ring
  · intro hd
    apply hn
    simp [hd]

theorem cold_triple (n : ℕ) {x : ℝ} (hx : x < 0) :
    Triple (cold n x) (cold (n+1) x) (cold (n+2) x) := by
  induction n with
  | zero =>
    have h := mul_neg_of_neg_of_pos hx (sq_pos_of_ne_zero hx.ne)
    simp [cold,P,Triple,h.not_ge, hx.ne]
  | succ n ih =>
    have h := shift ih hx (by positivity : 0 < ((n:ℝ)+2)*(n+1)/4)
    change Triple _ _ ((P (0:ℝ) (n+3)).eval x)
    rw [P.eq_4]
    simpa only [eval_add,eval_mul,eval_X,eval_C,mul_zero,zero_mul,add_zero] using h

theorem cold_sturm (n : ℕ) {x : ℝ} (hx : x < 0) (hz : cold (n+1) x = 0) :
    cold (n+2) x * cold n x < 0 := by
  have h := cold_triple n hx
  have hn : cold (n+2) x ≠ 0 := by
    intro he
    have h1 := h.2 he
    simp [hz] at h1
  rw [mul_comm]
  exact h.1 (by simp [hz]) hn

#print axioms cold_sturm
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem cold_rec (j : ℕ) (x : ℝ) : cold (j+3) x =
    x*cold (j+2) x + (((j:ℝ)+2)*(j+1)/4)*cold j x := by
  unfold cold
  rw [P.eq_4]
  simp

theorem cold_origin (n : ℕ) :
    (n%3 = 0 → 0 < cold n 0) ∧ (n%3 ≠ 0 → cold n 0 = 0) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => norm_num [cold,P]
    | j+3 =>
      rw [cold_rec,zero_mul,zero_add]
      obtain ⟨h1,h2⟩ := ih j (by omega)
      constructor
      · intro e
        exact mul_pos (by positivity) (h1 (by omega))
      · intro e
        rw [h2 (by omega),mul_zero]

theorem cold_pos (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < cold n x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [cold,P,hx]
    | j+3 =>
      rw [cold_rec]
      exact add_pos (mul_pos hx (ih (j+2) (by omega))) (mul_pos (by positivity) (ih j (by omega)))

theorem cold_left (n : ℕ) : ∀ᶠ x in 𝓝[<] (0:ℝ),
    (n%3 = 1 → cold n x < 0) ∧ (n%3 ≠ 1 → 0 < cold n x) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases he : n%3 = 0
    · have ht := ((P (0:ℝ) n).continuous.continuousAt (x := 0)).eventually
        (Ioi_mem_nhds ((cold_origin n).1 he))
      filter_upwards [ht.filter_mono nhdsWithin_le_nhds] with x h
      exact ⟨fun h' => by omega,fun _ => h⟩
    match n with
    | 0 => omega
    | 1 | 2 =>
      filter_upwards [self_mem_nhdsWithin] with x h
      have hx : x < 0 := h
      norm_num [cold,P,hx,sq_pos_of_ne_zero hx.ne]
    | j+3 =>
      filter_upwards [ih j (by omega),ih (j+2) (by omega),self_mem_nhdsWithin] with x h g hx
      have hneg : x < 0 := hx
      rw [cold_rec]
      constructor
      · intro e
        exact add_neg (mul_neg_of_neg_of_pos hneg (g.2 (by omega)))
          (mul_neg_of_pos_of_neg (by positivity) (h.1 (by omega)))
      · intro e
        exact add_pos (mul_pos_of_neg_of_neg hneg (g.1 (by omega)))
          (mul_pos (by positivity) (h.2 (by omega)))

theorem at_cold (n : ℕ) : val 0 1 n = cold n := by
  unfold val cold
  have h := W_heat 0 n
  rw [mul_zero] at h
  rw [h]

theorem cold_flag (n : ℕ) :
    ∀ᶠ x in 𝓝[<] (0:ℝ), flag (val 0 1 (n+1)) (val 0 1 n) x = if n%3 = 2 then 0 else 1 := by
  filter_upwards [cold_left n,cold_left (n+1)] with x h g
  rw [at_cold,at_cold]
  split
  · exact flag_zero (mul_pos (g.2 (by omega)) (h.2 (by omega)))
  · apply flag_one
    by_cases he : n%3 = 0
    · exact mul_neg_of_neg_of_pos (g.1 (by omega)) (h.2 (by omega))
    · exact mul_neg_of_pos_of_neg (g.2 (by omega)) (h.1 (by omega))

#print axioms cold_origin
#print axioms cold_pos
#print axioms cold_flag
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem cold_opp (n : ℕ) {x : ℝ} (hx : x < 0) : Opp 0 1 n x := by
  intro hz
  rw [at_cold] at hz
  cases n with
  | zero => simp [cold,P] at hz
  | succ n =>
    rw [W_diff,eval_mul,eval_C,at_cold,mul_left_comm]
    change ((n:ℝ)+1) * (cold (n+2) x * val 0 1 n x) < 0
    rw [at_cold]
    exact mul_neg_of_pos_of_neg (by positivity) (cold_sturm n hx hz)

def below (n : ℕ) : Finset ℝ := (rootsR 0 1 n).filter (· < 0)

theorem in_below (n : ℕ) {x : ℝ} (hx : x < 0) :
    x ∈ below n ↔ val 0 1 n x = 0 := by simp [below,hx]

theorem below_end (n : ℕ) : ∀ᶠ x in 𝓝[<] (0:ℝ), cut (below n) x = (below n).card :=
  cut_left _ (fun _ h => (Finset.mem_filter.mp h).2)

theorem cold_neg (n : ℕ) : (below n).card = n/3 := by
  induction n with
  | zero => simp [below,rootsR,W]
  | succ n ih =>
    obtain ⟨x,hx,h1,h2,hx0⟩ := ((flag_bot 0 1 n).and ((cut_bot (below (n+1))).and
      ((cut_bot (below n)).and (eventually_lt_atBot 0)))).exists
    obtain ⟨y,hy,h3,h4,hy0⟩ := ((cold_flag n).and ((below_end (n+1)).and
      ((below_end n).and self_mem_nhdsWithin))).exists
    have e := balance (isPreconnected_Iio (a := (0:ℝ))) (A := below (n+1)) (B := below n)
      (fun _ h => inter_step (cold_opp n h) (in_below _ h) (in_below _ h))
      (show x ∈ Set.Iio (0:ℝ) from hx0) hy0
    rw [hx,h1,h2,hy,h3,h4] at e
    split at e <;> omega

theorem cold_card (n : ℕ) :
    (rootsR 0 1 n).card = n/3 + if n%3 = 0 then 0 else 1 := by
  have hv := fun x => congrFun (at_cold n) x
  have hs : rootsR 0 1 n = if n%3 = 0 then below n else insert 0 (below n) := by
    ext x
    rcases lt_trichotomy x 0 with h|rfl|h
    · split <;> simp [below,h,h.ne]
    · split
      · rename_i he
        simp [below,hv,((cold_origin n).1 he).ne']
      · rename_i he
        simp [hv,(cold_origin n).2 he]
    · split <;> simp [below,h.not_gt,h.ne',hv,(cold_pos n h).ne']
  rw [hs]
  split
  · simp [cold_neg]
  · rw [Finset.card_insert_of_notMem (by simp [below]),cold_neg]

theorem herm_pos_val (m : ℕ) {x : ℝ} (hx : 0 < x) : 0 < val 1 0 m x := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 => simp [val,W,hx]
    | n+2 =>
      rw [herm_rec]
      exact add_pos (mul_pos hx (ih (n+1) (by omega))) (mul_pos (by positivity) (ih n (by omega)))

theorem herm_origin (m : ℕ) : val 1 0 m 0 = 0 ↔ m%2 = 1 := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    match m with
    | 0 | 1 => norm_num [val,W]
    | n+2 =>
      rw [herm_rec,zero_mul,zero_add,mul_eq_zero,ih n (by omega)]
      have h : (1:ℝ)*(n+1) ≠ 0 := by positivity
      simp only [h,false_or]
      omega

theorem herm_pos (m : ℕ) : (rootsR 1 0 m).card = m%2 := by
  have ht : ∀ x ∈ rootsR 1 0 m, x = 0 := by
    intro x hx
    rw [in_roots] at hx
    rcases lt_trichotomy x 0 with h|h|h
    · have e := scale 1 0 (-1) x m
      rw [hx,mul_zero] at e
      norm_num at e
      exact ((herm_pos_val m (neg_pos.mpr h)).ne' e).elim
    · exact h
    · exact ((herm_pos_val m h).ne' hx).elim
  by_cases he : m%2 = 1
  · have h0 := (in_roots 1 0 m 0).mpr ((herm_origin m).mpr he)
    have hh : rootsR 1 0 m = {0} := by
      ext x
      simp only [Finset.mem_singleton]
      exact ⟨ht x,fun hx => hx.symm ▸ h0⟩
    rw [hh,Finset.card_singleton,he]
  · have h0 : rootsR 1 0 m = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro x hx
      exact he ((herm_origin m).mp ((in_roots _ _ _ _).mp ((ht x hx) ▸ hx)))
    rw [h0,Finset.card_empty]; omega

#print axioms cold_neg
#print axioms cold_card
#print axioms herm_pos
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def heats (m : ℕ) : Set ℝ := {q | (P (q:ℂ) m).discr = 0}

theorem small_heats {m : ℕ} (h : m < 2) : heats m = ∅ := by
  have hd : ∀ q : ℝ, (P (q:ℂ) m).discr = 1 := by
    intro q
    interval_cases m
    · simpa [P] using (discr_C (1:ℂ))
    · exact discr_of_degree_eq_one (by simp [P])
  ext x
  simp [heats,hd]

theorem finite_heats (m : ℕ) : (heats m).Finite := by
  match m with
  | 0 | 1 => rw [small_heats (by decide)]; exact Set.finite_empty
  | n+2 =>
    by_cases he : (heats (n+2)).Nonempty
    · obtain ⟨q,hq⟩ := he
      obtain ⟨a,hz,hd⟩ := (discr_contact _ n).mp hq
      have hn : Event.clock n ≠ 0 := by
        intro h
        have h' := Event.clock_simple q n a hz hd
        simp [h] at h'
      apply ((finite_setOfPred_isRoot hn).preimage Complex.ofReal_injective.injOn).subset
      intro t ht
      exact (Event.clock_zero _ n).mpr ((discr_contact _ n).mp ht)
    · exact Set.finite_empty.subset (by simpa using Set.not_nonempty_iff_eq_empty.mp he)

def events (m : ℕ) := (finite_heats m).toFinset

@[simp] theorem in_events (m : ℕ) (q : ℝ) : q ∈ events m ↔ (P (q:ℂ) m).discr = 0 := by
  rw [events,Set.Finite.mem_toFinset]
  rfl

theorem heat_zero (m : ℕ) (t x : ℝ) :
    cubic t m x = 0 ↔ val (2*t) 1 m x = 0 := by
  simp only [cubic_as_eval,val,W_heat,eval_real,Complex.ofReal_eq_zero]

theorem heat_deriv (n : ℕ) (t x : ℝ) :
    deriv (cubic t (n+2)) x = 0 ↔ (W (2*t) 1 (n+2)).derivative.eval x = 0 := by
  simp only [cubic_deriv,W_heat,eval_real_deriv t x (n+1),Complex.ofReal_eq_zero]

theorem real_criterion (n : ℕ) (q : ℝ) :
    q ∈ events (n+2) ↔ ∃ x : ℝ, val (2*q) 1 (n+2) x = 0 ∧
      (W (2*q) 1 (n+2)).derivative.eval x = 0 := by
  rw [in_events,discr_contact]
  constructor
  · rintro ⟨z,hz,hd⟩
    have he : (z.re:ℂ) = z := Complex.ext rfl (multiple_real q _ z hz hd).symm
    rw [← he] at hz hd
    exact ⟨z.re,(heat_zero _ _ _).mp hz,(heat_deriv _ _ _).mp hd⟩
  · rintro ⟨x,hx,hd⟩
    exact ⟨x,(heat_zero _ _ _).mpr hx,(heat_deriv _ _ _).mpr hd⟩

theorem origin_event (n : ℕ) : (0:ℝ) ∈ events (n+2) ↔ (n+2)%3 = 2 := by
  rw [real_criterion,mul_zero]
  have hc : ∀ x : ℝ, (W 0 1 (n+2)).derivative.eval x = 0 ↔ cold (n+1) x = 0 := by
    intro x
    rw [W_diff,eval_mul,eval_C,mul_eq_zero]
    have hv := congrFun (at_cold (n+1)) x
    have hne : ((n+1:ℕ):ℝ)+1 ≠ 0 := by positivity
    simp only [hne,false_or]
    rw [← hv]
  constructor
  · rintro ⟨x,hx,hd⟩
    rw [at_cold] at hx
    rw [hc] at hd
    rcases lt_trichotomy x 0 with h|rfl|h
    · have ht := cold_sturm n h hd
      simp [hx] at ht
    · have h1 : (n+2)%3 ≠ 0 := fun e => ((cold_origin _).1 e).ne' hx
      have h2 : (n+1)%3 ≠ 0 := fun e => ((cold_origin _).1 e).ne' hd
      omega
    · exact ((cold_pos _ h).ne' hx).elim
  · intro he
    refine ⟨0,?_,(hc _).mpr ((cold_origin _).2 (by omega))⟩
    rw [at_cold]
    exact (cold_origin _).2 (by omega)

#print axioms finite_heats
#print axioms real_criterion
#print axioms origin_event
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem one_zero {f g : ℝ → ℝ} {a b : ℝ} (h : a < b)
    (hd : ∀ x, HasDerivAt f (g x) x) (ha : f a < 0) (hb : 0 < f b)
    (hn : ∀ x ∈ Set.Ioo a b, g x ≠ 0) :
    ∃! x, x ∈ Set.Ioo a b ∧ f x = 0 := by
  have hc : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  obtain ⟨x,hx,hz⟩ := intermediate_value_Icc h.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨ha.le,hb.le⟩)
  have h1 := lt_of_le_of_ne hx.1 (fun he => ha.ne ((congrArg f he).trans hz))
  have h2 := lt_of_le_of_ne hx.2 (fun he => hb.ne (hz.symm.trans (congrArg f he)))
  refine ⟨x,⟨⟨h1,h2⟩,hz⟩,?_⟩
  have hno : ∀ u v, a < u → v < b → u < v → f u = f v → False := by
    intro u v hu hv huv he
    obtain ⟨w,hw,he'⟩ := exists_hasDerivAt_eq_zero huv hc.continuousOn he (fun y _ => hd y)
    exact hn w ⟨hu.trans hw.1,hw.2.trans hv⟩ he'
  rintro y ⟨hy,hy'⟩
  exact le_antisymm (le_of_not_gt fun ht => hno x y h1 hy.2 ht (hz.trans hy'.symm))
    (le_of_not_gt fun ht => hno y x hy.1 h2 ht (hy'.trans hz.symm))

theorem persist {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (F t) (G t x) x)
    {q x : ℝ} (hz : F q x = 0) (hne : G q x ≠ 0)
    {U : Set ℝ} (hu : U ∈ 𝓝 x) :
    ∃ V : Set ℝ, x ∈ V ∧ IsOpen V ∧ V ⊆ U ∧
      ∀ᶠ t in 𝓝 q, ∃! y, y ∈ V ∧ F t y = 0 := by
  let D := G q x
  have hD : D ≠ 0 := hne
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (q,x), G p.1 p.2 ≠ 0 := hg.continuousAt.eventually_ne hne
  obtain ⟨A,hA,B,hB,hi⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨r,hr,hr'⟩ := Metric.mem_nhds_iff.mp (inter_mem hu hB)
  have hh : ∀ᶠ y in 𝓝 x, dist y x < r := Metric.ball_mem_nhds _ hr
  have dh : ∀ t y, HasDerivAt (fun z => D*F t z) (D*G t y) y :=
    fun t y => (hd t y).const_mul _
  obtain ⟨hl,hu'⟩ := change_sign (dh q x) (by simp [hz])
    (by change 0 < D*D; exact mul_self_pos.mpr hD)
  obtain ⟨a,ha,had,hal⟩ := (hl.and ((hh.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  obtain ⟨b,hb,hbd,hbl⟩ := (hu'.and ((hh.filter_mono nhdsWithin_le_nhds).and
    self_mem_nhdsWithin)).exists
  have ha' : a < x := hal
  have hb' : x < b := hbl
  have hi' : Set.Ioo a b ⊆ U ∩ B := by
    intro y hy
    apply hr'
    rw [Metric.mem_ball, Real.dist_eq,abs_lt]
    rw [Real.dist_eq,abs_lt] at had hbd
    exact ⟨had.1.trans (by linarith [hy.1]), by linarith [hy.2,hbd.2]⟩
  refine ⟨Set.Ioo a b,⟨ha',hb'⟩,isOpen_Ioo,fun y h => (hi' h).1,?_⟩
  have ct (y : ℝ) : Continuous (fun t => D*F t y) :=
    continuous_const.mul (hc.comp (continuous_id.prodMk continuous_const))
  filter_upwards [hA,(ct a).continuousAt.eventually (Iio_mem_nhds ha),
    (ct b).continuousAt.eventually (Ioi_mem_nhds hb)] with t ht hta htb
  have hx := one_zero (ha'.trans hb') (dh t) hta htb (fun y hy =>
    mul_ne_zero hD (hi (show (t,y) ∈ A ×ˢ B from ⟨ht,(hi' hy).2⟩)))
  simpa only [mul_eq_zero,hD,false_or] using hx

#print axioms persist
end CubicAppell.Census
end
end
