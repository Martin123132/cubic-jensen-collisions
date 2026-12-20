import Leading

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Leading
open Quartic Triple Polynomial Filter Topology
open scoped Classical

private theorem tri_result (x y z : ℂ) (g : ℂ[X]) :
    resultant (tri x y z) g 3 g.natDegree = g.eval x * g.eval y * g.eval z := by
  have e := resultant_mul_left (X-C x) ((X-C y)*(X-C z)) g _ le_rfl
  have d := resultant_mul_left (X-C y) (X-C z) g _ le_rfl
  rw [natDegree_mul (monic_X_sub_C y).ne_zero (monic_X_sub_C z).ne_zero,d] at e
  simpa only [tri,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl,mul_assoc] using e

/-- Product formula on the punctured disk. Neither factor has to be separable. -/
theorem moving_product {p g : ℂ[X]} {x y z : ℂ} (hp : p ≠ 0)
    (hf : Triple.factor p g x y z) (hd : 3 < p.natDegree) :
    p.discr = (tri x y z).discr * (g.eval x*g.eval y*g.eval z)^2 * g.discr := by
  have hm : (tri x y z).Monic := (monic_X_sub_C _).mul
    ((monic_X_sub_C _).mul (monic_X_sub_C _))
  have h3 : (tri x y z).natDegree = 3 := by
    rw [tri,natDegree_mul (monic_X_sub_C x).ne_zero
      ((monic_X_sub_C y).mul (monic_X_sub_C z)).ne_zero,
      natDegree_mul (monic_X_sub_C y).ne_zero (monic_X_sub_C z).ne_zero]
    simp
  have he : p = tri x y z*g := by
    simpa only [tri,mul_assoc,Triple.factor] using hf
  rw [split_discr hp hf,weight,regular,cubic_resultant hm h3 he hd,tri_result,neg_neg,
      tri_discr,vand]
  have hu := normalizer_ne hp
  field_simp

variable {m : ℕ} {r v a : ℂ} {f g h : ℂ → ℂ}

/-- The moving quotient taken along Q3's three tracks, evaluated on the base. -/
def moving (m : ℕ) (v r : ℂ) (f g h : ℂ → ℂ) (s : ℂ) :=
  tail3 (heats m r) v 2 f g h (cover s)

def cross (m : ℕ) (v r : ℂ) (f g h : ℂ → ℂ) (s : ℂ) :=
  let N := moving m v r f g h s
  (N.eval (Triple.root v f s) * N.eval (Triple.root v g s) * N.eval (Triple.root v h s))^2

def unitCoeff (m : ℕ) (v r : ℂ) := -27*(Triple.coeff r)^2 * (R0 m v r).eval v^6

theorem cross_limit (c : Cluster (heats m r) v 2 f g h)
    (hi : (D m r).rootMultiplicity v = 3) :
    Tendsto (cross m v r f g h) (𝓝[≠] 0) (𝓝 ((R0 m v r).eval v^6)) := by
  have hc := c.varies (vary_q m r)
  have j (u : ℂ → ℂ) (hu : ContinuousAt u 0) :
      Tendsto (fun s => (moving m v r f g h s).eval (Triple.root v u s))
        (𝓝[≠] 0) (𝓝 ((R0 m v r).eval v)) := by
    have e : ContinuousAt (fun t => (tail3 (heats m r) v 2 f g h t).eval (loc v 2 u t)) 0 :=
      (hc.cont (a := loc v 2 u 0)).comp (f := fun t => (t,loc v 2 u t))
        (continuousAt_id.prodMk_nhds (loc_cont v 2 hu))
    have eq := (residual_facts (D_ne m r) hi).2.1
    have hz : (tail3 (heats m r) v 2 f g h 0).eval (loc v 2 u 0) = (R0 m v r).eval v := by
      simp [tail3,loc,heats,R0,eq]
    have ht := (e.tendsto.mono_left nhdsWithin_le_nhds).comp cover_lim
    rw [hz] at ht
    exact ht
  have ht := (((j f c.cu).mul (j g c.cv)).mul (j h c.cw)).pow 2
  rw [show (R0 m v r).eval v^6 =
      ((R0 m v r).eval v*(R0 m v r).eval v*(R0 m v r).eval v)^2 by ring]
  exact ht

theorem on_base (hit : Hit m v r a) (c : Cluster (heats m r) v 2 f g h) :
    ∀ᶠ s in 𝓝[≠] (0:ℂ), (outer m).eval (r+s) =
      localDisc v f g h s * cross m v r f g h s * (moving m v r f g h s).discr := by
  filter_upwards [cover_lim.eventually c.division] with s hs
  have hd : 3 < (heats m r (cover s)).natDegree := by
    rw [heats,(fixed_degree _ _).1,← (fixed_degree m r).1]
    exact degree_bound hit
  have e := moving_product (show heats m r (cover s) ≠ 0 from D_ne _ _) hs hd
  rw [outer_eval]
  rw [show heats m r (cover s) = D m (r+s) by rw [heats,cover_cube]] at e
  exact e

theorem unit_ne (hit : Hit m v r a) (hi : (D m r).rootMultiplicity v = 3) :
    unitCoeff m v r ≠ 0 := by
  have hu : (R0 m v r).eval v ≠ 0 := (residual_facts (D_ne m r) hi).2.2
  exact mul_ne_zero (mul_ne_zero (by norm_num)
    (pow_ne_zero _ (coeff_ne hit.regular.1))) (pow_ne_zero _ hu)

/-- Forward calculation from any supplied leading term of the moving
    discriminant. No outer order or coefficient is an input. -/
theorem from_residual (hit : Hit m v r a) (ha : Alone (F m v r) a)
    (hf : Track m v r a f) (hg : Track m v r a g) (hh : Track m v r a h)
    (c : Cluster (heats m r) v 2 f g h) {j : ℕ} {A : ℂ} (hA : A ≠ 0)
    (ht : Tendsto (fun s => (moving m v r f g h s).discr / s^j) (𝓝[≠] 0) (𝓝 A)) :
    (outer m).rootMultiplicity r = 4+j ∧
    (taylor r (outer m)).coeff (4+j) = unitCoeff m v r*A ∧ unitCoeff m v r*A ≠ 0 := by
  have hi := (inner_order hit).2.mpr ha
  have hn := mul_ne_zero (unit_ne hit hi) hA
  have hl : Tendsto (fun s => (outer m).eval (r+s)/s^(4+j))
      (𝓝[≠] 0) (𝓝 (unitCoeff m v r*A)) := by
    apply (((coefficient_law hf hg hh c.distinct).mul (cross_limit c hi)).mul ht).congr'
    filter_upwards [on_base hit c] with s hs
    rw [hs,div_mul_eq_mul_div,div_mul_div_comm,pow_add]
  have he : Exact (fun s => (outer m).eval (r+s)) ((outer m).rootMultiplicity r) := by
    simpa only [one_mul,pow_one] using shifted _ (outer_order m).1 r 1 (by decide)
  have ho : (outer m).rootMultiplicity r = 4+j := he.unique ⟨_,hn,hl⟩
  exact ⟨ho,coefficient_from_limit _ _ _ ho.ge hl,hn⟩

/-- Extract the first nonzero coefficient of a product when one factor has
    known order four. No regularity or nonvanishing at zero is needed for w. -/
theorem recover {p : ℂ[X]} {u w : ℂ → ℂ} {L : ℂ}
    (hp : p ≠ 0) (hd : 4 ≤ p.rootMultiplicity r)
    (he : ∀ᶠ s in 𝓝[≠] (0:ℂ), p.eval (r+s) = u s * w s)
    (hL : L ≠ 0) (hl : Tendsto (fun s => u s / s^4) (𝓝[≠] 0) (𝓝 L)) :
    ∃ (j : ℕ) (A : ℂ), A ≠ 0 ∧ Tendsto (fun s => w s / s^j) (𝓝[≠] 0) (𝓝 A) ∧
      p.rootMultiplicity r = 4+j ∧ (taylor r p).coeff (4+j) = L*A := by
  obtain ⟨j,hj⟩ := Nat.exists_eq_add_of_le hd
  have hE : Exact (fun s => p.eval (r+s)) (4+j) := by
    simpa only [one_mul,pow_one,hj] using shifted p hp r 1 (by decide)
  obtain ⟨b,hb,ht⟩ := hE
  refine ⟨j,b/L,div_ne_zero hb hL,?_,hj,?_⟩
  · apply (ht.div hl hL).congr'
    filter_upwards [he,hl.eventually_ne hL,self_mem_nhdsWithin] with s hs hn h0
    have hu : u s ≠ 0 := fun e => hn (by simp [e])
    have hz : s ≠ 0 := h0
    change p.eval (r+s)/s^(4+j)/(u s/s^4) = w s / s^j
    rw [hs,pow_add]
    field_simp
  · rw [mul_div_cancel₀ _ hL]
    exact coefficient_from_limit _ _ _ hj.ge ht

/-- Actual first nonzero term, including a multiple residual heat. The proof
    establishes the existence of the moving residual's leading term as well. -/
theorem true_leading (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    ∃ f g h, Track m v r a f ∧ Track m v r a g ∧ Track m v r a h ∧
      Cluster (heats m r) v 2 f g h ∧
      ∃ (j : ℕ) (A : ℂ), A ≠ 0 ∧
        Tendsto (fun s => (moving m v r f g h s).discr / s^j) (𝓝[≠] 0) (𝓝 A) ∧
        (outer m).rootMultiplicity r = 4+j ∧
        (taylor r (outer m)).coeff (4+j) = unitCoeff m v r*A ∧
        unitCoeff m v r*A ≠ 0 ∧
        (0 < j ↔ regular (D m r) (R0 m v r) (D m r).natDegree = 0) := by
  have hit := hit_iff.mpr ht
  have hi := (inner_order hit).2.mpr ha
  have hn := unit_ne hit hi
  obtain ⟨f,g,h,hf,hg,hh,c⟩ := heat_cluster hit
  have hl := (coefficient_law hf hg hh c.distinct).mul (cross_limit c hi)
  have hlim : Tendsto (fun s => localDisc v f g h s*cross m v r f g h s/s^4)
      (𝓝[≠] 0) (𝓝 (unitCoeff m v r)) := by
    simpa only [div_mul_eq_mul_div,unitCoeff] using hl
  obtain ⟨j,A,hA,hres,ho,htay⟩ :=
    recover (u := fun s => localDisc v f g h s*cross m v r f g h s)
      (w := fun s => (moving m v r f g h s).discr)
      (outer_order m).1 (fourth_order m v r a ht ha).1 (on_base hit c) hn hlim
  refine ⟨f,g,h,hf,hg,hh,c,j,A,hA,hres,ho,htay,mul_ne_zero hn hA,?_⟩
  obtain ⟨h1,h2⟩ := vanishing m v r a ht ha
  rw [← h1,h2,ho]
  omega

#check from_residual
#check true_leading
#print axioms unit_ne
#print axioms from_residual
#print axioms moving_product
#print axioms cross_limit
#print axioms on_base
#print axioms recover
#print axioms true_leading

end CubicAppell.Leading
