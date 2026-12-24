import Persist
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.AdicCompletion.Completeness

section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem boxes {F G : ℝ → ℝ → ℝ}
    (hc : Continuous (fun p : ℝ × ℝ => F p.1 p.2))
    (hg : Continuous (fun p : ℝ × ℝ => G p.1 p.2))
    (hd : ∀ t x, HasDerivAt (F t) (G t x) x)
    (q : ℝ) (S : Finset ℝ) (D : Set ℝ)
    (h : ∀ x ∈ S, F q x = 0 ∧ G q x ≠ 0 ∧ D ∈ 𝓝 x) :
    ∃ V : ℝ → Set ℝ, (∀ x ∈ S, x ∈ V x ∧ IsOpen (V x) ∧ V x ⊆ D) ∧
      (S : Set ℝ).PairwiseDisjoint V ∧
      ∀ᶠ t in 𝓝 q, ∀ x ∈ S, ∃! y, y ∈ V x ∧ F t y = 0 := by
  obtain ⟨U,hu,hsep⟩ := S.finite_toSet.t2_separation
  have hex : ∀ x ∈ S, ∃ V : Set ℝ, x ∈ V ∧ IsOpen V ∧ V ⊆ (D ∩ U x) ∧
      ∀ᶠ t in 𝓝 q, ∃! y, y ∈ V ∧ F t y = 0 := by
    intro x hx
    obtain ⟨hz,hn,hi⟩ := h x hx
    exact persist hc hg hd hz hn (inter_mem hi ((hu x).2.mem_nhds (hu x).1))
  choose! V hv using hex
  refine ⟨V,fun x hx => ⟨(hv x hx).1,(hv x hx).2.1,fun _ hy => ((hv x hx).2.2.1 hy).1⟩,
    ?_,(eventually_all_finset S).mpr fun x hx => (hv x hx).2.2.2⟩
  intro x hx y hy hne
  exact (hsep hx hy hne).mono (fun _ hz => ((hv x hx).2.2.1 hz).2)
    (fun _ hz => ((hv y hy).2.2.1 hz).2)

theorem boxes_card {S T : Finset ℝ} {V : ℝ → Set ℝ}
    (hd : (S : Set ℝ).PairwiseDisjoint V)
    (hu : ∀ x ∈ S, ∃! y, y ∈ V x ∧ y ∈ T)
    (hc : ∀ y ∈ T, ∃ x ∈ S, y ∈ V x) : S.card = T.card := by
  choose u hu' huniq using fun x hx => (hu x hx : ∃ y, (y ∈ V x ∧ y ∈ T) ∧
    ∀ z, (z ∈ V x ∧ z ∈ T) → z = y)
  apply Finset.card_bij u
  · exact fun x hx => (hu' x hx).2
  · intro x hx y hy he
    apply hd.elim hx hy
    exact Set.not_disjoint_iff.mpr ⟨u x hx,(hu' x hx).1,he.symm ▸ (hu' y hy).1⟩
  · intro y hy
    obtain ⟨x,hx,hxy⟩ := hc y hy
    exact ⟨x,hx,(huniq x hx y ⟨hxy,hy⟩).symm⟩

#print axioms boxes
#print axioms boxes_card
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

variable {c d : ℝ → ℝ}

theorem confine (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ) :
    ∃ R : ℝ, ∀ᶠ t in 𝓝 q, ∀ x, val (c t) (d t) m x = 0 → x ∈ Set.Icc (-R) R := by
  have h : Continuous (fun p : ℝ × ℝ => val (c p.1 * p.2^2) (d p.1 * p.2^3) m 1) :=
    val_cont (by fun_prop) (by fun_prop) continuous_const _
  have he : ∀ᶠ p : ℝ × ℝ in 𝓝 (q,0), val (c p.1 * p.2^2) (d p.1 * p.2^3) m 1 ≠ 0 :=
    h.continuousAt.eventually_ne (by simp)
  obtain ⟨A,hA,B,hB,hi⟩ := mem_nhds_prod_iff.mp he
  obtain ⟨ε,hε,he'⟩ := Metric.mem_nhds_iff.mp hB
  refine ⟨ε⁻¹,?_⟩
  filter_upwards [hA] with t ht
  intro x hx
  change -ε⁻¹ ≤ x ∧ x ≤ ε⁻¹
  rw [← abs_le]
  by_contra! hbig
  have hpos := (inv_pos.mpr hε).trans hbig
  have hsmall : x⁻¹ ∈ B := by
    apply he'
    rw [Metric.mem_ball, Real.dist_eq,sub_zero,abs_inv]
    exact (inv_lt_comm₀ hpos hε).mpr hbig
  have hne : x ≠ 0 := abs_pos.mp hpos
  have hn : val (c t * (x⁻¹)^2) (d t * (x⁻¹)^3) m 1 ≠ 0 :=
    hi (show (t,x⁻¹) ∈ A ×ˢ B from ⟨ht,hsmall⟩)
  apply hn
  have hs := scale (c t) (d t) (x⁻¹) x m
  rwa [inv_mul_cancel₀ hne,hx,mul_zero] at hs

theorem cover (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    {D U : Set ℝ} (hD : IsClosed D) (hU : IsOpen U)
    (h : ∀ x ∈ D, val (c q) (d q) m x = 0 → x ∈ U) :
    ∀ᶠ t in 𝓝 q, ∀ x ∈ D, val (c t) (d t) m x = 0 → x ∈ U := by
  obtain ⟨R,hR⟩ := confine hc hd m q
  have hK := (isCompact_Icc (a := -R) (b := R)).inter_right (hD.inter hU.isClosed_compl)
  have hcont : Continuous (fun p : ℝ × ℝ => val (c p.1) (d p.1) m p.2) :=
    val_cont (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd m
  have he := hK.eventually_forall_of_forall_eventually (x₀ := q)
    (P := fun t x => val (c t) (d t) m x ≠ 0)
    (fun x hx => hcont.continuousAt.eventually_ne (fun hz => hx.2.2 (h x hx.2.1 hz)))
  filter_upwards [hR,he] with t hr ht
  intro x hx hz
  by_contra hn
  exact ht x ⟨hr x hz,hx,hn⟩ hz

theorem deriv_cont (hc : Continuous c) (hd : Continuous d) (m : ℕ) :
    Continuous (fun p : ℝ × ℝ => (W (c p.1) (d p.1) m).derivative.eval p.2) := by
  cases m with
  | zero => simp [W,continuous_const]
  | succ n =>
    simp only [W_diff,eval_mul,eval_C]
    exact continuous_const.mul (val_cont (hc.comp continuous_fst) (hd.comp continuous_fst)
      continuous_snd n)

#print axioms confine
#print axioms cover
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open scoped Classical

def region (c d : ℝ) (m : ℕ) (D : Set ℝ) := (rootsR c d m).filter (· ∈ D)

theorem in_region (c d : ℝ) (m : ℕ) (D : Set ℝ) (x : ℝ) :
    x ∈ region c d m D ↔ val c d m x = 0 ∧ x ∈ D := by simp [region]

theorem stable {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    (D : Set ℝ) (hD : IsClosed D)
    (hs : ∀ x ∈ D, val (c q) (d q) m x = 0 →
      (W (c q) (d q) m).derivative.eval x ≠ 0 ∧ D ∈ 𝓝 x) :
    ∀ᶠ t in 𝓝 q, (region (c t) (d t) m D).card = (region (c q) (d q) m D).card := by
  let S := region (c q) (d q) m D
  obtain ⟨V,hV,hdis,hbox⟩ := boxes
    (F := fun t => val (c t) (d t) m)
    (G := fun t x => (W (c t) (d t) m).derivative.eval x)
    (val_cont (hc.comp continuous_fst) (hd.comp continuous_fst) continuous_snd m)
    (deriv_cont hc hd m) (fun t x => (W (c t) (d t) m).hasDerivAt x) q S D
    (by
      intro x hx
      obtain ⟨hz,hi⟩ := (in_region _ _ _ _ _).mp hx
      exact ⟨hz,hs x hi hz⟩)
  let U := ⋃ x ∈ S, V x
  have hU : IsOpen U := isOpen_iUnion fun x => isOpen_iUnion fun hx => (hV x hx).2.1
  have hc' := cover hc hd m q hD hU (by
    intro x hx hz
    have he := (in_region _ _ _ _ _).mpr ⟨hz,hx⟩
    exact Set.mem_iUnion₂.mpr ⟨x,he,(hV x he).1⟩)
  filter_upwards [hbox,hc'] with t ht he
  symm
  apply boxes_card hdis
  · intro x hx
    obtain ⟨y,⟨hy,hz⟩,huniq⟩ := ht x hx
    refine ⟨y,⟨hy,(in_region _ _ _ _ _).mpr ⟨hz,(hV x hx).2.2 hy⟩⟩,?_⟩
    rintro z ⟨h1,h2⟩
    exact huniq z ⟨h1,((in_region _ _ _ _ _).mp h2).1⟩
  · intro y hy
    obtain ⟨hz,hD'⟩ := (in_region _ _ _ _ _).mp hy
    obtain ⟨x,hx,hxy⟩ := Set.mem_iUnion₂.mp (he y hD' hz)
    exact ⟨x,hx,hxy⟩

theorem stable_all {c d : ℝ → ℝ} (hc : Continuous c) (hd : Continuous d) (m : ℕ) (q : ℝ)
    (hs : ∀ x, val (c q) (d q) m x = 0 → (W (c q) (d q) m).derivative.eval x ≠ 0) :
    ∀ᶠ t in 𝓝 q, (rootsR (c t) (d t) m).card = (rootsR (c q) (d q) m).card := by
  simpa [region] using stable hc hd m q Set.univ isClosed_univ
    (fun x _ h => ⟨hs x h, Filter.univ_mem⟩)

#print axioms stable
#print axioms stable_all
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def count (m : ℕ) (t : ℝ) := (rootsR (2*t) 1 m).card

theorem far {c : ℝ} (hc : c ≠ 0) (m : ℕ) :
    ∀ᶠ b : ℝ in atTop, count m (c*b^2/2) = (rootsR c 0 m).card := by
  have h := stable_all (c := fun _ => c) (d := fun t => t) continuous_const continuous_id
    m 0 (fun x => herm_simple c x hc m)
  have ht : Tendsto (fun b : ℝ => (b⁻¹)^3) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).pow 3
  filter_upwards [ht.eventually h,eventually_gt_atTop 0] with b hb hpos
  rw [count,show 2*(c*b^2/2) = c*b^2 by ring]
  have he := scale_card c ((b⁻¹)^3) b hpos.ne' m
  rw [← mul_pow,inv_mul_cancel₀ hpos.ne',one_pow] at he
  exact he.symm.trans hb

theorem far_ends (m : ℕ) (S : Finset ℝ) :
    (∃ q, count m q = m ∧ q ∉ S ∧ cut S q = 0) ∧
    (∃ q, count m q = m%2 ∧ q ∉ S ∧ cut S q = S.card) := by
  have hp : Tendsto (fun b : ℝ => 1*b^2/2) atTop atTop := by
    simp only [one_mul]
    exact (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_div_const (by norm_num)
  have hn : Tendsto (fun b : ℝ => -1*b^2/2) atTop atBot := by
    simpa only [Function.comp_def,neg_one_mul,one_mul,neg_div] using tendsto_neg_atTop_atBot.comp hp
  constructor
  · obtain ⟨a,ha⟩ := S.bddBelow
    obtain ⟨b,hb,hb',hcut⟩ := ((far (by norm_num : (-1:ℝ) ≠ 0) m).and
      ((hn.eventually (eventually_lt_atBot a)).and (hn.eventually (cut_bot S)))).exists
    exact ⟨_,hb.trans (herm_neg m),fun h => hb'.not_ge (ha h),hcut⟩
  · obtain ⟨a,ha⟩ := S.bddAbove
    obtain ⟨b,hb,hb',hcut⟩ := ((far (by norm_num : (1:ℝ) ≠ 0) m).and
      ((hp.eventually (eventually_gt_atTop a)).and (hp.eventually (cut_top S)))).exists
    exact ⟨_,hb.trans (herm_pos m),fun h => hb'.not_ge (ha h),hcut⟩

#print axioms far
#print axioms far_ends
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open Split
def leftRoots (m : ℕ) (t l : ℝ) : Finset ℝ := region (2*t) 1 m (Set.Iic l)

theorem root_mem (t x : ℝ) (m : ℕ) :
    x ∈ rootsR (2*t) 1 m ↔ cubic t m x = 0 := by rw [in_roots,heat_zero]

theorem left_mem (t x l : ℝ) (m : ℕ) :
    x ∈ leftRoots m t l ↔ cubic t m x = 0 ∧ x ≤ l := by
  rw [leftRoots,in_region,heat_zero]
  rfl

theorem near_regular {t : ℝ} {n : ℕ} (ht : t ∉ events (n+2)) :
    ∀ᶠ u in 𝓝 t, count (n+2) u = count (n+2) t := by
  apply stable_all (c := fun t => 2*t) (d := fun _ => 1) (by fun_prop) continuous_const
  exact fun x h hd => ht ((real_criterion _ _).mpr ⟨x,h,hd⟩)

/-- The cutoff lies strictly inside the A6 disk. This makes its boundary
    root-free at the event, even if a different root sits on the disk rim. -/
theorem central {q a r : ℝ} {n : ℕ} (hr : 0 < r)
    (hz : cubic q (n+2) a = 0) (hd : deriv (cubic q (n+2)) a = 0)
    (hb : ∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) :
    count (n+2) q = (leftRoots (n+2) q (a-r/2)).card + 1 ∧
    ∀ᶠ t in 𝓝 q, (leftRoots (n+2) t (a-r/2)).card =
      (leftRoots (n+2) q (a-r/2)).card := by
  have h : ∀ x : ℝ, cubic q (n+2) x = 0 → x ≠ a →
      deriv (cubic q (n+2)) x ≠ 0 ∧ x < a-r/2 := by
    intro x hx hn
    have ne := Complex.ofReal_injective.ne hn
    obtain ⟨h1,h2⟩ := (collision_location q n a hz hd).2.2 x hx ne
    refine ⟨h1,?_⟩
    have hlt : x < a := h2 rfl
    by_contra! hh
    apply ne
    apply (hb _ _).mp hx
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    constructor <;> linarith
  constructor
  · have e : rootsR (2*q) 1 (n+2) = insert a (leftRoots (n+2) q (a-r/2)) := by
      ext x
      rw [root_mem,Finset.mem_insert,left_mem]
      by_cases he : x = a
      · simp [he,hz]
      · exact ⟨fun hx => Or.inr ⟨hx,(h x hx he).2.le⟩,fun hu => (hu.resolve_left he).1⟩
    have ha : a ∉ leftRoots (n+2) q (a-r/2) := by
      rw [left_mem]
      rintro ⟨_,h'⟩
      linarith
    rw [count,e,Finset.card_insert_of_notMem ha]
  · apply stable (c := fun t => 2*t) (d := fun _ => 1) (by fun_prop) continuous_const
      _ _ _ isClosed_Iic
    intro x hx he
    have hn : x ≠ a := by
      have : x ≤ a-r/2 := hx
      linarith
    obtain ⟨h1,h2⟩ := h x ((heat_zero _ _ _).mpr he) hn
    exact ⟨fun h' => h1 ((heat_deriv _ _ _).mpr h'),Iic_mem_nhds h2⟩

#print axioms near_regular
#print axioms central
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

open Split

theorem add_pair {m : ℕ} {q a r h : ℝ} {b : ℂ → ℂ}
    (hr : 0 < r) (ht : Top m q a r b h) (hb : a-r/2 < (b (-step h)).re) :
    count m (q-h) = (leftRoots m (q-h) (a-r/2)).card + 2 ∧
    count m (q+h) = (leftRoots m (q+h) (a-r/2)).card := by
  obtain ⟨⟨hp,hs,_,_⟩,_,hlo,hhi⟩ := ht
  let x := (b (step h)).re
  let y := (b (-step h)).re
  have ex : (x:ℂ) = b (step h) := Complex.ext rfl hs.1.symm
  have ey : (y:ℂ) = b (-step h) := Complex.ext rfl hs.2.1.symm
  have hy : a-r/2 < y := hb
  have hyx : y < x := hs.2.2.1.trans hs.2.2.2
  have hx := hy.trans hyx
  have zx : cubic (q-h:ℝ) m x = 0 := by
    rw [ex]; exact (hp.2.2.2.2 _ hp.1).mpr (Or.inl rfl)
  have zy : cubic (q-h:ℝ) m y = 0 := by
    rw [ey]; exact (hp.2.2.2.2 _ hp.2.1).mpr (Or.inr rfl)
  constructor
  · let L := leftRoots m (q-h) (a-r/2)
    have e : rootsR (2*(q-h)) 1 m = insert x (insert y L) := by
      ext z
      rw [root_mem,Finset.mem_insert,Finset.mem_insert,left_mem]
      constructor
      · intro hz
        rcases hlo z hz with hu|hu|hu
        · exact Or.inl (Complex.ofReal_injective (hu.trans ex.symm))
        · exact Or.inr (Or.inl (Complex.ofReal_injective (hu.trans ey.symm)))
        · exact Or.inr (Or.inr ⟨hz,by linarith⟩)
      · rintro (rfl|rfl|⟨hz,_⟩)
        · exact zx
        · exact zy
        · exact hz
    have hxl : x ∉ insert y L := by
      rw [Finset.mem_insert,left_mem]
      exact fun hu => hx.not_ge (hu.resolve_left hyx.ne').2
    have hyl : y ∉ L := fun hu => hy.not_ge ((left_mem _ _ _ _).mp hu).2
    rw [count,e,Finset.card_insert_of_notMem hxl,Finset.card_insert_of_notMem hyl]
  · have e : rootsR (2*(q+h)) 1 m = leftRoots m (q+h) (a-r/2) := by
      ext z
      rw [root_mem,left_mem]
      exact ⟨fun hz => ⟨hz,by linarith [hhi z hz]⟩,And.left⟩
    rw [count,e]

theorem event_sides {q : ℝ} {n : ℕ} (he : q ∈ events (n+2)) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), count (n+2) (q-h) = count (n+2) q + 1 ∧
      count (n+2) (q+h) + 1 = count (n+2) q := by
  obtain ⟨a,r,δ,b,hr,hδ,hz,hd,_,hball,h0,h1,ht,_,_⟩ :=
    rightmost_split q n ((in_events _ _).mp he)
  obtain ⟨hs,hleft⟩ := central hr hz hd hball
  have hminus : Tendsto (fun h : ℝ => q-h) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun h : ℝ => q-h) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hplus : Tendsto (fun h : ℝ => q+h) (𝓝[>] 0) (𝓝 q) := by
    have hc : Continuous (fun h : ℝ => q+h) := by fun_prop
    simpa using (hc.tendsto 0).mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi (0:ℝ)))
  have hsmall : Tendsto (fun h => -step h) (𝓝[>] 0) (𝓝 0) := by
    simpa only [neg_zero] using (real_step.mono_right nhdsWithin_le_nhds).neg
  have hnear : Tendsto (fun h => (b (-step h)).re) (𝓝[>] 0) (𝓝 a) := by
    simpa only [Function.comp_def,h0,Complex.ofReal_re] using
      (Complex.continuous_re.tendsto _).comp (h1.continuousAt.tendsto.comp hsmall)
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hδ),
    hminus.eventually hleft,hplus.eventually hleft,
    hnear.eventually (Ioi_mem_nhds (by linarith : a-r/2 < a))]
    with h hp hh hm hu hn
  obtain ⟨e1,e2⟩ := add_pair hr (ht h hp hh) hn
  rw [e1,e2,hm,hu,hs]
  omega

#print axioms add_pair
#print axioms event_sides
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem no_neighbours (S : Finset ℝ) (x : ℝ) :
    (∀ᶠ t in 𝓝[<] x, t ∉ S) ∧ (∀ᶠ t in 𝓝[>] x, t ∉ S) := by
  have h : ∀ᶠ t in 𝓝 x, ∀ y ∈ S, y ≠ x → t ≠ y := by
    rw [eventually_all_finset]
    intro y _
    by_cases he : y = x
    · simp [he]
    · exact (eventually_ne_nhds (Ne.symm he)).mono fun t ht _ => ht
  constructor
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
    exact fun he => ht t he (ne_of_lt hlt) rfl
  · filter_upwards [h.filter_mono nhdsWithin_le_nhds,self_mem_nhdsWithin] with t ht hlt
    exact fun he => ht t he (ne_of_gt hlt) rfl

theorem adjacent {n : ℕ} {q : ℝ} (he : q ∈ events (n+2)) :
    (∀ᶠ t in 𝓝[<] q, count (n+2) t = count (n+2) q + 1) ∧
    (∀ᶠ t in 𝓝[>] q, count (n+2) t + 1 = count (n+2) q) := by
  have hm : Tendsto (fun t => q-t) (𝓝[<] q) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun t => q-t) := by fun_prop
    refine ⟨?_,?_⟩
    · simpa using (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := Set.Iio q))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show t < q from ht)
  have hp : Tendsto (fun t => t-q) (𝓝[>] q) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    have hc : Continuous (fun t => t-q) := by fun_prop
    refine ⟨?_,?_⟩
    · simpa using (hc.tendsto q).mono_left (nhdsWithin_le_nhds (s := Set.Ioi q))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact sub_pos.mpr (show q < t from ht)
  constructor
  · filter_upwards [hm.eventually (event_sides he)] with t ht
    simpa only [sub_sub_cancel] using ht.1
  · filter_upwards [hp.eventually (event_sides he)] with t ht
    simpa only [add_sub_cancel] using ht.2

def score (m : ℕ) (q : ℝ) : ℤ :=
  count m q + (if q ∈ events m then 1 else 0) + 2*cut (events m) q

theorem score_flat (n : ℕ) (q : ℝ) : Jump (score (n+2)) q 0 := by
  obtain ⟨hl,hr⟩ := no_neighbours (events (n+2)) q
  obtain ⟨hc,hd⟩ := cut_jump (events (n+2)) q
  by_cases he : q ∈ events (n+2)
  · obtain ⟨h1,h2⟩ := adjacent he
    constructor
    · filter_upwards [hl,hc,h1] with t ht hcut h
      simp only [score,ht,he,↓reduceIte,hcut,h,Nat.cast_add,Nat.cast_one]; ring
    · filter_upwards [hr,hd,h2] with t ht hcut h
      simp only [score,ht,he,↓reduceIte,hcut,← h,Nat.cast_add,Nat.cast_one]; ring
  · have hs := near_regular he
    constructor
    · filter_upwards [hl,hc,hs.filter_mono nhdsWithin_le_nhds] with t ht hcut h
      simp [score,ht,he,hcut,h]
    · filter_upwards [hr,hd,hs.filter_mono nhdsWithin_le_nhds] with t ht hcut h
      simp [score,ht,he,hcut,h]

theorem conservation (n : ℕ) (q : ℝ) : score (n+2) q = n+2 := by
  obtain ⟨u,hu,hn,hcut⟩ := (far_ends (n+2) (events (n+2))).1
  have e := flat isPreconnected_univ (fun x _ => score_flat n x) (Set.mem_univ q) (Set.mem_univ u)
  rw [e]
  simp [score,hu,hn,hcut]

theorem total (n : ℕ) : (events (n+2)).card = (n+2)/2 := by
  obtain ⟨u,hu,hn,hcut⟩ := (far_ends (n+2) (events (n+2))).2
  have h := conservation n u
  simp only [score,hu,hn,↓reduceIte,hcut] at h
  omega

theorem negative (n : ℕ) : ((events (n+2)).filter (· < 0)).card = (n+2)/3 := by
  have h := conservation n 0
  rw [score,count,mul_zero,cold_card,cut,Finset.sum_boole] at h
  simp only [origin_event] at h
  split_ifs at h <;> omega

#print axioms score_flat
#print axioms conservation
#print axioms total
#print axioms negative
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def delta (m : ℕ) := if m%3 = 2 then 1 else 0

theorem event_counts (m : ℕ) :
    (events m).card = m/2 ∧ ((events m).filter (· < 0)).card = m/3 ∧
      (0 ∈ events m ↔ m%3 = 2) := by
  match m with
  | 0 | 1 =>
    have hem : ∀ k, k < 2 → events k = ∅ := by
      intro k hk
      ext x
      simp [events,small_heats hk]
    simp [hem 0 (by decide),hem 1 (by decide)]
  | n+2 => exact ⟨total n,negative n,origin_event n⟩

theorem signed_card (S : Finset ℝ) :
    (S.filter (· < 0)).card + (if 0 ∈ S then 1 else 0) + (S.filter (0 < ·)).card = S.card := by
  have h : ∀ x : ℝ, (if x < 0 then 1 else 0) + (if x = 0 then 1 else 0) +
      (if 0 < x then 1 else 0) = (1:ℕ) := by
    intro x
    rcases lt_trichotomy x 0 with h|h|h
    · simp [h,h.ne,h.not_gt]
    · simp [h]
    · simp [h,h.ne',h.not_gt]
  rw [Finset.card_filter,Finset.card_filter,← Finset.sum_ite_eq' S 0 (fun _ => (1:ℕ)),
    ← Finset.sum_add_distrib,← Finset.sum_add_distrib]
  simp only [h,Finset.sum_const,smul_eq_mul,mul_one]

theorem num_sign (m : ℕ) (r : ℝ → Prop) [DecidablePred r] :
    {q : ℝ | r q ∧ (P (q:ℂ) m).discr = 0}.ncard = ((events m).filter r).card := by
  rw [← Set.ncard_coe_finset]
  congr 1
  ext q
  simp [and_comm]

/-- Every degree, including the two constant-discriminant cases. -/
theorem heat_census (m : ℕ) :
    {q : ℝ | (P (q:ℂ) m).discr = 0}.Finite ∧
    {q : ℝ | (P (q:ℂ) m).discr = 0}.ncard = m/2 ∧
    {q : ℝ | q < 0 ∧ (P (q:ℂ) m).discr = 0}.ncard = m/3 ∧
    ((P (0:ℂ) m).discr = 0 ↔ m%3 = 2) ∧
    {q : ℝ | 0 < q ∧ (P (q:ℂ) m).discr = 0}.ncard = m/2 - m/3 - delta m := by
  obtain ⟨ht,hn,hz⟩ := event_counts m
  refine ⟨finite_heats m,?_,(num_sign m (· < 0)).trans hn,?_,?_⟩
  · exact (Set.ncard_eq_toFinset_card (heats m) (finite_heats m)).trans ht
  · simpa only [in_events,Complex.ofReal_zero] using hz
  · rw [num_sign m (0 < ·)]
    have h := signed_card (events m)
    simp only [hz,ht,hn] at h
    unfold delta
    omega

theorem running (n : ℕ) (q : ℝ) :
    (rootsR (2*q) 1 (n+2)).card +
      (if (P (q:ℂ) (n+2)).discr = 0 then 1 else 0) +
      2*{u : ℝ | u < q ∧ (P (u:ℂ) (n+2)).discr = 0}.ncard = n+2 := by
  rw [num_sign _ (· < q)]
  have h := conservation n q
  simp only [score,count,cut,Finset.sum_boole,in_events] at h
  split_ifs at * <;> omega

#check heat_census
#check running

#print axioms heat_census
#print axioms running
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

def time (m : ℕ) (l q : ℝ) := -128*l^2/(m:ℝ)*q^3

theorem time_coe (m : ℕ) (l q : ℝ) :
    (time m l q : ℂ) = tick m l q := by simp [time,tick]

theorem time_bij (m : ℕ) (l : ℝ) (hm : 0 < m) (hl : l ≠ 0) :
    StrictAnti (time m l) ∧ Function.Surjective (time m l) := by
  let c := -128*l^2/(m:ℝ)
  have hc : c < 0 := div_neg_of_neg_of_pos
    (mul_neg_of_neg_of_pos (by norm_num) (sq_pos_of_ne_zero hl)) (by positivity)
  constructor
  · intro x y h
    exact mul_lt_mul_of_neg_left ((show Odd 3 by decide).strictMono_pow h) hc
  · have hu (u : ℝ) (h : 0 ≤ u) : ∃ x : ℝ, x^3 = u :=
      ⟨_,Real.rpow_inv_natCast_pow h (by decide : (3:ℕ) ≠ 0)⟩
    intro y
    have hv : ∃ x : ℝ, x^3 = y/c := by
      rcases le_total 0 (y/c) with hp | hn
      · exact hu _ hp
      obtain ⟨x,hx⟩ := hu _ (neg_nonneg.mpr hn)
      exact ⟨-x,by rw [show (-x)^3 = -(x^3) by ring,hx,neg_neg]⟩
    obtain ⟨x,hx⟩ := hv
    exact ⟨x,show c*x^3 = y by rw [hx,mul_div_cancel₀ _ hc.ne]⟩

theorem tick_zero_iff {m : ℕ} {l q : ℝ} (hm : 0 < m) (hl : l ≠ 0) (hq : q ≠ 0) :
    (power m l (time m l q)).discr = 0 ↔ (P (q:ℂ) m).discr = 0 := by
  have hl' := Complex.ofReal_ne_zero.mpr hl
  have hq' := Complex.ofReal_ne_zero.mpr hq
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*(l:ℂ)*q/m ≠ 0 := div_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hl') hq') hn
  rw [time_coe,disc_clock _ _ _ hm hl' hq',mul_eq_zero]
  exact or_iff_right (pow_ne_zero _ hb)

theorem time_image {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0)
    {U V : ℝ → Prop} (hu : ∀ q, U q → q ≠ 0)
    (hv : ∀ q, V (time m l q) ↔ U q) :
    {t : ℝ | V t ∧ (power m l t).discr = 0} =
      time m l '' {q : ℝ | U q ∧ (P (q:ℂ) m).discr = 0} := by
  ext t
  obtain ⟨q,rfl⟩ := (time_bij m l hm hl).2 t
  constructor
  · rintro ⟨ht,hd⟩
    have he := (hv q).mp ht
    exact ⟨q,⟨he,(tick_zero_iff hm hl (hu q he)).mp hd⟩,rfl⟩
  · rintro ⟨y,⟨hy,hz⟩,he⟩
    rw [(time_bij m l hm hl).1.injective he] at hy hz
    exact ⟨(hv q).mpr hy,(tick_zero_iff hm hl (hu q hy)).mpr hz⟩

theorem time_pos {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0) (q : ℝ) :
    0 < time m l q ↔ q < 0 := by
  simpa only [show time m l 0 = 0 by simp [time]] using
    (time_bij m l hm hl).1.lt_iff_gt (a := 0) (b := q)

theorem time_neg {m : ℕ} {l : ℝ} (hm : 0 < m) (hl : l ≠ 0) (q : ℝ) :
    time m l q < 0 ↔ 0 < q := by
  simpa only [show time m l 0 = 0 by simp [time]] using
    (time_bij m l hm hl).1.lt_iff_gt (a := q) (b := 0)

#print axioms time_bij
#print axioms tick_zero_iff
#print axioms time_image
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem nonzero_adj {q : ℂ} (hq : q ≠ 0) (x : ℂ) (n : ℕ) :
    (Q q 0 (n+1)).eval x = 0 → (Q q 0 n).eval x ≠ 0 := by
  induction n with
  | zero => simp [Q]
  | succ n ih =>
    intro hz hd
    have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    have hrec : (Q q 0 (n+2)).eval x = x*(Q q 0 (n+1)).eval x +
        2*q*(n+1)*(Q q 0 n).eval x := by
      cases n with
      | zero => simp [Q,pow_two]
      | succ j =>
        rw [Q.eq_4]
        simp only [eval_add,eval_mul,eval_X,eval_C,zero_mul,add_zero,Nat.cast_add,Nat.cast_one]
        ring
    rw [hrec,hd,mul_zero,zero_add] at hz
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hq) hc) (ih hd) hz

theorem herm_discr {q : ℂ} (hq : q ≠ 0) (m : ℕ) : (Q q 0 m).discr ≠ 0 := by
  cases m with
  | zero =>
    have e := discr_C (1:ℂ)
    simp only [map_one] at e
    simp [Q,e]
  | succ n =>
    have hres := resultant_eq_zero_iff (f := Q q 0 (n+1)) (g := Q q 0 n)
    rw [(Q_shape q 0 (n+1)).2,(Q_shape q 0 n).2] at hres
    have hco : IsCoprime (Q q 0 (n+1)) (Q q 0 n) := by
      rw [Event.coprime_iff]
      intro x
      by_cases h : (Q q 0 (n+1)).eval x = 0
      · exact Or.inr (nonzero_adj hq x n h)
      · exact Or.inl h
    have hc : (n:ℂ)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero n
    rw [res_Q]
    exact mul_ne_zero (inv_ne_zero (pow_ne_zero _ (by norm_num)))
      (mul_ne_zero (pow_ne_zero _ hc) (fun h => (hres.mp h).2 hco))

theorem zero_lambda {m : ℕ} (hm : 0 < m) {t : ℂ} (ht : t ≠ 0) :
    (power m 0 t).discr ≠ 0 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  rw [power,mul_zero,zero_div]
  exact herm_discr (div_ne_zero (neg_ne_zero.mpr ht) (mul_ne_zero (by norm_num) hn)) _

#print axioms herm_discr
#print axioms zero_lambda
end CubicAppell.Census
end
end
section

/- Formal coefficient identification for general cubic weight.
   Generalizes the A3 proof without modifying its sources. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census.Gen
open PowerSeries
variable {K : Type*} [Field K] [CharZero K]

def phase (q k z : K) : PowerSeries K :=
  C z * X + C q * X^2 + C (k/3 : K) * X^3

def generating (q k z : K) : PowerSeries K := (exp K).subst (phase q k z)

omit [CharZero K] in
private theorem nilPhase (q k z : K) : constantCoeff (phase q k z) = 0 := by
  simp [phase]

theorem start (q k z : K) : coeff 0 (generating q k z) = 1 := by
  have h := HasSubst.of_constantCoeff_zero' (nilPhase q k z)
  rw [generating, coeff_subst' h, finsum_eq_single _ 0]
  · simp
  · intro j hj
    rw [coeff_zero_eq_constantCoeff, map_pow, nilPhase, zero_pow hj, smul_zero]

theorem genODE (q k z : K) : derivative K (generating q k z) =
    C z * generating q k z + C (2*q) * (X * generating q k z) +
    C (k : K) * (X^2 * generating q k z) := by
  have hd : derivative K (phase q k z) =
      C z + C (2*q) * X + C (k : K) * X^2 := by
    have h : C (k : K) = 3 * C (k/3 : K) := by
      conv_lhs => rw [show (k:K) = 3*(k/3:K) by ring, map_mul, map_ofNat]
    rw [h]
    simp only [phase, map_add, Derivation.leibniz, derivative_C, derivative_X,
      derivative_pow, smul_eq_mul, map_mul, map_ofNat]
    norm_num
    ring
  unfold generating
  rw [derivative_subst (HasSubst.of_constantCoeff_zero' (nilPhase q k z)), derivative_exp, hd]
  ring

private theorem coeffStep (q k z : K) (n : ℕ) :
    coeff (n+1) (generating q k z) * ((n:K)+1) =
    z * coeff n (generating q k z) +
    2*q * (if 1 ≤ n then coeff (n-1) (generating q k z) else 0) +
    (k:K) * (if 2 ≤ n then coeff (n-2) (generating q k z) else 0) := by
  rw [← coeff_derivative, genODE]
  have e := coeff_X_pow_mul' (generating q k z) 1 n
  rw [pow_one] at e
  simp only [map_add, coeff_C_mul, coeff_X_pow_mul', e]

/-- The exponential coefficient formula of the manuscript in every degree. -/
theorem exponential_eq (q k z : K) (n : ℕ) :
    (n.factorial : K) * coeff n (generating q k z) = (Q q k n).eval z := by
  have h1 : coeff 1 (generating q k z) = z := by
    simpa [start] using coeffStep q k z 0
  have h2 : coeff 2 (generating q k z) * 2 = z*z + 2*q := by
    simpa [start, h1, one_add_one_eq_two] using coeffStep q k z 1
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Q, start]
    | 1 => simp [Q, h1]
    | 2 => simpa [Q, Nat.factorial, pow_two, mul_comm] using h2
    | n+3 =>
      have h := coeffStep q k z (n+2)
      simp only [Nat.add_sub_cancel, show n+2-1 = n+1 by omega, Nat.cast_add, Nat.cast_ofNat,
        show 1 ≤ n+2 by omega, show 2 ≤ n+2 by omega, ite_true] at h
      rw [Q.eq_4 q k n, Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_mul, Polynomial.eval_mul, Polynomial.eval_X,
        Polynomial.eval_C, Polynomial.eval_C, ← ih (n+2) (by omega),
        ← ih (n+1) (by omega), ← ih n (by omega)]
      simp only [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat]
      linear_combination ((n:K)+2)*((n:K)+1)*n.factorial * h


theorem power_coeff (m : ℕ) (l t z : ℂ) :
    (m.factorial : ℂ) * coeff m ((exp ℂ).subst (C z * X + C (-t/(2*m)) * X^2 +
      C (-t*l/(3*m^2))*X^3)) = (power m l t).eval z := by
  rw [power,← exponential_eq,generating,phase,show -t*l/(m:ℂ)^2/3 = -t*l/(3*m^2) by ring]

#print axioms exponential_eq
#print axioms power_coeff
end CubicAppell.Census.Gen
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- The time polynomial is the actual power family, not a pullback-defined event set. -/
theorem power_census (m : ℕ) (l : ℝ) (hm : 0 < m) (hl : l ≠ 0) :
    {t : ℝ | t ≠ 0 ∧ (power m l t).discr = 0}.Finite ∧
    {t : ℝ | 0 < t ∧ (power m l t).discr = 0}.ncard = m/3 ∧
    {t : ℝ | t < 0 ∧ (power m l t).discr = 0}.ncard = m/2 - m/3 - delta m := by
  obtain ⟨hf,_,hn,_,hp⟩ := heat_census m
  have hi := (time_bij m l hm hl).1.injective
  have z : time m l 0 = 0 := by simp [time]
  have hne : ∀ q, time m l q ≠ 0 ↔ q ≠ 0 := by
    intro q
    conv_lhs => rhs; rw [← z]
    exact not_congr hi.eq_iff
  refine ⟨?_,?_,?_⟩
  · rw [time_image hm hl (U := fun q => q ≠ 0) (V := fun q => q ≠ 0)
      (fun _ h => h) hne]
    exact (hf.subset (fun _ h => h.2)).image _
  · rw [time_image hm hl (U := fun q => q < 0) (V := fun q => 0 < q)
      (fun _ h => h.ne) (time_pos hm hl), Set.ncard_image_of_injective _ hi]
    exact hn
  · rw [time_image hm hl (U := fun q => 0 < q) (V := fun q => q < 0)
      (fun _ h => h.ne') (time_neg hm hl), Set.ncard_image_of_injective _ hi]
    exact hp

#check power_census

#print axioms power_census
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

/-- The polynomial in the parameter, with the scaling fixed by resultant_deriv. -/
def discForm (A B : ℂ[X]) : ℕ → ℂ[X]
  | 0 => 1
  | n+1 => C (((-1:ℂ)^((n+1)*n/2))⁻¹) * (C (((n:ℂ)+1)^(n+1)) *
      resultant (Q A B (n+1)) (Q A B n) (n+1) n)

theorem form_eval (A B : ℂ[X]) (m : ℕ) (t : ℂ) :
    (discForm A B m).eval t = (Q (A.eval t) (B.eval t) m).discr := by
  cases m with
  | zero =>
    have h := discr_C (1:ℂ)
    simp only [map_one] at h
    simp [discForm,Q,h]
  | succ n =>
    have he := resultant_map_map (f := Q A B (n+1)) (g := Q A B n)
      (m := n+1) (n := n) (evalRingHom t)
    rw [Q_map,Q_map] at he
    simp only [coe_evalRingHom] at he
    rw [discForm,eval_mul,eval_mul,eval_C,eval_C,← he,res_Q]

def heatD (m : ℕ) := discForm X (C (1/4)) m
def powerD (m : ℕ) (l : ℂ) :=
  discForm (C (-1/(2*(m:ℂ))) * X) (C (-l/(m:ℂ)^2) * X) m

theorem heatD_eval (m : ℕ) (q : ℂ) : (heatD m).eval q = (P q m).discr := by
  rw [heatD,form_eval,eval_C,eval_X,at_quarter]

theorem powerD_eval (m : ℕ) (l t : ℂ) : (powerD m l).eval t = (power m l t).discr := by
  rw [powerD,form_eval,power,eval_mul,eval_mul,eval_X,eval_C,eval_C]
  congr 2 <;> ring

def mass (m : ℕ) := m*(m-1)

theorem off_zero (f g : ℂ[X]) (h : ∀ x : ℂ, x ≠ 0 → f.eval x = g.eval x) :
    f = g := by
  apply eq_of_infinite_eval_eq
  apply (Set.infinite_univ.sdiff (Set.finite_singleton (0:ℂ))).mono
  intro x hx
  exact h x hx.2

theorem clock_poly {m : ℕ} (hm : 0 < m) {l : ℂ} (hl : l ≠ 0) :
    (powerD m l).comp (C (-128*l^2/m)*X^3) =
    (C (8*l/m)*X)^mass m * heatD m := by
  apply off_zero
  intro x hx
  rw [eval_comp,eval_mul,eval_C,eval_pow,eval_X,powerD_eval,eval_mul,eval_pow,
    eval_mul,eval_C,eval_X,heatD_eval,mass]
  rw [show 8*l/m*x = 8*l*x/m by ring]
  exact disc_clock m l x hm hl hx

#print axioms form_eval
#print axioms heatD_eval
#print axioms powerD_eval
#print axioms clock_poly
end CubicAppell.Census
end
end
section

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Census
open Polynomial Filter Topology

theorem simple_D {m : ℕ} {q : ℝ} (he : (heatD m).eval (q:ℂ) = 0) :
    (heatD m).derivative.eval (q:ℂ) ≠ 0 := by
  rw [heatD_eval] at he
  match m with
  | 0 | 1 =>
    have h : q ∈ heats _ := he
    rw [small_heats (by decide)] at h
    exact (Set.notMem_empty q h).elim
  | n+2 =>
    have h := simple_heat q n he
    have heq : (fun t : ℂ => (P t (n+2)).discr) = fun t => (heatD (n+2)).eval t :=
      funext fun t => (heatD_eval _ t).symm
    rw [heq, ((heatD (n+2)).hasDerivAt (q:ℂ)).deriv] at h
    exact h

theorem heatD_ne (m : ℕ) : heatD m ≠ 0 := by
  intro he
  have h := simple_D (m := m) (q := 0) (by rw [he,eval_zero])
  simp [he] at h

theorem exact_ord {p : ℂ[X]} {k : ℕ} {w : ℂ[X]} (e : p = X^k * w) (hw : w.eval 0 ≠ 0) :
    p.rootMultiplicity 0 = k := by
  have hn : w ≠ 0 := by intro h; simp [h] at hw
  have h := rootMultiplicity_mul_X_sub_C_pow (a := 0) (n := k) hn
  rw [map_zero,sub_zero,rootMultiplicity_eq_zero hw,zero_add] at h
  rw [e,mul_comm,h]

theorem heat_factorization (m : ℕ) :
    ∃ w : ℂ[X], heatD m = X^(delta m)*w ∧ w.eval 0 ≠ 0 := by
  have he : (heatD m).eval 0 = 0 ↔ m%3 = 2 := by
    rw [heatD_eval]
    exact (heat_census m).2.2.2.1
  by_cases h : m%3 = 2
  · have hz := he.mpr h
    have hd := simple_D (m := m) (q := 0) (by simpa using hz)
    obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (show (heatD m).IsRoot 0 from hz)
    rw [map_zero,sub_zero] at hw
    refine ⟨w,by simp [delta,h,hw],?_⟩
    simpa [hw,derivative_mul] using hd
  · exact ⟨heatD m,by simp [delta,h],mt he.mp h⟩

theorem powerD_ne {m : ℕ} {l : ℂ} (hm : 0 < m) (hl : l ≠ 0) :
    powerD m l ≠ 0 := by
  have hn : (m:ℂ) ≠ 0 := by exact_mod_cast hm.ne'
  have hb : 8*l/(m:ℂ) ≠ 0 := div_ne_zero (mul_ne_zero (by norm_num) hl) hn
  intro e
  have h := clock_poly hm hl
  rw [e,zero_comp] at h
  exact mul_ne_zero (pow_ne_zero _ (mul_ne_zero (C_ne_zero.mpr hb) X_ne_zero)) (heatD_ne m) h.symm

#print axioms simple_D
#print axioms exact_ord
#print axioms heat_factorization
#print axioms powerD_ne
end CubicAppell.Census
end
end
section

/- Work at heat q+s. Keep all powers of s in the resultant; use the
   dual-number computation from A8 only on individual contact factors. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event Census

abbrev S := PowerSeries ℂ
abbrev red : S →+* ℂ := PowerSeries.constantCoeff
abbrev s : S := PowerSeries.X

def shiftHeat (q : ℂ) : ℂ[X] →+* S :=
  eval₂RingHom PowerSeries.C (PowerSeries.C q + s)

theorem red_shift (q : ℂ) : red.comp (shiftHeat q) = evalRingHom q := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [shiftHeat,red]
  · simp [shiftHeat,red,s]

theorem shift_order (q : ℂ) (p : ℂ[X]) (hp : p ≠ 0) :
    (shiftHeat q p).order = ↑(p.rootMultiplicity q) := by
  obtain ⟨g,he,hg⟩ := p.exists_eq_pow_rootMultiplicity_mul_and_not_dvd hp q
  have hu : IsUnit (shiftHeat q g) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit ((red.comp (shiftHeat q)) g)
    rw [red_shift,coe_evalRingHom,isUnit_iff_ne_zero]
    exact fun hz => hg (dvd_iff_isRoot.mpr hz)
  have ht : shiftHeat q (X - C q) = s := by simp [shiftHeat]
  conv_lhs => rw [he]
  rw [map_mul,map_pow,ht,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hu,add_zero]
  exact PowerSeries.order_X_pow _

def jet1 : S →+* E where
  toFun f := pair (red f) (PowerSeries.coeff 1 f)
  map_zero' := by apply TrivSqZeroExt.ext <;> simp
  map_one' := by apply TrivSqZeroExt.ext <;> simp
  map_add' f g := by apply TrivSqZeroExt.ext <;> simp
  map_mul' f g := by
    apply TrivSqZeroExt.ext
    · simp
    · rw [DualNumber.snd_mul]
      simp only [vel_pair,val_pair,PowerSeries.coeff_one_mul,red]
      ring

theorem jet_shift (q : ℂ) : jet1.comp (shiftHeat q) = atHeat q := by
  apply Polynomial.ringHom_ext
  · intro a
    apply TrivSqZeroExt.ext <;> simp [jet1,shiftHeat,red,atHeat]
  · apply TrivSqZeroExt.ext <;> simp [jet1,shiftHeat,red,s,atHeat]

def family (q : ℂ) (m : ℕ) : S[X] := (F m).map (shiftHeat q)

theorem family_red (q : ℂ) (m : ℕ) : (family q m).map red = P q m := by
  rw [family,Polynomial.map_map,red_shift,specialize]

theorem family_shape (q : ℂ) (m : ℕ) :
    (family q m).Monic ∧ (family q m).natDegree = m :=
  ⟨(shape m).1.map _, ((shape m).1.natDegree_map _).trans (shape m).2⟩

theorem first_order (u : S) (h : red u = 0) (h1 : PowerSeries.coeff 1 u ≠ 0) :
    u.order = 1 := by
  obtain ⟨v,hv⟩ := PowerSeries.X_dvd_iff.mpr h
  rw [hv,PowerSeries.coeff_succ_X_mul,PowerSeries.coeff_zero_eq_constantCoeff] at h1
  have hunit := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h1)
  rw [hv,PowerSeries.order_mul,PowerSeries.order_zero_of_isUnit hunit,add_zero,
    PowerSeries.order_X]

theorem contact_order (q : ℂ) (n : ℕ) (b : S)
    (h : (P q (n+2)).eval (red b) = 0)
    (h' : (P q (n+2)).derivative.eval (red b) = 0) :
    ((family q (n+2)).eval b).order = 1 := by
  have hj : jet1 ((family q (n+2)).eval b) =
      pair 0 ((P q (n+2)).derivative.derivative.eval (red b)) := by
    rw [← eval₂_at_apply,← eval_map,family,Polynomial.map_map,jet_shift]
    change (liftP q (n+2)).eval (pair (red b) (PowerSeries.coeff 1 b)) = _
    rw [eval_lift,h,h',zero_mul,add_zero]
  apply first_order
  · exact congrArg TrivSqZeroExt.fst hj
  · have h1 := congrArg TrivSqZeroExt.snd hj
    exact fun hz => noTriple q _ n h h' (h1.symm.trans hz)

#print axioms shift_order
#print axioms contact_order
end CubicAppell.Multiplicity
end
end
section

/- Peel off one simple critical point at a time. Other roots of the
   critical polynomial need not be simple, real, or lifted at all. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event
open scoped Classical

theorem lift_simple (f : S[X]) (hf : f.Monic) (a : ℂ)
    (ha : (f.map red).eval a = 0)
    (hs : (f.map red).derivative.eval a ≠ 0) :
    ∃ b : S, red b = a ∧ f.eval b = 0 := by
  let I : Ideal S := Ideal.span {s}
  let a₀ : S := PowerSeries.C a
  have h₀ : red a₀ = a := by simp [red,a₀]
  have ev (g : S[X]) : red (g.eval a₀) = (g.map red).eval a := by
    rw [← eval₂_at_apply,eval_map,h₀]
  have hr : f.eval a₀ ∈ I := by
    rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff]
    exact (ev f).trans ha
  have hu : IsUnit (f.derivative.eval a₀) := by
    apply PowerSeries.isUnit_iff_constantCoeff.mpr
    change IsUnit (red _)
    rw [ev,← derivative_map,isUnit_iff_ne_zero]
    exact hs
  obtain ⟨b,hb,hm⟩ := HenselianRing.is_henselian (I := I) f hf a₀ hr
    (hu.map (Ideal.Quotient.mk I))
  rw [Ideal.mem_span_singleton,PowerSeries.X_dvd_iff] at hm
  exact ⟨b, sub_eq_zero.mp (by rw [← h₀,← map_sub]; exact hm), hb⟩

theorem empty_order (f g : S[X]) (hf : f.Monic) (hg : g.Monic)
    (h : ∀ a : ℂ, (f.map red).eval a ≠ 0 ∨ (g.map red).eval a ≠ 0) :
    (resultant f g f.natDegree g.natDegree).order = 0 := by
  have ne := resultant_ne_zero _ _ ((coprime_iff _ _).mpr h)
  rw [hf.natDegree_map,hg.natDegree_map,resultant_map_map] at ne
  exact PowerSeries.order_zero_of_isUnit
    (PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr ne))

/-- A local resultant count. Only the common roots of the reductions
    need be simple on the first side. Each lifted evaluation on the
    second side is required to have order one. -/
theorem count_resultant (f g : S[X]) (hf : f.Monic) (hg : g.Monic)
    (t : Finset ℂ)
    (sites : ∀ a, a ∈ t ↔ (f.map red).eval a = 0 ∧ (g.map red).eval a = 0)
    (simple : ∀ a ∈ t, (f.map red).derivative.eval a ≠ 0)
    (one : ∀ b : S, red b ∈ t → (g.eval b).order = 1) :
    (resultant f g f.natDegree g.natDegree).order = ↑t.card := by
  induction t using Finset.induction_on generalizing f with
  | empty =>
    rw [Finset.card_empty,Nat.cast_zero]
    apply empty_order _ _ hf hg
    intro a
    by_contra! h
    exact Finset.notMem_empty a ((sites a).mpr h)
  | @insert a t ha ih =>
    have hin := Finset.mem_insert_self a t
    have hs := simple a hin
    obtain ⟨b,hb,hroot⟩ := lift_simple f hf a ((sites a).mp hin).1 hs
    obtain ⟨r,fr⟩ := dvd_iff_isRoot.mpr (show f.IsRoot b from hroot)
    have hr := (monic_X_sub_C b).of_mul_monic_left (show ((X-C b)*r).Monic by
      rw [← fr]; exact hf)
    have fac : f.map red = (X - C a) * r.map red := by
      rw [fr,Polynomial.map_mul,Polynomial.map_sub,map_X,map_C,hb]
    have ra : (r.map red).eval a ≠ 0 := by
      simpa [fac,derivative_mul] using hs
    have nextSites (x : ℂ) :
        x ∈ t ↔ (r.map red).eval x = 0 ∧ (g.map red).eval x = 0 := by
      by_cases hx : x = a
      · subst x
        simp [ha,ra]
      · have ht := sites x
        simpa [fac,eval_mul,sub_ne_zero.mpr hx,hx] using ht
    have nextSimple (x : ℂ) (hx : x ∈ t) : (r.map red).derivative.eval x ≠ 0 := by
      intro h
      apply simple x (Finset.mem_insert_of_mem hx)
      rw [fac,derivative_mul,eval_add,eval_mul,eval_mul,((nextSites x).mp hx).1,h,
        mul_zero,mul_zero,add_zero]
    have tail := ih r hr nextSites nextSimple (fun c hc => one c (Finset.mem_insert_of_mem hc))
    have deg : f.natDegree = (X-C b).natDegree + r.natDegree := by
      rw [fr,(monic_X_sub_C b).natDegree_mul hr]
    have split := resultant_mul_left (X-C b) r g g.natDegree le_rfl
    rw [← deg,← fr,natDegree_X_sub_C,resultant_X_sub_C_left _ _ _ le_rfl] at split
    rw [split,PowerSeries.order_mul,tail,one b (hb ▸ hin),Finset.card_insert_of_notMem ha,
      Nat.cast_add,Nat.cast_one,add_comm]

#print axioms lift_simple
#print axioms count_resultant
end CubicAppell.Multiplicity
end
end
section

/- Complex heat multiplicities for the actual A8 discriminant. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Multiplicity
open Polynomial Event Census
open scoped Classical

def contacts (q : ℂ) (m : ℕ) : Finset ℂ :=
  (P q m).roots.toFinset.filter (fun x => (P q m).derivative.eval x = 0)

theorem mem_contacts (q a : ℂ) (m : ℕ) :
    a ∈ contacts q m ↔ (P q m).eval a = 0 ∧ (P q m).derivative.eval a = 0 := by
  rw [contacts,Finset.mem_filter,Multiset.mem_toFinset,mem_roots (shape_P q m).1.ne_zero]
  rfl

theorem double_iff (q a : ℂ) (m : ℕ) :
    (P q m).rootMultiplicity a = 2 ↔ a ∈ contacts q m := by
  rw [mem_contacts]
  have hh := one_lt_rootMultiplicity_iff_isRoot (t := a) (shape_P q m).1.ne_zero
  constructor
  · intro he
    exact hh.mp (by omega)
  · rintro ⟨h,h'⟩
    have lower := hh.mpr ⟨h,h'⟩
    match m with
    | 0 => simp [P] at h
    | 1 => simp [P] at h'
    | n+2 =>
      by_contra ht
      have h3 : 2 < (P q (n+2)).rootMultiplicity a := by omega
      exact noTriple q a n h h' (isRoot_iterate_derivative_of_lt_rootMultiplicity h3)

theorem adjacent (q a : ℂ) (n : ℕ) :
    a ∈ contacts q (n+2) ↔
      (P q (n+1)).eval a = 0 ∧ (P q (n+2)).eval a = 0 := by
  rw [mem_contacts,common,cubic_deriv,cubic_as_eval]

theorem critical_simple (q a : ℂ) (n : ℕ) (ha : a ∈ contacts q (n+2)) :
    (P q (n+1)).derivative.eval a ≠ 0 := by
  obtain ⟨h,h'⟩ := (mem_contacts q a _).mp ha
  intro hz
  apply noTriple q a n h h'
  rw [appell _ (n+1),derivative_mul,derivative_C,zero_mul,zero_add,eval_mul,hz,mul_zero]

theorem clock_order (q : ℂ) (n : ℕ) :
    (shiftHeat q (clock n)).order = ↑(contacts q (n+2)).card := by
  have hc := count_resultant (family q (n+1)) (family q (n+2))
    (family_shape _ _).1 (family_shape _ _).1 (contacts q (n+2))
  rw [(family_shape q (n+1)).2,(family_shape q (n+2)).2] at hc
  rw [clock,← resultant_map_map]
  apply hc
  · intro a
    rw [family_red,family_red,adjacent]
  · intro a ha
    rw [family_red]
    exact critical_simple q a n ha
  · intro b hb
    obtain ⟨h,h'⟩ := (mem_contacts _ _ _).mp hb
    exact contact_order q n b h h'

theorem disc_clock_eq (n : ℕ) :
    heatD (n+2) = C (Event.scale n) * clock n := by
  apply Polynomial.funext
  intro q
  rw [heatD_eval,discr_identity,eval_mul,eval_C]

theorem contacts_order (q : ℂ) (m : ℕ) :
    (heatD m).rootMultiplicity q = (contacts q m).card := by
  by_cases hm : m < 2
  · have hsmall : (heatD m).eval q = 1 := by
      rw [heatD_eval]
      interval_cases m
      · simpa [P] using (discr_C (1:ℂ))
      · exact discr_of_degree_eq_one (by simp [P])
    have hne : ¬(heatD m).IsRoot q := fun h => one_ne_zero (hsmall.symm.trans h)
    rw [rootMultiplicity_eq_zero hne]
    interval_cases m <;> simp [contacts,P]
  · obtain ⟨n,rfl⟩ : ∃ n, m = n+2 := ⟨m-2, by omega⟩
    have hu : IsUnit (shiftHeat q (C (Event.scale n))) :=
      ((isUnit_iff_ne_zero.mpr (scale_ne n)).map C).map (shiftHeat q)
    have he := shift_order q _ (heatD_ne (n+2))
    conv_lhs at he => rw [disc_clock_eq,map_mul,PowerSeries.order_mul,
      PowerSeries.order_zero_of_isUnit hu,zero_add,clock_order]
    exact_mod_cast he.symm

/-- Every complex heat, including regular parameters and all small degrees.
    The set contains locations, not occurrences in a multiset of roots. -/
theorem all_heats (m : ℕ) (q : ℂ) :
    {a : ℂ | (P q m).rootMultiplicity a = 2}.Finite ∧
    (heatD m).rootMultiplicity q =
      {a : ℂ | (P q m).rootMultiplicity a = 2}.ncard := by
  have h : {a : ℂ | (P q m).rootMultiplicity a = 2} = (contacts q m : Set ℂ) :=
    Set.ext fun a => double_iff q a m
  rw [h,Set.ncard_coe_finset]
  exact ⟨Finset.finite_toSet _,contacts_order q m⟩

#check all_heats
#print axioms double_iff
#print axioms clock_order
#print axioms contacts_order
#print axioms all_heats
end CubicAppell.Multiplicity
end
end
