import QuarticChart
import QuarticOrder

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Quartic
open Polynomial Census Filter Topology
open scoped Classical

abbrev Point := Σ _v : ℂ, ℂ

def charge (i j : Point) : ℕ := if i.1 = j.1 then 1 else 0

theorem pair_order {m : ℕ} {i j : Point} {q x t y : ℂ → ℂ}
    (hi : Branch m i.1 i.2 q x) (hj : Branch m j.1 j.2 t y) (ne : i ≠ j) :
    Exact (fun r => q r - t r) (charge i j) := by
  unfold charge
  split_ifs with he
  · have hne : slope i.1 i.2 ≠ slope j.1 j.2 := by
      intro h
      apply ne
      rcases i with ⟨v,a⟩
      rcases j with ⟨u,b⟩
      change v = u at he
      subst u
      have e : a = b := by
        change 4*a - 64*v^2 = 4*b - 64*v^2 at h
        linear_combination h / 4
      rw [e]
    exact Exact.of_one (hi.slope_q.sub hj.slope_q)
      (by rw [hi.q_zero,hj.q_zero,he,sub_self]) (sub_ne_zero.mpr hne)
  · apply Exact.of_zero (hi.slope_q.continuousAt.sub hj.slope_q.continuousAt)
    rw [Pi.sub_apply,hi.q_zero,hj.q_zero]
    exact sub_ne_zero.mpr he

theorem D_root (m : ℕ) (hm : 2 ≤ m) (q r a : ℂ)
    (h : (F m q r).eval a = 0) (h' : (F m q r).derivative.eval a = 0) :
    (D m r).eval q = 0 := by
  rw [D_eval]
  let p := F m q r
  have hp : p.Monic := (F_shape _ _ _).1
  have hdeg : 0 < p.degree :=
    natDegree_pos_iff_degree_pos.mp ((F_shape m q r).2.symm ▸ (by omega : 0 < m))
  have hres : resultant p p.derivative p.natDegree p.derivative.natDegree = 0 := by
    rw [resultant_eq_zero_iff,Event.coprime_iff]
    exact ⟨Or.inl hp.ne_zero,fun f => (f a).elim (fun e => e h) (fun e => e h')⟩
  rw [natDegree_derivative,resultant_deriv hdeg,hp.leadingCoeff,mul_one] at hres
  exact (mul_eq_zero.mp hres).resolve_left (pow_ne_zero _ (by norm_num))

variable {m : ℕ} {T : Finset Point} {q x : Point → ℂ → ℂ}

def Tracks (m : ℕ) (T : Finset Point) (q x : Point → ℂ → ℂ) :=
  ∀ i ∈ T, Branch m i.1 i.2 (q i) (x i)

theorem separated (hm : 2 ≤ m) (h : Tracks m T q x) :
    ∀ᶠ r in 𝓝[≠] (0:ℂ), (∀ i ∈ T, (D m r).eval (q i r) = 0) ∧
      Set.InjOn (fun i => q i r) T := by
  have hr : ∀ᶠ r in 𝓝[≠] (0:ℂ), ∀ i ∈ T, (D m r).eval (q i r) = 0 := by
    apply (eventually_all_finset T).mpr
    intro i hi
    filter_upwards [(h i hi).contact.filter_mono nhdsWithin_le_nhds] with r e
    exact D_root m hm _ _ _ e.1 e.2
  have hi : ∀ᶠ r in 𝓝[≠] (0:ℂ), ∀ i ∈ T, ∀ j ∈ T, q i r = q j r → i = j := by
    apply (eventually_all_finset T).mpr
    intro i hi
    apply (eventually_all_finset T).mpr
    intro j hj
    by_cases he : i = j
    · exact Eventually.of_forall fun _ _ => he
    filter_upwards [(pair_order (i := i) (j := j) (h i hi) (h j hj) he).eventually_ne]
      with r hh
    exact fun eqn => (hh (sub_eq_zero.mpr eqn)).elim
  filter_upwards [hr,hi] with r h1 h2
  exact ⟨h1,fun _ ha _ hb => h2 _ ha _ hb⟩

def energy (T : Finset Point) := ∑ i ∈ T, ∑ j ∈ T.erase i, charge i j

theorem product_order (hm : 2 ≤ m) (h : Tracks m T q x) (hc : T.card = d m) :
    Exact (fun r => (outer m).eval r) (energy T) := by
  have hd : 0 < d m := by
    unfold d
    have : 2 ≤ m * (m-1) := by nlinarith [Nat.mul_le_mul hm (show 1 ≤ m-1 by omega)]
    omega
  let A := lead m
  let L (i : Point) (r : ℂ) := A * ∏ j ∈ T.erase i, (q i r - q j r)
  have ha : A ≠ 0 := lead_ne _
  have ho (i : Point) (hi : i ∈ T) :
      Exact (L i) (∑ j ∈ T.erase i, charge i j) := by
    have hs := Exact.prod (T.erase i) (fun j r => q i r - q j r) (charge i)
      (fun j hj => pair_order (i := i) (j := j) (h i hi)
        (h j (Finset.mem_of_mem_erase hj)) (Ne.symm (Finset.mem_erase.mp hj).1))
    simpa only [zero_add] using (Exact.const ha).mul hs
  have hb := (Exact.const (pre_ne (d m) ha)).mul
    (Exact.prod T L (fun i => ∑ j ∈ T.erase i, charge i j) ho)
  rw [zero_add] at hb
  apply hb.congr
  filter_upwards [separated hm h] with r hr
  obtain ⟨hdeg,hl⟩ := fixed_degree m r
  have hprod := disc_product T (D m r) (fun i => q i r) (D_ne m r)
    (hdeg.symm ▸ hd) (hc.trans hdeg.symm) hr.1 hr.2
  rw [hl,hdeg] at hprod
  rw [outer_eval]
  rw [hprod]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  dsimp only [L,A]
  congr 2
  ext j
  simp only [Finset.mem_erase]

#print axioms separated
#print axioms product_order

end CubicAppell.Quartic
