import FieldLaw
import Mathlib.NumberTheory.Padics.ProperSpace

noncomputable section
namespace WildTrace
open Filter Topology

variable {p t s : ℕ} [Fact p.Prime]
local notation "Z" => ℤ_[p]
local notation "E" => (p^t)

lemma digit_eventually {u : ℕ → ℤ_[p]} {x : ℤ_[p]} (h : Tendsto u atTop (𝓝 x)) (s : ℕ) :
    ∀ᶠ n in atTop, PadicInt.toZModPow s (u n) = PadicInt.toZModPow s x := by
  have hp : 0 < (p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).pos
  filter_upwards [Metric.tendsto_nhds.mp h ((p:ℝ)^(-(s:ℤ))) (by positivity)] with n hn
  rw [dist_eq_norm] at hn
  rw [← sub_eq_zero, ← map_sub, ← RingHom.mem_ker, PadicInt.ker_toZModPow,
    ← PadicInt.norm_le_pow_iff_mem_span_pow]
  exact hn.le

lemma compact_subseq (b : ℤ_[p]ˣ) (u : ℕ → whole t b) :
    ∃ y : whole t b, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ s : ℕ, 0 < s →
      ∀ᶠ n in atTop, reduce t s b (u (φ n)) = reduce t s b y := by
  have pr := (Fact.out : p.Prime)
  have he := pow_pos pr.pos t
  let B := (standard p (b:Z) he).b
  obtain ⟨v,φ,hφ,h⟩ := CompactSpace.tendsto_subseq (fun n => B.equivFun (u n))
  let y := B.equivFun.symm v
  refine ⟨y,φ,hφ,?_⟩
  intro s hs
  have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
  have H : ∀ᶠ n in atTop, ∀ i : Fin E,
      PadicInt.toZModPow s (B.repr (u (φ n)) i) = PadicInt.toZModPow s (B.repr y i) := by
    apply eventually_all.mpr
    intro i
    have hv : B.repr y i = v i := congrFun (B.equivFun.apply_symm_apply v) i
    rw [hv]
    exact digit_eventually (tendsto_pi_nhds.mp h i) s
  filter_upwards [H] with n hn
  apply (standard p (PadicInt.toZModPow s (b:Z)) he).b.repr.injective
  ext i
  unfold reduce
  rw [change_repr he, change_repr he]
  exact hn i

lemma separate (b : ℤ_[p]ˣ) {z : whole t b}
    (h : ∀ s : ℕ, 0 < s → reduce t s b z = 0) : z = 0 := by
  have pr := (Fact.out : p.Prime)
  have he := pow_pos pr.pos t
  apply (standard p (b:Z) he).b.repr.injective
  rw [map_zero]
  ext i
  apply PadicInt.ext_of_toZModPow.mp
  intro s
  by_cases hs : 0 < s
  · have : Fact (1 < p^s) := ⟨pr.one_lt.trans_le (Nat.le_self_pow hs.ne' _)⟩
    rw [← change_repr he]
    have hz := h s hs
    unfold reduce at hz
    rw [hz]; simp
  · have : Subsingleton (ZMod (p^s)) := by rw [show s = 0 by omega, pow_zero]; infer_instance
    exact Subsingleton.elim _ _

/-- Approximate roots at each finite precision need not be compatible. -/
theorem compact_root (b : ℤ_[p]ˣ) (ht : 0 < t) (c : whole t b)
    (h : ∀ s : ℕ, t < s → ∃ y : fiber t s b, evalAt p E (reduce t s b c) y = 0) :
    ∃ y : whole t b, evalAt p E c y = 0 := by
  have lifts (n : ℕ) : ∃ z : whole t b, (p:whole t b)^(n+1) ∣ evalAt p E c z := by
    obtain ⟨y,hy⟩ := h (n+t+1) (by omega)
    obtain ⟨_,_,_,onto,ker,_⟩ := field_bridge b ht (Nat.succ_pos (n+t))
    obtain ⟨z,rfl⟩ := onto y
    refine ⟨z,dvd_trans (pow_dvd_pow _ (show n+1 ≤ n+t+1 by omega)) ((ker _).mp ?_)⟩
    simpa only [evalAt,map_add,map_mul,map_pow,map_natCast] using hy
  choose u hu using lifts
  obtain ⟨y,φ,hφ,lim⟩ := compact_subseq b u
  refine ⟨y,separate b ?_⟩
  intro s hs
  obtain ⟨n,hn,heq⟩ := ((eventually_ge_atTop s).and (lim s hs)).exists
  have hle : s ≤ φ n+1 := hn.trans ((hφ.id_le n).trans (Nat.le_succ _))
  have hz := ((field_bridge b ht hs).2.2.2.2.1 _).mpr
    (dvd_trans (pow_dvd_pow (p:whole t b) hle) (hu (φ n)))
  simp only [evalAt,map_add,map_mul,map_pow,map_natCast,heq] at hz ⊢
  exact hz

end WildTrace
