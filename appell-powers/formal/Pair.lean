import Branches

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
