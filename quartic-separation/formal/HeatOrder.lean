import DiscForm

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
