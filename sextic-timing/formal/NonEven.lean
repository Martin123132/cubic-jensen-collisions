import PureRow
import Kernel
noncomputable section
open Polynomial Filter Topology
namespace Timing
namespace Rank
set_option maxHeartbeats 2900000
set_option maxRecDepth 6500

theorem kernel12 {x v : Source} (hn : NonEven x) (h : Blind 12 x v) : v = 0 := by
  rcases kernel10 hn (v := v) (fun j hj => h j (by omega)) with he|⟨hp,hv⟩
  · exact he
  rcases x with ⟨a,b,c,d⟩
  change a = 0 ∧ b = 0 ∧ d = 0 ∧ c ≠ 0 at hp
  obtain ⟨rfl,rfl,rfl,hc⟩ := hp
  have eq := h 12 le_rfl
  rw [hv] at eq
  have g : fderiv ℂ (row 12) (0,0,c,0) (0,v.2.1,0,0) = 12960*c^4*v.2.1 :=
    pure_response c v.2.1 ⟨12,by decide⟩
  rw [g] at eq
  have hu := (mul_eq_zero.mp eq).resolve_left
    (mul_ne_zero (by norm_num) (pow_ne_zero 4 hc))
  rw [hv,hu]; rfl

theorem rank_from_kernel {x : Source} {m : ℕ} (h : m ≤ 15)
    (ker : ∀ v, Blind m x v → v = 0) :
    Function.Injective (fderiv ℂ (observe (m+1)) x) := by
  intro v w eq
  apply sub_eq_zero.mp
  apply ker
  rw [blind_iff h,map_sub,eq,sub_self]

theorem non_even_rank {x : Source} (hn : NonEven x) {m : ℕ}
    (hm : m ≤ 15) (sufficient : 12 ≤ m ∨ (10 ≤ m ∧ ¬ Pure x)) :
    Function.Injective (fderiv ℂ (observe (m+1)) x) := by
  apply rank_from_kernel hm
  intro v h
  rcases sufficient with h12|⟨h10,np⟩
  · exact kernel12 hn fun j hj => h j (hj.trans h12)
  rcases kernel10 hn (v := v) (fun j hj => h j (hj.trans h10)) with hv|⟨hp,_⟩
  · exact hv
  · exact (np hp).elim

/-- Exact first injective prefix at the exceptional pure fifth-coordinate source. -/
theorem pure_threshold (c : ℂ) (hc : c ≠ 0) {m : ℕ} (hm : m ≤ 15) :
    Function.Injective (fderiv ℂ (observe (m+1)) (0,0,c,0)) ↔ 12 ≤ m := by
  constructor
  · intro inj
    by_contra h
    have hv : Blind m (0,0,c,0) (0,1,0,0) := fun j hj => pure_blind11 c 1 j (by omega)
    have z := inj (((blind_iff hm _ _).mp hv).trans (map_zero _).symm)
    exact one_ne_zero (show (1:ℂ) = 0 from congrArg (fun u : Source => u.2.1) z)
  · exact fun h => non_even_rank (.inr hc) hm (.inl h)

/-- At an even source the reflection kills every odd directional derivative. -/
theorem even_blind (a b c d : ℂ) {m : ℕ} (hm : m ≤ 16) :
    fderiv ℂ (observe m) (0,b,0,d) (a,0,c,0) = 0 := by
  let x : Source := (0,b,0,d)
  let v : Source := (a,0,c,0)
  have hd := ((smooth_observe hm).differentiable (by decide) x).hasFDerivAt
  have hp := hd.comp_hasDerivAt_of_eq 0 (ray x v) (by simp)
  have hn := hd.comp_hasDerivAt_of_eq 0 (ray x (-v)) (by simp)
  have eq : observe m ∘ (fun z : ℂ => x + z • v) =
      observe m ∘ (fun z : ℂ => x + z • -v) := by
    funext z i
    have h : x + z • -v = mirror (x + z • v) := by
      simp [x,v,mirror,smul_eq_mul]
    simp only [Function.comp_apply,observe,row,h,mirror_sample]
  rw [eq] at hp
  have e := hp.unique hn
  rw [map_neg] at e
  change fderiv ℂ (observe m) x v = 0
  funext i
  have k := congrFun e i
  simp only [Pi.neg_apply] at k
  change (fderiv ℂ (observe m) x v) i = 0
  linear_combination k/2

theorem rank_iff (x : Source) {m : ℕ} (lo : 12 ≤ m) (hi : m ≤ 15) :
    Function.Injective (fderiv ℂ (observe (m+1)) x) ↔ NonEven x := by
  refine ⟨?_,fun h => non_even_rank h hi (.inl lo)⟩
  rintro inj
  rcases x with ⟨a,b,c,d⟩
  by_contra h
  change ¬(a ≠ 0 ∨ c ≠ 0) at h
  push Not at h
  obtain ⟨rfl,rfl⟩ := h
  have eq := inj ((even_blind 1 b 0 d (m := m+1) (by omega)).trans (map_zero _).symm)
  exact one_ne_zero (show (1:ℂ) = 0 from congrArg Prod.fst eq)

end Rank
end Timing
