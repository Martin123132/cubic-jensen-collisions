import ClockShift

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


variable {S T : Multiset ℂ} {n : ℕ}

def Apart (S T : Multiset ℂ) : Prop := ∀ x ∈ S, x ∉ T

theorem apart_map {f : ℂ → ℂ} (hf : Function.Injective f) (a : Apart S T) :
    Apart (S.map f) (T.map f) := by
  intro x hx ht
  obtain ⟨y,hy,rfl⟩ := Multiset.mem_map.mp hx
  obtain ⟨z,hz,e⟩ := Multiset.mem_map.mp ht
  exact a y hy (hf e ▸ hz)

theorem positive_cost (a : Apart S T) (h : S.card = T.card) (hs : 0 < S.card) :
    0 < bottleneck S T := by
  obtain ⟨w,hw,kw,c⟩ := (optimal h).2
  rw [← hw,Multiset.card_map] at hs
  obtain ⟨z,hz⟩ := Multiset.card_pos_iff_exists_mem.mp hs
  apply lt_of_lt_of_le _ (c z hz)
  apply dist_pos.mpr
  intro eq
  rw [← hw,← kw] at a
  exact a z.1 (Multiset.mem_map_of_mem _ hz) (eq.symm ▸ Multiset.mem_map_of_mem Prod.snd hz)

theorem contract (h : S.card = T.card) (f : ℂ → ℂ) {k : ℝ}
    (hp : 0 ≤ k) (e : ∀ x y, dist (f x) (f y) = k * dist x y) :
    bottleneck (S.map f) (T.map f) ≤ k * bottleneck S T := by
  apply Positions.below (mul_nonneg hp (optimal h).1)
  obtain ⟨w,rfl,rfl,c⟩ := (optimal h).2
  refine ⟨w.map (fun z => (f z.1,f z.2)),?_,?_,?_⟩
  · rw [Multiset.map_map,Multiset.map_map]; rfl
  · rw [Multiset.map_map,Multiset.map_map]; rfl
  intro x hx
  obtain ⟨z,hz,rfl⟩ := Multiset.mem_map.mp hx
  exact (e _ _).trans_le (mul_le_mul_of_nonneg_left (c _ hz) hp)

theorem clock_price (hcard : S.card = T.card) {h : ℝ} (hp : 0 < h) :
    bottleneck (S.map (clock h)) (T.map (clock h)) = h^2 * bottleneck S T := by
  apply le_antisymm
  · apply contract hcard _ (sq_nonneg h)
    intro x y
    rw [clock,clock,dist_eq_norm_sub,add_sub_add_right_eq_sub,← mul_sub,norm_mul,
      norm_pow,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,dist_eq_norm_sub]
  have he : (S.map (clock h)).card = (T.map (clock h)).card := by simpa using hcard
  let g := fun t : ℂ => ((h:ℂ)^2)⁻¹ * (t-1)
  have hyp (x y : ℂ) : dist (g x) (g y) = (h^2)⁻¹ * dist x y := by
    dsimp [g]
    rw [dist_eq_norm_sub,← mul_sub,sub_sub_sub_cancel_right,norm_mul,norm_inv,norm_pow,
      Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,dist_eq_norm_sub]
  have eq : g ∘ clock h = id := by
    funext t
    simp only [Function.comp_apply,g,clock,add_sub_cancel_right,
      inv_mul_cancel_left₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.mpr hp.ne')),id_eq]
  have back := contract he g (by positivity) hyp
  rw [Multiset.map_map,Multiset.map_map,eq,Multiset.map_id,Multiset.map_id] at back
  exact (le_inv_mul_iff₀ (by positivity : 0 < h^2)).mp back

def price (n : ℕ) (b : ℂ) := bottleneck (times (seed n b 0)) (times (seed n b 1))

theorem calibrated (hn : 2 ≤ n) {b : ℂ} (a : Apart (times (seed n b 0)) (times (seed n b 1))) :
    0 < price n b ∧ ∀ h : ℝ, 0 < h →
      Apart (times (input n b 0 h)) (times (input n b 1 h)) ∧
      bottleneck (times (input n b 0 h)) (times (input n b 1 h)) = h^2 * price n b := by
  have c (x : ℂ) := time_card hn (seed_shape hn b x).1 (seed_shape hn b x).2
  have e := (c 0).trans (c 1).symm
  refine ⟨positive_cost a e ?_,?_⟩
  · rw [c]
    have := Nat.mul_le_mul hn (show 1 ≤ n-1 by omega)
    omega
  intro h hh
  rw [times_input hn _ _ hh,times_input hn _ _ hh]
  exact ⟨apart_map (clock_inj hh) a,clock_price e hh⟩

end Sharp
