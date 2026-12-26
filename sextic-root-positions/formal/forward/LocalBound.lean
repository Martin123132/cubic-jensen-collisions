import Labels

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


variable {n : ℕ}

theorem small_coord (hn : 2 ≤ n) (b c : ℂ) :
    Tendsto (coord n b c) (𝓝[>] 0) (𝓝 0) := by
  have h : Continuous (coord n b c) := by unfold coord; fun_prop
  have e : coord n b c 0 = 0 := by
    simp [coord,zero_pow (show n - 1 ≠ 0 by omega), zero_pow (show n ≠ 0 by omega)]
  simpa only [ContinuousWithinAt,e] using h.continuousWithinAt (x := 0) (s := Set.Ioi 0)

theorem label_bound {R : ℝ} {P : ℂ[X]} {u : Tuple n}
    (e : entries u = P.roots) (h : ‖u‖ < R) : Bounded P R := by
  intro x hx
  rw [← e] at hx
  obtain ⟨i,_,rfl⟩ := Multiset.mem_map.mp hx
  exact (norm_le_pi_norm u i).trans h.le

theorem label_cost {P Q : ℂ[X]} {u v : Tuple n}
    (e : entries u = P.roots) (f : entries v = Q.roots) : spatial P Q ≤ dist u v := by
  apply le_trans (min_le_left _ _)
  rw [← e,← f]
  apply Positions.below dist_nonneg
  apply entries_match
  intro i
  rw [dist_eq_norm_sub,dist_eq_norm_sub]
  exact norm_le_pi_norm (u-v) i

/-- The common linear coefficient varies one order earlier. The estimate needs
    the same local labelling of both sources, not two estimates to the limit. -/
theorem joint (hn : 2 ≤ n) (b : ℂ) :
    ∃ R L : ℝ, 0 < R ∧ 0 ≤ L ∧ ∀ᶠ h in 𝓝[>] (0:ℝ),
      Bounded (input n b 0 h) R ∧ Bounded (input n b 1 h) R ∧
      spatial (input n b 0 h) (input n b 1 h) ≤ L*h^n := by
  obtain ⟨g,c,e⟩ := labels hn
  obtain ⟨L,S,ns,hl⟩ := c.exists_lipschitzOnWith
  let R := ‖g 0‖ + 1
  have good : ∀ᶠ w in 𝓝 (0:Plane), w ∈ S ∧ entries (g w) = (perturb n w).roots ∧ ‖g w‖ < R :=
    (eventually_mem_set.mpr ns).and (e.and (c.continuousAt.norm.eventually
      (gt_mem_nhds (show ‖g 0‖ < R by dsimp [R]; linarith))))
  refine ⟨R,L,by unfold R; positivity,L.coe_nonneg,?_⟩
  filter_upwards [self_mem_nhdsWithin,(small_coord hn b 0).eventually good,
    (small_coord hn b 1).eventually good] with h hh u v
  have hpos : 0 < h := hh
  refine ⟨label_bound u.2.1 u.2.2,label_bound v.2.1 v.2.2,?_⟩
  apply (label_cost u.2.1 v.2.1).trans
  apply (hl.dist_le_mul _ u.1 _ v.1).trans
  simp [coord,Prod.dist_eq,abs_of_pos hpos,norm_pow,max_eq_right (pow_nonneg hpos.le n)]

end Sharp
