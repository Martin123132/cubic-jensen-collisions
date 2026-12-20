import TripleCoefficient

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

variable {m : ℕ} {v r a : ℂ} {f g h : ℂ → ℂ}

def Disk (m : ℕ) (v r : ℂ) (ε : ℝ) (s x y z : ℂ) : Prop :=
  dist x v < ε ∧ dist y v < ε ∧ dist z v < ε ∧ Apart x y z ∧
    ∀ b, dist b v < ε → ((D m (r+s)).eval b = 0 ↔ b = x ∨ b = y ∨ b = z)

theorem disk_law (hit : Hit m v r a) (ha : Alone (F m v r) a)
    (c : Cluster (heats m r) v 2 f g h) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ),
      Disk m v r ε s (root v f s) (root v g s) (root v h s) := by
  have hi := (inner_order hit).2.mpr ha
  obtain ⟨ε,he,hb⟩ := c.disk (vary_q m r) (D_ne _ _) (by simpa [heats] using hi)
  refine ⟨ε,he,?_⟩
  filter_upwards [cover_lim.eventually hb] with s hs
  simpa only [Disk,root,heats,cover_cube] using hs

/-- The heat branches on the cover, the local discriminant on the base,
    and the local part of the actual derivative resultant on the base. -/
theorem three_branches (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    ∃ f g h, Track m v r a f ∧ Track m v r a g ∧ Track m v r a h ∧
      (∃ ε : ℝ, 0 < ε ∧ ∀ᶠ s in 𝓝[≠] (0:ℂ),
        Disk m v r ε s (root v f s) (root v g s) (root v h s)) ∧
      Tendsto (fun s => localDisc v f g h s / s^4) (𝓝[≠] 0) (𝓝 (-27*(coeff r)^2)) ∧
      Exact (localDisc v f g h) 4 ∧
      Exact (fun s => localPart (heats m r) v 2 f g h (cover s)) 4 := by
  have hit := hit_iff.mpr ht
  obtain ⟨f,g,h,hf,hg,hh,c⟩ := heat_cluster hit
  have he := coefficient_law hf hg hh c.distinct
  have hn := coeff_ne hit.regular.1
  refine ⟨f,g,h,hf,hg,hh,disk_law hit ha c,he,
    ⟨_,mul_ne_zero (by norm_num : (-27:ℂ) ≠ 0) (pow_ne_zero _ hn),he⟩,?_⟩
  have hi := (inner_order hit).2.mpr ha
  exact cover_order (c.contribution (vary_q m r) (D_ne _ _) (by simpa [heats] using hi))

/-- The same disk works for every tolerance and every complex direction of approach. -/
theorem splitting_law (m : ℕ) (v r a : ℂ) (ht : (F m v r).rootMultiplicity a = 3)
    (ha : Alone (F m v r) a) :
    r ≠ 0 ∧ coeff r ≠ 0 ∧ 0 < radius r ∧ (D m r).rootMultiplicity v = 3 ∧
    ∃ ε : ℝ, 0 < ε ∧
      (∀ᶠ s in 𝓝[≠] (0:ℂ), ∃ x y z, Disk m v r ε s x y z) ∧
      ∀ η : ℝ, 0 < η → ∀ᶠ s in 𝓝[≠] (0:ℂ), ∀ q, dist q v < ε →
        (D m (r+s)).eval q = 0 →
        dist ((q-v)^3/s^2) (coeff r) < η ∧
        dist (‖q-v‖ / ‖s‖ ^ (2/3:ℝ)) (radius r) < η := by
  have hit := hit_iff.mpr ht
  have hr := hit.regular.1
  have hn := coeff_ne hr
  obtain ⟨f,g,h,hf,hg,hh,⟨ε,hε,hd⟩,_⟩ := three_branches m v r a ht ha
  refine ⟨hr,hn,Real.rpow_pos_of_pos (norm_pos_iff.mpr hn) _,(inner_order hit).2.mpr ha,
    ε,hε,hd.mono fun _ e => ⟨_,_,_,e⟩,?_⟩
  intro η hη
  have aux (l : ℂ → ℂ) (hl : Track m v r a l) :
      ∀ᶠ s in 𝓝[≠] (0:ℂ), dist ((root v l s-v)^3/s^2) (coeff r) < η ∧
        dist (‖root v l s-v‖ / ‖s‖ ^ (2/3:ℝ)) (radius r) < η :=
    (hl.limits.1.eventually (Metric.ball_mem_nhds _ hη)).and
      (hl.limits.2.eventually (Metric.ball_mem_nhds _ hη))
  filter_upwards [hd,aux f hf,aux g hg,aux h hh] with s hs h1 h2 h3
  intro q hq hz
  rcases (hs.2.2.2.2 q hq).mp hz with rfl|rfl|rfl
  · exact h1
  · exact h2
  · exact h3

/-- A nonvacuous witness on the fourth-degree boundary. -/
theorem boundary (a : ℂ) (ha : a^3 = 1/4) :
    (F 4 (-(a^2)/2) (-a/16)).rootMultiplicity a = 3 ∧
    Alone (F 4 (-(a^2)/2) (-a/16)) a ∧ (-a/16)^3 = -1/16384 := by
  have hn : a ≠ 0 := by intro h; rw [h] at ha; norm_num at ha
  have e : F 4 (-(a^2)/2) (-a/16) = (X-C a)*(X-C a)*(X-C a)*(X+C (3*a)) := by
    apply Polynomial.funext
    intro x
    norm_num [F,U,at_quarter,P,wt,Nat.descFactorial,Nat.factorial,eval_add,eval_mul,eval_pow]
    linear_combination (-8*x+6*a)*ha
  refine ⟨hit_iff.mp ?_,?_,?_⟩
  · constructor
    · simp [e]
    · simp [e,derivative_mul]
    · simp [e,derivative_mul]
    · have ht : third (F 4 (-(a^2)/2) (-a/16)) a = 24*a := by
        simp only [third,e,derivative_mul,map_add,map_sub,derivative_X,derivative_C,
          derivative_one,derivative_zero,eval_mul,eval_sub,eval_add,eval_X,eval_C,eval_one,eval_zero]
        ring
      rw [ht]
      exact mul_ne_zero (by norm_num) hn
  · intro z hz hd
    by_contra ne
    have hza : z+3*a = 0 := by simpa [e,sub_ne_zero.mpr ne] using hz
    simp [e,derivative_mul,hza,sub_ne_zero.mpr ne] at hd
  · linear_combination -ha/4096

theorem example_exists : ∃ v r a : ℂ, (F 4 v r).rootMultiplicity a = 3 ∧
    Alone (F 4 v r) a ∧ r^3 = -1/16384 := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq (1/4:ℂ) (show 0 < 3 by decide)
  exact ⟨_,_,a,boundary a ha⟩

#print axioms example_exists
#check three_branches
#check splitting_law
#print axioms disk_law
#print axioms three_branches
#print axioms splitting_law

end CubicAppell.Triple
