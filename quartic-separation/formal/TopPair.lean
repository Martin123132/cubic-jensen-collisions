import Ray

/- The isolated splitting really loses the top two real roots. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Split
open Filter Topology

theorem outside_left {a t r : ℝ} {m : ℕ} {u v : ℂ}
    (hp : PairAt m a r t u v)
    (hc : ∀ x : ℝ, a+r ≤ x → cubic t m x ≠ 0)
    (x : ℝ) (hx : cubic t m x = 0) :
    (x:ℂ) = u ∨ (x:ℂ) = v ∨ x ≤ a-r := by
  by_cases h : x ≤ a-r
  · exact Or.inr (Or.inr h)
  have hu : x < a+r := lt_of_not_ge (fun he => hc x he hx)
  have hball : dist (x:ℂ) (a:ℂ) < r := by
    rw [Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt]
    constructor <;> linarith
  exact ((hp.2.2.2.2 _ hball).mp hx).imp_right Or.inl

def Top (m : ℕ) (q a r : ℝ) (b : ℂ → ℂ) (h : ℝ) : Prop :=
  Across m q a r b h ∧
  a-r < (b (-step h)).re ∧
  (∀ x : ℝ, cubic (q-h:ℝ) m x = 0 →
    (x:ℂ) = b (step h) ∨ (x:ℂ) = b (-step h) ∨ x ≤ a-r) ∧
  (∀ x : ℝ, cubic (q+h:ℝ) m x = 0 → x ≤ a-r)

theorem top_of_across {m : ℕ} {q a r h : ℝ} {b : ℂ → ℂ}
    (hp : Across m q a r b h)
    (hm : ∀ x : ℝ, a+r ≤ x → cubic (q-h:ℝ) m x ≠ 0)
    (hu : ∀ x : ℝ, a+r ≤ x → cubic (q+h:ℝ) m x ≠ 0) :
    Top m q a r b h := by
  obtain ⟨hl,hs,hr,ht⟩ := hp
  refine ⟨⟨hl,hs,hr,ht⟩,?_,outside_left hl hm,?_⟩
  · have hb := hl.2.1
    have he : ((b (-step h)).re:ℂ) = b (-step h) := Complex.ext rfl hs.2.1.symm
    rw [← he,Complex.isometry_ofReal.dist_eq,Real.dist_eq,abs_lt] at hb
    linarith [hb.1]
  · intro x hx
    rcases outside_left hr hu x hx with h1 | h2 | h3
    · exact False.elim (ht.1.ne (congrArg Complex.im h1))
    · exact False.elim (ht.2.2.ne' (congrArg Complex.im h2))
    · exact h3

/-- Below the event the pair is the rightmost real pair, not just a real pair.
    Above the event all real roots lie to the left of the fixed disk. -/
theorem rightmost_split (q : ℝ) (n : ℕ) (he : (P (q:ℂ) (n+2)).discr = 0) :
    ∃ (a r δ : ℝ) (b : ℂ → ℂ), 0 < r ∧ 0 < δ ∧
      cubic q (n+2) a = 0 ∧ deriv (cubic q (n+2)) a = 0 ∧
      deriv (deriv (cubic q (n+2))) a ≠ 0 ∧
      (∀ z : ℂ, dist z (a:ℂ) < r → (cubic q (n+2) z = 0 ↔ z = (a:ℂ))) ∧
      b 0 = (a:ℂ) ∧ HasDerivAt b 1 0 ∧
      (∀ h : ℝ, 0 < h → h < δ → Top (n+2) q a r b h) ∧ Rates b ∧
      Tendsto (fun s : ℂ => (b s - b (-s))^2 / (-(s^2)/2)) (𝓝[≠] 0) (𝓝 (-8)) := by
  obtain ⟨a,r,d,b,hr,hd,hz,h1,h2,ha,h0,hb,hs,hg,hc⟩ := real_splitting q n he
  have hn := clear_ray hr hz h1
  obtain ⟨ε,hε,hw⟩ := Metric.mem_nhds_iff.mp hn
  refine ⟨a,r,min d ε,b,hr,lt_min hd hε,hz,h1,h2,ha,h0,hb,?_,hg,hc⟩
  intro h hp hh
  obtain ⟨hsmall,heps⟩ := lt_min_iff.mp hh
  apply top_of_across (hs h hp hsmall)
  · apply hw (a := q-h)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith
  · apply hw (a := q+h)
    rw [Metric.mem_ball,Real.dist_eq,abs_lt]
    constructor <;> linarith

#check rightmost_split
#print axioms top_of_across
#print axioms rightmost_split
end CubicAppell.Split
