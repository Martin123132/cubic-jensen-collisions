import Comparison

noncomputable section
open Polynomial Filter Topology Metric
open Timing Nearby Forward
namespace Sharp
set_option maxHeartbeats 2800000
set_option maxRecDepth 7000


def Fits (n : ℕ) (G : ℂ[X] → Prop) (R : ℝ) (P : ℂ[X]) : Prop :=
  P.Monic ∧ P.natDegree = n ∧ Bounded P R ∧ G P

def Failure (n : ℕ) (G : ℂ[X] → Prop) (R α C ε : ℝ) (P Q : ℂ[X]) : Prop :=
  Fits n G R P ∧ Fits n G R Q ∧ Apart (times P) (times Q) ∧
  0 < spatial P Q ∧ spatial P Q < ε ∧
  0 < bottleneck (times P) (times Q) ∧ bottleneck (times P) (times Q) < ε ∧
  C * spatial P Q ^ α < bottleneck (times P) (times Q)

def Witness (n : ℕ) (b : ℂ) (G : ℂ[X] → Prop) : Prop :=
  0 < price n b ∧ ∃ R : ℝ, 0 < R ∧ ∀ α : ℝ, 2/(n:ℝ) < α →
    ∀ C ε : ℝ, 0 < ε → ∀ᶠ h in 𝓝[>] (0:ℝ),
      Failure n G R α C ε (input n b 0 h) (input n b 1 h) ∧
      bottleneck (times (input n b 0 h)) (times (input n b 1 h)) = h^2*price n b

variable {n : ℕ} {b : ℂ} {G : ℂ[X] → Prop}

theorem witness (hn : 2 ≤ n) (a : Apart (times (seed n b 0)) (times (seed n b 1)))
    (g : ∀ᶠ h in 𝓝[>] (0:ℝ), G (input n b 0 h) ∧ G (input n b 1 h)) :
    Witness n b G := by
  obtain ⟨B,k⟩ := calibrated hn a
  obtain ⟨R,L,hr,hl,m⟩ := joint hn b
  refine ⟨B,R,hr,?_⟩
  intro α ha C ε he
  filter_upwards [self_mem_nhdsWithin,g,m,asymptotic hn ha C B hl he] with h hh gh mh ah
  have hp : 0 < h := hh
  have s (c : ℂ) : (input n b c h).Monic ∧ (input n b c h).natDegree = n :=
    pert_shape hn _
  obtain ⟨sep,e⟩ := k h hp
  have t := (mul_pos (pow_pos hp 2) B).trans_eq e.symm
  have d := spatial_pos hn hr (s 0).1 (s 1).1 (s 0).2 (s 1).2 mh.1 mh.2.1 t
  obtain ⟨dε,tε,c⟩ := ah _ d.le mh.2.2
  exact ⟨⟨⟨(s 0).1,(s 0).2,mh.1,gh.1⟩,⟨(s 1).1,(s 1).2,mh.2.1,gh.2⟩,sep,d,dε,t,
    e.trans_lt tε,c.trans_eq e.symm⟩,e⟩

/-- Every sufficiently small prescribed timing cost occurs, not merely a sequence. -/
theorem prescribe (w : Witness n b G) :
    ∃ R : ℝ, 0 < R ∧ ∀ α : ℝ, 2/(n:ℝ) < α → ∀ C ε : ℝ, 0 < ε →
      ∀ᶠ δ in 𝓝[>] (0:ℝ), ∃ P Q,
        Failure n G R α C ε P Q ∧ bottleneck (times P) (times Q) = δ := by
  obtain ⟨B,R,hr,go⟩ := w
  refine ⟨R,hr,?_⟩
  intro α ha C ε he
  have lim : Tendsto (fun δ : ℝ => Real.sqrt (δ / price n b)) (𝓝[>] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within
    · have l : Tendsto (fun δ : ℝ => δ) (𝓝[>] 0) (𝓝 0) :=
        tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
      simpa using (l.div_const (price n b)).sqrt
    · filter_upwards [self_mem_nhdsWithin] with δ hd
      exact Real.sqrt_pos.mpr (div_pos (show 0 < δ from hd) B)
  filter_upwards [self_mem_nhdsWithin,lim.eventually (go α ha C ε he)] with δ hd h
  refine ⟨_,_,h.1,h.2.trans ?_⟩
  rw [Real.sq_sqrt (div_nonneg (show 0 < δ from hd).le B.le),div_mul_cancel₀ _ B.ne']

end Sharp
