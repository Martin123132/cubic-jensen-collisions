import Approx
import Descent
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Sequences

/- Compactness is used only in the two-dimensional space of initial data. -/
set_option autoImplicit false
noncomputable section
namespace CubicAppell.Edge
open Filter Topology

private theorem zero_law (q a u v : ℂ) : Law q a 0 (jet q a u v) := by
  intro j
  cases j with
  | zero => simp [jet]; ring
  | succ j =>
    rw [jet.eq_4]
    simp only [Nat.cast_add,Nat.cast_one,Nat.add_sub_cancel]
    ring

private theorem jets_limit {q a u v : ℂ} {z : ℕ → ℕ → ℂ} {c : ℕ → ℂ}
    (h : ∀ k, Law q a (c k) (z k))
    (hc : Tendsto c atTop (𝓝 0))
    (h0 : Tendsto (fun k => z k 0) atTop (𝓝 u))
    (h1 : Tendsto (fun k => z k 1) atTop (𝓝 v)) (n : ℕ) :
    Tendsto (fun k => z k n) atTop (𝓝 (jet q a u v n)) := by
  have const (x : ℂ) : Tendsto (fun _ : ℕ => x) atTop (𝓝 x) := tendsto_const_nhds
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => exact h0
    | 1 => exact h1
    | j+2 =>
      have a1 := (const (8*q)).add ((const (a-4*q^2)).mul hc)
      have a2 := ((const (-4*a)).sub ((const (4*q*(a-4*q^2))).mul hc)).add
        ((const j).mul hc)
      have a3 := (const j).mul ((const 4).add ((const (4*q)).mul hc))
      rw [zero_law q a u v j]
      simp_rw [fun k => h k j]
      exact ((a1.mul (ih (j+1) (by omega))).add (a2.mul (ih j (by omega)))).sub
        (a3.mul (ih (j-1) (by omega)))

private theorem closed_S {a u v : ℂ} {x y : ℕ → ℂ}
    (hx : Tendsto x atTop (𝓝 u)) (hy : Tendsto y atTop (𝓝 v))
    (h : ∀ i, S a (x i) (y i) ≤ 0) : S a u v ≤ 0 := by
  have hc : Continuous (fun b : ℂ × ℂ => S a b.1 b.2) := by unfold S; fun_prop
  exact le_of_tendsto' ((hc.tendsto (u,v)).comp (hx.prodMk_nhds hy)) h

private theorem closed_signs {a : ℂ} {z : ℕ → ℕ → ℂ} {f : ℕ → ℂ}
    (ht : ∀ j, Tendsto (fun k => z k j) atTop (𝓝 (f j)))
    (hs : ∀ k, Signs a (z k)) : Signs a f := by
  intro j
  refine ⟨closed_S (ht j) (ht (j+1)) (fun i => (hs i j).1),?_⟩
  intro b
  have hb : Tendsto (fun _ : ℕ => (b:ℂ)) atTop (𝓝 b) := tendsto_const_nhds
  exact closed_S ((ht (j+1)).sub (hb.mul (ht j))) ((ht (j+2)).sub (hb.mul (ht (j+1))))
    (fun i => (hs i j).2 b)

theorem witness (q : ℝ) {a : ℂ} (ha : a.im ≠ 0) :
    ∃ u v : ℂ, ∀ j : ℕ, jet (q:ℂ) a u v j ≠ 0 := by
  choose z hz hs hl using approximants q ha
  have mem (i : ℕ) : (z i 0,z i 1) ∈ Metric.sphere (0 : ℂ × ℂ) 1 := by
    simpa [Metric.mem_sphere,dist_zero_right] using hz i
  obtain ⟨b,hb,φ,hφ,ht⟩ := (isCompact_sphere (0 : ℂ × ℂ) 1).tendsto_subseq mem
  have hn : (b.1,b.2) ≠ (0,0) := by
    change b ≠ 0
    intro he
    simp [he] at hb
  have hc : Tendsto (fun i => (slope (φ i):ℂ)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp hφ.tendsto_atTop
    simpa only [Complex.ofReal_zero, Function.comp_def, slope] using
      (Complex.continuous_ofReal.tendsto 0).comp h
  have hu : Tendsto (fun k => z (φ k) 0) atTop (𝓝 b.1) :=
    (continuous_fst.tendsto b).comp ht
  have hv : Tendsto (fun k => z (φ k) 1) atTop (𝓝 b.2) :=
    (continuous_snd.tendsto b).comp ht
  have lim := jets_limit (z := fun i => z (φ i)) (u := b.1) (v := b.2)
    (fun i => hl (φ i)) hc hu hv
  exact ⟨b.1,b.2, full_nonzero q ha (closed_signs lim (fun i => hs (φ i))) hn⟩

#print axioms witness
end CubicAppell.Edge
