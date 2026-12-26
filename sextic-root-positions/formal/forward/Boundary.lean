import Profile
import Trap

noncomputable section
open Polynomial Filter Topology Metric
namespace Nearby
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

theorem tube {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    {S : Set Y} (hS : IsCompact S) (x : X) {P : X × Y → Prop}
    (ho : IsOpen {v | P v}) (h : ∀ y ∈ S, P (x,y)) :
    ∀ᶠ a in 𝓝 x, ∀ y ∈ S, P (a,y) := by
  obtain ⟨U,V,oU,_,sU,sV,s⟩ := generalized_tube_lemma
    (isCompact_singleton (x := x)) hS ho (by
      rintro ⟨a,b⟩ ⟨ha,hb⟩
      change a = x at ha
      subst a
      exact h b hb)
  filter_upwards [oU.mem_nhds (sU (Set.mem_singleton x))] with a ha
  exact fun y hy => s (show (a,y) ∈ U ×ˢ V from ⟨ha,sV hy⟩)

variable {n : ℕ}

/-- Near an isolated homogeneous model, a small initial zero
beats all boundary points. The two independent scales are fixed first. -/
theorem clearance {f : Row n}
    (zf : act K f 0 = 0)
    (iso : ∀ u : Plane, act J f u = 0 → act K f u = 0 → u = 0) :
    ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ a in 𝓝 f,
      ∀ w : Plane, ‖w‖ ≤ δ → ∀ u : Plane, ‖u‖ = 1 → act J a u = 0 →
        ‖act K a w‖ < ‖act K a u‖ := by
  let P := fun v : (Row n × Plane) × Plane =>
    ‖act K v.1.1 v.1.2‖ < ‖act J v.1.1 v.2‖ + ‖act K v.1.1 v.2‖
  have cj := act_cont (n := n) smoothJ
  have ck := act_cont (n := n) smoothK
  have ho : IsOpen {v | P v} := isOpen_lt (ck.comp continuous_fst).norm
    ((cj.comp (continuous_fst.fst.prodMk continuous_snd)).norm.add
      (ck.comp (continuous_fst.fst.prodMk continuous_snd)).norm)
  have ev := tube (isCompact_sphere 0 1) (f,0) ho (by
    intro u hu
    change ‖act K f 0‖ < ‖act J f u‖ + ‖act K f u‖
    rw [zf,norm_zero]
    by_cases h : act J f u = 0
    · have ne : act K f u ≠ 0 := fun hk => by simp [iso u h hk] at hu
      exact add_pos_of_nonneg_of_pos (norm_nonneg _) (norm_pos_iff.mpr ne)
    · exact add_pos_of_pos_of_nonneg (norm_pos_iff.mpr h) (norm_nonneg _))
  obtain ⟨U,hU,V,hV,s⟩ := mem_nhds_prod_iff.mp ev
  obtain ⟨r,rp,hr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hV
  refine ⟨min r 1,lt_min rp one_pos,min_le_right _ _,?_⟩
  filter_upwards [hU] with a ha
  intro w hw u hu h
  have hw' : w ∈ V := hr (by simpa using hw.trans (min_le_left _ _))
  have he : ‖act K a w‖ < ‖act J a u‖ + ‖act K a u‖ :=
    s (show (a,w) ∈ U ×ˢ V from ⟨ha,hw'⟩) u (by simpa using hu)
  simpa only [h,norm_zero,zero_add] using he

theorem initial_root {f : Row n}
    (zf : act J f 0 = 0)
    (iso : ∀ z : ℂ, z ≠ 0 → act J f (0,z) ≠ 0)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ a in 𝓝 f, ∃ w : Plane, ‖w‖ ≤ δ ∧ act J a w = 0 := by
  let P := fun v : Row n × ℂ => ‖act J v.1 0‖ < ‖act J v.1 (0,δ*v.2)‖
  have cj := act_cont (n := n) smoothJ
  have ho : IsOpen {v | P v} := isOpen_lt
    (cj.comp (continuous_fst.prodMk continuous_const)).norm
    (cj.comp (continuous_fst.prodMk (continuous_const.prodMk
      (continuous_const.mul continuous_snd)))).norm
  have ev := tube (isCompact_sphere 0 1) f ho (by
    intro x hx
    change ‖act J f 0‖ < ‖act J f (0,δ*x)‖
    rw [zf,norm_zero]
    exact norm_pos_iff.mpr (iso _ (mul_ne_zero (by exact_mod_cast hδ.ne')
      (by rintro rfl; simp at hx))))
  filter_upwards [ev] with a ha
  let G := fun u : Plane => act J a (0,δ*u.1)
  have cg : ContDiff ℂ 1 G := (act_smooth smoothJ a).comp
    (contDiff_const.prodMk (contDiff_const.mul contDiff_fst))
  obtain ⟨⟨t,x⟩,ht,_,hg⟩ := force_zero Prod.snd G contDiff_snd cg
    (fun u _ _ => ⟨1,hasDerivAt_id' _,one_ne_zero⟩) 0 (by simp) rfl (by
      rintro ⟨t,x⟩ h e
      change x = 0 at e
      subst x
      have hn : ‖t‖ = 1 := by simpa [Prod.norm_def] using h
      change ‖act J a (0,δ*(0:ℂ))‖ < ‖act J a (0,δ*t)‖
      rw [mul_zero]
      exact ha t (by simpa using hn))
  refine ⟨(0,δ*t),?_,hg⟩
  have hl : ‖t‖ ≤ 1 := le_trans (le_max_left _ ‖x‖) ht
  simpa [Prod.norm_def,norm_mul,abs_of_pos hδ,hδ.le] using
    mul_le_mul_of_nonneg_left hl hδ.le

theorem persists {f : Row n} (j0 : act J f 0 = 0) (k0 : act K f 0 = 0)
    (ix : ∀ z : ℂ, z ≠ 0 → act J f (0,z) ≠ 0)
    (iso : ∀ u : Plane, act J f u = 0 → act K f u = 0 → u = 0) :
    ∀ᶠ a in 𝓝 f, Hits a 1 := by
  obtain ⟨δ,hδ,h1,cap⟩ := clearance k0 iso
  filter_upwards [initial_root j0 ix hδ,cap] with a ia ca
  obtain ⟨w,hw,zw⟩ := ia
  obtain ⟨u,hu,hj,hk⟩ := force_zero (act J a) (act K a)
    (act_smooth smoothJ a) (act_smooth smoothK a)
    (fun u _ ne => ⟨_,act_jet a u,ne⟩) w (hw.trans h1) zw (ca w hw)
  exact ⟨u,(le_max_left _ ‖u.2‖).trans hu,hj,hk⟩

end Nearby
