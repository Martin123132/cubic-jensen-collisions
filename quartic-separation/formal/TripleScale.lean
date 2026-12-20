import TripleDivide
import QuarticChart

set_option autoImplicit false
noncomputable section
namespace CubicAppell.Triple
open Quartic Polynomial Census Filter Topology
open scoped Classical

theorem factor3 (p : ℂ[X]) (a : ℂ) (h : p.eval a = 0) (hd : p.derivative.eval a = 0)
    (hdd : p.derivative.derivative.eval a = 0) :
    ∃ b c d : ℂ[X], p = (X-C a)^3*b ∧ p.derivative = (X-C a)^2*c ∧
      p.derivative.derivative = (X-C a)*d ∧
      b.eval a = third p a/6 ∧ c.eval a = third p a/2 ∧ d.eval a = third p a := by
  obtain ⟨u,hu⟩ := dvd_iff_isRoot.mpr (show p.IsRoot a from h)
  have h1 : u.eval a = 0 := by simpa [hu,derivative_mul] using hd
  obtain ⟨w,hw⟩ := dvd_iff_isRoot.mpr (show u.IsRoot a from h1)
  have h2 : w.eval a = 0 := by
    simp [hu,hw,derivative_mul] at hdd
    exact hdd
  obtain ⟨b,hb⟩ := dvd_iff_isRoot.mpr (show w.IsRoot a from h2)
  have e : p = (X-C a)^3*b := by rw [hu,hw,hb]; ring
  let c := C 3*b + (X-C a)*b.derivative
  let d := C 2*c + (X-C a)*c.derivative
  have ec : p.derivative = (X-C a)^2*c := by
    rw [e]; simp [derivative_mul,derivative_pow,c]; ring
  have ed : p.derivative.derivative = (X-C a)*d := by
    rw [ec]; simp [derivative_mul,derivative_pow,d]; ring
  refine ⟨b,c,d,e,ec,ed,?_⟩
  simp [third,ed,derivative_mul,d,c]
  ring

theorem rad_smooth (m : ℕ) (g : ℕ → ℂ[X]) (p q w : Space → ℂ)
    (hp : ContDiff ℂ ⊤ p) (hq : ContDiff ℂ ⊤ q) (hw : ContDiff ℂ ⊤ w) :
    ContDiff ℂ ⊤ (fun t => (Rad m g (q t) (p t)).eval (w t)) ∧
    ContDiff ℂ ⊤ (fun t => (Rad m g (q t) (p t)).derivative.eval (w t)) := by
  simp only [Rad,derivative_sum,derivative_C_mul,eval_finsetSum,eval_mul,eval_C]
  constructor
  · apply ContDiff.sum
    intro i _
    exact (contDiff_const.mul ((smooth_eval (g i)).comp hp)).mul
      ((smoothP _).comp (hp.prodMk (hq.prodMk hw)))
  · apply ContDiff.sum
    intro i _
    exact (contDiff_const.mul ((smooth_eval (g i)).comp hp)).mul
      ((smoothP' _).comp (hp.prodMk (hq.prodMk hw)))

theorem rad_value (m : ℕ) (g : ℕ → ℂ[X]) (v r a : ℂ)
    (e : ∀ q s, F m q s = F m q r + C (s-r)*Rad m g q s) :
    (Rad m g v r).eval a = push m v a r := by
  have hd := ((rad_smooth m g Prod.fst (fun _ => v) (fun _ => a)
    contDiff_fst contDiff_const contDiff_const).1.comp
    (show ContDiff ℂ ⊤ axis by unfold axis; fun_prop)).differentiable (by simp) r
  change DifferentiableAt ℂ (fun t => (Rad m g v t).eval a) r at hd
  have ht := (((hasDerivAt_id' r).sub_const r).mul hd.hasDerivAt).const_add ((F m v r).eval a)
  have he : (fun s => (F m v r).eval a + (s-r)*(Rad m g v s).eval a) =
      (fun s => (F m v s).eval a) := by
    funext s
    conv_rhs => rw [e v s,eval_add,eval_mul,eval_C]
  simp only [Pi.mul_apply,he,sub_self,one_mul,zero_mul,add_zero] at ht
  exact ht.unique (radial m v a r)

structure Scale (m : ℕ) (v r a k : ℂ) (G H : Space → ℂ) : Prop where
  smoothG : ContDiff ℂ ⊤ G
  smoothH : ContDiff ℂ ⊤ H
  first : ∀ z y : ℂ, G (0,z,y) =
    third (F m v r) a*(y^3/6+z*y) + k * push m v a r
  second : ∀ z y : ℂ, H (0,z,y) = third (F m v r) a*(y^2/2+z)
  exactG : ∀ h z y : ℂ, (F m (v+h^2*z) (r+h^3*k)).eval (a+h*y) = h^3*G (h,z,y)
  exactH : ∀ h z y : ℂ, (F m (v+h^2*z) (r+h^3*k)).derivative.eval (a+h*y) = h^2*H (h,z,y)

set_option maxHeartbeats 1000000 in
theorem rescale {m : ℕ} {v r a : ℂ} (hit : Hit m v r a) (k : ℂ) :
    ∃ G H, Scale m v r a k G H := by
  obtain ⟨b,c,d,eb,ec,ed,hb,hc,hd⟩ := factor3 _ a hit.value hit.first hit.second
  obtain ⟨f,hf⟩ := heat_tail m v r
  obtain ⟨g,hg⟩ := rad_tail m r
  let p (t : Space) := r+t.1^3*k
  let q (t : Space) := v+t.1^2*t.2.1
  let x (t : Space) := a+t.1*t.2.2
  have hp : ContDiff ℂ ⊤ p := by unfold p; fun_prop
  have hq : ContDiff ℂ ⊤ q := by unfold q; fun_prop
  have hx : ContDiff ℂ ⊤ x := by unfold x; fun_prop
  let G (t : Space) := t.2.2^3*b.eval (x t) + t.2.1*t.2.2*d.eval (x t) +
    t.1*t.2.1^2*(specP f (q t)).eval (x t) + k*(Rad m g (q t) (p t)).eval (x t)
  let H (t : Space) := t.2.2^2*c.eval (x t) + t.2.1*(F m v r).derivative.derivative.derivative.eval (x t) +
    t.1^2*t.2.1^2*(specP f (q t)).derivative.eval (x t) +
    t.1*k*(Rad m g (q t) (p t)).derivative.eval (x t)
  obtain ⟨hr,hr'⟩ := rad_smooth m g p q x hp hq hx
  have ht := smooth_spec f q x hq hx
  have ht' := smooth_spec f.derivative q x hq hx
  simp only [specP,← derivative_map] at ht'
  have hs : ContDiff ℂ ⊤ (fun t : Space => t.1) := contDiff_fst
  have hz : ContDiff ℂ ⊤ (fun t : Space => t.2.1) := contDiff_fst.comp contDiff_snd
  have hy : ContDiff ℂ ⊤ (fun t : Space => t.2.2) := contDiff_snd.comp contDiff_snd
  refine ⟨G,H,?_,?_,?_,?_,?_,?_⟩
  · have hb' : ContDiff ℂ ⊤ (fun t => b.eval (x t)) := (smooth_eval b).comp hx
    have hd' : ContDiff ℂ ⊤ (fun t => d.eval (x t)) := (smooth_eval d).comp hx
    exact ((((hy.pow 3).mul hb').add ((hz.mul hy).mul hd')).add ((hs.mul (hz.pow 2)).mul ht)).add
      (contDiff_const.mul hr)
  · have hc' : ContDiff ℂ ⊤ (fun t => c.eval (x t)) := (smooth_eval c).comp hx
    have hf' : ContDiff ℂ ⊤ (fun t => (F m v r).derivative.derivative.derivative.eval (x t)) :=
      (smooth_eval _).comp hx
    exact ((((hy.pow 2).mul hc').add (hz.mul hf')).add (((hs.pow 2).mul (hz.pow 2)).mul ht')).add
      ((hs.mul contDiff_const).mul hr')
  · intro z y
    simp [G,p,q,x,hb,hd,rad_value m g v r a hg]
    ring
  · intro z y
    simp [H,x,hc,third]
    ring
  · intro h z y
    rw [hg _ (r+h^3*k),hf (v+h^2*z),ed,eb]
    simp only [G,x,p,q,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    ring
  · intro h z y
    rw [hg _ (r+h^3*k),hf (v+h^2*z)]
    simp only [map_add,derivative_C_mul]
    nth_rw 1 [ec]
    simp only [H,x,p,q,eval_add,eval_mul,eval_C,eval_pow,eval_sub,eval_X]
    ring

#print axioms rescale

end CubicAppell.Triple
