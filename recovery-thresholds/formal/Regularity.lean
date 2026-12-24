import LogChart
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4

open Polynomial
variable {n i : ℕ}

section
variable {D A : Type} [CommRing D] [CommRing A] [Nontrivial A]
def assemble (g : ℕ → D[X]) (f : D →+* A) (w : ℕ → A) (n : ℕ) :=
  ∑ t ∈ range (n+1), C (w t) * (g (n-t)).map f

theorem asm_shape {g : ℕ → D[X]} (hg : ∀ m, (g m).Monic ∧ (g m).natDegree=m)
    (f : D →+* A) {w : ℕ → A} (h0 : w 0=1) (hn : 0 < n) :
    (assemble g f w n).Monic ∧ (assemble g f w n).natDegree=n := by
  let V := fun t => C (w (t+1)) * (g (n-(t+1))).map f
  have deg (t) : ((g t).map f).natDegree = t :=
    ((hg t).1.natDegree_map f).trans (hg t).2
  have low : (∑ t ∈ range n, V t).natDegree ≤ n-1 := by
    apply natDegree_sum_le_of_forall_le
    intro t _
    apply (natDegree_C_mul_le _ _).trans
    rw [deg]
    omega
  have l : (∑ t ∈ range n, V t).natDegree < ((g n).map f).natDegree := by rw [deg];omega
  have e : assemble g f w n = (g n).map f + ∑ t ∈ range n, V t := by
    rw [assemble,sum_range_succ',h0,C_1,one_mul,Nat.sub_zero,add_comm]
  rw [e]
  exact ⟨((hg n).1.map f).add_of_left (degree_lt_degree l),
    (natDegree_add_eq_left_of_natDegree_lt l).trans (deg n)⟩

omit [Nontrivial A] in
theorem specialize_asm (g : ℕ → D[X]) {f : D →+* A} (h : A →+* D)
    (e : h.comp f = RingHom.id D) (w : ℕ → A) (n : ℕ) :
    (assemble g f w n).map h = ∑ t ∈ range (n+1), C (h (w t)) * g (n-t) := by
  simp only [assemble,Polynomial.map_sum,Polynomial.map_mul,Polynomial.map_C,
    Polynomial.map_map,e,Polynomial.map_id]
end

section
variable (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E]
def smooth : Subring (E → ℂ) where
  carrier := {f | ContDiff ℂ 1 f}
  add_mem' := by
    intro f g h k
    exact (show ContDiff ℂ 1 f from h).add (show ContDiff ℂ 1 g from k)
  zero_mem' := by change ContDiff ℂ 1 (fun _ : E => (0:ℂ)); exact contDiff_const
  neg_mem' := by
    intro f h
    exact (show ContDiff ℂ 1 f from h).neg
  one_mem' := by change ContDiff ℂ 1 (fun _ : E => (1:ℂ)); exact contDiff_const
  mul_mem' := by
    intro f g h k
    exact (show ContDiff ℂ 1 f from h).mul (show ContDiff ℂ 1 g from k)

def fixed : ℂ →+* smooth E where
  toFun z := ⟨fun _ => z, show ContDiff ℂ 1 (fun _ : E => z) from contDiff_const⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

variable {E}
def atPoint (y : E) : smooth E →+* ℂ where
  toFun f := f.val y
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
end


def Regular (v : ℂ → R) := ∀ q, DifferentiableAt ℂ (fun s => PowerSeries.coeff q (v s)) 0

theorem ps_regular (v : PowerSeries (smooth ℂ)) :
    Regular (fun s => PowerSeries.map (atPoint s) v) := by
  intro q
  simp only [PowerSeries.coeff_map]
  exact (show ContDiff ℂ 1 (PowerSeries.coeff q v).val from
    (PowerSeries.coeff q v).property).differentiable one_ne_zero _

theorem reg_family {b : ℂ → ℕ → ℂ} (h : ∀ j, ContDiff ℂ 1 (fun s => b s j))
    (b0 : ∀ s, b s 0 = 1) (hn : 0 < n) :
    Regular (fun s => (family n (b s)).discr) ∧
    ∀ j, Regular (fun s => (family n (b s)).coeff j) := by
  let B (j : ℕ) : smooth ℂ := ⟨fun s => b s j,h j⟩
  let w (j : ℕ) : PowerSeries (smooth ℂ) := PowerSeries.X^j * PowerSeries.C (B j)
  let f := PowerSeries.map (fixed ℂ)
  let p := assemble heat f w n
  have hw : w 0 = 1 := by
    have e : B 0 = 1 := Subtype.ext (funext b0)
    simp [w,e]
  have ep (s : ℂ) : p.map (PowerSeries.map (atPoint s)) = family n (b s) := by
    have e : (PowerSeries.map (atPoint s)).comp f = RingHom.id R := by
      unfold f
      rw [← PowerSeries.map_comp, show (atPoint s).comp (fixed ℂ) = RingHom.id ℂ from rfl]
      exact RingHom.ext fun x => congrFun PowerSeries.map_id x
    rw [specialize_asm heat _ e,family]
    refine sum_congr rfl fun j _ => ?_
    unfold w
    rw [map_mul,map_pow,PowerSeries.map_X,PowerSeries.map_C]
    rfl
  obtain ⟨hm,hd⟩ := asm_shape heat_shape f hw hn
  have hp : 0 < p.natDegree := by unfold p; rw [hd]; exact hn
  have ed (s : ℂ) : (family n (b s)).discr = PowerSeries.map (atPoint s) p.discr := by
    rw [← ep]; exact map_disc _ hm hp
  have ec (j : ℕ) (s : ℂ) : (family n (b s)).coeff j =
      PowerSeries.map (atPoint s) (p.coeff j) := by rw [← ep,coeff_map]
  simp_rw [ed,ec]
  exact ⟨ps_regular _,fun _ => ps_regular _⟩


open Polynomial
variable {n i : ℕ}

theorem high_moment {f : R[X]} (x : Nodes f n) (hm : f.Monic) (hd : f.natDegree=n)
    (l : ℕ) : x.mom 1 1 (n+l) =
      -(∑ t ∈ range n, f.coeff t * x.mom 1 1 (t+l)) := by
  have root (k : Fin n) : x.a k ^ n = -(∑ t ∈ range n, f.coeff t * x.a k ^ t) := by
    have e : eval (x.a k) f = 0 := x.root k
    have lead : f.coeff n = 1 := hd ▸ hm.coeff_natDegree
    rw [eval_eq_sum_range' (by omega : f.natDegree < n+1),
      sum_range_succ,lead,one_mul,add_comm] at e
    exact eq_neg_of_add_eq_zero_left e
  simp only [Nodes.mom,mul_sum]
  rw [Finset.sum_comm (s:=range n),← sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  rw [pow_add,root]
  simp only [neg_mul,mul_neg,Finset.sum_mul,mul_sum,pow_add]
  congr 1
  apply sum_congr rfl
  intros
  ring

theorem reg_prod {v w : ℂ → R} (hv : Regular v) (hw : Regular w) :
    Regular (fun s => v s * w s) := by
  intro q
  simp only [PowerSeries.coeff_mul]
  exact DifferentiableAt.fun_sum fun j _ => (hv _).mul (hw _)

theorem reg_sum {ι : Type} (u : Finset ι) (v : ι → ℂ → R)
    (hv : ∀ i ∈ u, Regular (v i)) : Regular (fun s => ∑ i ∈ u, v i s) := by
  intro q
  simp only [_root_.map_sum]
  exact DifferentiableAt.fun_sum fun i hi => hv i hi q


/-- Only the first row needs reduction modulo the spatial polynomial.
    The recurrence controls every later row coefficientwise. -/
theorem flux_regular {k : ℂ → ℕ → ℂ} (F : ∀ s, Flux n n (k s))
    (first : ∀ l, Regular (fun s => (F s).W 1 l))
    (hk : ∀ i, DifferentiableAt ℂ (fun s => k s i) 0)
    (q m l : ℕ) :
    DifferentiableAt ℂ (fun s => PowerSeries.coeff q ((F s).W m l)) 0 := by
  induction q using Nat.strong_induction_on generalizing m l with
  | h q ih =>
    induction m using Nat.strong_induction_on generalizing l with
    | h m im =>
      match m with
      | 0 => simp only [Flux.base];exact differentiableAt_const _
      | 1 => exact first l q
      | m+2 =>
        have hsub (u v : R) : PowerSeries.coeff q (u-v) =
            PowerSeries.coeff q u - PowerSeries.coeff q v := map_sub _ u v
        simp only [Flux.step,hsub,_root_.map_sum,show hC = PowerSeries.C from rfl,
          PowerSeries.coeff_C_mul,coeff_wt]
        apply DifferentiableAt.sub
        · exact ((differentiableAt_const _).mul (im m (by omega) l)).sub
            (im (m+1) (by omega) (l+1))
        apply DifferentiableAt.fun_sum
        intro i hi
        obtain ⟨hl,_⟩ := mem_Icc.mp hi
        by_cases h : i ≤ q
        · simp only [ite_eq_left h]
          exact (hk i).mul (ih (q-i) (by omega) _ _)
        · simp only [ite_eq_right h]
          exact differentiableAt_const _

theorem first_regular {p : ℂ → R[X]} (x : ∀ s, Nodes (p s) n)
    (hm : ∀ s, (p s).Monic) (hd : ∀ s, (p s).natDegree = n)
    (hn : 1 < n) (hc : ∀ j, Regular (fun s => (p s).coeff j))
    (l : ℕ) : Regular (fun s => (x s).mom 1 1 l) := by
  induction l using Nat.strong_induction_on with
  | h l ih =>
    by_cases e : l < n
    · have low (s) := (x s).mom_first (hm s) (hd s) hn (j:=n) le_rfl
        (monic_one : (1:R[X]).Monic) (by simp) l (by omega)
      intro q
      simp_rw [low]
      exact differentiableAt_const _
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt e)
    have h := reg_sum (range n) (fun t s => (p s).coeff t * (x s).mom 1 1 (t+d))
      fun t ht => reg_prod (hc t) (ih _ (by have := mem_range.mp ht;omega))
    intro q
    simp_rw [fun s => high_moment (x s) (hm s) (hd s) d,map_neg]
    exact (h q).neg

end InverseI4
