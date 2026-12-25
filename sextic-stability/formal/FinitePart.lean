import Place
import Mathlib.Order.Filter.Germ.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Analysis.RCLike.Basic

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology
abbrev U : Filter ℕ := ↑(hyperfilter ℕ)
variable {K : Type} [RCLike K]
abbrev Ambient (K : Type) := Germ U K
def finitePart (K : Type) [RCLike K] : Subring (Ambient K) where
  carrier := {g | ∃ x : K, g.Tendsto (𝓝 x)}
  zero_mem' := ⟨0, Germ.coe_tendsto.2 (tendsto_const_nhds (x := (0:K)))⟩
  one_mem' := ⟨1, Germ.coe_tendsto.2 (tendsto_const_nhds (x := (1:K)))⟩
  add_mem' := by
    intro a b
    induction a, b using Germ.inductionOn₂ with
    | h a b =>
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x+y,Germ.coe_tendsto.2 ((Germ.coe_tendsto.1 hx).add (Germ.coe_tendsto.1 hy))⟩
  neg_mem' := by
    intro a
    induction a using Germ.inductionOn with
    | h a =>
      rintro ⟨x,hx⟩
      exact ⟨-x,Germ.coe_tendsto.2 (Germ.coe_tendsto.1 hx).neg⟩
  mul_mem' := by
    intro a b
    induction a, b using Germ.inductionOn₂ with
    | h a b =>
      rintro ⟨x,hx⟩ ⟨y,hy⟩
      exact ⟨x*y,Germ.coe_tendsto.2 ((Germ.coe_tendsto.1 hx).mul (Germ.coe_tendsto.1 hy))⟩

abbrev FiniteG (K : Type) [RCLike K] := ↥(finitePart K)

lemma bddMem (x : ℕ → K) {C : ℝ} (h : ∀ᶠ n in U, ‖x n‖ ≤ C) :
    (x : Ambient K) ∈ finitePart K := by
  obtain ⟨a,_,ha⟩ := isCompact_iff_ultrafilter_le_nhds'.mp (isCompact_closedBall (0:K) C)
    ((hyperfilter ℕ).map x) (show ∀ᶠ n in U, x n ∈ Metric.closedBall 0 C from
      by simpa [Metric.mem_closedBall] using h)
  exact ⟨a,Germ.coe_tendsto.2 ha⟩

def std (a : FiniteG K) : K := Classical.choose a.property
lemma stdlim (a : FiniteG K) : a.val.Tendsto (𝓝 (std a)) := Classical.choose_spec a.property

lemma glimit {a : Ambient K} {v w : K} (h : a.Tendsto (𝓝 v)) (g : a.Tendsto (𝓝 w)) : v = w := by
  induction a using Germ.inductionOn with
  | h x => exact tendsto_nhds_unique (Germ.coe_tendsto.1 h) (Germ.coe_tendsto.1 g)

def residue (K : Type) [RCLike K] : FiniteG K →+* K where
  toFun := std
  map_zero' := glimit (stdlim _) (Germ.coe_tendsto.2 (tendsto_const_nhds (x := (0:K))))
  map_one' := glimit (stdlim _) (Germ.coe_tendsto.2 (tendsto_const_nhds (x := (1:K))))
  map_add' a b := by
    apply glimit (stdlim (a+b))
    change (a.val+b.val).Tendsto _
    have h := stdlim a
    have k := stdlim b
    generalize a.val = x at h ⊢
    generalize b.val = y at k ⊢
    induction x,y using Germ.inductionOn₂ with
    | h x y => exact Germ.coe_tendsto.2 ((Germ.coe_tendsto.1 h).add (Germ.coe_tendsto.1 k))
  map_mul' a b := by
    apply glimit (stdlim (a*b))
    change (a.val*b.val).Tendsto _
    have h := stdlim a
    have k := stdlim b
    generalize a.val = x at h ⊢
    generalize b.val = y at k ⊢
    induction x,y using Germ.inductionOn₂ with
    | h x y => exact Germ.coe_tendsto.2 ((Germ.coe_tendsto.1 h).mul (Germ.coe_tendsto.1 k))

lemma rep (a : FiniteG K) : ∃ x : ℕ → K, a.val = (x : Ambient K) :=
  Germ.inductionOn a.val (fun x => ⟨x,rfl⟩)

lemma repLimit {a : FiniteG K} {x : ℕ → K} (h : a.val = (x : Ambient K)) :
    Tendsto x U (𝓝 (residue K a)) := by
  apply Germ.coe_tendsto.1; rw [← h]; exact stdlim a

lemma smaller {a b : FiniteG K} {x y : ℕ → K} (ha : a.val = (x : Ambient K)) (hb : b.val = (y : Ambient K))
    (le : ∀ᶠ n in U, ‖x n‖ ≤ ‖y n‖) : b ∣ a := by
  let z := fun i => x i / y i
  have hz : ∀ᶠ i in U, ‖z i‖ ≤ 1 := by
    filter_upwards [le] with i hi
    by_cases hy : y i = 0
    · simp [z,hy]
    rw [show z i = x i/y i from rfl,norm_div,div_le_iff₀ (norm_pos_iff.mpr hy),one_mul]
    exact hi
  refine ⟨⟨_,bddMem z hz⟩,Subtype.ext ?_⟩
  change a.val = b.val*(z : Ambient K)
  rw [ha,hb]
  apply (Germ.coe_eq (l := U) (f := x) (g := y*z)).mpr
  filter_upwards [le] with i hi
  by_cases hy : y i = 0
  · simp [hy] at hi
    simp [hy,hi]
  simp only [Pi.mul_apply,z]
  field_simp

instance finitePlace : Place (residue K) where
  total a b := by
    obtain ⟨x,hx⟩ := rep a
    obtain ⟨y,hy⟩ := rep b
    rcases Ultrafilter.eventually_or.mp (show ∀ᶠ i in U, ‖y i‖ ≤ ‖x i‖ ∨ ‖x i‖ ≤ ‖y i‖ from
      Eventually.of_forall fun _ => le_total _ _) with h|h
    · exact Or.inl (smaller hy hx h)
    exact Or.inr (smaller hx hy h)
  unit a ha := by
    obtain ⟨x,hx⟩ := rep a
    have h := (repLimit hx).inv₀ ha
    refine IsUnit.of_mul_eq_one (⟨((x⁻¹ : ℕ → K) : Ambient K),⟨_,Germ.coe_tendsto.2 h⟩⟩ : FiniteG K) ?_
    apply Subtype.ext
    change a.val * ((x⁻¹ : ℕ → K) : Ambient K) = 1
    rw [hx]
    apply (Germ.coe_eq (l := U) (f := x*x⁻¹) (g := 1)).mpr
    filter_upwards [(repLimit hx).eventually_ne ha] with i hi
    simp [hi]

end S4
