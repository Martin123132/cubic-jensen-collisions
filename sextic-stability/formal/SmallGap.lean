import SequenceSix
import Mathlib.Analysis.SpecificLimits.Basic

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K] {x y : ℕ → K} {a b : FiniteG K}

lemma makeTiny (hx : emb K a = gg K x) (hy : emb K b = gg K y)
    (hs : ∀ n : ℕ, ((n:ℝ)+1)*‖y n‖ < ‖x n‖) : Tiny (residue K) a b := by
  have hp (n : ℕ) : 0 < ‖x n‖ :=
    lt_of_le_of_lt (mul_nonneg (by positivity : (0:ℝ) ≤ (n:ℝ)+1) (norm_nonneg (y n))) (hs n)
  have hd (n : ℕ) : ‖y n/x n‖ ≤ 1/((n:ℝ)+1) := by
    rw [norm_div,div_le_div_iff₀ (hp _) (by positivity),one_mul,mul_comm]
    exact (hs n).le
  have ht : Tendsto (y/x) U (𝓝 0) := by
    apply squeeze_zero_norm (fun n => hd n)
    exact (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜:=ℝ)).mono_left Nat.hyperfilter_le_atTop
  let r : FiniteG K := ⟨gg K (y/x),⟨0,Germ.coe_tendsto.mpr ht⟩⟩
  refine ⟨r,glimit (stdlim r) (Germ.coe_tendsto.mpr ht),Subtype.ext ?_⟩
  change emb K b = emb K a*gg K (y/x)
  rw [hx,hy,←map_mul]
  apply congrArg (gg K)
  funext n
  have hn := norm_pos_iff.mp (hp n)
  simp only [Pi.mul_apply,Pi.div_apply];field_simp

lemma tinyBound (hx : emb K a = gg K x) (hy : emb K b = gg K y) (pos : ∀ n, 0 < ‖x n‖)
    (h : Tiny (residue K) a b) : ∀ᶠ n in U, ‖y n‖ < ‖x n‖ := by
  obtain ⟨v,hv,hb⟩ := h
  obtain ⟨g,hg⟩ := rep v
  have lt := (repLimit hg).norm
  rw [hv,norm_zero] at lt
  have eq : gg K y = gg K (x*g) := by rw [←hy,hb,map_mul,map_mul,←hx];exact congrArg (fun t => emb K a*t) hg
  have ev : y =ᶠ[U] x*g := Germ.coe_eq.mp eq
  filter_upwards [ev,lt.eventually (gt_mem_nhds zero_lt_one)] with n hn hn'
  rw [hn,Pi.mul_apply,norm_mul]
  exact mul_lt_of_lt_one_right (pos n) hn'

lemma smallGap {p q : ℕ → K[X]} {P Q : (FiniteG K)[X]} (hp : Fits p P) (hq : Fits q Q)
    (hx : emb K a = gg K x) (pos : ∀ n, 0 < ‖x n‖)
    (h : ∀ i, Tiny (residue K) a (P.coeff i-Q.coeff i)) :
    ∀ᶠ n in U, gap (p n) (q n) < ‖x n‖ := by
  unfold gap size
  apply boxLt
  intro i _
  apply tinyBound hx _ pos (h i)
  rw [map_sub,hp i,hq i,←map_sub]
  apply congrArg (gg K)
  funext n
  rw [coeff_sub];rfl

end S4
