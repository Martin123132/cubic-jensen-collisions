import RawShift
import Measures

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K]
abbrev emb (K : Type) [RCLike K] := (finitePart K).subtype
abbrev gg (K : Type) [RCLike K] := (Germ.coeRingHom U : (ℕ → K) →+* Ambient K)

def Fits (p : ℕ → K[X]) (x : (FiniteG K)[X]) : Prop :=
  ∀ i, emb K (x.coeff i) = gg K (fun n => (p n).coeff i)

theorem pullScalar (c : FiniteG K) {x : Ambient K} (hc : residue K c ≠ 0)
    (h : emb K c*x ∈ finitePart K) : x ∈ finitePart K := by
  obtain ⟨v,hv⟩ := (Place.unit (f:=residue K) _ hc).exists_right_inv
  have e : emb K c*emb K v = 1 := by rw [←map_mul,hv,map_one]
  have g := (finitePart K).mul_mem h v.property
  change emb K c*x*emb K v ∈ finitePart K at g
  rwa [mul_right_comm,e,one_mul] at g

theorem makeFits {p : ℕ → K[X]} {M : ℝ} (hp : ∀ n, Sext (p n)) (bd : ∀ n, size (p n) ≤ M) :
    ∃ u a b c d : FiniteG K, Fits p (F u a b c d) ∧
      Fits (fun n => (p n).comp (-X)) (F u (-a) b (-c) d) ∧
      Fits (fun n => record (p n)) (out u a b c d) := by
  choose t x y z w eq using fun n => exists_F (hp n)
  have coeffs (i : ℕ) :
      (F (gg K t) (gg K x) (gg K y) (gg K z) (gg K w)).coeff i = gg K (fun n => (p n).coeff i) := by
    rw [← mapF, coeff_map]
    apply congrArg (gg K)
    funext n
    change Pi.evalRingHom (fun _ : ℕ => K) n ((F t x y z w).coeff i) = _
    rw [← coeff_map,mapF,eq]
    rfl
  have mem (i : ℕ) (hi : i ≤ 6) :
      (F (gg K t) (gg K x) (gg K y) (gg K z) (gg K w)).coeff i ∈ finitePart K := by
    rw [coeffs]
    exact bddMem _ (Eventually.of_forall fun n => (sizeAt (p n) hi).trans (bd n))
  have ht := mem 4 (by decide)
  have hx := mem 3 (by decide)
  have hy := mem 2 (by decide)
  have hz := mem 1 (by decide)
  have hw := mem 0 (by decide)
  simp only [F,coeff_add,coeff_C_mul,coeff_X_pow,coeff_C,coeff_X] at ht hx hy hz hw
  norm_num at ht hx hy hz hw
  let R := finitePart K
  have mt := pullScalar (15:FiniteG K) (x:=gg K t) (by norm_num [map_ofNat]) (by rw [map_ofNat];exact ht)
  have mx := pullScalar (40:FiniteG K) (x:=gg K x) (by norm_num [map_ofNat]) (by rw [map_ofNat];exact hx)
  have my := pullScalar (90:FiniteG K) (x:=gg K y) (by norm_num [map_ofNat]) (by
    rw [map_ofNat]
    exact (R.add_mem_cancel_left (R.mul_mem (ofNat_mem R 45) (R.pow_mem mt 2))).mp hy)
  have mz := pullScalar (144:FiniteG K) (x:=gg K z) (by norm_num [map_ofNat]) (by
    rw [map_ofNat]
    exact (R.add_mem_cancel_left (R.mul_mem (R.mul_mem (ofNat_mem R 120) mx) mt)).mp hz)
  have mw := pullScalar (120:FiniteG K) (x:=gg K w) (by norm_num [map_ofNat]) (by
    rw [map_ofNat]
    exact (R.add_mem_cancel_left (R.add_mem (R.add_mem (R.mul_mem (ofNat_mem R 15) (R.pow_mem mt 3))
      (R.mul_mem (R.mul_mem (ofNat_mem R 90) my) mt)) (R.mul_mem (ofNat_mem R 40) (R.pow_mem mx 2)))).mp hw)
  refine ⟨⟨_,mt⟩,⟨_,mx⟩,⟨_,my⟩,⟨_,mz⟩,⟨_,mw⟩,?_,?_,?_⟩
  · intro i
    rw [← coeff_map,mapF]
    exact coeffs i
  · intro i
    rw [← coeff_map,mapF,map_neg,map_neg]
    change (F (gg K t) (-(gg K x)) (gg K y) (-(gg K z)) (gg K w)).coeff i = _
    rw [← map_neg,← map_neg,← mapF,coeff_map]
    apply congrArg (gg K)
    funext n
    change Pi.evalRingHom (fun _ : ℕ => K) n ((F t (-x) y (-z) w).coeff i) = _
    rw [← coeff_map,mapF]
    dsimp only
    rw [eq,Sextic.flip]
    rfl
  · intro i
    rw [←coeff_map,mapOut]
    change (out (gg K t) (gg K x) (gg K y) (gg K z) (gg K w)).coeff i = _
    rw [← mapOut,coeff_map]
    apply congrArg (gg K)
    funext n
    change Pi.evalRingHom (fun _ : ℕ => K) n ((out t x y z w).coeff i) = _
    rw [← coeff_map,mapOut]
    dsimp only
    rw [eq,actual]
    rfl

end S4
