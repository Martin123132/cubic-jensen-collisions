import MixedDerivative
open Finset InverseI3
open scoped Topology
noncomputable section
namespace InverseI4
section

open Polynomial
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {n : ℕ}

abbrev Sm (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] := ↥(smooth E)

def coeffFamily (b : E → ℕ → ℂ) (hb : ∀ j, ContDiff ℂ 1 (fun y => b y j))
    (j : ℕ) : Sm E := ⟨fun y => b y j,hb j⟩

def raiseTime (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] :
    U →+* (Sm E)[X][X] := mapRingHom (C.comp (fixed E))

def shifted (n : ℕ) (b : E → ℕ → ℂ) (hb : ∀ j, ContDiff ℂ 1 (fun y => b y j))
    (j : ℕ) : (Sm E)[X][X] :=
  C (C (coeffFamily b hb j) + if j=n then X else 0)

def taylorPoly (n : ℕ) (b : E → ℕ → ℂ) (hb : ∀ j, ContDiff ℂ 1 (fun y => b y j))
    (r : ℕ) : (Sm E)[X] :=
  (assemble flow (raiseTime E) (shifted n b hb) n).discr.coeff (n*(n-1)/2-r) *
    C (fixed E (top n)⁻¹)

theorem time_comp (y : E) (d : ℂ) :
    (mapRingHom (eval₂RingHom (atPoint y) d)).comp (raiseTime E) = RingHom.id U := by
  have g : (eval₂RingHom (atPoint y) d).comp (C.comp (fixed E)) = RingHom.id ℂ := by
    ext z
    simp
    rfl
  refine RingHom.ext fun p => ?_
  change (p.map (C.comp (fixed E))).map (eval₂RingHom (atPoint y) d) = p
  rw [Polynomial.map_map,g,Polynomial.map_id]

theorem taylor_value {b : E → ℕ → ℂ} (hb : ∀ j, ContDiff ℂ 1 (fun y => b y j))
    (b0 : ∀ y, b y 0 = 1) (hn : 0 < n) (r : ℕ) (d : ℂ) (y : E) :
    eval₂ (atPoint y) d (taylorPoly n b hb r) = measurement n (move (b y) n d) r := by
  let ev := eval₂RingHom (atPoint y) d
  have e (j : ℕ) : mapRingHom ev (shifted n b hb j) = C (move (b y) n d j) := by
    change Polynomial.map ev (C _) = _
    rw [Polynomial.map_C]
    by_cases he : j=n <;> simp [move,ev,he] <;> rfl
  have hw : shifted n b hb 0 = 1 := by
    have e0 : coeffFamily b hb 0 = 1 := Subtype.ext (funext b0)
    simp [shifted,e0,Ne.symm hn.ne']
  obtain ⟨hm,hd⟩ := asm_shape (w:=shifted n b hb) flow_shape (raiseTime E) hw hn
  have hp := map_disc (mapRingHom ev) hm (by omega)
  rw [specialize_asm flow (f:=raiseTime E) (mapRingHom ev) (time_comp y d) (shifted n b hb) n] at hp
  simp_rw [e] at hp
  change (time n (move (b y) n d)).discr = Polynomial.map ev _ at hp
  rw [measurement,hp,Polynomial.coeff_map,div_eq_mul_inv,taylorPoly,eval₂_mul,eval₂_C]
  rfl

end

section

open Polynomial
variable {n m r : ℕ} {t a : ℂ}
open InverseI2 (Vec)

theorem coord_base (t a : ℂ) (m : ℕ) :
    centre t a (0 : Vec m) = cubic (m+3) t a := by
  have e : coords t a (0 : Vec m) = logs t a := by ext; simp [coords]
  rw [centre,e,from_cubic]

theorem centre_zero (t a : ℂ) (y : Vec m) : centre t a y 0 = 1 := fl0 _ _

theorem centre_one (t a : ℂ) (y : Vec m) : centre t a y 1 = 0 :=
  fl1 _ (by rw [coords_low _ _ _ 1 (by omega)]; rfl)

theorem centre_smooth (t a : ℂ) (m j : ℕ) :
    ContDiff ℂ 1 (fun y : Vec m => centre t a y j) :=
  fromLog_smooth _ (coord_smooth t a m) (m+3) j

def packet (m : ℕ) (t a : ℂ) (r : ℕ) :=
  taylorPoly (m+3) (centre t a) (centre_smooth t a m) r

def line (t a : ℂ) (r : ℕ) (y : Vec m) := (packet m t a r).map (atPoint y)

def data (t a : ℂ) (r k : ℕ) (y : Vec m) := atPoint y ((packet m t a r).coeff k)

theorem data_C1 (t a : ℂ) (m r k : ℕ) :
    ContDiff ℂ 1 (data (m:=m) t a r k) :=
  (show ContDiff ℂ 1 ((packet m t a r).coeff k).val from ((packet m t a r).coeff k).property)

theorem line_eval (t a : ℂ) (r : ℕ) (d : ℂ) (y : Vec m) :
    eval d (line t a r y) = measurement (m+3) (move (centre t a y) (m+3) d) r := by
  rw [line,eval_map]
  exact taylor_value _ (centre_zero t a) (by omega) _ _ _

theorem data_slope (t a : ℂ) (r : ℕ) (y : Vec m) :
    data t a r 1 y = slopeAt (m+3) (centre t a y) r := by
  rw [slopeAt]
  simp_rw [← line_eval]
  rw [((line t a r y).hasDerivAt 0).deriv,← coeff_zero_eq_eval_zero,coeff_derivative,line,
    Polynomial.coeff_map]
  simp [data]

theorem low_shift (b : ℕ → ℂ) (h0 : b 0=1) (h1 : b 1=0) (hn : 3 ≤ n)
    (hr : r<n) (d : ℂ) :
    HasDerivAt (fun s => measurement n (move b n s) r) 0 d := by
  have e0 : move b n d 0=1 := by simp [move,show 0≠n by omega,h0]
  have e1 : move b n d 1=0 := by simp [move,show 1≠n by omega,h1]
  have h := equation_nine e0 e1 hn le_rfl r hr.le
  rw [ite_eq_right hr.ne] at h
  have e (s : ℂ) : move (move b n d) n (s-d) = move b n s := by
    ext j
    by_cases p : j=n <;> simp [move,p]
  have hd := (hasDerivAt_id' d).sub_const d
  have h' : HasDerivAt (fun z => measurement n (move (move b n d) n z) r) 0 (d-d) :=
    sub_self d ▸ h
  have g := h'.comp (h:=fun x => x-d) d hd
  simpa only [Function.comp_def,e,zero_mul] using g

theorem data_low (t a : ℂ) (hr : r < m+3) (k : ℕ) (hk : 0<k) (y : Vec m) :
    data t a r k y = 0 := by
  have e : derivative (line t a r y) = 0 := by
    apply Polynomial.funext
    intro d
    rw [eval_zero]
    have h := (line t a r y).hasDerivAt d
    simp_rw [line_eval] at h
    exact h.unique (low_shift _ (centre_zero t a y) (centre_one t a y) (by omega) hr d)
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  have z := congrArg (fun p : ℂ[X] => p.coeff j) e
  rw [coeff_derivative,coeff_zero,line,Polynomial.coeff_map] at z
  exact (mul_eq_zero.mp z).resolve_right (by exact_mod_cast Nat.succ_ne_zero j)

end

end InverseI4
