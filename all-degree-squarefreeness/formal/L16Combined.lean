import Q1
import K01Conclusion
import Mathlib.FieldTheory.Perfect
import Mathlib.Data.Sym.Card
import Mathlib.FieldTheory.Minpoly.IsConjRoot

section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

/-- Signed area with the sign of the parameter's imaginary part. -/
def area (z a b : ℂ) : ℝ := z.im * (a.re * b.im - a.im * b.re)

lemma areaLeft (z a b c : ℂ) (r s : ℝ) :
    area z (r*a+s*b) c = r * area z a c + s * area z b c := by
  simp [area]
  ring

lemma areaRight (z a b c : ℂ) (r s : ℝ) :
    area z c (r*a+s*b) = r * area z c a + s * area z c b := by
  simp [area]
  ring

lemma areaScale (z a b : ℂ) :
    area z (z*a) (z*b) = (z.re^2+z.im^2) * area z a b := by
  simp [area]
  ring

lemma areaSelf (z a : ℂ) :
    area z a (z*a) = z.im^2 * (a.re^2 + a.im^2) := by
  simp [area]
  ring

structure Cone (z a b c : ℂ) : Prop where
  ab : 0 ≤ area z a b
  ac : 0 ≤ area z a c
  bc : 0 ≤ area z b c
  ba : 0 ≤ area z b (z*a)
  ca : 0 ≤ area z c (z*a)
  cb : 0 ≤ area z c (z*b)

lemma initial (z : ℂ) : Cone z 1 0 (2*z) := by
  constructor <;> simp [area] <;> nlinarith [sq_nonneg z.im]

lemma propagate {z a b c : ℂ} (h : Cone z a b c) {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Cone z b c (z * (r*b + s*a)) := by
  have d : z * (r*b+s*a) = (r:ℂ)*(z*b) + s*(z*a) := by ring
  have j : 0 ≤ area z a b := h.ab
  have k : 0 ≤ area z a c := h.ac
  have l : 0 ≤ area z b c := h.bc
  have m : 0 ≤ area z b (z*a) := h.ba
  have n : 0 ≤ area z c (z*a) := h.ca
  have o : 0 ≤ area z c (z*b) := h.cb
  refine ⟨l,?_,?_,o,?_,?_⟩
  · rw [d,areaRight,areaSelf]
    positivity
  · rw [d,areaRight]
    positivity
  · rw [areaScale,areaLeft,show area z b b = 0 by simp [area,mul_comm]]
    positivity
  · rw [areaScale,areaLeft]
    positivity

lemma forced {z a b : ℂ} (hz : z.im ≠ 0) (h : 0 ≤ area z b (z*a))
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (e : z * (r*b + s*a) = 0) : b = 0 ∧ a = 0 := by
  have nz : z ≠ 0 := fun f => hz (by rw [f];rfl)
  have t := (mul_eq_zero.mp e).resolve_left nz
  have g : area z (r*b+s*a) (z*a) = 0 := by simp [t,area]
  rw [areaLeft,areaSelf] at g
  have eq : a = 0 := by
    by_contra ne
    have v : 0 < a.re^2 + a.im^2 := by
      by_cases w : a.re = 0
      · have wi : a.im ≠ 0 := fun j => ne (Complex.ext w j)
        positivity
      positivity
    exact (add_pos_of_nonneg_of_pos (mul_nonneg hr.le h)
      (mul_pos hs (mul_pos (sq_pos_of_ne_zero hz) v))).ne' g
  rw [eq,mul_zero,add_zero] at t
  exact ⟨(mul_eq_zero.mp t).resolve_left (Complex.ofReal_ne_zero.mpr hr.ne'),eq⟩

end CubicHeat.Finish
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

def atZero (q : ℂ) (i : ℕ) := q^i * (P q i).eval 0

theorem zeroStep (q : ℂ) (i : ℕ) :
    atZero q (i+3) = q^3 * (((2*((i:ℝ)+2):ℝ):ℂ)*atZero q (i+1) +
        ((((i:ℝ)+2)*(i+1)/4:ℝ):ℂ)*atZero q i) := by
  unfold atZero
  rw [P.eq_4]
  simp only [eval_add,eval_mul,eval_X,eval_C]
  push_cast
  ring

theorem chain (q : ℂ) (i : ℕ) :
    Cone (q^3) (atZero q i) (atZero q (i+1)) (atZero q (i+2)) := by
  induction i with
  | zero =>
    simpa [atZero,P,show q^2*(2*q) = 2*q^3 by ring] using initial (q^3)
  | succ i ih =>
    rw [show i.succ+2=i+3 by omega,zeroStep]
    exact propagate ih (by positivity) (by positivity)

/-- Already at a zero of the contact polynomial at the origin, its
two predecessor values cannot both permit nonreal cubed heat. -/
theorem originCube {q : ℂ} {n : ℕ} (h : (0:ℂ) ∈ contacts q (n+2)) :
    (q^3).im = 0 := by
  by_contra t
  have Q : q ≠ 0 := fun e => t (by simp [e])
  obtain ⟨l,r⟩ := (adjacent _ _ _).mp h
  cases n with
  | zero => simp [P,Q] at r
  | succ i =>
    have w : atZero q (i+3) = 0 := by
      change (P q (i+3)).eval 0 = 0 at r
      simp [atZero,r]
    rw [zeroStep] at w
    have d := forced t (chain q i).ba
      (by positivity : 0 < (2:ℝ)*(i+2))
      (by positivity : 0 < ((i:ℝ)+2)*(i+1)/4) w
    exact consecutive q 0 (i+1) l r ((mul_eq_zero.mp d.1).resolve_left (pow_ne_zero _ Q))

end CubicHeat.Finish
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

lemma rotateEval (q x t : ℂ) (ht : t^3 = 1) (n : ℕ) :
    (P (t^2*q) n).eval (t*x) = t^n * (P q n).eval x := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 | 2 => simp [P]; try ring
    | i+3 =>
      rw [P.eq_4,P.eq_4]
      simp only [eval_add,eval_mul,eval_C,eval_X,ih (i+2) (by omega),
        ih (i+1) (by omega),ih i (by omega)]
      linear_combination -t^i * (((i:ℂ)+2)*(i+1)/4) * (P q i).eval x * ht

lemma rotateContact {q x t : ℂ} {i : ℕ} (ht : t^3 = 1)
    (h : x ∈ contacts q (i+2)) : t*x ∈ contacts (t^2*q) (i+2) := by
  rw [adjacent] at h ⊢
  rw [rotateEval _ _ _ ht,rotateEval _ _ _ ht,h.1,h.2,mul_zero,mul_zero]
  exact ⟨rfl,rfl⟩

lemma rotateHeat {q : ℂ} (h : (q^3).im = 0) :
    ∃ (t : ℂ) (r : ℝ), t^3 = 1 ∧ t^2*q = r := by
  by_cases f : q.im = 0
  · exact ⟨1,q.re,by norm_num,by rw [one_pow,one_mul];exact Complex.ext rfl f⟩
  have e : 3*q.re^2 - q.im^2 = 0 := by
    apply (mul_eq_zero.mp (show q.im*(3*q.re^2 - q.im^2) = 0 from ?_)).resolve_left f
    rw [← h]
    simp only [pow_succ, pow_zero,one_mul,Complex.mul_re,Complex.mul_im]
    ring
  let r := -2*q.re
  have c : q^3 = (r:ℂ)^3 := by
    apply Complex.ext
    · dsimp [r]
      push_cast
      simp only [pow_succ,pow_zero,one_mul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,
        Complex.ofReal_im,Complex.neg_re,Complex.neg_im,Complex.re_ofNat,Complex.im_ofNat]
      linear_combination 3*q.re*e
    · rw [h,← Complex.ofReal_pow,Complex.ofReal_im]
  have nr : (r:ℂ) ≠ 0 := fun t => f (by
    have j : q ≠ 0 := fun g => f (by rw [g];rfl)
    exact (pow_ne_zero 3 j (by rw [c,t];ring)).elim)
  refine ⟨q/r,r,?_,?_⟩
  · rw [div_pow,c,div_self (pow_ne_zero _ nr)]
  · field_simp
    linear_combination c

theorem realCubeUnique {q x y : ℂ} {n : ℕ} (h : (q^3).im = 0)
    (a : x ∈ contacts q (n+2)) (b : y ∈ contacts q (n+2)) : x=y := by
  obtain ⟨t,r,ht,e⟩ := rotateHeat h
  have A := rotateContact ht a
  have B := rotateContact ht b
  rw [e,mem_contacts] at A B
  have ne : t ≠ 0 := fun s => by simp [s] at ht
  apply mul_left_cancel₀ ne
  apply unique_contact r n
  · rw [cubic_as_eval]; exact A.1
  · rw [cubic_deriv]; exact A.2
  · rw [cubic_as_eval]; exact B.1
  · rw [cubic_deriv]; exact B.2

end CubicHeat.Finish
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

open CubicAppell.Census
open scoped Classical

def UniqueAt (n : ℕ) (q : ℂ) : Prop :=
  ∀ ⦃x y : ℂ⦄, x ∈ contacts q n → y ∈ contacts q n → x = y

theorem discrCriterion (n : ℕ) :
    Squarefree (heatD n) ↔ ∀ q : ℂ, UniqueAt n q := by
  rw [← PerfectField.separable_iff_squarefree,
    ← nodup_roots_iff_of_splits (heatD_ne n) (IsAlgClosed.splits _),
    Multiset.nodup_iff_count_le_one]
  simp only [count_roots,contacts_order,Finset.card_le_one_iff,UniqueAt]

lemma tiny {n : ℕ} (h : n < 2) (q : ℂ) : UniqueAt n q := by
  intro x y hx hy
  interval_cases n <;> simp [mem_contacts,P] at hx

theorem offAxes {n : ℕ} {q x y : ℂ}
    (a : x ∈ contacts q n) (b : y ∈ contacts q n) (ne : x ≠ y) :
    (q^3).im ≠ 0 ∧ x ≠ 0 ∧ y ≠ 0 ∧ q ≠ 0 := by
  by_cases small : n < 2
  · exact (ne (tiny small q a b)).elim
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  have t : (q^3).im ≠ 0 := fun h => ne (realCubeUnique h a b)
  exact ⟨t,fun e => t (originCube (e ▸ a)),fun e => t (originCube (e ▸ b)),
    fun e => t (by simp [e])⟩

theorem axes {n : ℕ} {q x y : ℂ}
    (a : x ∈ contacts q n) (b : y ∈ contacts q n)
    (h : x*y*q = 0) : x=y := by
  by_contra ne
  obtain ⟨_,r,s,t⟩ := offAxes a b ne
  exact mul_ne_zero (mul_ne_zero r s) t h

end CubicHeat.Finish
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

open CubicAppell.Census

/-- Heat discriminant for exp(xz+uz^2/2+z^3/3). -/
def normalizedD (n : ℕ) := discForm (C (2:ℂ)⁻¹*X) 1 n

lemma normalizedEval (u : ℂ) (n : ℕ) :
    (normalizedD n).eval u = (Q (u/2) 1 n).discr := by
  rw [normalizedD,form_eval,eval_mul,eval_X,eval_C,eval_one,div_eq_mul_inv,mul_comm u]

lemma scalePull {f g : ℂ[X]} {s v : ℂ} (hs : s ≠ 0) (hv : v ≠ 0)
    (e : f.comp (C s * X) = C v * g) (h : Squarefree g) : Squarefree f := by
  intro x d
  have w := map_dvd (compRingHom (C s * X)) d
  rw [map_mul,coe_compRingHom_apply,coe_compRingHom_apply,e] at w
  have dd := dvd_trans w (show C v * g ∣ g from
    ⟨C v⁻¹,by rw [mul_comm (C v),mul_assoc,← map_mul,mul_inv_cancel₀ hv,map_one,mul_one]⟩)
  have z := (h _ dd).map (compRingHom (C s⁻¹ * X))
  rw [coe_compRingHom_apply,comp_assoc,mul_comp,C_comp,X_comp,
    ← mul_assoc,← map_mul,mul_inv_cancel₀ hs,map_one,one_mul,comp_X] at z
  exact z

theorem heatScale {t : ℂ} (e : t^3 = 4) (n : ℕ) :
    (normalizedD n).comp (C (2*t^2)*X) = C (t^(n*(n-1))) * heatD n := by
  have ne : t ≠ 0 := fun s => by simp [s] at e
  apply Polynomial.funext
  intro q
  rw [eval_comp,eval_mul,eval_X,eval_C,normalizedEval,eval_mul,eval_C,heatD_eval]
  have z := disc_scale q (1/4) t ne n
  rw [e,show (1/4:ℂ)*4=1 by norm_num,at_quarter] at z
  rw [show (2*t^2)*q/2=q*t^2 by ring,z]

theorem normalizedIff (n : ℕ) :
    Squarefree (normalizedD n) ↔ Squarefree (heatD n) := by
  obtain ⟨t,ht⟩ := IsAlgClosed.exists_pow_nat_eq (4:ℂ) (show 0 < 3 by decide)
  have ne : t ≠ 0 := fun s => by simp [s] at ht
  have hs : 2*t^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ ne)
  have hv := pow_ne_zero (n*(n-1)) ne
  have k := heatScale ht n
  refine ⟨?_,scalePull hs hv k⟩
  apply scalePull (inv_ne_zero hs) (inv_ne_zero hv)
  have a := congrArg (fun p : ℂ[X] => p.comp (C (2*t^2)⁻¹ * X)) k
  rw [comp_assoc,mul_comp,C_comp,X_comp,← mul_assoc,← map_mul,mul_inv_cancel₀ hs,
    map_one,one_mul,comp_X,mul_comp,C_comp] at a
  rw [a,← mul_assoc,← map_mul,inv_mul_cancel₀ hv,map_one,one_mul]

end CubicHeat.Finish
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity Polynomial

open CubicAppell.Census CubicHeat.Place

lemma modelQ (u : ℂ) (n : ℕ) : poly u n = Q (u/2) 1 n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 | 1 => simp [poly,Q]
    | 2 => rw [poly,Q,show 2*(u/2)=u by ring]
    | j+3 =>
      rw [poly,Q,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      rw [show 2*(u/2)*(j+2) = ((j:ℂ)+2)*u by ring,one_mul]

theorem evalDiscr (n : ℕ) (u : ℂ) :
    (normalizedD n).eval u = (poly u n).discr := by
  rw [normalizedEval,modelQ]

lemma spatialScale {t : ℂ} (e : t^3 = 4) (x q : ℂ) (n : ℕ) :
    (poly (2*t^2*q) n).eval (t*x) = t^n * (P q n).eval x := by
  have z := Q_eval q (1/4) t x n
  rw [e,show (1/4:ℂ)*4=1 by norm_num,at_quarter] at z
  rw [modelQ,show 2*t^2*q/2=q*t^2 by ring,z]

theorem transportContact {t : ℂ} (e : t^3 = 4) (x q : ℂ) (m : ℕ) :
    Place.Contact m (t*x) (2*t^2*q) ↔ x ∈ contacts q m := by
  have ne : t ≠ 0 := fun s => by simp [s] at e
  rw [Place.Contact,mem_contacts]
  simp only [Polynomial.IsRoot]
  cases m with
  | zero => simp [poly,P]
  | succ j =>
    rw [polyDerivative,appell,eval_mul,eval_mul,eval_C,eval_C,
       spatialScale e,spatialScale e]
    simp only [mul_eq_zero,pow_ne_zero _ ne,false_or]

theorem upperHeat {n : ℕ} (hn : 10726905041 ≤ n) :
    Squarefree (heatD n) := by
  apply (discrCriterion n).mpr
  intro q x y a b
  by_contra ne
  obtain ⟨_,hx,hy,hq⟩ := offAxes a b ne
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq (4:ℂ) (show 0 < 3 by decide)
  have ht : t ≠ 0 := fun s => by simp [s] at e
  have h := Global.complexHeat hn ((transportContact e x q n).mpr a)
    ((transportContact e y q n).mpr b) (mul_right_injective₀ ht |>.ne ne)
  exact (mul_ne_zero (mul_ne_zero (mul_ne_zero ht hx) (mul_ne_zero ht hy))
    (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) hq)) h

theorem upperNormalized {n : ℕ} (hn : 10726905041 ≤ n) :
    Squarefree (normalizedD n) := (normalizedIff n).mpr (upperHeat hn)

end CubicHeat.Finish
end
end
section

namespace CubicHeat.Frontier
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite CubicHeat.Global

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}


theorem fourthCold {F G : Column c s h 0} {a b t : K}
    (avoid : ¬c.p ∣ 12*h+1) (sc : Scale c s) (side : Opposite s x y t)
    (o : Oriented F G) (pair : Matched F G x y (t^2) a b) : False := by
  obtain ⟨L,M,R,S,n,d,e,f⟩ := normalizePair o pair
  have l : Branch L M x t R := ⟨n,side.size,side.ax,d⟩
  have r : Branch L M y (-t) S :=
    ⟨n,by rw [norm_neg,side.size],side.byy,by rwa [neg_sq]⟩
  have v := firstObstruction (fixedZero c) sc l r f
  have z : Bnd s 7 (trial (0:K) h t + trial (0:K) h (-t)) := by
    convert (f.weaken (by decide : 7 ≤ 9)).sub
      ((predict (fixedZero c) l v).add (predict (fixedZero c) r v)) using 1
    ring
  have k : Bnd s (4+3) (t^4 * ((↑(12*h+1:ℕ)):K)) := by
    convert z.left (show ‖(30:K)‖ ≤ 1 by simpa using (Fixed.nat c 30).le) using 1
    unfold trial
    push_cast
    ring
  exact (natResidue c _ avoid).not_lt ((atLayer side.size k).sm (by decide))

omit [CharZero K] in
lemma sumCold (c : Chart K) (side : Opposite s x y z)
    (cost : s.r^(c.p+1) ≤ ‖(c.p:K)‖) :
    Bnd s 9 ((-x^c.p)/(c.p:K) + (-y^c.p)/(c.p:K)) := by
  have hp := c.large
  have g : Bnd s 2 (x+y) := by
    convert side.ax.add side.byy using 1
    ring
  have e := scaledFresh c (oneLayer side.normA.le) (oneLayer side.normB.le)
  have b : ‖(x+y)^c.p‖ ≤ ‖(c.p:K)‖ * s.r^9 := by
    apply (g.pw c.p).trans
    calc
      _ ≤ s.r^(c.p+1+9) := s.drop (by omega)
      _ ≤ _ := by rw [pow_add]; exact mul_le_mul_of_nonneg_right cost (pow_pos s.pos _).le
  have a := e.trans (mul_le_mul_of_nonneg_left (s.drop (by omega : 9 ≤ c.p)) (norm_nonneg _))
  rw [Bnd,← add_div,← neg_add,norm_div,norm_neg,div_le_iff₀ (primePos c),mul_comm]
  simpa only [sub_sub_cancel] using subBound b a

end
end CubicHeat.Frontier
end
section

namespace CubicHeat.Frontier
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite CubicHeat.Global

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}


lemma prepared (sc : Scale c s) (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (dl : ‖rootP‖ ≤ s.r^9)
    (hx : ‖x‖ ≤ c.q^2) (hu : ‖u‖ ≤ c.q) (a : Hit (1*c.p+h) x u) :
    Holds (first sc (fixedZero c) hh) (second sc (fixedZero c) hh)
      x u ((-x^c.p)/(c.p:K)) := by
  intro d hd
  have pr : 0 < ‖rootP‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  have nz := norm_pos_iff.mp pr
  have t := coldRows cube hh hx hu a d hd
  have et (i : ℕ) (e : i ≤ 1) :
      tile c h i d x u = fac K h * (low sc (fixedZero c) hh e).val x u d := by
    simpa only [zero_add] using Column.asTile (x:=x) (z:=u) (d:=d) sc (fixedZero c) hh e
  rw [et 0 (by decide),et 1 le_rfl] at t
  have m : ∀ A B : K, loc c x rootP * (fac K h * A) + -rootP * (fac K h * B) =
      -rootP * (fac K h * (B + -x^c.p/(c.p:K)*A)) := by
    intro A B
    rw [← cube,loc]
    field_simp
    ring
  rw [m,norm_mul,norm_neg,norm_mul,factSmall c hh,one_mul,sq] at t
  exact ((mul_le_mul_iff_right₀ pr).mp t).trans dl

end
end CubicHeat.Frontier
end
section

namespace CubicHeat.Frontier
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite CubicHeat.Global

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}

/-- L15 coldRate's determinant estimate, retaining the signed ratios. -/
theorem coldSeparate (avoid : ¬ c.p ∣ 12*h+1) (sc : Scale c s) (cube : rootP^3 = (c.p:K)) (hh : h < c.p)
    (ne : x ≠ y) (mx : s.r ≤ max ‖x‖ (max ‖y‖ ‖z‖))
    (hx : Bnd s 1 x) (hy : Bnd s 1 y) (hz : Bnd s 1 z)
    (ax : ‖x‖ ≤ c.q^2) (ay : ‖y‖ ≤ c.q^2) (au : ‖z^2‖ ≤ c.q)
    (a : Hit (1*c.p+h) x (z^2)) (b : Hit (1*c.p+h) y (z^2))
    (high : ‖rootP‖ ≤ ‖x-y‖^9) : False := by
  have dl := high.trans (pow_le_pow_of_le_one (norm_nonneg _) ((layer (hx.sub hy)).trans s.lt.le) (by decide : 4 ≤ 9))
  let F := first sc (fixedZero c) hh
  let G := second sc (fixedZero c) hh
  have ind : Independent F G := rank sc (fixedZero c) hh
  have sz := hz.pw 2
  have gn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have gl := layer (hx.sub hy)
  have ea := coldMinor sc cube hh ax au a
  have eb := coldMinor sc cube hh ay au b
  have av : Bnd s 4 (Hermite.wedge F G x (z^2)) :=
    ea.trans (dl.trans (pow_le_pow_left₀ (norm_nonneg _) gl 4))
  have dd : Bnd s 2 ((Hermite.wedge F G x (z^2)-Hermite.wedge F G y (z^2))/(x-y)) := by
    rw [Bnd,norm_div,div_le_iff₀ gn]
    refine (subBound ea eb).trans (dl.trans ?_)
    rw [show 4 = 3+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ gn.le gl 3).trans (s.drop (by decide))) gn.le
  obtain ⟨q,m⟩ := center sc ind hx hy sz ne (av.weaken (by decide)) dd
  have f := wedgeCubic (fixedZero c) q hx sz av
  obtain ⟨_,t,et,side⟩ := signPair c hx hz mx (localQuad c (fixedZero c).le hx f) m
  have sl := slopeSize q sc side.normA sz
  have r := (mul_le_mul_of_nonneg_left sl (norm_nonneg _)).trans
    (coldSlope sc cube hh ax au a)
  have pr : 0 < ‖rootP‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  rw [loc,norm_div,norm_pow,norm_pow,side.normA,div_mul_eq_mul_div,div_le_iff₀
    (pow_pos pr _),← pow_succ,← pow_succ',← norm_pow,cube] at r
  have cost := sumCold c side r
  have al := high.trans (pow_le_pow_left₀ gn.le gl 9)
  have aa := prepared sc cube hh al ax au a
  have bb := prepared sc cube hh al ay au b
  obtain ⟨L,M,R,S,o,pair⟩ := orient sc q hx hy sz ⟨aa,bb,cost⟩
  rw [← et] at pair
  exact fourthCold avoid sc side o pair

end
end CubicHeat.Frontier
end
section

namespace CubicHeat.Frontier
noncomputable section
open Finset Real CubicHeat.Place CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Lift CubicHeat.Poles CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Hermite CubicHeat.Global

variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {x y u z rootP : K} {c : Chart K} {h : ℕ}
variable {s : Radius}

theorem firstSeparate [IsAlgClosed K] (avoid : ¬ c.p ∣ 12*h+1) (cov : Covers c.U) (cube : rootP^3 = (c.p:K))
    (hh : h < c.p) (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ < 1)
    (a : Hit (1*c.p+h) x u) (b : Hit (1*c.p+h) y u) (ne : x ≠ y) :
    False := by
  have hp := c.large
  have hi : (1*c.p+h)/c.p < c.p := by
    apply (Nat.div_lt_iff_lt_mul c.prime.pos).mpr
    have t := Nat.mul_le_mul_right c.p (show 2 ≤ c.p by omega)
    omega
  have gap := rawGap c (by omega) hi a b ne
  have su := heatFloor hh le_rfl (by omega) cov cube a b hx hy hu gap
  have sx := spatial hh (by omega) cov cube a hx su
  have sy := spatial hh (by omega) cov cube b hy su
  obtain ⟨z,hz2⟩ := IsAlgClosed.exists_pow_nat_eq u (by decide : 0 < 2)
  subst u
  have hz : ‖z‖ < 1 := by
    rw [norm_pow] at hu
    exact lt_of_not_ge fun e => hu.not_ge (one_le_pow₀ e)
  have me : ‖x-y‖ ≤ max ‖x‖ (max ‖y‖ ‖z‖) := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  let s : Radius := ⟨_,(norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le me,max_lt hx (max_lt hy hz)⟩
  have dg : ‖x-y‖ < 1 := me.trans_lt s.lt
  have sc : Scale c s :=
    ⟨(show ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1) from gap).trans
      ((pow_le_pow_left₀ (norm_nonneg _) (show ‖x-y‖ ≤ s.r from me) _).trans (s.drop (by omega)))⟩
  have dl : ‖rootP‖ ≤ ‖x-y‖^9 := by
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) (by decide : 3 ≠ 0)).mp
    rw [← norm_pow,cube,← pow_mul]
    exact (show ‖(c.p:K)‖ ≤ ‖x-y‖^(c.p-1) from gap).trans (pow_le_pow_of_le_one (norm_nonneg _) dg.le (by omega))
  exact coldSeparate avoid sc cube hh ne le_rfl (oneLayer (le_max_left _ _))
    (oneLayer (le_max_of_le_right (le_max_left _ _)))
    (oneLayer (le_max_of_le_right (le_max_right _ _))) sx sy su a b dl

theorem noMerger [IsAlgClosed K] (cov : Covers c.U) (cube : c.scale^3 = (c.p:K))
    {n : ℕ} (hn : n/c.p = 1) (avoid : ¬ c.p ∣ 12*(n%c.p)+1)
    (a : Hit n x u) (b : Hit n y u) (ne : x ≠ y)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) : False := by
  have hp := c.large
  have le := Nat.mul_div_le n c.p
  rw [hn,mul_one] at le
  have two : 2 ≤ n := by omega
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])).2
  have us := hu.eq_or_lt.resolve_left (noUnit c cov cube hn.ge (by omega) a b ne hx hy)
  have bare : 1*c.p+n%c.p=n := by rw [← hn,Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  exact firstSeparate avoid cov cube (Nat.mod_lt n c.prime.pos) hx hy us
    (by rwa [bare]) (by rwa [bare]) ne

end
end CubicHeat.Frontier
end
section

noncomputable section
namespace CubicHeat.Count
open Global Finset Submodule Module
variable {I K : Type*} [Field K] {x u : I → K} {m : ℕ}

def V (x u : I → K) (i : ℕ) : I → K := fun r => model (x r) (u r) i

lemma recurrence (x u : I → K) (i : ℕ) :
    x * V x u i = V x u (i+1) - (i:K) • (u * V x u (i-1)) -
      ((i:K)*↑(i-1:ℕ)) • V x u (i-2) := by
  funext r
  match i with
  | 0 => simp [V,model]
  | 1 => simp [V,model]; ring
  | i+2 =>
    simp only [Pi.mul_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,V,
      Nat.add_sub_cancel,Nat.cast_add,Nat.cast_ofNat]
    rw [model.eq_4 _ _ i]
    push_cast
    ring

def column (x u : I → K) (m : ℕ) : Sym2 (Fin (m+1)) → I → K :=
  Sym2.lift ⟨fun i j => V x u i * V x u j,fun _ _ => mul_comm _ _⟩

def rows (x u : I → K) (m : ℕ) :=
  span K (Set.range (column x u m))

structure System (x u : I → K) (m : ℕ) : Prop where
  last : V x u (m+1) = 0
  top : V x u (m+2) = 0
  units : ∀ j : ℕ, j ≤ m → (↑j+1:K) ≠ 0

lemma block (a : System x u m) {i j : ℕ} (hi : i ≤ m+2) (hj : j ≤ m+2) :
    V x u i * V x u j ∈ rows x u m := by
  have eq (k : ℕ) (e : k ≤ m+2) (l : ¬k ≤ m) : V x u k = 0 := by
    rcases (show k=m+1 ∨ k=m+2 by omega) with rfl|rfl
    · exact a.last
    · exact a.top
  by_cases b : i ≤ m
  · by_cases c : j ≤ m
    · apply subset_span
      exact ⟨s(⟨i,by omega⟩,⟨j,by omega⟩),rfl⟩
    rw [eq j hj c,mul_zero]
    exact zero_mem _
  rw [eq i hi b,zero_mul]
  exact zero_mem _

end CubicHeat.Count
end
end
section

noncomputable section
namespace CubicHeat.Count
open Global Finset Submodule Module
variable {I K : Type*} [Field K] {x u : I → K} {m : ℕ}

lemma shiftX (a : System x u m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m+1)
    (ih : 0 < i → u * (V x u (i-1) * V x u j) ∈ rows x u m) :
    x * (V x u i * V x u j) ∈ rows x u m := by
  have d : (i:K) • (u * (V x u (i-1) * V x u j)) ∈ rows x u m := by
    rcases i with _|i
    · simp
    exact smul_mem _ _ (ih (by omega))
  rw [← mul_assoc,recurrence,sub_mul,sub_mul,smul_mul_assoc,smul_mul_assoc,mul_assoc u]
  exact sub_mem (sub_mem (block a (by omega) (by omega)) d)
    (smul_mem _ _ (block a (by omega) (by omega)))

theorem shiftU (a : System x u m) {i j : ℕ} (hi : i ≤ m) (hj : j ≤ m+1) :
    u * (V x u i * V x u j) ∈ rows x u m := by
  induction i using Nat.strong_induction_on generalizing j with
  | h i ih =>
    by_cases l : j=m+1
    · simp [l,a.last]
    have v := shiftX a hi (by omega : j+1 ≤ m+1)
      (fun f => ih (i-1) (by omega) (by omega) (by omega))
    have e := congrArg (fun f => V x u i * f) (recurrence x u (j+1))
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_sub,mul_smul_comm] at e
    rw [mul_left_comm _ x, mul_left_comm _ u] at e
    apply (Submodule.smul_mem_iff _ (a.units j (by omega))).mp
    have r := sub_mem (sub_mem (block a hi.step.step (by omega : j+1+1 ≤ m+2))
        (smul_mem _ (((j:K)+1)*j) (block a hi.step.step (by omega : j+1-2 ≤ m+2)))) v
    convert r using 1
    rw [e]
    abel

theorem generators (a : System x u m) {f : I → K} (h : f ∈ rows x u m) :
    x*f ∈ rows x u m ∧ u*f ∈ rows x u m := by
  induction h using span_induction with
  | mem f w =>
    obtain ⟨b,rfl⟩ := w
    induction b using Sym2.ind with
    | _ i j =>
      apply And.intro
      · apply shiftX a (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt j.isLt)
        exact fun _ => shiftU a (by omega) (by omega)
      exact shiftU a (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt j.isLt)
  | zero => simp
  | add _ _ _ _ f g =>
    rw [mul_add,mul_add]
    exact ⟨add_mem f.1 g.1,add_mem f.2 g.2⟩
  | smul r _ _ f =>
    rw [mul_smul_comm,mul_smul_comm]
    exact ⟨smul_mem _ _ f.1,smul_mem _ _ f.2⟩

end CubicHeat.Count
end
end
section

noncomputable section
namespace CubicHeat.Count
open Global Finset Submodule Module
variable {I K : Type*} [Field K] {x u : I → K} {m : ℕ}

def Apart (x u : I → K) := ∀ i j, x i = x j → u i = u j → i=j

lemma separate (a : System x u m) (ne : Apart x u) (i : I)
    (S : Finset I) (n : i ∉ S) :
    ∃ f ∈ rows x u m, f i ≠ 0 ∧ ∀ j ∈ S, f j = 0 := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    have h := block a (by omega : 0 ≤ m+2) (by omega : 0 ≤ m+2)
    exact ⟨_,h,by simp [V,model],by simp⟩
  | @insert j s _ ih =>
    obtain ⟨ij,h⟩ := not_or.mp (by simpa using n : ¬(i=j ∨ i∈s))
    obtain ⟨f,hf,v,z⟩ := ih h
    have t : ∃ g : I → K, g i ≠ g j ∧ g*f ∈ rows x u m := by
      by_cases e : x i = x j
      · exact ⟨u,fun w => ij (ne i j e w),(generators a hf).2⟩
      exact ⟨x,e,(generators a hf).1⟩
    obtain ⟨g,d,r⟩ := t
    refine ⟨_,sub_mem r (smul_mem _ (g j) hf),?_,?_⟩
    · simpa [sub_mul] using mul_ne_zero (sub_ne_zero.mpr d) v
    intro k w
    rcases mem_insert.mp w with rfl|l
    · simp
    simp [z k l]

theorem capacity [Fintype I] (a : System x u m) (ne : Apart x u) :
    Fintype.card I ≤ (m+2).choose 2 := by
  classical
  have e : rows x u m = ⊤ := by
    apply eq_top_iff.mpr
    intro y _
    have h (i : I) := separate a ne i (univ.erase i) (by simp)
    choose g f nz z using h
    have t : y = ∑ i : I, (y i / g i i) • g i := by
      funext i
      rw [Finset.sum_apply,sum_eq_single i]
      · exact (div_mul_cancel₀ _ (nz i)).symm
      · intro j _ ij
        simp [z j i (mem_erase.mpr ⟨ij.symm,mem_univ _⟩)]
      simp
    rw [t]
    exact Submodule.sum_mem _ (fun i _ => smul_mem _ _ (f i))
  have h := finrank_le_of_span_eq_top (v:=column x u m) (R:=K) e
  simpa [Module.finrank_pi,Sym2.card] using h

theorem capacityTest [Fintype I] {n : ℕ}
    (a : ∀ i, test n (x i) (u i)) (ne : Apart x u)
    (unit : ∀ j : ℕ, 1 ≤ j → j ≤ n → (j:K) ≠ 0) :
    Fintype.card I ≤ n.choose 2 := by
  match n with
  | 0 | 1 =>
    have emp : IsEmpty I := ⟨fun i => by simpa [test,model] using a i⟩
    simp
  | k+2 =>
    have l : V x u (k+1) = 0 := by
      funext i
      exact (mul_eq_zero.mp (a i).2).resolve_left (unit _ (by omega) le_rfl)
    apply capacity (m:=k) ⟨l,funext fun i => (a i).1,?_⟩ ne
    intro j hj
    simpa using unit (j+1) (by omega) (by omega)

end CubicHeat.Count
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u v : Cp}

def disk (p : ℕ) [Fact p.Prime] : Subring (PadicAlgCl p) where
  carrier := {a | ‖a‖ ≤ 1}
  mul_mem' hx hy := leftBound hx hy
  one_mem' := (norm_one (α:=PadicAlgCl p)).le
  add_mem' hx hy := addBound hx hy
  zero_mem' := by simp
  neg_mem' := by intro a h; change ‖-a‖ ≤ 1; rwa [norm_neg]

def small (p : ℕ) [Fact p.Prime] : Ideal (disk p) where
  carrier := {a | ‖a.val‖ < 1}
  add_mem' {x y} hx hy := (IsUltrametricDist.norm_add_le_max x.val y.val).trans_lt (max_lt hx hy)
  zero_mem' := by change ‖(0:PadicAlgCl p)‖ < 1; simp
  smul_mem' a b hb := (leftBound (show ‖a.val‖ ≤ 1 from a.property) le_rfl).trans_lt hb

instance maximal (p : ℕ) [Fact p.Prime] : (small p).IsMaximal := by
  apply Ideal.isMaximal_iff.mpr
  constructor
  · change ¬ ‖(1:PadicAlgCl p)‖ < 1
    simp
  intro J x _ e b
  have t : ‖x.val‖ = 1 := le_antisymm x.property (le_of_not_gt e)
  let y : disk p := ⟨x.val⁻¹,show ‖x.val⁻¹‖ ≤ 1 by rw [norm_inv,t,inv_one]⟩
  have h : y*x=1 := Subtype.ext (inv_mul_cancel₀ (norm_pos_iff.mp (t.symm ▸ zero_lt_one)))
  exact h ▸ J.mul_mem_left y b

abbrev Res (p : ℕ) [Fact p.Prime] := (disk p) ⧸ small p
noncomputable instance resField (p : ℕ) [Fact p.Prime] : Field (Res p) :=
  Ideal.Quotient.field (small p)

def reduce (p : ℕ) [Fact p.Prime] := Ideal.Quotient.mk (small p)

theorem redEq (x y : disk p) :
    reduce p x = reduce p y ↔ ‖x.val-y.val‖ < 1 := by
  rw [← sub_eq_zero,← map_sub]
  exact Ideal.Quotient.eq_zero_iff_mem

theorem redUnit {j : ℕ} (lo : 1 ≤ j) (hi : j < p) : (j:Res p) ≠ 0 := by
  have s : ‖(j:Cp)‖ = 1 := primeUnit p (fun d => hi.not_ge (Nat.le_of_dvd lo d))
  have e : ‖((j:disk p).val)‖ = 1 := by simpa using s
  rw [← map_natCast (reduce p)]
  exact fun h => e.not_lt (show ‖(j:disk p).val‖ < 1 from Ideal.Quotient.eq_zero_iff_mem.mp h)

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ}

lemma remainder {x u : PadicAlgCl p} (big : 5 ≤ p) (hx : ‖x‖ = 1) (hu : ‖u‖ ≤ 1) (n : ℕ)
    (a : ‖value n x u‖ < 1) (b : ‖LiftBridge.slope n x u‖ < 1) :
    ‖value (n%p) x u‖ < 1 ∧ ‖LiftBridge.slope (n%p) x u‖ < 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases h : p ≤ n
    · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le h
      have t := atPrime (p:=p) big hx hu
      obtain ⟨e,d,_⟩ := shiftJet (p:=p) hx.le hu j
      rw [Nat.add_mod_left]
      exact ih j (by omega) (shrink t a e) (shrink t b d)
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ⟨a,b⟩

lemma lowTest (big : 5 ≤ p) (X U : disk p) (hx : ‖X.val‖ = 1)
    (a : Hit n X.val U.val) :
    test (n%p) (reduce p X) (reduce p U) := by
  have b := remainder big hx (show ‖U.val‖ ≤ 1 from U.property) n
      (by rw [a.1,norm_zero]; exact zero_lt_one) (by rw [a.2,norm_zero]; exact zero_lt_one)
  rw [testMap]
  have t : (model X U (n%p)).val = value (n%p) X.val U.val := by
    change (disk p).subtype (model X U (n%p)) = _
    rw [modelMap,← modelEval]
    exact mapped (RingHom.id Cp) X.val U.val _
  have d : (((n%p:ℕ):disk p)*model X U (n%p-1)).val = LiftBridge.slope (n%p) X.val U.val := by
    change (disk p).subtype (((n%p:ℕ):disk p)*model X U (n%p-1)) = _
    rw [map_mul,map_natCast,modelMap,← modelEval]
    exact congrArg (fun z => ((n%p:ℕ):Cp)*z) (mapped (RingHom.id Cp) X.val U.val _)
  exact ⟨Ideal.Quotient.eq_zero_iff_mem.mpr (show ‖(model X U (n%p)).val‖ < 1 by rw [t]; exact b.1),
    Ideal.Quotient.eq_zero_iff_mem.mpr (show ‖(((n%p:ℕ):disk p)*model X U (n%p-1)).val‖ < 1 by
      rw [d];exact b.2)⟩

theorem unitCapacity {I : Type*} [Fintype I] (big : 41 ≤ p) (two : 2 ≤ n)
    (X U : I → Cp) (e : ∀ i, ‖X i‖ = 1) (a : ∀ i, Hit n (X i) (U i))
    (d : Count.Apart X U) : Fintype.card I ≤ (n%p).choose 2 := by
  have t (i : I) := (integralHit (n:=n-2) (x:=X i) (u:=U i)
    (by rw [Nat.sub_add_cancel two]; exact a i)).2
  let l (i : I) : disk p := ⟨X i,(e i).le⟩
  let r (i : I) : disk p := ⟨U i,t i⟩
  apply Count.capacityTest (fun i => lowTest (by omega) (l i) (r i) (e i) (a i))
  · intro i j f g
    obtain ⟨c,_⟩ := localField p big
    have b : Hit n (X j+(X i-X j)) (U j+(U i-U j)) := by
      rw [add_sub_cancel,add_sub_cancel]; exact a i
    obtain ⟨h,k⟩ := unitUnique c (e j).le (t j) (unitContact (by omega) two (a j) (e j))
      (a j) b ((redEq (l i) (l j)).mp f) ((redEq (r i) (r j)).mp g)
    exact d i j (sub_eq_zero.mp h) (sub_eq_zero.mp k)
  · exact fun j lo hi => redUnit lo (hi.trans_lt (Nat.mod_lt n hp.out.pos))

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u v : PadicAlgCl p}

lemma unrestrictedPower (large : 5 ≤ p) {d : Cp} (bad : ‖d‖^(p-2) < ‖(p:Cp)‖)
    (j : ℕ) (lo : 2 ≤ j) : ‖d‖^(j-1) < ‖fac Cp j‖ := by
  have lt : ‖d‖ < 1 := lt_of_not_ge fun e =>
    (bad.trans (normP p)).not_ge (one_le_pow₀ e)
  by_cases z : j < p
  · rw [fac,nlt z]
    exact pow_lt_one₀ (norm_nonneg _) lt (by omega)
  let v := j.factorial.factorization p
  have h : (p-1)*v ≤ j := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_right (p-1)
      (Nat.factorization_factorial_le_div_pred hp.out j)).trans (Nat.div_mul_le_self j (p-1))
  have e : ‖fac Cp j‖ = ‖(p:Cp)‖ ^ v := by
    have l := Nat.ordProj_mul_ordCompl_eq_self j.factorial p
    have f := congrArg (fun i : ℕ => (i:Cp)) l
    change (((p ^ v) * ordCompl[p] j.factorial : ℕ):Cp) = fac Cp j at f
    rw [← f,Nat.cast_mul,Nat.cast_pow,norm_mul,norm_pow,primeUnit p
      (Nat.not_dvd_ordCompl hp.out (Nat.factorial_ne_zero j)),mul_one]
  rw [e]
  by_cases b : v=0
  · rw [b,pow_zero]
    exact pow_lt_one₀ (norm_nonneg _) lt (by omega)
  have r : (p-2)*v ≤ j-1 := by
    rw [show p-1=p-2+1 by omega,add_mul,one_mul] at h
    omega
  apply lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) lt.le r)
  rw [pow_mul]
  exact pow_lt_pow_left₀ bad (by positivity) b

/-- L11's strict translation argument with the new factorial bound. -/
theorem allGap (large : 5 ≤ p) (a : Hit (n+2) x u) (b : Hit (n+2) y u) (ne : x ≠ y) :
    ‖(p:Cp)‖ ≤ ‖x-y‖^(p-2) := by
  rw [norm_sub_rev]
  by_contra! bad
  let d := y-x
  have pos : 0 < ‖d‖ := norm_pos_iff.mpr (sub_ne_zero.mpr ne.symm)
  have mx := hMax a (integralHit a).1 (integralHit a).2
  have big : 0 < ‖H x u n‖ := by
    have e := mx 0 (by omega)
    rw [hZero,norm_one] at e
    exact zero_lt_one.trans_le e
  let F (i : ℕ) := d^i / fac Cp i * H x u (n+1-i)
  have rem : ‖∑ i ∈ Finset.range n, F (i+2)‖ < ‖d * H x u n‖ := by
    rw [norm_mul]
    apply sumStrict (mul_pos pos big)
    intro i hi'
    have l := Finset.mem_range.mp hi'
    have e : ‖d‖^(i+1) < ‖fac Cp (i+2)‖ :=
      unrestrictedPower large bad (i+2) (by omega)
    have sm : ‖d^(i+2)/fac Cp (i+2)‖ < ‖d‖ := by
      rw [norm_div,norm_pow,div_lt_iff₀ (norm_pos_iff.mpr (facNe _)),pow_succ' _ (i+1)]
      exact mul_lt_mul_of_pos_left e pos
    rw [show F (i+2) = _ from rfl,norm_mul]
    exact (mul_le_mul_of_nonneg_left (mx _ (by omega)) (norm_nonneg _)).trans_lt
      (mul_lt_mul_of_pos_right sm big)
  have t : (∑ i ∈ Finset.range (n+1+1), F i) = 0 := by
    change (∑ i ∈ Finset.range (n+1+1), d^i / fac Cp i * H x u (n+1-i)) = 0
    rw [← translated,show x+d=y by unfold d; ring]
    exact (ends b).1
  have f0 : F 0 = 0 := by simp [F,(ends a).1]
  have f1 : F 1 = d * H x u n := by simp [F,fac]
  rw [Finset.sum_range_succ',Finset.sum_range_succ',f0,add_zero,f1] at t
  have eq : (∑ i ∈ Finset.range n, F (i+2)) = -(d * H x u n) := eq_neg_of_add_eq_zero_left t
  rw [eq,norm_neg] at rem
  exact lt_irrefl _ rem


end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ

theorem carry {E F : Type*} [Field E] [Field F] (f : E →+* F)
    {x y u : E} (h : PairData n x y u) : PairData n (f x) (f y) (f u) := by
  have t (z : E) (e : Place.Contact n z u) : Place.Contact n (f z) (f u) := by
    rw [contactTest,testMap,map_eq_zero_iff f f.injective,map_eq_zero_iff f f.injective]
    exact (contactTest _ _ _).mp e
  exact ⟨t x h.a,t y h.b,f.injective.ne h.ne,
    (map_ne_zero_iff _ f.injective).mpr h.nx,(map_ne_zero_iff _ f.injective).mpr h.ny,
    (map_ne_zero_iff _ f.injective).mpr h.nu⟩

def Bad (n : ℕ) := {z : A × A // ∃ y, PairData n z.1 y z.2}

def loc (i : Bad n) : A := i.val.1
def ht (i : Bad n) : A := i.val.2
theorem existsPair (i : Bad n) : ∃ y, PairData n (loc i) y (ht i) := i.property
theorem locContact (i : Bad n) : Place.Contact n (loc i) (ht i) :=
  (existsPair i).choose_spec.a

lemma apart : Count.Apart (loc (n:=n)) ht := fun _ _ f g => Subtype.ext (Prod.ext f g)

instance finiteBad (n : ℕ) : Finite (Bad n) := by
  by_contra h
  let _ : Infinite (Bad n) := ⟨h⟩
  obtain ⟨s,e⟩ := Infinite.exists_subset_card_eq (Bad n) (n.choose 2+1)
  have d : Count.Apart (fun i : s => loc i.val) (fun i : s => ht i.val) :=
    fun _ _ f g => Subtype.ext (apart _ _ f g)
  have a := Count.capacityTest (fun i : s => (contactTest _ _ _).mp (locContact i.val)) d
    (fun j l _ => Nat.cast_ne_zero.mpr (by omega))
  rw [Fintype.card_coe,e] at a
  omega

instance fintypeBad (n : ℕ) : Fintype (Bad n) := Fintype.ofFinite _

def size (n : ℕ) := Fintype.card (Bad n)

theorem allConjugates (i : Bad n) :
    (minpoly ℚ (loc i)).natDegree ≤ size n := by
  let P := minpoly ℚ (loc i)
  have hi : IsIntegral ℚ (loc i) := Algebra.IsIntegral.isIntegral _
  have ss : P.Separable := PerfectField.separable_of_irreducible (minpoly.irreducible hi)
  have h : (P.aroots A).toFinset ⊆ univ.image (loc (n:=n)) := by
    intro z e
    have g := (isConjRoot_iff_mem_minpoly_aroots hi).mpr (Multiset.mem_toFinset.mp e)
    obtain ⟨σ,t⟩ := g.symm.exists_algEquiv
    obtain ⟨y,d⟩ := existsPair i
    have c := carry σ.toAlgHom.toRingHom d
    exact mem_image.mpr ⟨⟨(σ (loc i),σ (ht i)),σ y,c⟩,mem_univ _,t⟩
  have l := (card_le_card h).trans card_image_le
  rw [Multiset.toFinset_card_of_nodup (Polynomial.nodup_roots ss.map),
      IsAlgClosed.card_aroots_eq_natDegree,card_univ] at l
  exact l

end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

open Polynomial
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p

lemma tied (s : Finset ℕ) (F : ℕ → Cp) (t : ∑ i ∈ s, F i = 0)
    (pos : ∃ i ∈ s, 0 < ‖F i‖) : ∃ i ∈ s, ∃ j ∈ s, i < j ∧ ‖F i‖ = ‖F j‖ ∧ 0 < ‖F i‖ := by
  obtain ⟨k,hk,b⟩ := pos
  obtain ⟨i,hi,m⟩ := exists_max_image s (fun j => ‖F j‖) ⟨k,hk⟩
  have w := b.trans_le (m k hk)
  by_cases e : ∀ j ∈ s.erase i, ‖F j‖ < ‖F i‖
  · have a := sumStrict w _ _ e
    rw [← add_sum_erase _ F hi] at t
    rw [eq_neg_of_add_eq_zero_right t,norm_neg] at a
    exact (lt_irrefl _ a).elim
  push Not at e
  obtain ⟨j,hj,g⟩ := e
  obtain ⟨d,h⟩ := mem_erase.mp hj
  have eq := le_antisymm g (m j h)
  exact d.lt_or_gt.elim (fun l => ⟨j,h,i,hi,l,eq.symm,w.trans_le g⟩)
    (fun l => ⟨i,hi,j,h,l,eq,w⟩)

theorem newton {P : ℚ[X]} {x : Cp} (hP : P.Monic) (hx : x ≠ 0)
    (small : ‖x‖ < 1) (root : aeval x P = 0) :
    ‖x‖ ^ P.natDegree ≤ ‖(p:Cp)‖ := by
  let f := algebraMap ℚ Cp
  let F (i : ℕ) := f (P.coeff i) * x^i
  rw [aeval_def,eval₂_eq_sum_range] at root
  have h : 0 < ‖F P.natDegree‖ := by
    unfold F
    rw [hP.coeff_natDegree,map_one,one_mul]
    exact norm_pos_iff.mpr (pow_ne_zero _ hx)
  obtain ⟨i,_,j,hj,l,e,r⟩ := tied _ F root ⟨_,mem_range.mpr (Nat.lt_succ_self _),h⟩
  have d := mem_range.mp hj
  have b : f (P.coeff j) ≠ 0 := fun z => by
    rw [e] at r
    unfold F at r
    rw [z,zero_mul,norm_zero] at r
    exact lt_irrefl _ r
  have eq : ‖x‖ ^ (j-i) = ‖f (P.coeff i / P.coeff j)‖ := by
    rw [map_div₀,norm_div,eq_div_iff (norm_ne_zero_iff.mpr b)]
    apply mul_right_cancel₀ (pow_ne_zero i (norm_ne_zero_iff.mpr hx))
    simp only [F,norm_mul,norm_pow] at e
    rw [e,mul_right_comm,← pow_add,Nat.sub_add_cancel l.le,mul_comm]
  apply (pow_le_pow_of_le_one (norm_nonneg _) small.le (show j-i ≤ P.natDegree by omega)).trans
  have a := pow_lt_one₀ (norm_nonneg _) small (show j-i ≠ 0 by omega)
  rw [eq] at a ⊢
  apply baseGap p _ _ a
  exact RingHom.mem_fieldRange.mpr ⟨((P.coeff i/P.coeff j:ℚ):ℚ_[p]),by simp [f]⟩


end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p

open Frontier LiftBridge

theorem strictSmall (f : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) (i : Bad n) (thin : size n+2 < p) (e : ‖(f (loc i) : Cp)‖ < 1) :
    ‖(f (loc i) : Cp)‖ ^ (p-2) < ‖(p:Cp)‖ := by
  have ne := f.injective.ne (existsPair i).choose_spec.nx
  rw [map_zero] at ne
  have h : Polynomial.aeval (f (loc i)) (minpoly ℚ (loc i)) = 0 := by
    rw [Polynomial.aeval_algHom_apply,minpoly.aeval,map_zero]
  have a := newton (minpoly.monic (Algebra.IsIntegral.isIntegral (R:=ℚ) (loc i))) ne e h
  have d := allConjugates i
  apply lt_of_lt_of_le _ a
  apply lt_of_le_of_lt (pow_le_pow_of_le_one (norm_nonneg _) e.le
    (show (minpoly ℚ (loc i)).natDegree+1 ≤ p-2 by omega))
  rw [pow_succ]
  exact mul_lt_of_lt_one_right (pow_pos (norm_pos_iff.mpr ne) _) e

def Useful (n p : ℕ) := (n/p=1 ∧ ¬p ∣ 12*(n%p)+1) ∨ size n + 2 < p

lemma separate (f : AlgebraicClosure ℚ →ₐ[ℚ] PadicAlgCl p) (big : 41 ≤ p) (two : 2 ≤ n) (g : Useful n p) (i j : Bad n)
    (e : ht i = ht j) (a : ‖(f (loc i) : Cp)‖ < 1) (b : ‖(f (loc j) : Cp)‖ < 1) : i=j := by
  by_contra ij
  have ne := f.injective.ne (fun m => ij (apart i j m e))
  have hi : Hit n (f (loc i)) (f (ht i)) := (transport f.toRingHom).mp (locContact i)
  have hj : Hit n (f (loc j)) (f (ht i)) := by
    rw [e]; exact (transport f.toRingHom).mp (locContact j)
  rcases g with ⟨l,r⟩|thin
  · obtain ⟨c,cp,cov,cube⟩ := localField p big
    exact noMerger (n:=n) cov (by rwa [cp]) (by rwa [cp]) (by rwa [cp]) hi hj ne a b
  have t := allGap (p:=p) (n:=n-2) (x:=f (loc i)) (y:=f (loc j)) (u:=f (ht i))
    (by omega) (by rwa [Nat.sub_add_cancel two]) (by rwa [Nat.sub_add_cancel two]) ne
  rw [sub_eq_add_neg] at t
  have h := t.trans (pow_le_pow_left₀ (norm_nonneg _) (IsUltrametricDist.norm_add_le_max _ _) _)
  rw [norm_neg] at h
  rcases le_total ‖(f (loc i) : Cp)‖ ‖(f (loc j) : Cp)‖ with v|v
  · rw [max_eq_right v] at h; exact (strictSmall f j thin b).not_ge h
  rw [max_eq_left v] at h
  exact (strictSmall f i thin a).not_ge h


end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p

open Frontier LiftBridge

theorem mate (i : Bad n) : ∃ j : Bad n, ht i = ht j ∧ i ≠ j := by
  obtain ⟨y,d⟩ := existsPair i
  have t : PairData n y (loc i) (ht i) := ⟨d.b,d.a,d.ne.symm,d.ny,d.nx,d.nu⟩
  exact ⟨⟨(y,ht i),loc i,t⟩,rfl,fun e => d.ne (congrArg loc e)⟩

theorem countUnits (P : Bad n → Prop)
    (u : ∀ i j, ht i = ht j → ¬P i → ¬P j → i=j) :
    size n ≤ 2 * Fintype.card {i // P i} := by
  have e (i : Bad n) : ∃ j : {i // P i}, ht i = ht j.val ∧ (P i → i = j.val) := by
    by_cases v : P i
    · exact ⟨⟨i,v⟩,rfl,fun _ => rfl⟩
    obtain ⟨j,h,ne⟩ := mate i
    exact ⟨⟨j,by_contra fun s => ne (u i j h v s)⟩,h,fun d => (v d).elim⟩
  choose a h w using e
  let m (i : Bad n) := (decide (P i), a i)
  have inj : Function.Injective m := by
    intro i j eq
    have t : a i = a j := congrArg Prod.snd eq
    have r : decide (P i) = decide (P j) := congrArg Prod.fst eq
    by_cases b : P i
    · have d : P j := of_decide_eq_true (r.symm.trans (decide_eq_true b))
      rw [w i b,w j d,t]
    have d : ¬ P j := fun k => b (of_decide_eq_true (r.trans (decide_eq_true k)))
    exact u i j ((h i).trans (by rw [t,← h j])) b d
  have t := Fintype.card_le_of_injective _ inj
  rwa [Fintype.card_prod,Fintype.card_bool] at t

theorem reduction (big : 41 ≤ p) (two : 2 ≤ n) (g : Useful n p) :
    size n ≤ 2 * (n%p).choose 2 ∧ (n%p ≤ 2 → size n=0) := by
  let f : A →ₐ[ℚ] Cp := IsAlgClosed.lift
  let x (i : Bad n) : Cp := f (loc i)
  let u (i : Bad n) : Cp := f (ht i)
  have a (i) : Hit n (x i) (u i) := (transport f.toRingHom).mp (locContact i)
  have b (i) := integralHit (n:=n-2) (x:=x i) (u:=u i) (by rw [Nat.sub_add_cancel two]; exact a i)
  let P (i : Bad n) := ‖x i‖=1
  have t := countUnits P (fun i j d h k => separate f big two g i j d
    (lt_of_le_of_ne (b i).1 h) (lt_of_le_of_ne (b j).1 k))
  have q := unitCapacity big two (fun i : {i // P i} => x i.val) (fun i => u i.val)
    (fun i => i.property) (fun i => a i.val)
    (fun i j e l => Subtype.ext (apart _ _ (f.injective e) (f.injective l)))
  refine ⟨t.trans (Nat.mul_le_mul_left 2 q),fun last => ?_⟩
  by_cases z : n%p < 2
  · rw [Nat.choose_eq_zero_of_lt z] at q
    omega
  have empty : IsEmpty {i // P i} := by
    constructor
    rintro ⟨i,h⟩
    let X : disk p := ⟨x i,(b i).1⟩
    let U : disk p := ⟨u i,(b i).2⟩
    have e := lowTest (by omega) X U h (a i)
    rw [show n%p=2 by omega] at e
    have nz := redUnit (p:=p) (j:=2) (by decide) (by omega)
    have zero : reduce p X = 0 := (mul_eq_zero.mp e.2).resolve_left nz
    exact (show ‖x i‖ = 1 from h).not_lt (Ideal.Quotient.eq_zero_iff_mem.mp zero)
  rw [Fintype.card_eq_zero] at t
  omega


end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

/-- Distance d is an upper bound, not necessarily the remainder. -/
inductive Trail (n : ℕ) : ℕ → Prop
| start {p d : ℕ} (pr : p.Prime) (big : 41 ≤ p) (block : n/p=1)
    (avoid : ¬p ∣ 12*(n%p)+1) (rem : n%p ≤ d) : Trail n d
| advance {p d r : ℕ} (prev : Trail n d) (pr : p.Prime) (big : 41 ≤ p)
    (lt : d*(d-1)+2 < p) (rem : n%p ≤ r) : Trail n r

theorem boundTrail (two : 2 ≤ n) {d : ℕ} (walk : Trail n d) :
    size n ≤ d*(d-1) ∧ (d ≤ 2 → size n = 0) := by
  have step (p r : ℕ) (pr : p.Prime) (big : 41 ≤ p) (g : Useful n p) (h : n%p ≤ r) :
      size n ≤ r*(r-1) ∧ (r ≤ 2 → size n = 0) := by
    let _ : Fact p.Prime := ⟨pr⟩
    obtain ⟨t,l⟩ := reduction big two g
    rw [Nat.choose_two_right] at t
    have u := Nat.mul_le_mul h (Nat.sub_le_sub_right h 1)
    exact ⟨by omega,fun b => l (h.trans b)⟩
  induction walk with
  | start pr big q a rem => exact step _ _ pr big (.inl ⟨q,a⟩) rem
  | advance prev pr big lt rem ih =>
    exact step _ _ pr big (.inr (lt_of_le_of_lt (Nat.add_le_add_right ih.1 _) lt)) rem

def Window (n d : ℕ) := ∃ p : ℕ, p.Prime ∧ n/p=1 ∧ n%p ≤ d

def Offset (n y d : ℕ) := ∃ p : ℕ, p.Prime ∧ y < p ∧ n%p ≤ d

lemma initial {d : ℕ} (hn : 720752 ≤ n) (small : d ≤ 381) (w : Window n d) : Trail n d := by
  obtain ⟨p,pr,t,h⟩ := w
  have b := Nat.mod_add_div n p
  rw [t,mul_one] at b
  exact .start pr (by omega) t (fun e => by have := Nat.le_of_dvd (by omega) e; omega) h

lemma extend {d y r : ℕ} (a : Trail n d) (o : Offset n y r)
    (l : 40 ≤ y) (b : d*(d-1)+2 ≤ y) : Trail n r := by
  obtain ⟨p,pr,g,e⟩ := o
  exact .advance a pr (by omega) (b.trans_lt g) e

def Middle (n : ℕ) := Window n 281 ∧ Offset n 100000 42 ∧ Offset n 4096 15 ∧
  Offset n 512 6 ∧ Offset n 40 2
def Last (n : ℕ) := Window n 381 ∧ Offset n 145000 22 ∧ Offset n 4096 9 ∧ Offset n 74 2

theorem middleTrail (hn : 720752 ≤ n) (h : Middle n) : Trail n 2 := by
  obtain ⟨w,a,b,c,d⟩ := h
  have s := initial hn (by decide) w
  have t := extend s a (by decide) (by decide)
  have u := extend t b (by decide) (by decide)
  have v := extend u c (by decide) (by decide)
  exact extend v d (by decide) (by decide)

theorem lastTrail (hn : 720752 ≤ n) (h : Last n) : Trail n 2 := by
  obtain ⟨w,a,b,c⟩ := h
  have s := initial hn (by decide) w
  have t := extend s a (by decide) (by decide)
  have u := extend t b (by decide) (by decide)
  exact extend u c (by decide) (by decide)


end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u : PadicAlgCl p}


theorem modelValue (x u : disk p) (n : ℕ) :
    (model x u n).val = value n x.val u.val := by
  change (disk p).subtype (model x u n) = _
  rw [modelMap,← modelEval]
  exact mapped (RingHom.id Cp) x.val u.val _

lemma diskUnit (z : disk p) : reduce p z ≠ 0 ↔ ‖z.val‖ = 1 := by
  rw [ne_eq,reduce,Ideal.Quotient.eq_zero_iff_mem]
  change ¬‖z.val‖ < 1 ↔ _
  exact ⟨fun h => le_antisymm z.property (le_of_not_gt h),fun h => h.not_lt⟩

def SimpleRow (p n : ℕ) [Fact p.Prime] : Prop :=
  ∀ a b w : Res p, test n a w → test n b w → a = b

lemma simpleContact (big : 41 ≤ p) (two : 2 ≤ n) (a : Hit n x u) (b : Hit n y u)
    (j : ‖curvature n x u‖ = 1) (d : ‖x-y‖ < 1) : x=y := by
  obtain ⟨c,_⟩ := localField p big
  obtain ⟨hx,hu⟩ := integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])
  have e : Hit n (x+(y-x)) (u+0) := by rw [add_sub_cancel,add_zero]; exact b
  have r := unitUnique c hx hu j a e (by rwa [norm_sub_rev]) (by simp)
  exact (sub_eq_zero.mp r.1).symm

lemma directTest (X U : disk p) (a : Hit n X.val U.val) :
    test n (reduce p X) (reduce p U) := by
  rw [testMap]
  have h : model X U n = 0 := Subtype.ext ((modelValue X U n).trans a.1)
  have t : (n:disk p)*model X U (n-1) = 0 := by
    apply Subtype.ext
    change (disk p).subtype ((n:disk p)*model X U (n-1)) = 0
    rw [map_mul,map_natCast]
    change (n:Cp)*(model X U (n-1)).val=0
    rw [modelValue]
    exact a.2
  simp only [t,h,map_zero,and_self]

theorem direct (big : 41 ≤ p) (two : 2 ≤ n) (gt : n < p) (row : SimpleRow p n)
    (a : Hit n x u) (b : Hit n y u) : x=y := by
  obtain ⟨hx,hu⟩ := integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])
  have hy := (integralHit (n:=n-2) (x:=y) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  let X : disk p := ⟨x,hx⟩
  let Y : disk p := ⟨y,hy⟩
  let U : disk p := ⟨u,hu⟩
  have e := row (reduce p X) (reduce p Y) (reduce p U) (directTest X U a) (directTest Y U b)
  refine simpleContact big two a b ?_ ((redEq X Y).mp e)
  have r := jetLower two a
  rw [nlt gt] at r
  exact le_antisymm (wholeAt hx hu n).2.2 r

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u : PadicAlgCl p}


open Polynomial

def Divide (p n : ℕ) (G : ℤ[X]) := model (0:ℤ[X]) X n = (p:ℤ[X])*G

def SecondDigit (p n : ℕ) [Fact p.Prime] : Prop :=
  ∃ G H J : ℤ[X], Divide p n G ∧ Divide p (n-1) H ∧ Divide p (n-2) J ∧
    ∀ w : Res p, w ≠ 0 →
      G.eval₂ (Int.castRingHom (Res p)) w = 0 →
      H.eval₂ (Int.castRingHom (Res p)) w ≠ 0

def atDisk (U : disk p) : ℤ[X] →+* disk p :=
  eval₂RingHom (Int.castRingHom (disk p)) U

lemma divideValue (U : disk p) {G : ℤ[X]} (d : Divide p n G) :
    value n 0 U.val = (p:Cp)*(atDisk U G).val := by
  have h := congrArg (atDisk U) d
  have f : atDisk U X = U := by simp [atDisk]
  rw [modelMap,map_zero,f,map_mul,map_natCast] at h
  have a := modelValue (0:disk p) U n
  rw [h] at a
  exact a.symm.trans (by
    change (disk p).subtype ((p:disk p)*atDisk U G) = _
    rw [map_mul,map_natCast];rfl)

lemma toResidue (U : disk p) {G : ℤ[X]} (d : Divide p n G)
    (s : ‖value n 0 U.val‖ < ‖(p:Cp)‖) :
    G.eval₂ (Int.castRingHom (Res p)) (reduce p U) = 0 := by
  rw [divideValue U d,norm_mul] at s
  have t : ‖(atDisk U G).val‖ < 1 :=
    lt_of_mul_lt_mul_left (by rwa [mul_one]) (norm_nonneg (p:Cp))
  have w : reduce p (atDisk U G) = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr t
  change reduce p (G.eval₂ (Int.castRingHom (disk p)) U) = 0 at w
  rw [hom_eval₂] at w
  have e : (reduce p).comp (Int.castRingHom (disk p)) = Int.castRingHom (Res p) :=
    Subsingleton.elim _ _
  rwa [e] at w

lemma lastLow (U : disk p) {G : ℤ[X]} (d : Divide p (n-2) G) :
    ‖curvature n 0 U.val‖ ≤ ‖(p:Cp)‖ := by
  unfold curvature LiftBridge.slope
  rw [Nat.sub_sub]
  change ‖(n:Cp)*(((n-1:ℕ):Cp)*value (n-2) 0 U.val)‖ ≤ _
  rw [divideValue U d]
  refine leftBound (IsUltrametricDist.norm_natCast_le_one _ _) ?_
  exact leftBound (IsUltrametricDist.norm_natCast_le_one _ _)
    (show ‖(p:Cp)*(atDisk U G).val‖ ≤ ‖(p:Cp)‖ by
      rw [norm_mul];exact mul_le_of_le_one_right (norm_nonneg _) (atDisk U G).property)

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u : PadicAlgCl p}


lemma digitBound {v c t : Cp} {R : ℝ} (b : ‖0-v-c*t‖ ≤ R^2)
    (a : ‖c‖ ≤ R) (e : ‖t‖ ≤ R) : ‖v‖ ≤ R^2 := by
  have w := addBound b (show ‖c*t‖ ≤ R^2 by rw [sq]; exact times a e)
  rwa [sub_add_cancel,zero_sub,norm_neg] at w

theorem digitImpossible (big : 41 ≤ p) (nd : ¬p ∣ n) (test2 : SecondDigit p n)
    (U : disk p) (unit : ‖U.val‖ = 1) (a : Hit n y U.val)
    (s : ‖y‖ ≤ ‖(p:Cp)‖) : False := by
  obtain ⟨G,H,J,d,e,f,z⟩ := test2
  obtain ⟨c,_⟩ := localField p big
  let R := ‖(p:Cp)‖
  have sm := normP p
  have q : R^2 < R := by
    rw [sq]
    exact mul_lt_of_lt_one_right (norm_pos_iff.mpr (Nat.cast_ne_zero.mpr hp.out.ne_zero)) sm
  have r : Increment 0 U.val y 0 R (R^2) :=
    ⟨by simp,unit.le,s,by rw [norm_zero]; exact norm_nonneg _,by rw [norm_zero]; exact sq_nonneg _,le_rfl,sm.le⟩
  have t := r.slopeTaylor (c:=c) n
  rw [zero_add,add_zero,a.2] at t
  have w := digitBound t (lastLow U f) s
  have l := r.linear (c:=c) n (r.taylor (c:=c) n)
  rw [zero_add,add_zero,a.1] at l
  have j := digitBound l (w.trans q.le) s
  apply z _ ((diskUnit U).mpr unit) (toResidue U d (j.trans_lt q))
  apply toResidue U e
  unfold LiftBridge.slope at w
  rw [norm_mul,primeUnit p nd,one_mul] at w
  exact w.trans_lt q

theorem mixedGap (big : 41 ≤ p) (two : 2 ≤ n) (one : n/p=1)
    (a : Hit n x u) (b : Hit n y u) (hx : ‖x‖ = 1) (hy : ‖y‖ < 1) (hu : ‖u‖ = 1) :
    ‖y‖ ≤ ‖(p:Cp)‖ := by
  apply inertiaStep y hy
  intro σ s
  have moved := moveHit b σ
  rw [fixedHeat big two a hx σ s] at moved
  obtain ⟨c,l,cov,f⟩ := localField p big
  by_contra ne
  exact Hermite.noUnit c cov (by rwa [l]) (by rw [l,one]) (by rw [l,one];omega)
    moved b ne (by rwa [iso]) hy hu

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Frontier
open Global Place LiftBridge Lift Poles Contact Pivot Block Finset
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p
variable {n : ℕ} {x y u : PadicAlgCl p}


structure Rescue (p n : ℕ) [Fact p.Prime] : Prop where
  big : 41 ≤ p
  one : n/p=1
  first : ¬p ∣ 12*(n%p)+1
  nd : ¬p ∣ n
  row : SimpleRow p (n%p)
  origin : ∀ z : Res p, test (n%p) z 0 → z=0
  digit : SecondDigit p n

theorem unitSide (r : Rescue p n) (two : 2 ≤ n) (a : Hit n x u) (b : Hit n y u)
    (hx : ‖x‖ = 1) : x=y := by
  have big := r.big
  have hu := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])).2
  have hy := (integralHit (n:=n-2) (x:=y) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  let X : disk p := ⟨x,hx.le⟩
  let Y : disk p := ⟨y,hy⟩
  let U : disk p := ⟨u,hu⟩
  have h := lowTest (by omega) X U hx a
  rcases hy.eq_or_lt with k|k
  · have eq := r.row _ _ _ h (lowTest (by omega) Y U k b)
    exact simpleContact big two a b (unitContact (by omega) two a hx) ((redEq X Y).mp eq)
  have t : reduce p U ≠ 0 := by
    intro e
    rw [e] at h
    exact ((diskUnit X).mpr hx) (r.origin _ h)
  have s : ‖u‖ = 1 := (diskUnit U).mp t
  exact (digitImpossible big r.nd r.digit U s b (mixedGap big two r.one a b hx k s)).elim

theorem rescue (r : Rescue p n) (two : 2 ≤ n)
    (a : Hit n x u) (b : Hit n y u) : x=y := by
  have hx := (integralHit (n:=n-2) (x:=x) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  have hy := (integralHit (n:=n-2) (x:=y) (u:=u) (by rwa [Nat.sub_add_cancel two])).1
  rcases hx.eq_or_lt with l|l
  · exact unitSide r two a b l
  rcases hy.eq_or_lt with t|t
  · exact (unitSide r two b a t).symm
  obtain ⟨c,e,cov,cube⟩ := localField p r.big
  by_contra ne
  exact noMerger (n:=n) cov (by rwa [e]) (by rw [e];exact r.one)
    (by rw [e];exact r.first) a b ne l t

end CubicHeat.Frontier
end
end
section

noncomputable section
namespace CubicHeat.Orbit
open Global Place Finset
open scoped Classical
variable {n : ℕ}

attribute [local instance 2000] AlgebraicClosure.instAlgebra
local notation "A" => AlgebraicClosure ℚ
variable {p : ℕ} [hp : Fact p.Prime]
local notation "Cp" => PadicAlgCl p

open Frontier LiftBridge

/-- Three different certificates. All algebraic tests here are in reduction,
    not assertions about the characteristic-zero heat discriminant. -/
def VerifiedRow (n : ℕ) : Prop :=
  Trail n 2 ∨ ∃ (p : ℕ) (_ : Fact p.Prime), (41 ≤ p ∧ n < p ∧ SimpleRow p n) ∨ Rescue p n

structure FiniteInputs : Prop where
  initialRows : ∀ n : ℕ, 2 ≤ n → n ≤ 720751 → VerifiedRow n
  middle : ∀ n : ℕ, 720752 ≤ n → n ≤ 1000000000 → Middle n
  last : ∀ n : ℕ, 1000000001 ≤ n → n ≤ 10726905040 → Last n

theorem row (h : FiniteInputs) (two : 2 ≤ n) (stop : n ≤ 10726905040) : VerifiedRow n := by
  by_cases a : n ≤ 720751
  · exact h.initialRows n two a
  by_cases b : n ≤ 1000000000
  · exact .inl (middleTrail (by omega) (h.middle n (by omega) b))
  exact .inl (lastTrail (by omega) (h.last n (by omega) stop))

theorem checked (two : 2 ≤ n) (h : VerifiedRow n) : IsEmpty (Bad n) := by
  rcases h with t|⟨q,pr,h⟩
  · exact Fintype.card_eq_zero_iff.mp ((boundTrail two t).2 le_rfl)
  let _ : Fact q.Prime := pr
  let f : A →ₐ[ℚ] PadicAlgCl q := IsAlgClosed.lift
  constructor
  intro i
  obtain ⟨y,d⟩ := existsPair i
  have a : Hit n (f (loc i)) (f (ht i)) := (transport f.toRingHom).mp d.a
  have b : Hit n (f y) (f (ht i)) := (transport f.toRingHom).mp d.b
  apply f.injective.ne d.ne
  rcases h with ⟨big,gt,r⟩|r
  · exact direct big two gt r a b
  exact rescue r two a b

universe v

theorem finiteExclusion (two : 2 ≤ n) (h : VerifiedRow n) : Exclusion.{v} n := by
  intro F _ _ _ x y u d
  let f : F →ₐ[ℚ] A := IsAlgClosed.lift
  have c := carry f.toRingHom d
  exact (checked two h).false ⟨(f x,f u),f y,c⟩

theorem fullExclusion (two : 2 ≤ n) (h : FiniteInputs) : Exclusion.{v} n := by
  by_cases endpt : n ≤ 10726905040
  · exact finiteExclusion two (row h two endpt)
  exact fun _ _ _ _ _ _ _ a => noPair (by omega) a


end CubicHeat.Orbit
end
end
section

noncomputable section
namespace CubicHeat.Finish
open CubicAppell CubicAppell.Multiplicity CubicAppell.Census
open Global Orbit

/-- Includes the spatial origin and heat zero, without dividing by them. -/
theorem ofExclusion {n : ℕ} (exclude : Exclusion.{0} n) : Squarefree (heatD n) := by
  apply (discrCriterion n).mpr
  intro q x y a b
  by_contra ne
  obtain ⟨_,hx,hy,hq⟩ := offAxes a b ne
  obtain ⟨t,e⟩ := IsAlgClosed.exists_pow_nat_eq (4:ℂ) (show 0 < 3 by decide)
  have ht : t ≠ 0 := fun s => by simp [s] at e
  exact descend exclude (x:=t*x) (y:=t*y) (u:=2*t^2*q)
    ⟨(transportContact e x q n).mpr a,(transportContact e y q n).mpr b,
      mul_right_injective₀ ht |>.ne ne,mul_ne_zero ht hx,mul_ne_zero ht hy,
      mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ht)) hq⟩

theorem finiteRow {n : ℕ} (two : 2 ≤ n) (r : VerifiedRow n) :
    Squarefree (heatD n) := ofExclusion (finiteExclusion two r)

/-- The finite arithmetic inputs are explicit. This is not an unconditional
    Lean proof that the external sieve and modular tests are correct. -/
theorem allHeat (h : FiniteInputs) (n : ℕ) : Squarefree (heatD n) := by
  by_cases small : n < 2
  · exact (discrCriterion n).mpr (tiny small)
  exact ofExclusion (fullExclusion (by omega) h)

theorem allNormalized (h : FiniteInputs) (n : ℕ) :
    Squarefree (normalizedD n) := (normalizedIff n).mpr (allHeat h n)

theorem allUnique (h : FiniteInputs) (n : ℕ) (q : ℂ) :
    UniqueAt n q := (discrCriterion n).mp (allHeat h n) q

end CubicHeat.Finish
end
end

#print axioms CubicHeat.Finish.areaLeft
#print axioms CubicHeat.Finish.areaRight
#print axioms CubicHeat.Finish.areaScale
#print axioms CubicHeat.Finish.areaSelf
#print axioms CubicHeat.Finish.initial
#print axioms CubicHeat.Finish.propagate
#print axioms CubicHeat.Finish.forced
#print axioms CubicHeat.Finish.zeroStep
#print axioms CubicHeat.Finish.chain
#print axioms CubicHeat.Finish.originCube
#print axioms CubicHeat.Finish.rotateEval
#print axioms CubicHeat.Finish.rotateContact
#print axioms CubicHeat.Finish.rotateHeat
#print axioms CubicHeat.Finish.realCubeUnique
#print axioms CubicHeat.Finish.discrCriterion
#print axioms CubicHeat.Finish.tiny
#print axioms CubicHeat.Finish.offAxes
#print axioms CubicHeat.Finish.axes
#print axioms CubicHeat.Finish.normalizedEval
#print axioms CubicHeat.Finish.scalePull
#print axioms CubicHeat.Finish.heatScale
#print axioms CubicHeat.Finish.normalizedIff
#print axioms CubicHeat.Finish.modelQ
#print axioms CubicHeat.Finish.evalDiscr
#print axioms CubicHeat.Finish.spatialScale
#print axioms CubicHeat.Finish.transportContact
#print axioms CubicHeat.Finish.upperHeat
#print axioms CubicHeat.Finish.upperNormalized
#print axioms CubicHeat.Frontier.fourthCold
#print axioms CubicHeat.Frontier.sumCold
#print axioms CubicHeat.Frontier.prepared
#print axioms CubicHeat.Frontier.coldSeparate
#print axioms CubicHeat.Frontier.firstSeparate
#print axioms CubicHeat.Frontier.noMerger
#print axioms CubicHeat.Count.recurrence
#print axioms CubicHeat.Count.block
#print axioms CubicHeat.Count.shiftX
#print axioms CubicHeat.Count.shiftU
#print axioms CubicHeat.Count.generators
#print axioms CubicHeat.Count.separate
#print axioms CubicHeat.Count.capacity
#print axioms CubicHeat.Count.capacityTest
#print axioms CubicHeat.Frontier.redEq
#print axioms CubicHeat.Frontier.redUnit
#print axioms CubicHeat.Frontier.remainder
#print axioms CubicHeat.Frontier.lowTest
#print axioms CubicHeat.Frontier.unitCapacity
#print axioms CubicHeat.Frontier.unrestrictedPower
#print axioms CubicHeat.Frontier.allGap
#print axioms CubicHeat.Orbit.carry
#print axioms CubicHeat.Orbit.existsPair
#print axioms CubicHeat.Orbit.locContact
#print axioms CubicHeat.Orbit.apart
#print axioms CubicHeat.Orbit.allConjugates
#print axioms CubicHeat.Orbit.tied
#print axioms CubicHeat.Orbit.newton
#print axioms CubicHeat.Orbit.strictSmall
#print axioms CubicHeat.Orbit.separate
#print axioms CubicHeat.Orbit.mate
#print axioms CubicHeat.Orbit.countUnits
#print axioms CubicHeat.Orbit.reduction
#print axioms CubicHeat.Orbit.boundTrail
#print axioms CubicHeat.Orbit.initial
#print axioms CubicHeat.Orbit.extend
#print axioms CubicHeat.Orbit.middleTrail
#print axioms CubicHeat.Orbit.lastTrail
#print axioms CubicHeat.Frontier.modelValue
#print axioms CubicHeat.Frontier.diskUnit
#print axioms CubicHeat.Frontier.simpleContact
#print axioms CubicHeat.Frontier.directTest
#print axioms CubicHeat.Frontier.direct
#print axioms CubicHeat.Frontier.divideValue
#print axioms CubicHeat.Frontier.toResidue
#print axioms CubicHeat.Frontier.lastLow
#print axioms CubicHeat.Frontier.digitBound
#print axioms CubicHeat.Frontier.digitImpossible
#print axioms CubicHeat.Frontier.mixedGap
#print axioms CubicHeat.Frontier.unitSide
#print axioms CubicHeat.Frontier.rescue
#print axioms CubicHeat.Orbit.row
#print axioms CubicHeat.Orbit.checked
#print axioms CubicHeat.Orbit.finiteExclusion
#print axioms CubicHeat.Orbit.fullExclusion
#print axioms CubicHeat.Finish.ofExclusion
#print axioms CubicHeat.Finish.finiteRow
#print axioms CubicHeat.Finish.allHeat
#print axioms CubicHeat.Finish.allNormalized
#print axioms CubicHeat.Finish.allUnique
