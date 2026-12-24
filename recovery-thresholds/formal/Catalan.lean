import Evolution
import Mathlib.RingTheory.PowerSeries.Catalan
import Mathlib.RingTheory.PowerSeries.Exp
open Finset
noncomputable section
namespace InverseI3

section
open PowerSeries
variable {n : ℕ}

def phase (t a : ℂ) : R := C (t/2) * X^2 + C (a/3) * X^3
def seed (t a : ℂ) : R := (exp ℂ).subst (phase t a)
def symbol (t a : ℂ) : R := C t * X^2 + C a * X^3
def cubic (n : ℕ) (t a : ℂ) (i : ℕ) : ℂ := (n.descFactorial i : ℂ) * coeff i (seed t a)
theorem admissible (t a : ℂ) : HasSubst (phase t a) :=
  HasSubst.of_constantCoeff_zero' (by simp [phase])
theorem seed_eq (t a : ℂ) :
    X * derivative ℂ (seed t a) = symbol t a * seed t a := by
  rw [seed,derivative_subst (admissible _ _),derivative_exp]
  simp only [phase,symbol,map_add,Derivation.leibniz,derivative_C,derivative_pow,
    derivative_X,smul_eq_mul]
  rw [show C t = C (t/2)*2 by rw [← map_ofNat (C : ℂ →+* R) 2,← map_mul]; congr 1;ring,
      show C a = C (a/3)*3 by rw [← map_ofNat (C : ℂ →+* R) 3,← map_mul]; congr 1;ring]
  ring

theorem seed_zero (t a : ℂ) : coeff 0 (seed t a) = 1 := by
  rw [coeff_zero_eq_constantCoeff_apply,seed,constantCoeff.eq_def,constantCoeff_subst (admissible _ _)]
  rw [finsum_eq_single _ 0]
  · simp
  · intro d hd
    have h : MvPowerSeries.constantCoeff (phase t a) = 0 := by
      rw [← constantCoeff.eq_def]
      simp [phase]
    rw [map_pow,h,zero_pow hd,smul_zero]


theorem cubic_zero (n : ℕ) (t a : ℂ) : cubic n t a 0 = 1 := by
  simp [cubic,seed_zero]

theorem cubic_one (n : ℕ) (t a : ℂ) : cubic n t a 1 = 0 := by
  have h := congrArg (coeff 1) (seed_eq t a)
  rw [show (X:R) = X^1 from (pow_one _).symm,coeff_X_pow_mul',
      ite_eq_left le_rfl,Nat.sub_self,coeff_derivative] at h
  simp only [symbol,add_mul,mul_assoc,coeff_C_mul,PowerSeries.coeff_X_pow_mul',map_add] at h
  norm_num at h
  simp [cubic,h]

theorem beta_cubic (t a : ℂ) {s : ℕ} (hs : s ≤ n) :
    beta n (cubic n t a) s = coeff s (seed t a) := by
  have h : (n.descFactorial s : ℂ) ≠ 0 := by
    exact_mod_cast (Nat.descFactorial_pos.mpr hs).ne'
  exact mul_div_cancel_left₀ _ h

theorem cubic_kappa (t a : ℂ) (s : ℕ) (hs : s ≤ n) :
    kappa n (cubic n t a) s = coeff s (symbol t a) := by
  induction s using Nat.strong_induction_on with
  | h s ih =>
    have h := log_convolution (cubic_zero n t a) n s
    have e := congrArg (coeff s) (seed_eq t a)
    rw [show (X:R) = X^1 from (pow_one _).symm,coeff_X_pow_mul',coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j =>
          coeff i (symbol t a) * coeff j (seed t a))] at e
    have rhs : (s:ℂ) * beta n (cubic n t a) s =
        (if 1 ≤ s then coeff (s-1) (derivative ℂ (seed t a)) else 0) := by
      rw [beta_cubic t a hs]
      cases s with
      | zero => simp
      | succ s => simp [coeff_derivative,mul_comm]
    rw [rhs,e,sum_range_succ,sum_range_succ, Nat.sub_self,
      beta_cubic _ _ (Nat.zero_le n),seed_zero,mul_one,mul_one] at h
    have same : (∑ i ∈ range s, kappa n (cubic n t a) i * beta n (cubic n t a) (s-i)) =
        ∑ i ∈ range s, coeff i (symbol t a) * coeff (s-i) (seed t a) := by
      apply sum_congr rfl
      intro i hi
      rw [ih i (mem_range.mp hi) (by have := mem_range.mp hi;omega),beta_cubic _ _ (by omega)]
    rw [same] at h
    exact add_left_cancel h
end


section
open PowerSeries
variable {n j : ℕ} {k : ℕ → ℂ}

/- Same normalization as I2. -/
def cat : PowerSeries ℂ := PowerSeries.map (Nat.castRingHom ℂ) catalanSeries

theorem cat_coeff (q : ℕ) : coeff q cat = (catalan q : ℂ) := by
  simp [cat, coeff_map]

theorem cat_eq : cat = 1 + X * cat^2 := by
  have h := congrArg (PowerSeries.map (Nat.castRingHom ℂ)) catalanSeries_sq_mul_X_add_one
  simpa [cat, PowerSeries.map_X, add_comm, mul_comm] using h.symm

def edge (a : ℂ) (m d : ℕ) : ℂ :=
  (-1:ℂ)^m * a^d * coeff d (cat^m)

theorem edge_step (a : ℂ) (m d : ℕ) :
    edge a (m+1) d = -edge a m d - if d=0 then 0 else a * edge a (m+2) (d-1) := by
  have e : cat^(m+1) = cat^m + X * cat^(m+2) := by
    rw [pow_succ, show cat^(m+2) = cat^m * cat^2 from pow_add _ _ _]
    conv_lhs => rhs; rw [cat_eq]
    ring
  unfold edge
  rw [e,map_add,show X * cat^(m+2) = X^1 * cat^(m+2) by rw [pow_one],coeff_X_pow_mul']
  cases d with
  | zero => simp [pow_succ]
  | succ d =>
    simp only [Nat.succ_ne_zero,ite_false,Nat.succ_sub_one,pow_succ,show 1 ≤ d+1 by omega,ite_true]
    ring


theorem Flux.cubic (F : Flux n j k) (h3 : 3 ≤ n) (hk : ∀ i, 4 ≤ i → i ≤ n → k i=0)
    (q m l d : ℕ) (hd : m+1+l+d = j) (hq : q ≤ 3*d) :
    coeff q (F.W (m+1) l) = if q=3*d then edge (k 3) m d else 0 := by
  induction q using Nat.strong_induction_on generalizing m l d with
  | h q ih =>
    induction m using Nat.strong_induction_on generalizing l d with
    | h m im =>
      match m with
      | 0 =>
        rw [F.first _ (by omega)]
        cases d with
        | zero =>
          have e : q=0 := by omega
          subst q
          simp [edge,show 1+l=j by omega]
        | succ d =>
          simp [edge,show 1+l≠j by omega,coeff_one]
      | m+1 =>
        have low : coeff q (F.W m l) = 0 := by
          cases m with
          | zero => simp [F.base]
          | succ m =>
            rw [im m (by omega) l (d+2) (by omega) (by omega),ite_eq_right (by omega)]
        have sum3 : coeff q (∑ i ∈ Icc 2 n, wt k i * F.W (m+i) l) =
            if q=3*d ∧ d≠0 then k 3 * edge (k 3) (m+2) (d-1) else 0 := by
          rw [map_sum, sum_eq_single_of_mem 3 (mem_Icc.mpr ⟨by omega,h3⟩),coeff_wt]
          · split
            · rw [ih (q-3) (by omega) (m+2) l (d-1) (by omega) (by omega)]
              split_ifs <;> first | (exfalso; omega) | ring
            · rw [ite_eq_right (by omega)]
          · intro i hi hi3
            obtain ⟨hi2,hin⟩ := mem_Icc.mp hi
            rw [coeff_wt]
            split
            · by_cases h2 : i=2
              · subst i
                rw [ih (q-2) (by omega) (m+1) l d (by omega) (by omega),
                    ite_eq_right (by omega),mul_zero]
              · rw [hk _ (by omega) hin,zero_mul]
            · rfl
        rw [F.step,map_sub,map_sub,show hC = PowerSeries.C from rfl,coeff_C_mul,low,
          mul_zero,zero_sub,im m (by omega) (l+1) d (by omega) hq,sum3,edge_step (k 3) m d]
        split_ifs <;> first | (exfalso; omega) | ring

end


open Polynomial
local notation "cc" => (PowerSeries.constantCoeff (R := ℂ))
variable {n j : ℕ}

theorem read_front (A B : R) (hn : cc A ≠ 0) (v : ℂ) (hj : 2 ≤ j)
    (h : ∀ q, q ≤ 3*(j-2) → PowerSeries.coeff q B =
      if q=3*(j-2) then v else 0) (r : ℕ) (hr : r ≤ 2*j-3) :
    PowerSeries.coeff (2*r) (H^j * (A*B)) / cc A = if r=2*j-3 then v else 0 := by
  rw [PowerSeries.coeff_X_pow_mul']
  by_cases e : r=2*j-3
  · subst r
    rw [ite_eq_left (by omega),show 2*(2*j-3)-j=3*(j-2) by omega, PowerSeries.coeff_mul,
      sum_eq_single_of_mem (0,3*(j-2)) (by simp), h _ le_rfl,ite_eq_left rfl,
      PowerSeries.coeff_zero_eq_constantCoeff_apply]
    · simpa using mul_div_cancel_left₀ v hn
    · rintro ⟨x,y⟩ hxy hne
      rw [mem_antidiagonal] at hxy
      have hne2 : ¬(x=0 ∧ y=3*(j-2)) := fun ⟨h₁,h₂⟩ => hne (Prod.ext h₁ h₂)
      dsimp only at hxy ⊢
      rw [h y (by omega),ite_eq_right (by omega),mul_zero]
  · rw [ite_eq_right e, div_eq_zero_iff]
    left
    split
    · rw [PowerSeries.coeff_mul]
      refine sum_eq_zero fun p hp => ?_
      rw [mem_antidiagonal] at hp
      rw [h p.2 (by omega),ite_eq_right (by omega),mul_zero]
    · rfl


theorem cubic_response {b : ℕ → ℂ} (b0 : b 0 = 1) (b1 : b 1 = 0)
    (h3 : 3 ≤ n) (hk : ∀ i, 4 ≤ i → i ≤ n → kappa n b i=0)
    (hj : 2 ≤ j) (hn : j ≤ n) (r : ℕ) (hr : r ≤ 2*j-3) :
    response (family n b) (heat (n-j)) j r =
      if r=2*j-3 then (catalan (j-2):ℂ) * kappa n b 3^(j-2) else 0 := by
  obtain ⟨hm,hf,hs⟩ := family_shape b0 (by omega : 0<n)
  have simple : ∀ x, ((family n b).map cc).eval x = 0 →
      eval x (derivative ((family n b).map cc)) ≠ 0 := by rw [hs]; exact origin_simple _
  obtain ⟨a⟩ := exists_nodes hm hf simple
  let T := heat (n-j)
  let B := a.flux hm hf (by omega) hn (heat_shape (n-j)).1
    (heat_shape _).2 (family_equation b0 b1 n)
  have he : a.mom (C (H^j)*T) 2 0 = H^j * B.W 2 0 := by
    change a.mom _ _ _ = _ * a.mom T _ _
    unfold Nodes.mom
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [eval_mul,eval_C]
    ring
  have hd : (C (H^j)*T).natDegree < n :=
    lt_of_le_of_lt (natDegree_C_mul_le _ _) (by unfold T;rw [(heat_shape _).2];omega)
  unfold response
  rw [a.variation hm hf (by omega) hd,pair1,he,← mul_neg,mul_left_comm]
  apply read_front _ _ (a.nonzero hm hf (by omega)) _ hj _ r hr
  intro q hq
  rw [map_neg,B.cubic h3 hk q 1 0 (j-2) (by omega) hq]
  split
  · simp only [edge,pow_one,cat_coeff]
    ring
  · exact neg_zero


/-- I1 (11) for the unscaled time record, with no assumption about its jets. -/
theorem equation_eleven (t a : ℂ) (h3 : 3 ≤ n) (hj : 2 ≤ j) (hn : j ≤ n)
    (r : ℕ) (hr : r ≤ 2*j-3) :
    HasDerivAt (fun s => measurement n (move (cubic n t a) j s) r)
      (if r=2*j-3 then (catalan (j-2):ℂ)*a^(j-2) else 0) 0 := by
  have bound : r ≤ n*(n-1)/2 := by
    have h : 0 ≤ (n-3)*(n-2) := Nat.zero_le _
    have e : n*(n-1) = 4*n-6 + (n-3)*(n-2) := by
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h3
      rw [show 3+d-1=2+d by omega,show 3+d-3=d by omega,
        show 3+d-2=1+d by omega,show 4*(3+d)-6=6+4*d by omega]
      ring
    omega
  have h0 := cubic_zero n t a
  have e : (fun s => measurement n (move (cubic n t a) j s) r) =
      fun s => record n (move (cubic n t a) j s) r := by
    funext s
    exact (bridge (by simp [move,show 0 ≠ j by omega,h0]) (by omega) r bound).symm
  have van : ∀ i, 4 ≤ i → i ≤ n → kappa n (cubic n t a) i = 0 := by
    intro i hi hin
    rw [cubic_kappa t a i hin,symbol,map_add,
      PowerSeries.coeff_C_mul_X_pow,PowerSeries.coeff_C_mul_X_pow,
      ite_eq_right (by omega),ite_eq_right (by omega),add_zero]
  have h := response_is_derivative h0 (by omega : 0 < j) hn r
  rw [cubic_response h0 (cubic_one n t a) h3 van hj hn r hr,cubic_kappa _ _ 3 h3] at h
  rw [e]
  simpa [symbol, PowerSeries.coeff_C_mul_X_pow] using h

end InverseI3
