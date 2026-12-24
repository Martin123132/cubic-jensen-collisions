import Applications

section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

/- A single positive scale. We use it first at the maximum of the
   three input radii, and then at the actual spatial separation. -/
structure Radius where
  r : ℝ
  pos : 0 < r
  lt : r < 1

variable {s : Radius}

def Bnd (s : Radius) (i : ℕ) (x : K) := ‖x‖ ≤ s.r^i

namespace Radius
variable (s : Radius)

lemma drop (h : i ≤ j) : s.r^j ≤ s.r^i :=
  pow_le_pow_of_le_one s.pos.le s.lt.le h

lemma tiny (h : 0 < i) : s.r^i < 1 := pow_lt_one₀ s.pos.le s.lt h.ne'
end Radius

namespace Bnd
omit [CharZero K] [IsUltrametricDist K] in
lemma zro (s : Radius) (i : ℕ) : Bnd s i (0 : K) := by
  simpa only [Bnd,norm_zero] using (pow_pos s.pos i).le

omit [CharZero K] [IsUltrametricDist K] in
lemma base (s : Radius) (e : ‖x‖ ≤ 1) : Bnd s 0 x := by simpa only [Bnd,pow_zero] using e

omit [CharZero K] [IsUltrametricDist K] in
lemma weaken (e : Bnd s j x) (l : i ≤ j) : Bnd s i x := le_trans e (s.drop l)

omit [CharZero K] [IsUltrametricDist K] in
lemma le (e : Bnd s i x) : ‖x‖ ≤ 1 := by
  simpa only [Bnd,pow_zero] using e.weaken (Nat.zero_le i)

omit [CharZero K] [IsUltrametricDist K] in
lemma sm (e : Bnd s i x) (l : 0 < i) : ‖x‖ < 1 := lt_of_le_of_lt e (s.tiny l)

omit [CharZero K] in
lemma add (e : Bnd s i x) (f : Bnd s i y) : Bnd s i (x+y) := addBound e f

omit [CharZero K] in
lemma sub (e : Bnd s i x) (f : Bnd s i y) : Bnd s i (x-y) := subBound e f

omit [CharZero K] [IsUltrametricDist K] in
lemma neg (e : Bnd s i x) : Bnd s i (-x) := by rwa [Bnd,norm_neg]

omit [CharZero K] [IsUltrametricDist K] in
lemma mul (e : Bnd s i x) (f : Bnd s j y) : Bnd s (i+j) (x*y) := by
  rw [Bnd,pow_add]
  exact times e f

omit [CharZero K] [IsUltrametricDist K] in
lemma pw (e : Bnd s i x) (j : ℕ) : Bnd s (i*j) (x^j) := by
  rw [Bnd,norm_pow,pow_mul]
  exact pow_le_pow_left₀ (norm_nonneg x) e _

omit [CharZero K] [IsUltrametricDist K] in
lemma left (e : Bnd s i y) (b : ‖x‖ ≤ 1) : Bnd s i (x*y) := leftBound b e

omit [CharZero K] [IsUltrametricDist K] in
lemma right (e : Bnd s i x) (b : ‖y‖ ≤ 1) : Bnd s i (x*y) := by
  rw [mul_comm]; exact e.left b

omit [CharZero K] [IsUltrametricDist K] in
lemma dv (e : Bnd s i x) (b : ‖y‖ = 1) : Bnd s i (x/y) := by
  rwa [Bnd,norm_div,b,div_one]

omit [CharZero K] [IsUltrametricDist K] in
lemma cancel (e : Bnd s (i+j) (x*y)) (b : ‖x‖ = s.r^i) : Bnd s j y := by
  rw [Bnd,norm_mul,b,pow_add] at e
  exact le_of_mul_le_mul_left e (pow_pos s.pos i)

omit [CharZero K] in
lemma join (e : Bnd s i (x-y)) (f : Bnd s i (y-z)) : Bnd s i (x-z) :=
  closeChain e f

omit [CharZero K] in
lemma recover (e : Bnd s i (x-y)) (f : Bnd s i x) : Bnd s i y := by
  simpa using f.sub e

omit [CharZero K] in
lemma get (e : Bnd s i (x-y)) (f : Bnd s i y) : Bnd s i x := by
  simpa using e.add f

omit [CharZero K] [IsUltrametricDist K] in
lemma rev (e : Bnd s i (x-y)) : Bnd s i (y-x) := by rwa [Bnd,norm_sub_rev]

omit [CharZero K] in
lemma many {ι : Type*} (S : Finset ι) (f : ι → K) (H : ∀ j ∈ S, Bnd s i (f j)) :
    Bnd s i (∑ j ∈ S, f j) := by
  simpa only [Finset.sum_const_zero,sub_zero,Bnd] using sumError S f (fun _ => 0)
    (s.r^i) (pow_pos s.pos i).le (by simpa only [Bnd,sub_zero] using H)
end Bnd

structure Scale (c : Chart K) (s : Radius) : Prop where
  deep : Bnd s 40 (c.p:K)

variable {s : Radius}

structure Fixed (c : Chart K) (x : K) : Prop where
  mem : x ∈ c.U
  le : ‖x‖ ≤ 1

namespace Fixed
omit [CharZero K] in
lemma nat (c : Chart K) (i : ℕ) : Fixed c (i:K) :=
  ⟨natCast_mem c.U i,IsUltrametricDist.norm_natCast_le_one K i⟩

omit [CharZero K] in
lemma add (f : Fixed c x) (g : Fixed c y) : Fixed c (x+y) :=
  ⟨c.U.add_mem f.mem g.mem,addBound f.le g.le⟩
omit [CharZero K] in
lemma sub (f : Fixed c x) (g : Fixed c y) : Fixed c (x-y) :=
  ⟨c.U.sub_mem f.mem g.mem,subBound f.le g.le⟩
omit [CharZero K] [IsUltrametricDist K] in
lemma mul (f : Fixed c x) (g : Fixed c y) : Fixed c (x*y) :=
  ⟨c.U.mul_mem f.mem g.mem,leftBound f.le g.le⟩
omit [CharZero K] [IsUltrametricDist K] in
lemma dv (f : Fixed c x) (g : Fixed c y) (hy : ‖y‖ = 1) : Fixed c (x/y) :=
  ⟨c.U.div_mem f.mem g.mem,by rw [norm_div,hy,div_one]; exact f.le⟩
omit [CharZero K] [IsUltrametricDist K] in
lemma pow (f : Fixed c x) (n : ℕ) : Fixed c (x^n) :=
  ⟨c.U.pow_mem f.mem n,powBound f.le _⟩
omit [CharZero K] [IsUltrametricDist K] in
lemma lift (f : Fixed c x) (sc : Scale c s) (hx : ‖x‖ < 1) : Bnd s 40 x :=
  le_trans (c.gap _ f.mem hx) sc.deep
end Fixed

omit [CharZero K] in
lemma fixedTwo (c : Chart K) : Fixed c (2:K) := by
  simpa using Fixed.nat c 2

omit [CharZero K] in
lemma fixedOne (c : Chart K) : Fixed c (1:K) := by
  simpa using Fixed.nat c 1

omit [CharZero K] in
lemma fixedZero (c : Chart K) : Fixed c (0:K) := by
  simpa using Fixed.nat c 0

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

/- After r^2=pi, put D=r*pi.  The normalized Appell recurrence
   has third coefficient D. At D=0 it is the Hermite recurrence.
   Reflection changes the sign of D as well as the location. -/
def herm (x u z : K) : ℕ → K
  | 0 => 1
  | 1 => x
  | j+2 => x * herm x u z (j+1) + ((j+1:ℕ):K)*u * herm x u z j +
    (((j+1:ℕ):K)*(j:K)*z) * (match j with | 0 => 0 | i+1 => herm x u z i)

omit [CharZero K] [IsUltrametricDist K] in
lemma hrec (x u z : K) (j : ℕ) :
    herm x u z (j+2) = x * herm x u z (j+1) + ((j+1:ℕ):K)*u * herm x u z j +
     (((j+1:ℕ):K)*(j:K)*z) * herm x u z (j-1) := by
  cases j with
  | zero => simp [herm]
  | succ j => rw [herm]; rfl

omit [CharZero K] [IsUltrametricDist K] in
lemma relative (r X V : K) (k : ℕ) :
    A r X V k = herm (r*X) (r^2*V) (r^3) k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [A,value,appell,herm]
    | 1 => simp [A,value,appell,herm]
    | j+2 => rw [Astep,hrec,ih (j+1) (by omega),ih j (by omega),ih (j-1) (by omega)]

omit [CharZero K] [IsUltrametricDist K] in
lemma mirror (x u z : K) (k : ℕ) :
    herm (-x) u (-z) k = (-1:K)^k * herm x u z k := by
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 | 2 => simp [herm]
    | j+3 =>
      rw [hrec,hrec x u z,Nat.add_sub_cancel,ih (j+2) (by omega),ih (j+1) (by omega),ih j (by omega)]
      simp only [pow_succ]
      ring

omit [CharZero K] in
lemma hermBound (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1) (k : ℕ) :
    ‖herm x u z k‖ ≤ 1 := by
  have N := IsUltrametricDist.norm_natCast_le_one K
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => simp [herm]
    | 1 => exact hx
    | j+2 =>
      rw [hrec]
      exact addBound (addBound (leftBound hx (ih _ (by omega)))
        (leftBound (leftBound (N _) hu) (ih _ (by omega))))
        (leftBound (leftBound (leftBound (N _) (N _)) hz) (ih _ (by omega)))

omit [CharZero K] in
lemma hermFixed (hx : Fixed c x) (hu : Fixed c u) (hz : Fixed c z) (k : ℕ) :
    Fixed c (herm x u z k) := by
  have N := Fixed.nat c
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact fixedOne c
    | 1 => exact hx
    | j+2 =>
      rw [hrec]
      exact ((hx.mul (ih _ (by omega))).add (((N _).mul hu).mul (ih _ (by omega)))).add
        ((((N _).mul (N _)).mul hz).mul (ih _ (by omega)))

variable {v D : K}

omit [CharZero K] in
lemma prodClose {x' u' : K} {r : ℝ} (hx : ‖x‖ ≤ 1) (hu : ‖u'‖ ≤ 1)
    (a : ‖x-x'‖ ≤ r) (b : ‖u-u'‖ ≤ r) : ‖x*u-x'*u'‖ ≤ r := by
  convert addBound (leftBound hx b) (leftBound hu a) using 2
  ring

omit [CharZero K] in
lemma hermClose {r : ℝ} (hx : ‖x‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hz : ‖z‖ ≤ 1)
    (hy : ‖y‖ ≤ 1) (hv : ‖v‖ ≤ 1) (hd : ‖D‖ ≤ 1)
    (a : ‖x-y‖ ≤ r) (b : ‖u-v‖ ≤ r) (d : ‖z-D‖ ≤ r) (k : ℕ) :
    ‖herm x u z k-herm y v D k‖ ≤ r := by
  have n := IsUltrametricDist.norm_natCast_le_one K
  have f := hermBound hy hv hd
  have same (q : K) : ‖q-q‖ ≤ r := by rw [sub_self,norm_zero]; exact (norm_nonneg _).trans a
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 => exact same 1
    | 1 => exact a
    | j+2 =>
      rw [hrec,hrec y v D]
      have g := prodClose hx (f (j+1)) a (ih _ (by omega))
      have h := prodClose (leftBound (n (j+1)) hu) (f j)
        (prodClose (n _) hv (same _) b) (ih _ (by omega))
      have l := prodClose (leftBound (leftBound (n (j+1)) (n j)) hz) (f (j-1))
        (prodClose (leftBound (n _) (n _)) hd (same _) d) (ih _ (by omega))
      convert addBound (addBound g h) l using 2
      ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

variable {s : Radius} {D U : K}

omit [CharZero K] [IsUltrametricDist K] in
lemma noThird (x u : K) (j : ℕ) :
    herm x u 0 (j+1) = x*herm x u 0 j + (j:K)*u*herm x u 0 (j-1) := by
  cases j with
  | zero => simp [herm]
  | succ j => rw [hrec]; simp

omit [CharZero K] in
lemma hermTaylor (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (hu : ‖u‖ ≤ 1) (k : ℕ) :
    ‖herm y u 0 k - herm x u 0 k - (y-x) * ((k:K)*herm x u 0 (k-1))‖ ≤ ‖y-x‖^2 := by
  have n := IsUltrametricDist.norm_natCast_le_one K
  induction k using Nat.strong_induction_on with
  | h k ih =>
    match k with
    | 0 | 1 => simp [herm]
    | j+2 =>
      have e := leftBound hy (ih (j+1) (by omega))
      have v := leftBound (leftBound (n (j+1)) hu) (ih j (by omega))
      have m := leftBound (leftBound (n (j+1)) (hermBound hx hu (by simp : ‖(0:K)‖ ≤ 1) j))
        (show ‖(y-x)^2‖ ≤ ‖y-x‖^2 by rw [norm_pow])
      convert addBound (addBound e v) m using 2
      rw [show j+2-1=j+1 by omega,noThird y u (j+1),noThird x u (j+1),Nat.add_sub_cancel,noThird x u j]
      push_cast
      ring

def Near (c : Chart K) (s : Radius) (x : K) : Prop :=
  ∃ X, Fixed c X ∧ Bnd s 9 (x-X)

namespace Near
omit [CharZero K] [IsUltrametricDist K] in
lemma const (s : Radius) (v : Fixed c x) : Near c s x :=
  ⟨x,v,by rw [sub_self]; exact Bnd.zro _ _⟩

omit [CharZero K] in
lemma small (c : Chart K) (e : Bnd s 9 x) : Near c s x :=
  ⟨0,fixedZero _,by rwa [sub_zero]⟩

omit [CharZero K] in
lemma le (e : Near c s x) : ‖x‖ ≤ 1 := by
  obtain ⟨_,v,w⟩ := e
  simpa using addBound w.le v.le

omit [CharZero K] in
lemma plus (e : Near c s x) (g : Near c s y) : Near c s (x+y) := by
  obtain ⟨_,v,t⟩ := e
  obtain ⟨_,r,q⟩ := g
  refine ⟨_,v.add r,?_⟩
  convert t.add q using 1
  ring

omit [CharZero K] in
lemma neg (e : Near c s x) : Near c s (-x) := by
  obtain ⟨_,v,t⟩ := e
  refine ⟨_,(fixedZero c).sub v,?_⟩
  convert t.neg using 1
  ring

omit [CharZero K] in
lemma minus (e : Near c s x) (g : Near c s y) : Near c s (x-y) := by
  rw [sub_eq_add_neg]
  exact e.plus g.neg

omit [CharZero K] in
lemma mul (e : Near c s x) (g : Near c s y) : Near c s (x*y) := by
  have a := e.le
  obtain ⟨_,v,t⟩ := e
  obtain ⟨_,r,q⟩ := g
  exact ⟨_,v.mul r,prodClose a r.le t q⟩

omit [CharZero K] in
lemma dv (e : Near c s x) (g : Near c s y) (h : ‖y‖ = 1) : Near c s (x/y) := by
  obtain ⟨a,v,t⟩ := e
  obtain ⟨b,r,q⟩ := g
  have n := closeUnit h (s.tiny (by decide : 0 < 9)) q.rev
  refine ⟨a/b,v.dv r n,?_⟩
  convert (((t.right r.le).sub (q.left v.le)).dv h).dv n using 1
  have := unitNe n
  have := unitNe h
  field_simp
  ring

omit [CharZero K] in
lemma perturb (e : Near c s x) (g : Bnd s 9 (y-x)) :
    Near c s y := by
  obtain ⟨a,v,t⟩ := e
  exact ⟨a,v,g.join t⟩
end Near

omit [CharZero K] in
lemma hermNear (q : Near c s x) (u0 : Near c s u) (d : Near c s D) (j : ℕ) :
    Near c s (herm x u D j) := by
  have l := q.le
  have m := u0.le
  have n := d.le
  obtain ⟨a,f,hx⟩ := q
  obtain ⟨b,g,hu⟩ := u0
  obtain ⟨z,v,hz⟩ := d
  exact ⟨_,hermFixed f g v j,hermClose l m n f.le g.le v.le hx hu hz j⟩

omit [CharZero K] in
theorem unramified (sc : Scale c s) (cov : Covers c.U) (ht : k < c.p) (lo : 1 ≤ k)
    (hx : ‖x‖ ≤ 1) (heat : Near c s u) (d : Bnd s 9 D)
    (small : Bnd s 9 (herm x u D k)) (adj : ‖herm x u D (k-1)‖ = 1) :
    Near c s x := by
  obtain ⟨U,mU,vU⟩ := heat
  have hu : ‖u‖ ≤ 1 := by simpa using addBound vU.le mU.le
  have h := hermClose hx hu
    d.le hx mU.le (show ‖(0:K)‖ ≤ 1 by simp)
    (by rw [sub_self,norm_zero]; exact (pow_pos s.pos 9).le : ‖x-x‖ ≤ s.r^9)
    vU (by rwa [sub_zero])
  have sx := (show Bnd s 9 (_-_) from h k).recover small
  have unit := closeUnit adj (s.tiny (by decide : 0 < 9))
    (show Bnd s 9 (_-_) from h (k-1)).rev
  obtain ⟨y,m,l⟩ := cov x hx
  have fy : Fixed c y := ⟨m,by simpa using addBound l.le hx⟩
  have close := hermClose fy.le mU.le (by simp : ‖(0:K)‖ ≤ 1) hx mU.le (by simp : ‖(0:K)‖ ≤ 1)
    (le_refl ‖y-x‖) (by rw [sub_self,norm_zero]; exact norm_nonneg _)
    (by rw [sub_self,norm_zero]; exact norm_nonneg _) k
  have sy : ‖herm y U 0 k‖ < 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt
      (close.trans_lt l) (sx.sm (by decide)))
  have st := (hermFixed fy mU (fixedZero c) k).lift sc sy
  refine ⟨y,fy,Bnd.rev ?_⟩
  by_contra! big
  have g : s.r^9 < ‖y-x‖ := lt_of_not_ge big
  have f := (st.weaken (by decide : 9 ≤ 40)).sub sx
  have e := hermTaylor hx fy.le mU.le k
  have a := closeNorm (lt_of_le_of_lt e (by
    rw [norm_mul,norm_mul,natUnit lo ht,unit,one_mul,mul_one,sq]
    exact mul_lt_of_lt_one_right ((pow_pos s.pos _).trans g) l))
  rw [norm_mul,norm_mul,natUnit lo ht,unit,one_mul,mul_one] at a
  exact g.not_ge (a ▸ (show ‖herm y U 0 k-herm x U 0 k‖ ≤ s.r^9 from f))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

variable {s : Radius} {D U : K}

omit [CharZero K] in
lemma reflectedDiff (X : Near c s x) (Y : Near c s y) (H : Near c s U)
    (d : Near c s D) (q : Near c s ((x-y)/D)) (j : ℕ) :
    Near c s ((herm x U D j - herm y U (-D) j)/D) := by
  have l := hermNear X H d
  have r := hermNear Y H d.neg
  have g (i : ℕ) := Near.const s (Fixed.nat c i)
  by_cases z : D = 0
  · rw [z,div_zero]
    exact Near.const s (fixedZero c)
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 =>
      rw [herm,herm,sub_self,zero_div]
      exact Near.const s (fixedZero c)
    | 1 => exact q
    | i+2 =>
      rw [hrec,hrec y U (-D)]
      have a := (X.mul (ih (i+1) (by omega))).plus (q.mul (r (i+1)))
      have b := ((g (i+1)).mul H).mul (ih i (by omega))
      have w := ((g (i+1)).mul (g i)).mul ((l (i-1)).plus (r (i-1)))
      convert (a.plus b).plus w using 1
      field_simp
      ring

def Q (k : ℕ) (x U D : K) := -(k:K)*herm x U D (k-1)
def ratio (k : ℕ) (x U D : K) := herm x U D k/(D*Q k x U D)

omit [CharZero K] [IsUltrametricDist K] in
lemma flipRatio (lo : 1 ≤ k) :
    ratio k (-x) U (-D) = (ratio k x U D) := by
  unfold ratio Q
  rw [mirror,mirror,show (-1:K)^k=(-1:K)^(k-1)*(-1) by
    rw [← pow_succ,Nat.sub_add_cancel lo]]
  have b : (-1:K)^(k-1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  rw [show -D * (-(k:K) * ((-1:K)^(k-1) * herm x U D (k-1))) =
        -((-1:K)^(k-1))*(D * (-(k:K) * herm x U D (k-1))) by ring]
  rw [show (-1:K)^(k-1)* -1 * herm x U D k = -((-1:K)^(k-1)) * herm x U D k by ring,
    mul_div_mul_left _ _ (neg_ne_zero.mpr b)]

omit [CharZero K] in
lemma signedSum (lo : 1 ≤ k) (X : Near c s x) (Y : Near c s y) (H : Near c s U)
    (d : Near c s D) (nd : D ≠ 0)
    (q : Near c s ((x+y)/D))
    (u1 : ‖Q k x U D‖ = 1) (u2 : ‖Q k y U D‖ = 1) :
    Near c s (ratio k x U D + ratio k y U D) := by
  have u3 : ‖Q k (-y) U (-D)‖ = 1 := by
    unfold Q at u2 ⊢
    rw [mirror,norm_mul,norm_mul,norm_pow,norm_neg (1:K),norm_one,one_pow,one_mul]
    rwa [← norm_mul]
  have g := reflectedDiff X Y.neg H d (by rwa [sub_neg_eq_add])
  have p := Near.const s (Fixed.nat c k)
  have r := hermNear Y.neg H d.neg k
  have a : Near c s (Q k x U D) := p.neg.mul (hermNear X H d _)
  have b : Near c s (Q k (-y) U (-D)) := p.neg.mul (hermNear Y.neg H d.neg _)
  have e : Near c s ((Q k x U D-Q k (-y) U (-D))/D) := by
    unfold Q
    rw [← mul_sub,mul_div_assoc]
    exact p.neg.mul (g _)
  have ux := unitNe u1
  have uy := unitNe u3
  rw [← flipRatio (x:=y) lo]
  convert ((g k).dv a u1).minus ((e.dv a u1).mul (r.dv b u3)) using 1
  unfold ratio
  field_simp
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

/- The unscaled jets extend by zero instead of using truncated subtraction. -/
def jet (n d : ℕ) (w : K) := ∑ z ∈ atoms n d, term 0 w z

omit [CharZero K] [IsUltrametricDist K] in
lemma jetZero (l : n < d) : jet n d w = 0 := by
  have em : atoms n d = ∅ := by
    ext i
    simp only [memAtoms,Finset.notMem_empty,iff_false]
    omega
  simp [jet,em]

omit [CharZero K] [IsUltrametricDist K] in
lemma jetH (l : d ≤ n) : jet n d w = H 0 w (n-d) := by
  have e : atoms n d = atoms (n-d) 0 := by
    ext i; rw [memAtoms,memAtoms]; omega
  rw [jet,e,H]

omit [CharZero K] in
lemma jetFixed (hn : n < 2*c.p) (fw : Fixed c w) (i : ℕ) : Fixed c (jet n i w) := by
  have b (z : Ix) (hz : z ∈ atoms n i) : Fixed c (term 0 w z) := by
    refine ⟨?_,?_⟩
    · unfold term mon bot fac
      repeat' first | apply c.U.div_mem | apply c.U.mul_mem | apply c.U.pow_mem |
                    exact c.U.zero_mem | exact fw.mem | apply natCast_mem c.U
    by_cases e : z.1 = 0
    · rw [memAtoms,wt] at hz
      have l : Low c.p z := by unfold Low; omega
      rw [term,norm_div,botUnit l,div_one,mon,e,pow_zero,one_mul]
      exact powBound fw.le _
    · simp [term,mon,zero_pow e]
  refine ⟨c.U.sum_mem fun z hz => (b z hz).mem,?_⟩
  let s : Radius := ⟨1/2,by norm_num,by norm_num⟩
  exact (Bnd.many (atoms n i) (fun z => term 0 w z)
    (fun z hz => Bnd.base s (b z hz).le)).le

omit [IsUltrametricDist K] in
lemma heatSeries (hn : n < 2*c.p) (w z : K) (d : ℕ) :
    jet n d (w+z) = ∑ j ∈ Finset.range c.p,
      z^j / (2^j*fac K j) * jet n (d+2*j) w := by
  let P (a : Ix) (j : ℕ) :=
    (0:K)^a.1 * (z^j * w^(a.2.1-j) * (a.2.1.choose j:K)) / bot K a
  have one (a : Ix) (ha : a ∈ atoms n d) :
      term 0 (w+z) a = ∑ j ∈ Finset.range c.p, P a j := by
    rw [term,mon,add_comm w z,add_pow,Finset.mul_sum,div_eq_mul_inv,Finset.sum_mul]
    simp_rw [← div_eq_mul_inv]
    have sub : Finset.range (a.2.1+1) ⊆ Finset.range c.p := by
      rw [memAtoms,wt] at ha
      exact Finset.range_mono (by omega)
    apply Finset.sum_subset sub
    intro j _ h
    simp [Nat.choose_eq_zero_of_lt (by simp at h; omega : a.2.1 < j)]
  rw [jet,Finset.sum_congr rfl one,Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases l : d+2*j ≤ n
  · rw [jetH l,H,Finset.mul_sum]
    have e : atoms n d = atoms (n-(d+2*j)+2*j) 0 := by
      ext; rw [memAtoms,memAtoms]; omega
    rw [e]
    apply move _ _ (fun a => (a.1,a.2.1+j,a.2.2))
    · rintro ⟨a,b,r⟩ ⟨i,k,m⟩; simp
    · intro; unfold wt; dsimp; omega
    · rintro ⟨a,b,r⟩ ne
      by_cases t : j ≤ b
      · exact ⟨(a,b-j,r),by simp [Nat.sub_add_cancel t]⟩
      · exact False.elim (ne (by simp [P,Nat.choose_eq_zero_of_lt (lt_of_not_ge t)]))
    · rintro ⟨a,b,r⟩
      have g : (((b+j).choose j):K)*fac K b*fac K j = fac K (b+j) := by
        unfold fac
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial b j
      have a0 := facNe (K:=K) a
      have b0 := facNe (K:=K) b
      have j0 := facNe (K:=K) j
      have r0 := facNe (K:=K) r
      have bj := facNe (K:=K) (b+j)
      simp only [P,term,mon,bot,Nat.add_sub_cancel,pow_add]
      field_simp
      linear_combination (0:K)^a*z^j*w^b*g
  · rw [jetZero (lt_of_not_ge l),mul_zero]
    apply Finset.sum_eq_zero
    intro a ha
    rw [memAtoms,wt] at ha
    simp [P,Nat.choose_eq_zero_of_lt (by omega : a.2.1 < j)]

omit [CharZero K] [IsUltrametricDist K] in
lemma tileSeries (hh : h < c.p) (ht : t ≤ 1) (x u : K) (d : ℕ) :
    tile c h t d x u = fac K h * (∑ i ∈ Finset.range c.p,
      x^i / fac K i * jet (h+t*c.p) (d+i) u) := by
  let n := h+t*c.p
  have hn : n < 2*c.p := by unfold n; rcases Nat.le_one_iff_eq_zero_or_eq_one.mp ht with e|e <;> simp [e] <;> omega
  have one (a : Ix) (ha : a ∈ digits c.p h t d) :
      chip K h a * mon x u a =
        fac K h * ∑ i ∈ Finset.range c.p, if a.1 = i then term x u a else 0 := by
    rw [Finset.sum_ite_eq (Finset.range c.p) a.1]
    simp only [Finset.mem_range.mpr (memDigits.mp ha).2.1,ite_true,chip,term]
    ring
  rw [tile,Finset.sum_congr rfl one,← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  rw [← Finset.sum_filter,jet,Finset.mul_sum]
  let f : Ix → Ix := fun a => (i,a.2)
  have e : ((atoms n (d+i)).filter fun a => a.1 = 0).image f =
      (digits c.p h t d).filter fun a => a.1 = i := by
    ext a
    simp only [Finset.mem_image,Finset.mem_filter,memAtoms,memDigits]
    constructor
    · rintro ⟨⟨j,b,r⟩,⟨m,z⟩,rfl⟩
      rw [Finset.mem_range] at hi
      simp only [Low,wt,f] at *
      unfold n at hn
      exact ⟨⟨by omega, by omega,by omega,by omega⟩,trivial⟩
    · rintro ⟨⟨m,_⟩,v⟩
      exact ⟨(0,a.2),⟨by unfold wt at *; dsimp; unfold n; omega,rfl⟩,by simp [f,← v]⟩
  rw [← e,Finset.sum_image]
  · rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ => ?_
    by_cases ha : a.1 = 0
    · simp [term,f,mon,bot,ha,show fac K 0 = 1 by simp [fac],div_eq_mul_inv]
      ring
    · simp [term,mon,ha,zero_pow ha]
  · rintro ⟨i,b⟩ h1 ⟨j,d⟩ h2 eq
    simp [f] at eq
    have u1 : i = 0 := (Finset.mem_filter.mp h1).2
    have u2 : j = 0 := (Finset.mem_filter.mp h2).2
    simp [u1,u2,eq]

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

variable {s : Radius}

omit [IsUltrametricDist K] in
lemma jetStep (w : K) (n i : ℕ) :
    jet n (i+3) w = ((n:K)-i)*jet n i w - w * jet n (i+2) w := by
  by_cases l : i+3 ≤ n
  · rw [jetH (by omega : i+3 ≤ n),jetH (by omega : i ≤ n),jetH (by omega : i+2 ≤ n)]
    let j := n-(i+3)
    have E := hBack (0 : K) w j
    rw [zero_mul,sub_zero,show j+3=n-i by unfold j; omega,
      show j+1=n-(i+2) by unfold j; omega,Nat.cast_sub (by omega : i ≤ n)] at E
    exact E
  rw [jetZero (by omega : n < i+3)]
  by_cases ll : n < i
  · rw [jetZero ll,jetZero (by omega : n < i+2)]; ring
  rcases (show n=i ∨ n=i+1 ∨ n=i+2 by omega) with e|e|e
  · rw [jetZero (by omega : n < i+2),e]; ring
  · rw [jetH (by omega : i ≤ n),show n-i=1 by omega,hOne,jetZero (by omega : n < i+2)]
    ring
  · rw [jetH (by omega : i ≤ n),jetH (by omega : i+2 ≤ n),
      show n-i=2 by omega,show n-(i+2)=0 by omega,e]
    push_cast
    linear_combination -(hTwo (0:K) w)

structure Column (c : Chart K) (s : Radius) (h : ℕ) (w : K) where
  J : ℕ → K
  fix : ∀ i, Fixed c (J i)
  step : ∀ i, Bnd s 40 (J (i+3) - (((h:K)-i)*J i - w * J (i+2)))

def low (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p) (ht : t ≤ 1) :
    Column c s h w where
  J i := jet (h+t*c.p) i w
  fix := jetFixed (by have := Nat.mul_le_mul_right c.p ht; omega) fw
  step i := by
    rw [jetStep]
    push_cast
    have hn : h+t*c.p < 2*c.p := by have := Nat.mul_le_mul_right c.p ht; omega
    convert (sc.deep.left (IsUltrametricDist.norm_natCast_le_one K t)).right
      (jetFixed hn fw i).le using 1
    ring

namespace Column
def combine (F G : Column c s h w) (a b : K) (fa : Fixed c a) (fb : Fixed c b) :
    Column c s h w where
  J i := a*F.J i + b*G.J i
  fix i := (fa.mul (F.fix i)).add (fb.mul (G.fix i))
  step i := by
    convert ((F.step i).left fa.le).add ((G.step i).left fb.le) using 1
    ring

omit [CharZero K] in
lemma vanish (F : Column c s h w) (fw : Fixed c w)
    (a : ‖F.J 0‖ < 1) (b : ‖F.J 1‖ < 1) (d : ‖F.J 2‖ < 1) (i : ℕ) :
    ‖F.J i‖ < 1 := by
  induction i using Nat.strong_induction_on with
  | h i ih =>
    match i with
    | 0 => exact a
    | 1 => exact b
    | 2 => exact d
    | j+3 =>
      have e := (F.step j).sm (by decide)
      have l : ‖((h:K)-j)*F.J j - w*F.J (j+2)‖ < 1 := by
        rw [sub_eq_add_neg]
        apply (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        rw [norm_neg]
        exact max_lt ((leftBound ((Fixed.nat c h).sub (Fixed.nat c j)).le le_rfl).trans_lt
          (ih j (by omega))) ((leftBound fw.le le_rfl).trans_lt (ih _ (by omega)))
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt (max_lt e l)
end Column

def Independent (F G : Column c s h w) : Prop :=
  ∀ a b : K, Fixed c a → Fixed c b →
    (∀ i, i ≤ 2 → ‖a*F.J i + b*G.J i‖ < 1) → ‖a‖ < 1 ∧ ‖b‖ < 1

theorem rank (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p) :
    Independent (low sc fw hh (show 0 ≤ 1 by decide)) (low sc fw hh (show 1 ≤ 1 by decide)) := by
  intro a b fa fb drop
  let F := low sc fw hh (show 0 ≤ 1 by decide)
  let G := low sc fw hh (show 1 ≤ 1 by decide)
  have e (i : ℕ) : ‖a * jet h i w + b * jet (h+c.p) i w‖ < 1 := by
    have v := (F.combine G a b fa fb).vanish fw (drop 0 (by decide))
      (drop 1 (by decide)) (drop 2 (by decide)) i
    simpa only [Column.combine,F,G,low,zero_mul,one_mul,Nat.add_zero] using v
  have hp := c.large
  have s1 (j : ℕ) (hj : 0 < j) (jp : j ≤ c.p) : ‖b * H 0 w (c.p-j)‖ < 1 := by
    have q := e (h+j)
    rwa [jetZero (by omega : h < h+j),jetH (by omega : h+j ≤ h+c.p),
      show h+c.p-(h+j) = c.p-j by omega,mul_zero,zero_add] at q
  have mb : ‖b‖ < 1 := by
    by_contra! v
    have eb := le_antisymm fb.le v
    have p1 := s1 1 (by decide) (by omega)
    have p2 := s1 2 (by decide) (by omega)
    have p3 := s1 3 (by decide) (by omega)
    rw [unitStrip eb] at p1 p2 p3
    let r := max ‖H 0 w (c.p-3)‖ (max ‖H 0 w (c.p-2)‖ ‖H 0 w (c.p-1)‖)
    have bad : ‖H 0 w 0‖ ≤ r := by
      refine backAll (by simp) fw.le (c.p-3) (le_max_left _ _) ?_ ?_ 0 (by omega)
      · rw [show c.p-3+1=c.p-2 by omega]
        exact le_max_of_le_right (le_max_left _ _)
      · rw [show c.p-3+2=c.p-1 by omega]
        exact le_max_of_le_right (le_max_right _ _)
    rw [hZero,norm_one] at bad
    exact (max_lt p3 (max_lt p2 p1)).not_ge bad
  have l := e h
  rw [jetH le_rfl,Nat.sub_self,hZero,mul_one] at l
  have v := (leftBound (jetFixed (by omega : h+c.p < 2*c.p) fw h).le le_rfl).trans_lt mb
  rw [mul_comm] at v
  refine ⟨?_,mb⟩
  simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt
    (max_lt l (show ‖-(b*jet (h+c.p) h w)‖ < 1 by rwa [norm_neg]))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

namespace Column

def part (F : Column c s h w) (x z : K) (d i j : ℕ) :=
  x^i / fac K i * (z^j / (2^j * fac K j) * F.J (d+i+2*j))

def val (F : Column c s h w) (x z : K) (d : ℕ) :=
  ∑ i ∈ Finset.range c.p, ∑ j ∈ Finset.range c.p, F.part x z d i j

omit [CharZero K] in
lemma combined (F G : Column c s h w) (fa : Fixed c a) (fb : Fixed c b) :
    (F.combine G a b fa fb).val x z d = a*F.val x z d + b*G.val x z d := by
  simp only [val,Finset.mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  unfold part combine
  ring

lemma asTile (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p) (ht : t ≤ 1) :
    tile c h t d x (w+z) = fac K h * (low sc fw hh ht).val x z d := by
  rw [tileSeries hh ht,val]
  have hn : h+t*c.p < 2*c.p := by have := Nat.mul_le_mul_right c.p ht; omega
  simp only [heatSeries hn,Finset.mul_sum,part,low]

omit [CharZero K] in
lemma partSize (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z)
    (hi : i < c.p) (hj : j < c.p) (d : ℕ) :
    Bnd s (i+2*j) (F.part x z d i j) := by
  have a := (hx.pw i).dv (factSmall c hi)
  rw [one_mul] at a
  have b := (hz.pw j).dv (show ‖(2:K)^j * fac K j‖ = 1 by
    rw [norm_mul,norm_pow,c.two,one_pow,factSmall c hj,mul_one])
  exact a.mul (b.right (F.fix _).le)

omit [CharZero K] in
lemma trim {p m : ℕ} (h : m ≤ p) (f : ℕ → K)
    (e : ∀ i, m ≤ i → i < p → Bnd s n (f i)) :
    Bnd s n ((∑ i ∈ Finset.range p, f i) - ∑ i ∈ Finset.range m, f i) := by
  rw [← Finset.sum_sdiff_eq_sub (Finset.range_mono h)]
  refine Bnd.many _ _ fun i hi => ?_
  simp only [Finset.mem_sdiff,Finset.mem_range,not_lt] at hi
  exact e i hi.2 hi.1

def cut (F : Column c s h w) (x z : K) (d m : ℕ) :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range ((m+1-i)/2), F.part x z d i j

omit [CharZero K] in
lemma tail (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z)
    (d m : ℕ) (hm : m ≤ 8 := by decide) :
    Bnd s m (F.val x z d - F.cut x z d m) := by
  have hp := c.large
  refine Bnd.join (trim (by omega : m ≤ c.p) _ fun i il ih =>
    Bnd.many _ _ fun j jh => (F.partSize hx hz ih (Finset.mem_range.mp jh) d).weaken
      (by omega)) ?_
  rw [cut,← Finset.sum_sub_distrib]
  refine Bnd.many _ _ fun i hi => trim (by omega) _ fun j jl jh => ?_
  rw [Finset.mem_range] at hi
  exact (F.partSize hx hz (by omega) jh d).weaken (by omega)

omit [CharZero K] in
lemma atZero (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z) (d : ℕ) :
    Bnd s 1 (F.val x z d - F.J d) := by
  have e := F.tail hx hz d 1
  have r : F.cut x z d 1 = F.J d := by
    norm_num [cut,part,fac,Nat.factorial]
  rwa [r] at e

omit [CharZero K] in
lemma bounded (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z) (d : ℕ) :
    ‖F.val x z d‖ ≤ 1 := by
  have e := F.atZero hx hz d
  simpa using addBound e.le (F.fix d).le

omit [CharZero K] in
lemma near (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z) (d : ℕ) :
    Bnd s 2 (F.val x z d - (F.J d + x * F.J (d+1))) := by
  have e := F.tail hx hz d 2
  have r : F.cut x z d 2 = F.J d + x * F.J (d+1) := by
    norm_num [cut,part,fac,Nat.factorial,Finset.sum_range_succ]
  rwa [r] at e

lemma quad (F : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z) (d : ℕ) :
    Bnd s 3 (F.val x z d - (F.J d + x * F.J (d+1) + (x^2+z)/2 * F.J (d+2))) := by
  have e := F.tail hx hz d 3
  have r : F.cut x z d 3 = F.J d + x * F.J (d+1) + (x^2+z)/2 * F.J (d+2) := by
    norm_num [cut,part,fac,Nat.factorial,Finset.sum_range_succ]
    ring
  rwa [r] at e
end Column

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

namespace Column
omit [CharZero K] in
lemma powerDiv (hx : Bnd s 1 x) (hy : Bnd s 1 y) (j : ℕ) :
    Bnd s j ((x^(j+1)-y^(j+1))/(x-y)) := by
  by_cases e : x = y
  · simp only [e,sub_self,zero_div]
    exact Bnd.zro s _
  induction j with
  | zero =>
    rw [pow_one,pow_one,div_self (sub_ne_zero.mpr e)]
    exact Bnd.base s (norm_one.le)
  | succ j ih =>
    have id : (x^(j+1+1)-y^(j+1+1))/(x-y) =
        (x^(j+1)-y^(j+1))/(x-y)*x + y^(j+1) := by
      have := sub_ne_zero.mpr e
      field_simp
      ring
    rw [id]
    exact (ih.mul hx).add (by simpa only [one_mul] using hy.pw (j+1))

def between (F : Column c s h w) (x y z : K) (d : ℕ) :=
  (F.val x z d - F.val y z d)/(x-y)

lemma divide (F : Column c s h w) (hx : Bnd s 1 x) (hy : Bnd s 1 y)
    (hz : Bnd s 2 z) (ne : x ≠ y) (d : ℕ) :
    Bnd s 2 (F.between x y z d - (F.J (d+1)+(x+y)/2*F.J (d+2))) := by
  have hp := c.large
  have E (i j : ℕ) (hi : i < c.p) (hj : j < c.p) (l : 3 ≤ i+2*j) :
      Bnd s 2 ((F.part x z d i j - F.part y z d i j)/(x-y)) := by
    cases i with
    | zero =>
      simp only [part,pow_zero,sub_self,zero_div]
      exact Bnd.zro _ _
    | succ i =>
      have g := (powerDiv hx hy i).dv (factSmall c hi)
      have m := (hz.pw j).dv (show ‖(2:K)^j * fac K j‖ = 1 by
        rw [norm_mul,norm_pow,c.two,one_pow,factSmall c hj,mul_one])
      convert (g.mul (m.right (F.fix (d+(i+1)+2*j)).le)).weaken
        (by omega : 2 ≤ i+2*j) using 1
      unfold part
      ring
  let f i j := (F.part x z d i j-F.part y z d i j)/(x-y)
  have t : F.between x y z d =
      ∑ i ∈ Finset.range c.p, ∑ j ∈ Finset.range c.p, f i j := by
    simp only [between,val,← Finset.sum_sub_distrib,div_eq_mul_inv,Finset.sum_mul,f]
  rw [t]
  have cut : (∑ i ∈ Finset.range 3, ∑ j ∈ Finset.range ((4-i)/2), f i j) =
      F.J (d+1)+(x+y)/2*F.J (d+2) := by
    have nz := sub_ne_zero.mpr ne
    norm_num [f,part,fac,Nat.factorial,Finset.sum_range_succ]
    field_simp
    ring
  rw [← cut]
  refine Bnd.join (trim (by omega : 3 ≤ c.p) (fun i => ∑ j ∈ Finset.range c.p, f i j)
    fun i il ih => Bnd.many _ _ fun j jh => E i j ih (Finset.mem_range.mp jh) (by omega)) ?_
  rw [← Finset.sum_sub_distrib]
  refine Bnd.many _ _ fun i hi => trim (by omega) _ fun j jl jh => ?_
  rw [Finset.mem_range] at hi
  exact E i j (by omega) jh (by omega)
end Column

omit [CharZero K] in
lemma productError (a1 : ‖a‖ ≤ 1) (y1 : ‖y‖ ≤ 1)
    (h : Bnd s i (x-a)) (l : Bnd s i (y-b)) :
    Bnd s i (x*y-a*b) := by
  convert (h.right y1).add (l.left a1) using 1
  ring

omit [CharZero K] in
lemma addError (h : Bnd s i (x-a)) (l : Bnd s i (y-b)) :
    Bnd s i ((x+y)-(a+b)) := by
  convert h.add l using 1
  ring

omit [CharZero K] in
lemma subError (h : Bnd s i (x-a)) (l : Bnd s i (y-b)) :
    Bnd s i ((x-y)-(a-b)) := by
  convert h.sub l using 1
  ring

def wedge (F G : Column c s h w) (x z : K) :=
  F.val x z 0 * G.val x z 1 - G.val x z 0 * F.val x z 1

def Jdet (F G : Column c s h w) (i j : ℕ) := F.J i * G.J j - G.J i * F.J j

omit [CharZero K] in
lemma fixedDet (F G : Column c s h w) (i j : ℕ) : Fixed c (Jdet F G i j) :=
  ((F.fix i).mul (G.fix j)).sub ((G.fix i).mul (F.fix j))

omit [CharZero K] in
lemma wedge0 (F G : Column c s h w) (hx : Bnd s 1 x) (hz : Bnd s 2 z) :
    Bnd s 1 (wedge F G x z - Jdet F G 0 1) :=
  subError (productError (F.fix 0).le (G.bounded hx hz 1) (F.atZero hx hz 0) (G.atZero hx hz 1))
    (productError (G.fix 0).le (F.bounded hx hz 1) (G.atZero hx hz 0) (F.atZero hx hz 1))

omit [CharZero K] [IsUltrametricDist K] in
lemma wedgeDiff (F G : Column c s h w) (x y z : K) :
    (wedge F G x z - wedge F G y z)/(x-y) =
    F.val x z 0 * G.between x y z 1 + F.between x y z 0 * G.val y z 1 -
    (G.val x z 0 * F.between x y z 1 + G.between x y z 0 * F.val y z 1) := by
  unfold wedge Column.between
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

omit [CharZero K] in
lemma prodLin {v r : K} (e : Bnd s 2 (x-(a+v))) (g : Bnd s 2 (y-(b+r)))
    (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (l : Bnd s 1 v) (m : Bnd s 1 r) :
    Bnd s 2 (x*y-(a*b+v*b+a*r)) := by
  have er := productError (addBound ha l.le) (by simpa using addBound g.le (addBound hb m.le)) e g
  convert er.add (l.mul m) using 1
  ring

lemma firstDiff (F G : Column c s h w) (hx : Bnd s 1 x) (hy : Bnd s 1 y)
    (hz : Bnd s 2 z) (ne : x ≠ y) :
    Bnd s 2 ((wedge F G x z - wedge F G y z)/(x-y) -
      (Jdet F G 0 2 + (x+y)/2*(Jdet F G 0 3 + Jdet F G 1 2))) := by
  have l := (hx.add hy).dv c.two
  have p (A B : Column c s h w) := addError
    (prodLin (A.near hx hz 0) (B.divide hx hy hz ne 1) (A.fix 0).le (B.fix 2).le
      (hx.right (A.fix _).le) (l.right (B.fix _).le))
    (prodLin (A.divide hx hy hz ne 0) (B.near hy hz 1) (A.fix 1).le (B.fix 1).le
      (l.right (A.fix _).le) (hy.right (B.fix _).le))
  rw [wedgeDiff]
  convert subError (p F G) (p G F) using 1
  unfold Jdet
  ring

structure BasePair (F G : Column c s h w) : Prop where
  f : Bnd s 40 (F.J 0)
  g : Bnd s 40 (G.J 0)
  det : ‖Jdet F G 1 2‖ = 1

omit [CharZero K] in
theorem basePair (sc : Scale c s) (ind : Independent F G)
    (ab : Bnd s 1 (Jdet F G 0 1)) (ac : Bnd s 1 (Jdet F G 0 2)) :
    BasePair F G := by
  have bad (a b : K) (fa : Fixed c a) (fb : Fixed c b)
      (e : Bnd s 1 (a*F.J 0-b*G.J 0))
      (f : Bnd s 1 (a*F.J 1-b*G.J 1))
      (g : Bnd s 1 (a*F.J 2-b*G.J 2)) : ‖a‖ < 1 ∧ ‖b‖ < 1 := by
    have m : Fixed c (-b) := by simpa using (fixedZero c).sub fb
    have t := ind a (-b) fa m (by
      intro j hj
      simp only [neg_mul,← sub_eq_add_neg]
      interval_cases j
      · exact e.sm (by decide)
      · exact f.sm (by decide)
      · exact g.sm (by decide))
    simpa only [norm_neg] using t
  have z (x : K) : Bnd s 1 (x-x) := by rw [sub_self]; exact Bnd.zro _ _
  have v := bad _ _ (G.fix 0) (F.fix 0)
    (by rw [mul_comm]; exact z _) ab.rev ac.rev
  have ef := (F.fix 0).lift sc v.2
  have eg := (G.fix 0).lift sc v.1
  refine ⟨ef,eg,le_antisymm (fixedDet F G 1 2).le ?_⟩
  by_contra! sm
  have h12 := ((fixedDet F G 1 2).lift sc sm).weaken (by decide : 1 ≤ 40)
  have one := bad _ _ (G.fix 1) (F.fix 1)
    (by unfold Jdet at ab; rwa [mul_comm (G.J 1),mul_comm (F.J 1)])
    (by rw [mul_comm]; exact z _) h12.rev
  have two := bad _ _ (G.fix 2) (F.fix 2)
    (by unfold Jdet at ac; rwa [mul_comm (G.J 2),mul_comm (F.J 2)])
    (by unfold Jdet at h12; rwa [mul_comm (G.J 2),mul_comm (F.J 2)]) (by rw [mul_comm]; exact z _)
  have m := ind 1 0 (fixedOne c) (fixedZero c) (by
    intro j hj
    simp only [one_mul,zero_mul,add_zero]
    interval_cases j
    · exact v.2
    · exact one.2
    · exact two.2)
  exact (lt_irrefl (1:ℝ)) (by simpa only [norm_one] using m.1)

omit [CharZero K] in
lemma BasePair.small (q : BasePair F G) (i : ℕ) :
    Bnd s 40 (Jdet F G 0 i) :=
  (q.f.right (G.fix _).le).sub (q.g.right (F.fix _).le)

lemma center (sc : Scale c s) (ind : Independent F G) (hx : Bnd s 1 x) (hy : Bnd s 1 y)
    (hz : Bnd s 2 z) (ne : x ≠ y)
    (a : Bnd s 1 (wedge F G x z))
    (b : Bnd s 2 ((wedge F G x z - wedge F G y z)/(x-y))) :
    BasePair F G ∧ Bnd s 2 (x+y) := by
  have e := (wedge0 F G hx hz).recover a
  have g := (firstDiff F G hx hy hz ne).recover b
  have l := (hx.add hy).dv c.two
  have r := l.right (addBound (fixedDet F G 0 3).le (fixedDet F G 1 2).le)
  have ac : Bnd s 1 (Jdet F G 0 2) := by simpa using (g.weaken (by decide : 1 ≤ 2)).sub r
  have q := basePair sc ind e ac
  refine ⟨q,?_⟩
  have t : Bnd s 2 ((x+y)/2 * Jdet F G 1 2) := by
    convert (g.sub ((q.small 2).weaken (by decide : 2 ≤ 40))).sub
      (((q.small 3).left l.le).weaken (by decide : 2 ≤ 40)) using 1
    ring
  rwa [Bnd,norm_mul,q.det,mul_one,norm_div,c.two,div_one] at t

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

omit [CharZero K] in
lemma u3 (c : Chart K) : ‖(3:K)‖ = 1 := by
  have := c.large
  simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))

omit [CharZero K] in
lemma u6 (c : Chart K) : ‖(6:K)‖ = 1 := by
  have := c.large
  simpa using (natUnit (c:=c) (by decide : 0 < 6) (by omega))

def quadTerm (x z : K) := (x^2+z)/2
def cubTerm (x z : K) := x^3/6+x*z/2

omit [CharZero K] in
lemma lowSize (c : Chart K) (hx : Bnd s 1 x) (hz : Bnd s 2 z) :
    Bnd s 2 (quadTerm x z) ∧ Bnd s 3 (cubTerm x z) :=
  ⟨((hx.pw 2).add hz).dv c.two,((hx.pw 3).dv (u6 c)).add ((hx.mul hz).dv c.two)⟩

lemma cubic (F : Column c s h w) (e : Bnd s 40 (F.J 0))
    (hx : Bnd s 1 x) (hz : Bnd s 2 z) :
    Bnd s 4 (F.val x z 0 - (x*F.J 1 + quadTerm x z*F.J 2 - cubTerm x z*(w*F.J 2))) ∧
    Bnd s 3 (F.val x z 1 - (F.J 1 + x*F.J 2 - quadTerm x z*(w*F.J 2))) := by
  have j : Bnd s 40 (F.J 3+w*F.J 2) := by
    convert (F.step 0).add (e.left (Fixed.nat c h).le) using 1
    push_cast
    ring
  obtain ⟨l,m⟩ := lowSize c hx hz
  have r : F.cut x z 0 4 = F.J 0 + x*F.J 1 + quadTerm x z*F.J 2 + cubTerm x z*F.J 3 := by
    norm_num [Column.cut,Column.part,fac,Nat.factorial,
      Finset.sum_range_succ,quadTerm,cubTerm]
    ring
  have a := F.tail hx hz 0 4
  rw [r] at a
  constructor
  · convert a.add ((e.add (j.left m.le)).weaken (by decide : 4 ≤ 40)) using 1
    ring
  · convert (F.quad hx hz 1).add ((j.left l.le).weaken (by decide : 3 ≤ 40)) using 1
    unfold quadTerm
    ring

def localForm (w x z : K) := (x^2-z)/2 - w*x^3/3

lemma wedgeCubic (fw : Fixed c w) (q : BasePair F G) (hx : Bnd s 1 x) (hz : Bnd s 2 z)
    (ex : Bnd s 4 (wedge F G x z)) : Bnd s 4 (localForm w x z) := by
  obtain ⟨l,m⟩ := lowSize c hx hz
  have p (A B : Column c s h w) (f : Bnd s 40 (A.J 0)) (g : Bnd s 40 (B.J 0)) :
      Bnd s 4 (A.val x z 0*B.val x z 1 -
        (x*A.J 1*B.J 1 + x^2*A.J 1*B.J 2 + quadTerm x z*A.J 2*B.J 1 -
         cubTerm x z*w*A.J 2*B.J 1 - x*quadTerm x z*w*A.J 1*B.J 2 +
         x*quadTerm x z*A.J 2*B.J 2)) := by
    have a := (cubic A f hx hz).1
    have b := (cubic B g hx hz).2
    have v := ((hx.right (A.fix 1).le).add
      ((l.right (A.fix 2).le).weaken (by decide : 1 ≤ 2))).sub
        ((m.right (leftBound fw.le (A.fix 2).le)).weaken (by decide : 1 ≤ 3))
    have t := (a.right (B.bounded hx hz 1)).add (v.mul b)
    have j := (l.right (A.fix 2).le).mul (l.right (leftBound fw.le (B.fix 2).le))
    have r := (m.right (leftBound fw.le (A.fix 2).le)).mul
      ((hx.right (B.fix 2).le).sub ((l.right (leftBound fw.le (B.fix 2).le)).weaken
        (by decide : 1 ≤ 2)))
    convert (t.sub j).sub r using 1
    ring
  have e : Bnd s 4 (wedge F G x z - localForm w x z * Jdet F G 1 2) := by
    convert subError (p F G q.f q.g) (p G F q.g q.f) using 1
    unfold wedge localForm Jdet quadTerm cubTerm
    ring
  have g := e.recover ex
  rwa [Bnd,norm_mul,q.det,mul_one] at g

omit [CharZero K] in
lemma localQuad (c : Chart K) (hw : ‖w‖ ≤ 1) (hx : Bnd s 1 x)
    (e : Bnd s 4 (localForm w x z)) : Bnd s 3 (x^2-z) := by
  have a := (e.weaken (by decide : 3 ≤ 4)).add (((hx.pw 3).left hw).dv (u3 c))
  unfold localForm at a
  rwa [sub_add_cancel,Bnd,norm_div,c.two,div_one] at a

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

omit [CharZero K] [IsUltrametricDist K] in
lemma oneLayer (e : ‖x‖ ≤ s.r) : Bnd s 1 x := by rwa [Bnd,pow_one]

omit [CharZero K] [IsUltrametricDist K] in
lemma layer (e : Bnd s 1 x) : ‖x‖ ≤ s.r := by rwa [Bnd,pow_one] at e

omit [CharZero K] [IsUltrametricDist K] in
lemma deeper (e : Bnd s 2 x) : ‖x‖ < s.r := by
  rw [Bnd,pow_succ,pow_one] at e
  exact e.trans_lt (mul_lt_of_lt_one_right s.pos s.lt)

structure Opposite (s : Radius) (x y t : K) : Prop where
  size : ‖t‖ = s.r
  ax : Bnd s 2 (x-t)
  byy : Bnd s 2 (y-(-t))

namespace Opposite
omit [CharZero K] in
lemma normA (e : Opposite s x y z) : ‖x‖ = s.r :=
  (closeNorm ((deeper e.ax).trans_eq e.size.symm)).trans e.size
omit [CharZero K] in
lemma normB (e : Opposite s x y z) : ‖y‖ = s.r := by
  have n : ‖-z‖ = s.r := by rw [norm_neg,e.size]
  exact (closeNorm ((deeper e.byy).trans_eq n.symm)).trans n
end Opposite

omit [CharZero K] in
lemma signPair (c : Chart K) (hx : Bnd s 1 x) (ht : Bnd s 1 z)
    (maximal : s.r ≤ max ‖x‖ (max ‖y‖ ‖z‖))
    (a : Bnd s 3 (x^2-z^2)) (m : Bnd s 2 (x+y)) :
    ‖x-y‖ = s.r ∧ ∃ t : K, t^2=z^2 ∧ Opposite s x y t := by
  have nx : ‖x‖ = s.r := by
    refine le_antisymm (layer hx) ?_
    by_contra! v
    have ny : ‖y‖ < s.r := by
      simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt
        (max_lt (deeper m) (show ‖-x‖ < s.r by rwa [norm_neg]))
    have u : ‖z‖ = s.r := le_antisymm (layer ht)
      (le_of_not_gt fun g => (max_lt v (max_lt ny g)).not_ge maximal)
    have b : ‖x^2-z^2‖ < ‖z^2‖ := by
      rw [norm_pow,u]
      exact lt_of_le_of_lt a (by rw [pow_succ s.r 2]; exact mul_lt_of_lt_one_right (pow_pos s.pos 2) s.lt)
    have e := closeNorm b
    rw [norm_pow,norm_pow,u] at e
    exact (pow_lt_pow_left₀ v (norm_nonneg _) (by decide : 2 ≠ 0)).ne e
  have q : ‖2*x‖ = s.r := by rw [norm_mul,c.two,one_mul,nx]
  have g : ‖x-y‖ = s.r := by
    refine (closeNorm ?_).trans q
    rw [show x-y-2*x = -(x+y) by ring,norm_neg,q]
    exact deeper m
  have t (v : K) (b : v^2=z^2) (d : Bnd s 2 (x-v)) :
      ∃ t : K, t^2=z^2 ∧ Opposite s x y t := by
    have n := closeNorm (by rw [norm_sub_rev]; exact (deeper d).trans_eq nx.symm : ‖v-x‖ < ‖x‖)
    refine ⟨v,b,n.trans nx,d,?_⟩
    convert m.sub d using 1
    ring
  refine ⟨g,?_⟩
  have e : Bnd s (1+2) ((x+z)*(x-z)) := by
    rw [show (x+z)*(x-z)=x^2-z^2 by ring]
    exact a
  rcases lt_or_ge ‖x+z‖ s.r with l|l
  · have d : ‖x-z‖ = s.r := by
      refine (closeNorm ?_).trans q
      rw [show x-z-2*x = -(x+z) by ring,norm_neg,q]
      exact l
    rw [mul_comm] at e
    exact t (-z) (neg_sq z) (by rw [sub_neg_eq_add]; exact e.cancel (by rwa [pow_one]))
  · have d := le_antisymm (layer (hx.add ht)) l
    exact t z rfl (e.cancel (by rwa [pow_one]))

lemma signedCenter (c : Chart K) (hw : ‖w‖ ≤ 1) (gap : ‖x-y‖ = s.r)
    (m : Bnd s 2 (x+y)) (a : Bnd s 4 (localForm w x z))
    (b : Bnd s 4 (localForm w y z)) :
    Bnd s 3 (x+y-(-(2:K)*w/3)*x*y) := by
  have g : Bnd s (1+3) ((x-y)*((x+y)/2-w*(x^2+x*y+y^2)/3)) := by
    convert a.sub b using 1
    unfold localForm
    ring
  have d := g.cancel (by rwa [pow_one])
  have e := ((m.pw 2).left hw).dv (u3 c)
  convert (d.add (e.weaken (by decide : 3 ≤ 4))).left c.two.le using 1
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

omit [CharZero K] in
lemma scaledFresh (c : Chart K) (ha : Bnd s 1 a) (hb : Bnd s 1 b) :
    ‖(a+b)^c.p-(a^c.p+b^c.p)‖ ≤ ‖(c.p:K)‖ * s.r^c.p := by
  have basic {u v : K} (n : ‖v‖ ≤ s.r) (l : ‖u‖ ≤ ‖v‖) :
      ‖(u+v)^c.p-(u^c.p+v^c.p)‖ ≤ ‖(c.p:K)‖ * s.r^c.p := by
    by_cases e : v=0
    · simp only [e,add_zero,zero_pow c.prime.ne_zero,sub_self,norm_zero]
      exact mul_nonneg (norm_nonneg _) (pow_pos s.pos _).le
    have m := mixedTerms c.prime
      (show ‖u/v‖ ≤ 1 by rw [norm_div]; exact (div_le_one (norm_pos_iff.mpr e)).mpr l)
      (norm_one (α:=K)).le
    have t := times m (show ‖v^c.p‖ ≤ s.r^c.p by
      rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) n _)
    rwa [sub_mul,← mul_pow,add_mul,add_mul,← mul_pow,div_mul_cancel₀ _ e,one_mul,one_pow,one_mul] at t
  rcases le_total ‖a‖ ‖b‖ with l|l
  · exact basic (layer hb) l
  · rw [add_comm,add_comm (a^c.p)]; exact basic (layer ha) l

variable {D L : K}
omit [CharZero K] in
theorem poweredCenter (nd : D^2 = (c.p:K)) (sz : ‖x‖ = s.r) (hy : Bnd s 1 y)
    (hl : Fixed c L) (X : Near c s (x^c.p/D)) (Y : Near c s (y^c.p/D))
    (a : Bnd s 3 (x+y-L*x*y)) :
    Near c s ((x^c.p/D+y^c.p/D)/D) := by
  have hp := c.large
  have hpos : 0 < ‖(c.p:K)‖ := by rw [c.charNorm]; exact pow_pos c.pos _
  have dn : D ≠ 0 := by
    intro e
    simp [e] at nd
    rw [← nd,norm_zero] at hpos
    exact (lt_irrefl _) hpos
  have small : s.r^c.p ≤ ‖D‖ := by
    have e := X.le
    rw [norm_div,div_le_one (norm_pos_iff.mpr dn),norm_pow,sz] at e
    exact e
  have de : Bnd s 1 x := oneLayer sz.le
  have m := scaledFresh c de hy
  have p := scaledFresh c (((de.left hl.le).mul hy).weaken (by decide : 1 ≤ 2))
    (a.weaken (by decide : 1 ≤ 3))
  rw [add_sub_cancel] at p
  have e : ‖(x+y-L*x*y)^c.p‖ ≤ ‖(c.p:K)‖ * s.r^c.p := by
    have t := a.pw c.p
    rw [Bnd,Nat.mul_comm 3,pow_mul] at t
    rw [← nd,norm_pow D]
    rw [pow_succ] at t
    exact t.trans (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (pow_pos s.pos _).le small 2) (pow_pos s.pos _).le)
  have l : ‖x^c.p+y^c.p-(L*x*y)^c.p‖ ≤ ‖(c.p:K)‖*s.r^c.p := by
    convert addBound (subBound p m) e using 2
    ring
  have n := ((Near.const s (hl.pow c.p)).mul X).mul Y
  apply n.perturb
  rw [show (x^c.p/D+y^c.p/D)/D - L^c.p*(x^c.p/D)*(y^c.p/D) =
    (x^c.p+y^c.p-(L*x*y)^c.p)/D^2 by simp only [mul_pow]; field_simp,nd]
  rw [Bnd,norm_div,div_le_iff₀ hpos,mul_comm (s.r^9)]
  exact l.trans (mul_le_mul_of_nonneg_left (s.drop (by omega : 9 ≤ c.p)) hpos.le)

omit [CharZero K] in
lemma highHeat (sc : Scale c s) (fw : Fixed c w) (e : Bnd s 1 z) :
    Near c s (-((w+z^2)^c.p)) := by
  apply Near.neg
  apply (Near.const s (fw.pow c.p)).perturb
  have h := c.large
  have l := (mixedTerms c.prime fw.le (e.pw 2).le).trans (show ‖(c.p:K)‖ ≤ s.r^9 from
    sc.deep.weaken (by decide))
  rw [Bnd]
  convert addBound l (show ‖(z^2)^c.p‖ ≤ s.r^9 from
    ((e.pw 2).pw c.p).weaken (by omega)) using 2
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}

variable {D U X r π : K}
structure Raw (F G : Column c s h w) (k : ℕ) (x z X U D : K) : Prop where
  size : ‖X‖ ≤ 1
  pivot : ‖herm X U D k‖ = 1 ∨ ‖Q k X U D‖ = 1
  minor : ‖wedge F G x z‖ ≤ ‖D‖
  rows : ∀ d ≤ 1, ‖herm X U D k * F.val x z d +
      D * Q k X U D * G.val x z d‖ ≤ ‖D‖^2

def first (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p) :=
  low sc fw hh (by decide : 0 ≤ 1)
def second (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p) :=
  low sc fw hh (by decide : 1 ≤ 1)

omit [CharZero K] [IsUltrametricDist K] in
lemma rootEq (cube : π^3 = (c.p:K)) (er : r^2 = π) : (r^3)^2 = (c.p:K) := by
  rw [← pow_mul,Nat.mul_comm,pow_mul,er,cube]

theorem original (sc : Scale c s) (fw : Fixed c w) (hh : h < c.p)
    (lo : 1 ≤ k) (hk : k < c.p) (cov : Covers c.U) (cube : π^3 = (c.p:K))
    (er : r^2 = π) (hu : ‖w+z‖ = 1) (hx : ‖x‖ < 1)
    (hit : Hit (k*c.p+h) x (w+z)) :
    Raw (first sc fw hh) (second sc fw hh) k x z (x^c.p/r^3) (-((w+z)^c.p)) (r^3) := by
  let Y := loc c x π
  let V := heat c (w+z) π
  have pr : 0 < ‖π‖ := by rw [scaleOfCube cube]; exact pow_pos c.pos _
  have rn : r ≠ 0 := by
    intro H
    rw [H,zero_pow (by decide : 2 ≠ 0)] at er
    exact (norm_pos_iff.mp pr) er.symm
  have rv : r^2*V = -((w+z)^c.p) := by
    rw [er,show V = -((w+z)^c.p)/π from rfl]
    field_simp [norm_pos_iff.mp pr]
  have ry : r*Y = x^c.p/r^3 := by
    change r*(x^c.p/π^2) = _
    rw [← er]
    field_simp
  have hv : ‖r^2*V‖ = 1 := by rw [rv,norm_neg,norm_pow,hu,one_pow]
  have hot := c.lt.trans_eq hu.symm
  have zoom := heatZoom hh hk cov cube hit hx hu.le hot hv
  have rs := rootNorm (hotNorm cube hot) hv
  have rd : r*π = r^3 := by rw [← er]; ring
  have e := adjacent (c:=c) rs zoom.yl hv (k-1) (by omega)
  rw [Nat.sub_add_cancel lo] at e
  have bp : 0 < ‖r*π‖ := by rw [rd]; exact norm_pos_iff.mpr (pow_ne_zero _ rn)
  have le : ‖r*π‖ ≤ 1 := by rw [rd]; exact powBound rs.le _
  have sep : ‖r*π‖ ≤ ‖A r Y V k‖ ∨ ‖r*π‖ ≤ ‖B r Y V π k‖ := by
    rcases e with e|e
    · exact Or.inl (le.trans_eq e.symm)
    · right
      change ‖A r Y V (k-1)‖ = 1 at e
      simp only [B,norm_mul,norm_neg,natUnit lo hk,e,mul_one,le_refl]
  have ep : B r Y V π k = r^3 * Q k (x^c.p/r^3) (-((w+z)^c.p)) (r^3) := by
    unfold B Q
    rw [relative,ry,rv,rd]; ring
  have rel (d : ℕ) (l : d ≤ 1) :=
    twoBands zoom hh lo hk hv (d:=d) (by
      interval_cases d
      · rw [extract0]; exact hit.1
      · rw [extract1]; exact hit.2)
  refine ⟨by rw [← ry]; exact zoom.yl,?_,?_,?_⟩
  · change ‖A r Y V k‖ = 1 ∨ ‖A r Y V (k-1)‖ = 1 at e
    rw [relative,relative,ry,rv] at e
    unfold Q
    rwa [norm_mul,norm_neg,natUnit lo hk,one_mul]
  · have m := eliminateBands hh hx.le hu.le sep bp (rel 0 (by decide)) (rel 1 le_rfl)
    unfold minor at m
    simp only [Column.asTile sc fw hh (by decide : 0 ≤ 1),Column.asTile sc fw hh (by decide : 1 ≤ 1)] at m
    unfold wedge first second
    rw [← rd]
    apply le_trans _ m
    rw [show ∀ a b d e : K, fac K h*a*(fac K h*b)-fac K h*d*(fac K h*e) =
      fac K h^2*(a*b-e*d) by intros; ring, norm_mul,norm_pow,factSmall c hh,one_pow,one_mul]
  · intro d l
    have v := rel d l
    change ‖A r Y V k * tile c h 0 d x (w+z) + B r Y V π k * tile c h 1 d x (w+z)‖ ≤ _ at v
    rw [ep,relative,rv,ry,Column.asTile sc fw hh (by decide : 0 ≤ 1),
        Column.asTile sc fw hh (by decide : 1 ≤ 1),rd,mul_left_comm,mul_left_comm (r^3*_),
        ← mul_add,unitStrip (factSmall c hh)] at v
    exact v

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

omit [CharZero K] in
lemma strong (j : BasePair F G) (sc : Scale c s) (l : ‖F.J 1‖ < 1) :
    ‖F.J 2‖ = 1 ∧ ‖G.J 1‖ = 1 := by
  have e : ‖G.J 1*F.J 2‖ = 1 := by
    have v := ((F.fix 1).lift sc l).right (G.fix 2).le
    have E : ‖-(G.J 1*F.J 2)‖ = 1 := by
      refine closeUnit j.det (s.tiny (by decide : 0 < 40)) ?_
      unfold Jdet
      rw [show -(G.J 1*F.J 2)-(F.J 1*G.J 2-G.J 1*F.J 2) = -(F.J 1*G.J 2) by ring]
      exact v.neg
    rwa [norm_neg] at E
  exact ⟨le_antisymm (F.fix 2).le (e.symm.trans_le (leftBound (G.fix 1).le le_rfl)),
    le_antisymm (G.fix 1).le (e.symm.trans_le (by rw [mul_comm]; exact leftBound (F.fix 2).le le_rfl))⟩

omit [CharZero K] in
lemma slopeSize (j : BasePair F G) (sc : Scale c s) (nx : ‖x‖ = s.r)
    (hz : Bnd s 2 z) : s.r ≤ ‖F.val x z 1‖ := by
  have hx := oneLayer nx.le
  rcases (F.fix 1).le.eq_or_lt with e|e
  · exact s.lt.le.trans_eq (closeUnit e s.lt (layer (F.atZero hx hz 1))).symm
  have g : ‖x*F.J 2‖ = s.r := by rw [norm_mul,(strong j sc e).1,mul_one,nx]
  have l : Bnd s 2 (F.val x z 1-x*F.J 2) := by
    convert (F.near hx hz 1).add (((F.fix 1).lift sc e).weaken (by decide : 2 ≤ 40)) using 1
    ring
  exact ((closeNorm ((deeper l).trans_eq g.symm)).trans g).symm.le

def Holds (F G : Column c s h w) (x z R : K) :=
  ∀ d ≤ 1, Bnd s 9 (G.val x z d + R * F.val x z d)

omit [CharZero K] in
lemma usable (sc : Scale c s) (j : BasePair F G) (nx : ‖x‖ = s.r)
    (hz : Bnd s 2 z) (hd : Bnd s 20 D) (nd : D ≠ 0) (hu : Near c s U)
    (site : Raw F G k x z X U D) :
    Bnd s 9 (herm X U D k) ∧ ‖Q k X U D‖ = 1 ∧ Holds F G x z (ratio k X U D) := by
  have q : ‖Q k X U D‖ ≤ 1 := by
    rw [Q,norm_mul,norm_neg,← norm_mul]
    exact leftBound (IsUltrametricDist.norm_natCast_le_one K k)
      (hermBound site.size hu.le hd.le _)
  have hq : ‖D*Q k X U D‖ ≤ ‖D‖ := by rw [mul_comm]; exact leftBound q le_rfl
  have one := site.rows 1 le_rfl
  have v := G.bounded (oneLayer nx.le) hz 1
  have h : ‖herm X U D k * F.val x z 1‖ ≤ ‖D‖ := by
    simpa using subBound (one.trans (by rw [sq]; exact mul_le_of_le_one_left (norm_nonneg _) hd.le))
      (show ‖D*Q k X U D*G.val x z 1‖ ≤ ‖D‖ by rw [mul_comm]; exact leftBound v hq)
  have sm : Bnd s 9 (herm X U D k) := by
    rw [Bnd]
    apply le_of_mul_le_mul_right _ s.pos
    rw [← pow_succ]
    rw [norm_mul] at h
    exact (mul_le_mul_of_nonneg_left (slopeSize j sc nx hz) (norm_nonneg _)).trans
      (h.trans (hd.weaken (by decide : 10 ≤ 20)))
  have eq := site.pivot.resolve_left (sm.sm (by decide)).ne
  refine ⟨sm,eq,fun d l => ?_⟩
  have r := site.rows d l
  have nq := unitNe eq
  rw [show herm X U D k * F.val x z d + D * Q k X U D * G.val x z d =
    D*Q k X U D*(G.val x z d + ratio k X U D * F.val x z d) by
      unfold ratio; field_simp; ring,norm_mul,norm_mul,eq,mul_one,sq] at r
  exact (le_of_mul_le_mul_left r (norm_pos_iff.mpr nd)).trans
    (hd.weaken (by decide : 9 ≤ 20))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

structure Oriented (F G : Column c s h w) : Prop where
  f : Bnd s 40 (F.J 0)
  g : Bnd s 40 (G.J 0)
  slope : ‖F.J 1‖ = 1
  low : Bnd s 40 (G.J 1)
  curv : ‖G.J 2‖ = 1

omit [CharZero K] in
lemma ordinary (hx : Bnd s 1 x) (hz : Bnd s 2 z) (unit : ‖F.J 1‖ = 1)
    (a : Holds F G x z R) : Bnd s 1 (G.J 1 + R*F.J 1) := by
  have n := closeUnit unit s.lt (layer (F.atZero hx hz 1))
  have p : ‖R‖ ≤ 1 := by
    have t := subBound (a 1 le_rfl).le (G.bounded hx hz 1)
    rwa [add_sub_cancel_left,norm_mul,n,mul_one] at t
  convert ((a 1 le_rfl).weaken (by decide : 1 ≤ 9)).sub
    ((G.atZero hx hz 1).add ((F.atZero hx hz 1).left p)) using 1
  ring

omit [CharZero K] in
lemma inverseCase (hx : Bnd s 1 x) (hz : Bnd s 2 z) (sm : ‖F.J 1‖ < 1)
    (unit : ‖G.J 1‖ = 1) (a : Holds F G x z R) :
    1 < ‖R‖ ∧ Holds G F x z R⁻¹ := by
  have n := closeUnit unit s.lt (layer (G.atZero hx hz 1))
  have g : ‖F.val x z 1‖ < 1 := by
    simpa using (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((F.atZero hx hz 1).sm (by decide)) sm)
  have h : 1 < ‖R‖ := by
    by_contra! e
    have f := (leftBound e le_rfl).trans_lt g
    have t := (IsUltrametricDist.norm_add_le_max _ _).trans_lt
      (max_lt ((a 1 le_rfl).sm (by decide))
        (show ‖-(R*F.val x z 1)‖ < 1 by rwa [norm_neg]))
    simp [n] at t
  refine ⟨h,fun d l => ?_⟩
  have nr := norm_pos_iff.mp (zero_lt_one.trans h)
  convert (a d l).left (show ‖R⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ h.le) using 1
  field_simp
  ring

def Matched (F G : Column c s h w) (x y z R S : K) :=
  Holds F G x z R ∧ Holds F G y z S ∧ Bnd s 9 (R+S)

omit [CharZero K] in
theorem orient (sc : Scale c s) (q : BasePair F G) (hx : Bnd s 1 x)
    (hy : Bnd s 1 y) (hz : Bnd s 2 z) (e : Matched F G x y z R S) :
    ∃ L M : Column c s h w, ∃ a b : K, Oriented L M ∧ Matched L M x y z a b := by
  rcases e with ⟨ea,eb,es⟩
  rcases (F.fix 1).le.eq_or_lt with l|l
  · have t : Bnd s 1 (2*G.J 1) := by
      convert ((ordinary hx hz l ea).add (ordinary hy hz l eb)).sub
        ((es.right (F.fix 1).le).weaken (by decide : 1 ≤ 9)) using 1
      ring
    rw [Bnd,unitStrip c.two] at t
    have g := (G.fix 1).lift sc ((show Bnd s 1 (G.J 1) from t).sm (by decide))
    have j : ‖F.J 1 * G.J 2‖ = 1 := by
      apply closeUnit q.det (s.tiny (by decide : 0 < 40))
      unfold Jdet
      rw [sub_sub_cancel]
      exact g.right (F.fix _).le
    rw [norm_mul,l,one_mul] at j
    exact ⟨F,G,R,S,⟨q.f,q.g,l,g,j⟩,ea,eb,es⟩
  · obtain ⟨m,n⟩ := strong q sc l
    obtain ⟨ra,ra'⟩ := inverseCase hx hz l n ea
    obtain ⟨rb,rb'⟩ := inverseCase hy hz l n eb
    refine ⟨G,F,R⁻¹,S⁻¹,⟨q.g,q.f,n,(F.fix 1).lift sc l,m⟩,ra',rb',?_⟩
    have nr := norm_pos_iff.mp (zero_lt_one.trans ra)
    have ns := norm_pos_iff.mp (zero_lt_one.trans rb)
    convert (es.right (show ‖R⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ ra.le)).right
      (show ‖S⁻¹‖ ≤ 1 by rw [norm_inv]; exact inv_le_one_of_one_le₀ rb.le) using 1
    field_simp
    ring

theorem shiftSum (sc : Scale c s) (q : BasePair F G) (hx : Bnd s 1 x)
    (hy : Bnd s 1 y) (hz : Bnd s 2 z)
    (ea : Holds F G x z R) (eb : Holds F G y z S) (es : Near c s (R+S)) :
    ∃ L M : Column c s h w, ∃ a b : K, Oriented L M ∧ Matched L M x y z a b := by
  obtain ⟨v,fv,d⟩ := es
  let m := v/2
  have fm := fv.dv (fixedTwo c) c.two
  let J := F.combine G m 1 fm (fixedOne c)
  have u : BasePair F J := by
    refine ⟨q.f,?_,?_⟩
    · simpa only [J,Column.combine,one_mul] using (q.f.left fm.le).add q.g
    · rw [show Jdet F J 1 2 = Jdet F G 1 2 by unfold Jdet J Column.combine; ring]
      exact q.det
  apply orient (R:=R-m) (S:=S-m) sc u hx hy hz
  have t (a r : K) (l : Holds F G a z r) : Holds F J a z (r-m) := by
    intro i hi
    unfold J
    rw [Column.combined]
    convert l i hi using 1
    ring
  refine ⟨t x R ea,t y S eb,?_⟩
  convert d using 1
  unfold m
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

structure Frame (c : Chart K) where
  s : Radius
  h : ℕ
  w : K
  a : K
  b : K
  t : K
  L : Column c s h w
  M : Column c s h w
  A : K
  B : K
  base : Fixed c w
  unit : ‖w‖ = 1
  scale : Scale c s
  side : Opposite s a b t
  jets : Oriented L M
  errs : Matched L M a b (t^2) A B

omit [CharZero K] [IsUltrametricDist K] in
lemma depth (gap : Gap c x y) (nd : D^2 = (c.p:K)) :
    ‖D‖ ≤ ‖x-y‖^20 ∨ 1 < ‖x-y‖ := by
  by_cases l : ‖x-y‖ ≤ 1
  · left
    apply (pow_le_pow_iff_left₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) 20)
      (by decide : (2:ℕ) ≠ 0)).mp
    rw [← norm_pow,nd,← pow_mul]
    have hp := c.large
    exact le_trans gap (pow_le_pow_of_le_one (norm_nonneg _) l (by omega))
  exact Or.inr (lt_of_not_ge l)

lemma prepare (sc : Scale c s) (cov : Covers c.U)
    (fw : Fixed c w) (nw : ‖w‖ = 1) (lo : 1 ≤ k) (hi : k < c.p)
    (nd : D^2 = (c.p:K)) (dl : ‖D‖ ≤ ‖x-y‖^20)
    (ind : Independent F G)
    (hx : Bnd s 1 x) (hy : Bnd s 1 y) (hz : Bnd s 1 z)
    (mx : s.r ≤ max ‖x‖ (max ‖y‖ ‖z‖)) (ne : x ≠ y)
    (a : Raw F G k x (z^2) (x^c.p/D) (-((w+z^2)^c.p)) D)
    (b : Raw F G k y (z^2) (y^c.p/D) (-((w+z^2)^c.p)) D) :
    Nonempty (Frame c) := by
  have sz := hz.pw 2
  have gn := norm_pos_iff.mpr (sub_ne_zero.mpr ne)
  have gl := layer (hx.sub hy)
  have de : Bnd s 20 D := dl.trans (pow_le_pow_left₀ (norm_nonneg _) gl 20)
  have ax : Bnd s 20 (wedge F G x (z^2)) := le_trans a.minor de
  have byy : Bnd s 20 (wedge F G y (z^2)) := le_trans b.minor de
  have e : Bnd s 2 ((wedge F G x (z^2) - wedge F G y (z^2))/(x-y)) := by
    rw [Bnd,norm_div,div_le_iff₀ gn]
    apply le_trans (subBound a.minor b.minor)
    apply dl.trans
    rw [show 20 = 19+1 by decide,pow_succ]
    exact mul_le_mul_of_nonneg_right
      ((pow_le_pow_left₀ gn.le gl 19).trans (s.drop (by decide))) gn.le
  obtain ⟨q,m⟩ := center sc ind hx hy sz ne (ax.weaken (by decide)) e
  have A := wedgeCubic fw q hx sz (ax.weaken (by decide))
  have B := wedgeCubic fw q hy sz (byy.weaken (by decide))
  obtain ⟨ng,t,et,side⟩ := signPair c hx hz mx (localQuad c fw.le hx A) m
  have mid := signedCenter c fw.le ng m A B
  have fl : Fixed c (-(2:K)*w/3) := by
    apply Fixed.dv _ _ (u3 c)
    · exact (show Fixed c (-(2:K)) by simpa using (fixedZero c).sub (fixedTwo c)).mul fw
    · simpa using Fixed.nat c 3
  have dn : D ≠ 0 := by
    intro h
    rw [h,zero_pow (by decide : 2 ≠ 0)] at nd
    exact (primePos c).ne (by rw [← nd,norm_zero])
  have heat := highHeat sc fw hz
  obtain ⟨pa,qa,ea⟩ := usable sc q side.normA sz de dn heat a
  obtain ⟨pb,qb,eb⟩ := usable sc q side.normB sz de dn heat b
  have un (X : K) (l : ‖X‖ ≤ 1)
      (v : Bnd s 9 (herm X (-((w+z^2)^c.p)) D k))
      (u : ‖Q k X (-((w+z^2)^c.p)) D‖ = 1) : Near c s X := by
    rw [Q,norm_mul,norm_neg,natUnit lo hi,one_mul] at u
    exact unramified sc cov hi lo l heat (de.weaken (by decide)) v u
  have ua := un _ a.size pa qa
  have ub := un _ b.size pb qb
  have diff := poweredCenter nd side.normA hy fl ua ub mid
  have ss := signedSum lo ua ub heat (Near.small c (de.weaken (by decide))) dn diff qa qb
  obtain ⟨L,M,r,l,f,g⟩ := shiftSum sc q hx hy sz ea eb ss
  rw [← et] at g
  exact ⟨⟨s,h,w,x,y,t,L,M,r,l,fw,nw,sc,side,f,g⟩⟩

theorem fromContacts [IsAlgClosed K] (cov : Covers c.U) (cube : c.scale^3 = (c.p:K))
    (hh : h < c.p) (lo : 1 ≤ k) (hi : k < c.p)
    (a : Hit (k*c.p+h) x u) (b : Hit (k*c.p+h) y u) (ne : x ≠ y)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ = 1) (gap : Gap c x y) :
    Nonempty (Frame c) := by
  obtain ⟨w,mw,ew⟩ := cov u hu.le
  have nw := (closeNorm (ew.trans_eq hu.symm)).trans hu
  have fw : Fixed c w := ⟨mw,nw.le⟩
  obtain ⟨z,ez⟩ := IsAlgClosed.exists_pow_nat_eq (u-w) (by decide : 0 < 2)
  have lz : ‖z‖ < 1 := by
    by_contra! h
    have g := one_le_pow₀ h (n:=2)
    rw [← norm_pow,ez,norm_sub_rev] at g
    exact ew.not_ge g
  have me : ‖x-y‖ ≤ max ‖x‖ (max ‖y‖ ‖z‖) := by
    rw [sub_eq_add_neg]
    apply (IsUltrametricDist.norm_add_le_max _ _).trans
    rw [norm_neg]
    exact max_le_max le_rfl (le_max_left _ _)
  let s : Radius := ⟨_,(norm_pos_iff.mpr (sub_ne_zero.mpr ne)).trans_le me,max_lt hx (max_lt hy lz)⟩
  obtain ⟨r,er⟩ := IsAlgClosed.exists_pow_nat_eq c.scale (by decide : 0 < 2)
  have rd := rootEq cube er
  have dl := (depth gap rd).resolve_right (not_lt.mpr (me.trans s.lt.le))
  have sc : Scale c s := by
    refine ⟨?_⟩
    rw [Bnd,← rd,norm_pow,show 40 = 20*2 by decide,pow_mul]
    exact pow_le_pow_left₀ (norm_nonneg _) (dl.trans (pow_le_pow_left₀ (norm_nonneg _) me _)) _
  have ex : u = w+z^2 := by rw [ez]; ring
  rw [ex] at hu a b
  exact prepare sc cov fw nw lo hi rd dl (rank sc fw hh)
    (oneLayer (le_max_left _ _)) (oneLayer (le_max_of_le_right (le_max_left _ _)))
    (oneLayer (le_max_of_le_right (le_max_right _ _))) le_rfl ne
    (original sc fw hh lo hi cov cube er hu hx a)
    (original sc fw hh lo hi cov cube er hu hy b)

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

structure Normal (F G : Column c s h w) : Prop where
  f : Bnd s 40 (F.J 0)
  g : Bnd s 40 (G.J 0)
  slope : F.J 1 = 1
  low : Bnd s 40 (G.J 1)
  curv : G.J 2 = 1

omit [CharZero K] in
theorem normalizePair (e : Oriented F G) (r : Matched F G x y z R S) :
    ∃ L M : Column c s h w, ∃ a b : K, Normal L M ∧ Matched L M x y z a b := by
  let f := (F.J 1)⁻¹
  let g := (G.J 2)⁻¹
  have ff : Fixed c f := by simpa [f] using (fixedOne c).dv (F.fix 1) e.slope
  have fg : Fixed c g := by simpa [g] using (fixedOne c).dv (G.fix 2) e.curv
  let L := F.combine F f 0 ff (fixedZero c)
  let M := G.combine G g 0 fg (fixedZero c)
  have a := unitNe e.slope
  have b := unitNe e.curv
  have eqL (i : ℕ) : L.J i = f*F.J i := by simp [L,Column.combine]
  have eqM (i : ℕ) : M.J i = g*G.J i := by simp [M,Column.combine]
  let d := F.J 1*g
  have t (X P : K) (l : Holds F G X z P) : Holds L M X z (d*P) := by
    intro i hi
    unfold L M
    rw [Column.combined,Column.combined]
    convert (l i hi).left fg.le using 1
    simp only [d,f,zero_mul,add_zero]
    field_simp
  refine ⟨L,M,d*R,d*S,⟨?_,?_,?_,?_,?_⟩,t _ _ r.1,t _ _ r.2.1,?_⟩
  · rw [eqL]; exact e.f.left ff.le
  · rw [eqM]; exact e.g.left fg.le
  · rw [eqL]; exact inv_mul_cancel₀ a
  · rw [eqM]; exact e.low.left fg.le
  · rw [eqM]; exact inv_mul_cancel₀ b
  · rw [← mul_add]; exact r.2.2.left (leftBound e.slope.le fg.le)

structure Branch (F G : Column c s h w) (x t R : K) : Prop where
  norm : Normal F G
  size : ‖t‖ = s.r
  lead : Bnd s 2 (x-t)
  eq : Holds F G x (t^2) R

namespace Branch
variable {T : K}

omit [CharZero K] in
lemma nx (b : Branch F G x T R) : ‖x‖ = s.r :=
  (closeNorm ((deeper b.lead).trans_eq b.size.symm)).trans b.size

omit [CharZero K] [IsUltrametricDist K] in
lemma bt (b : Branch F G x T R) : Bnd s 1 T := oneLayer b.size.le

omit [CharZero K] in
lemma bx (b : Branch F G x T R) : Bnd s 1 x := oneLayer b.nx.le

omit [CharZero K] in
lemma br (b : Branch F G x T R) : Bnd s 1 R := by
  have ft : ‖F.val x (T^2) 1‖ = 1 :=
    closeUnit (by rw [b.norm.slope,norm_one]) s.lt (layer (F.atZero b.bx (b.bt.pw 2) 1))
  have g := (G.atZero b.bx (b.bt.pw 2) 1).get (b.norm.low.weaken (by decide))
  have p := ((b.eq 1 le_rfl).weaken (by decide : 1 ≤ 9)).sub g
  rwa [add_sub_cancel_left,Bnd,norm_mul,ft,mul_one] at p

omit [CharZero K] in
lemma leftSize (b : Branch F G x T R) (ht : Bnd s 2 (y-T)) :
    ‖F.val y (T^2) 0‖ = s.r := by
  have ny := (closeNorm ((deeper ht).trans_eq b.size.symm)).trans b.size
  have r := F.near (oneLayer ny.le) (b.bt.pw 2) 0
  rw [show 0+1=1 by decide,b.norm.slope,mul_one] at r
  have g : Bnd s 2 (F.val y (T^2) 0-y) := by
    convert r.add (b.norm.f.weaken (by decide : 2 ≤ 40)) using 1
    ring
  exact (closeNorm ((deeper g).trans_eq ny.symm)).trans ny

lemma rightSize (b : Branch F G x T R) (ht : Bnd s 2 (y-T)) (ne : y ≠ x) :
    ‖G.between y x (T^2) 1 + R*F.between y x (T^2) 1‖ = 1 := by
  have hy := oneLayer ((closeNorm ((deeper ht).trans_eq b.size.symm)).trans b.size).le
  have v (A : Column c s h w) : Bnd s 1 (A.between y x (T^2) 1 - A.J 2) := by
    have d := (A.divide hy b.bx (b.bt.pw 2) ne 1).weaken (by decide : 1 ≤ 2)
    convert d.add (((hy.add b.bx).dv c.two).right (A.fix 3).le) using 1
    ring
  have l : ‖F.between y x (T^2) 1‖ ≤ 1 := by
    simpa using addBound (v F).le (F.fix 2).le
  have e := (v G).add (b.br.right l)
  apply closeUnit (y:=G.J 2) (by rw [b.norm.curv,norm_one]) s.lt
  rw [add_sub_right_comm]
  exact layer e
end Branch

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

omit [CharZero K] in
lemma deltaPower (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) (b : Bnd s n (y-x)) (i : ℕ) :
    Bnd s (n+n) (y^(i+1)-x^(i+1)-(y-x)*(((i+1:ℕ):K)*x^i)) := by
  induction i with
  | zero => simpa only [pow_one,pow_zero,Nat.zero_add,Nat.cast_one,
      one_mul,mul_one,sub_self] using Bnd.zro (K:=K) s (n+n)
  | succ i ih =>
    convert (ih.left hy).add ((b.mul b).right
      (leftBound (IsUltrametricDist.norm_natCast_le_one K (i+1)) (powBound hx i))) using 1
    push_cast
    ring

namespace Column

lemma partTaylor (F : Column c s h w) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1)
    (hz : ‖z‖ ≤ 1) (b : Bnd s n (y-x)) (hi : i+1 < c.p) (hj : j < c.p) :
    Bnd s (n+n) (F.part y z 0 (i+1) j - F.part x z 0 (i+1) j -
      (y-x)*F.part x z 1 i j) := by
  have p : ‖z^j/(2^j*fac K j) * F.J (1+i+2*j)‖ ≤ 1 := by
    apply leftBound _ (F.fix _).le
    rw [norm_div,norm_mul,norm_pow (2:K),c.two,one_pow,factSmall c hj,one_mul,div_one]
    exact powBound hz _
  have e : (i:K)+1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero i
  have m := facNe (K:=K) i
  convert ((deltaPower hx hy b i).dv (factSmall c hi)).right p using 1
  simp only [part,Nat.zero_add,Nat.add_comm 1 i,facStep,Nat.cast_add,Nat.cast_one]
  generalize z^j/(2^j*fac K j) = q
  field_simp

lemma taylor (F : Column c s h w) (hx : Bnd s 1 x) (hy : Bnd s 1 y)
    (hz : Bnd s 2 z) (b : Bnd s n (y-x)) (l : n ≤ 4) :
    Bnd s (n+n) (F.val y z 0 - F.val x z 0 - (y-x)*F.val x z 1) := by
  have hp := c.large
  let P (x : K) (d i : ℕ) := ∑ j ∈ Finset.range c.p, F.part x z d i j
  have t (a : K) (ha : Bnd s 1 a) (d m : ℕ) (hm : m ≤ 8) :
      Bnd s m (F.val a z d - (∑ i ∈ Finset.range m, P a d i)) := by
    exact trim (by omega) _ fun i g hi => Bnd.many _ _ fun j hj =>
      (F.partSize ha hz hi (Finset.mem_range.mp hj) d).weaken (by omega)
  have e := (subError (t y hy 0 8 le_rfl) (t x hx 0 8 le_rfl)).weaken
    (by omega : n+n ≤ 8)
  have d := (b.mul (t x hx 1 7 (by decide))).weaken (by omega : n+n ≤ n+7)
  rw [mul_sub] at d
  apply (subError e d).get
  have same : P y 0 0 = P x 0 0 := by simp only [P,part,pow_zero]
  rw [show 8=7+1 by decide,Finset.sum_range_succ',Finset.sum_range_succ' (P x 0),
      same,add_sub_add_right_eq_sub]
  simp only [P,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Bnd.many
  intro i hi
  rw [Finset.mem_range] at hi
  exact Bnd.many _ _ fun j hj => F.partTaylor hx.le hy.le hz.le b (by omega) (Finset.mem_range.mp hj)
end Column

namespace Branch
variable {T : K}

lemma trial (b : Branch F G x T R) (hy : Bnd s 2 (y-T)) (q : Bnd s n (y-x))
    (l : n ≤ 4) : Bnd s (n+n) (G.val y (T^2) 0 + R*F.val y (T^2) 0) := by
  have byy := (hy.weaken (by decide : 1 ≤ 2)).get b.bt
  have e (A : Column c s h w) := A.taylor b.bx byy (b.bt.pw 2) q l
  have v := ((b.eq 0 (by decide)).add ((b.eq 1 le_rfl).left q.le)).weaken
    (by omega : n+n ≤ 9)
  convert ((e G).add ((e F).left b.br.le)).add v using 1
  ring

lemma readRatio (b : Branch F G x T R) (hy : Bnd s 2 (y-T))
    (q : Bnd s n (y-x)) (l : n ≤ 4) (hi : 1 ≤ n)
    (v : Bnd s (n+n) (G.val y (T^2) 0+S*F.val y (T^2) 0)) :
    Bnd s (n+n-1) (R-S) := by
  have e : Bnd s (1+(n+n-1)) (F.val y (T^2) 0*(R-S)) := by
    rw [show 1+(n+n-1)=n+n by omega]
    convert (b.trial hy q l).sub v using 1
    ring
  exact e.cancel (by rw [pow_one]; exact b.leftSize hy)

lemma improve (b : Branch F G x T R) (hy : Bnd s 2 (y-T))
    (q : Bnd s n (R-S)) (l : n ≤ 4)
    (v : Bnd s 4 (G.val y (T^2) 1+S*F.val y (T^2) 1)) : Bnd s n (y-x) := by
  by_cases ne : y = x
  · rw [ne,sub_self]; exact Bnd.zro _ _
  have byy := (hy.weaken (by decide : 1 ≤ 2)).get b.bt
  have r := q.right (F.bounded byy (b.bt.pw 2) 1)
  have h : Bnd s n ((y-x)*(G.between y x (T^2) 1 + R*F.between y x (T^2) 1)) := by
    have nz := sub_ne_zero.mpr ne
    convert ((v.weaken l).add r).sub ((b.eq 1 le_rfl).weaken (by omega)) using 1
    unfold Column.between
    field_simp
    ring
  rwa [Bnd,norm_mul,b.rightSize hy ne,mul_one] at h

theorem transfer (b : Branch F G x T R) (hy : Bnd s 2 (y-T))
    (v : Bnd s 8 (G.val y (T^2) 0+S*F.val y (T^2) 0))
    (d : Bnd s 4 (G.val y (T^2) 1+S*F.val y (T^2) 1)) : Bnd s 7 (R-S) := by
  have p : Bnd s 2 (y-x) := by convert hy.sub b.lead using 1; ring
  have h3 := b.readRatio hy p (by decide) (by decide) (v.weaken (by decide))
  have t3 : Bnd s 3 (y-x) := b.improve hy h3 (by decide) d
  have h5 := b.readRatio hy t3 (by decide) (by decide) (v.weaken (by decide))
  have t4 := b.improve hy (h5.weaken (by decide : 4 ≤ 3+3-1)) le_rfl d
  exact b.readRatio hy t4 le_rfl (by decide) v
end Branch

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

def firstTest (f w : K) := f+2*w/3

omit [CharZero K] in
lemma firstFixed (F : Column c s h w) (fw : Fixed c w) :
    Fixed c (firstTest (F.J 2) w) :=
  (F.fix 2).add (((fixedTwo c).mul fw).dv (by simpa using Fixed.nat c 3) (u3 c))

namespace Branch
variable {T : K}
lemma initial (b : Branch F G x T R) (fw : Fixed c w) :
    Bnd s 3 (R-(-T+firstTest (F.J 2) w*T^2)) := by
  have bt := b.bt
  have z := bt.pw 2
  have v : Bnd s 2 (T-T) := by rw [sub_self]; exact Bnd.zro _ _
  apply b.readRatio v b.lead.rev (by decide) (by decide)
  have g : Bnd s 4 (G.val T (T^2) 0 - (T^2-(2*w/3)*T^3)) := by
    have e := (cubic G b.norm.g bt z).1
    rw [b.norm.curv] at e
    convert e.add ((b.norm.low.left bt.le).weaken (by decide : 4 ≤ 40)) using 1
    unfold quadTerm cubTerm
    ring
  have f : Bnd s 3 (F.val T (T^2) 0 - (T + F.J 2*T^2)) := by
    have e := F.quad bt z 0
    rw [show 0+1=1 by decide,b.norm.slope] at e
    convert e.add (b.norm.f.weaken (by decide : 3 ≤ 40)) using 1
    ring
  have a := firstFixed F fw
  have l := bt.neg.add ((z.left a.le).weaken (by decide : 1 ≤ 1*2))
  have m := (z.left a.le).mul (z.left (F.fix 2).le)
  convert (g.add (l.mul f)).add m using 1
  unfold firstTest
  ring
end Branch

omit [CharZero K] [IsUltrametricDist K] in
lemma atLayer {T : K} (nt : ‖T‖ = s.r)
    (e : Bnd s (n+i) (T^n*x)) : Bnd s i x :=
  e.cancel (by rw [norm_pow,nt])

lemma firstObstruction (fw : Fixed c w) (sc : Scale c s)
    (a : Branch F G x z R) (b : Branch F G y (-z) S) (err : Bnd s 9 (R+S)) :
    Bnd s 40 (F.J 2 - (-(2:K)*w/3)) := by
  have q : Bnd s (2+1) (z^2 * (2 * firstTest (F.J 2) w)) := by
    convert (err.weaken (by decide : 3 ≤ 9)).sub ((a.initial fw).add (b.initial fw)) using 1
    ring
  have e := atLayer a.size q
  rw [Bnd,unitStrip c.two] at e
  have v := (firstFixed F fw).lift sc ((show Bnd s 1 _ from e).sm (by decide))
  convert v using 1
  unfold firstTest
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

/- Exact model jets. The step in an actual column differs by at most
   the fortieth power of the radius. -/
def model (w H A B : K) : ℕ → K
  | 0 => 0
  | 1 => A
  | 2 => B
  | i+3 => (H-i)*model w H A B i - w*model w H A B (i+2)

omit [CharZero K] in
lemma modelFits (F : Column c s h w) (fw : Fixed c w) (e : Bnd s 40 (F.J 0))
    (u : Bnd s 40 (F.J 1-a)) (v : Bnd s 40 (F.J 2-b)) (j : ℕ) :
    Bnd s 40 (F.J j - model w h a b j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => rwa [model,sub_zero]
    | 1 => exact u
    | 2 => exact v
    | i+3 =>
      rw [model]
      have t := (ih i (by omega)).left ((Fixed.nat c h).sub (Fixed.nat c i)).le
      convert (F.step i).add (t.sub ((ih (i+2) (by omega)).left fw.le)) using 1
      ring

def evalJet (E : ℕ → K) (x z : K) (d m : ℕ) :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range ((m+1-i)/2),
    x^i / fac K i * (z^j / (2^j * fac K j) * E (d+i+2*j))

omit [CharZero K] in
lemma useJet (F : Column c s h w) {E : ℕ → K}
    (fit : ∀ j, Bnd s 40 (F.J j - E j)) (hx : Bnd s 1 x) (hz : Bnd s 2 z)
    (d m : ℕ) (hm : m ≤ 8 := by decide) :
    Bnd s m (F.val x z d - evalJet E x z d m) := by
  refine (F.tail hx hz d m hm).join ?_
  simp only [Column.cut,Column.part,evalJet,← Finset.sum_sub_distrib]
  have hp := c.large
  refine Bnd.many _ _ fun i hi => Bnd.many _ _ fun j hj => ?_
  rw [Finset.mem_range] at hi hj
  rw [← mul_sub,← mul_sub]
  have xt : ‖x^i/fac K i‖ ≤ 1 := by
    rw [norm_div,factSmall c (by omega : i < c.p),div_one]
    exact powBound hx.le _
  have zt : ‖z^j/(2^j*fac K j)‖ ≤ 1 := by
    rw [norm_div,norm_mul,norm_pow (2:K),c.two,one_pow,factSmall c (by omega : j < c.p),
      one_mul,div_one]
    exact powBound hz.le _
  exact (((fit _).left zt).left xt).weaken (by omega)

def path (w T : K) := T+w*T^2/3+w^2*T^3/36

def trial (w H T : K) :=
  -T + T^3*w^2/12 + T^4*(108*H-8*w^3+9)/540 +
    T^5*w*(168-25*w^3)/4320 + T^6*w^2*(-432*H+32*w^3-153)/11340

omit [CharZero K] in
lemma pathStart (c : Chart K) (hw : ‖w‖ ≤ 1) (ht : Bnd s 1 x) :
    Bnd s 2 (path w x-x) := by
  have hp := c.large
  have l : ‖(36:K)‖ = 1 := by
    simpa using (natUnit (c:=c) (by decide : 0 < 36) (by omega))
  have a := ((ht.pw 2).left hw).dv (u3 c)
  have b := ((ht.pw 3).left (powBound hw 2)).dv l
  convert a.add (b.weaken (by decide : 1*2 ≤ 1*3)) using 1
  unfold path
  ring

abbrev Coeff := ℕ × ℕ × ℕ × ℤ
def ev (w H T : K) : List Coeff → K
  | [] => 0
  | (i,j,k,b)::a => b*T^i*w^j*H^k + ev w H T a

omit [CharZero K] in
lemma evBound (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) (a : List Coeff) :
    ‖ev w u x a‖ ≤ 1 := by
  induction a with
  | nil => simp [ev]
  | cons z a ih =>
    obtain ⟨i,j,k,b⟩ := z
    rw [ev]
    exact addBound (leftBound (leftBound (leftBound (IsUltrametricDist.norm_intCast_le_one K b)
      (powBound hx i)) (powBound hw j)) (powBound hu k)) ih

omit [CharZero K] in
lemma ratBound (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1) (hx : ‖x‖ ≤ 1) (a : List Coeff)
    (hd : ‖y‖ = 1) : ‖ev w u x a / y‖ ≤ 1 := by
  rw [norm_div,hd,div_one]
  exact evBound hw hu hx _

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

/- Each denominator here has prime factors only in 2,3,5,7. -/
omit [CharZero K] in
lemma den90720 (c : Chart K) : ‖(90720:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  have t7 : ‖(7:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 7) (by omega))
  rw [show (90720:K) = (2:K)^5 * (3:K)^4 * (5:K)^1 * (7:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,t7,one_pow,one_mul]

omit [CharZero K] in
lemma den394955387043840 (c : Chart K) : ‖(394955387043840:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  have t7 : ‖(7:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 7) (by omega))
  rw [show (394955387043840:K) = (2:K)^18 * (3:K)^16 * (5:K)^1 * (7:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,t7,one_pow,one_mul]

omit [CharZero K] in
lemma den6480 (c : Chart K) : ‖(6480:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  rw [show (6480:K) = (2:K)^4 * (3:K)^4 * (5:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,one_pow,one_mul]

omit [CharZero K] in
lemma den4701849845760 (c : Chart K) : ‖(4701849845760:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  rw [show (4701849845760:K) = (2:K)^16 * (3:K)^15 * (5:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,one_pow,one_mul]

omit [CharZero K] in
lemma den587865600 (c : Chart K) : ‖(587865600:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  have t7 : ‖(7:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 7) (by omega))
  rw [show (587865600:K) = (2:K)^9 * (3:K)^8 * (5:K)^2 * (7:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,t7,one_pow,one_mul]

omit [CharZero K] in
lemma den36 (c : Chart K) : ‖(36:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (36:K) = (2:K)^2 * (3:K)^2 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,one_pow,one_mul]

omit [CharZero K] in
lemma den279936 (c : Chart K) : ‖(279936:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (279936:K) = (2:K)^7 * (3:K)^7 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,one_pow,one_mul]

omit [CharZero K] in
lemma den9 (c : Chart K) : ‖(9:K)‖ = 1 := by
  have hp := c.large
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (9:K) = (3:K)^2 by norm_num]
  simp only [norm_pow,t3,one_pow]

omit [CharZero K] in
lemma den3888 (c : Chart K) : ‖(3888:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (3888:K) = (2:K)^4 * (3:K)^5 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,one_pow,one_mul]

omit [CharZero K] in
lemma den54 (c : Chart K) : ‖(54:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (54:K) = (2:K)^1 * (3:K)^3 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,one_pow,one_mul]

omit [CharZero K] in
lemma den12 (c : Chart K) : ‖(12:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  rw [show (12:K) = (2:K)^2 * (3:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,one_pow,one_mul]

omit [CharZero K] in
lemma den540 (c : Chart K) : ‖(540:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  rw [show (540:K) = (2:K)^2 * (3:K)^3 * (5:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,one_pow,one_mul]

omit [CharZero K] in
lemma den11340 (c : Chart K) : ‖(11340:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  have t7 : ‖(7:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 7) (by omega))
  rw [show (11340:K) = (2:K)^2 * (3:K)^4 * (5:K)^1 * (7:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,t7,one_pow,one_mul]

omit [CharZero K] in
lemma den1260 (c : Chart K) : ‖(1260:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  have t7 : ‖(7:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 7) (by omega))
  rw [show (1260:K) = (2:K)^2 * (3:K)^2 * (5:K)^1 * (7:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,t7,one_pow,one_mul]

omit [CharZero K] in
lemma den4320 (c : Chart K) : ‖(4320:K)‖ = 1 := by
  have hp := c.large
  have t2 : ‖(2:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 2) (by omega))
  have t3 : ‖(3:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 3) (by omega))
  have t5 : ‖(5:K)‖ = 1 := by simpa using (natUnit (c:=c) (by decide : 0 < 5) (by omega))
  rw [show (4320:K) = (2:K)^5 * (3:K)^3 * (5:K)^1 by norm_num]
  simp only [norm_mul,norm_pow,t2,t3,t5,one_pow,one_mul]

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

def seriesF1L (w H T : K) := ev w H T
  [(2,2,0,4), (1,1,0,-6), (0,0,0,9)] / 9

def seriesF1H (w H T : K) := ev w H T
  [(3,6,0,1), (2,5,0,24), (1,4,0,216),
   (0,3,0,792)] / 3888

omit [IsUltrametricDist K] in
lemma rowF1 (w H t : K) :
    evalJet (model w H 1 (-2*w/3)) (path w t) (t^2) 1 3 =
      seriesF1L w H t + t^3 * seriesF1H w H t := by
  norm_num [evalJet,Finset.sum_range_succ,model,path,fac,Nat.factorial,
    seriesF1L,seriesF1H,ev]
  ring

lemma boundF1 {s : Radius} (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) :
    Bnd s 3 (evalJet (model w u 1 (-2*w/3)) (path w x) (x^2) 1 3 - seriesF1L w u x) := by
  rw [rowF1,add_sub_cancel_left]
  exact (ht.pw 3).right (ratBound hw hu ht.le _ (den3888 c))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

def seriesG1L (w H T : K) := ev w H T
  [(3,2,0,13), (2,1,0,-24), (1,0,0,36)] / 36

def seriesG1H (w H T : K) := ev w H T
  [(5,8,0,1), (4,7,0,36), (3,6,0,540),
   (2,5,0,4212), (1,4,0,20736), (0,3,0,69984)] / 279936

omit [IsUltrametricDist K] in
lemma rowG1 (w H t : K) :
    evalJet (model w H 0 1) (path w t) (t^2) 1 4 =
      seriesG1L w H t + t^4 * seriesG1H w H t := by
  norm_num [evalJet,Finset.sum_range_succ,model,path,fac,Nat.factorial,
    seriesG1L,seriesG1H,ev]
  ring

lemma boundG1 {s : Radius} (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) :
    Bnd s 4 (evalJet (model w u 0 1) (path w x) (x^2) 1 4 - seriesG1L w u x) := by
  rw [rowG1,add_sub_cancel_left]
  exact (ht.pw 4).right (ratBound hw hu ht.le _ (den279936 c))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

def seriesF0L (w H T : K) := ev w H T
  [(6,5,0,-111), (6,2,1,576), (6,2,0,-1344),
   (5,4,0,296), (5,1,1,-900), (5,1,0,1836),
   (4,3,0,-720), (4,0,1,2700), (4,0,0,-2700),
   (3,2,0,1620), (2,1,0,-2160), (1,0,0,6480)] / 6480

def seriesF0H (w H T : K) := ev w H T
  [(11,17,0,-2), (11,14,1,7), (11,14,0,-13),
   (10,16,0,-144), (10,13,1,504), (10,13,0,-936),
   (9,15,0,-4752), (9,12,1,16632), (9,12,0,-30888),
   (8,14,0,-94608), (8,11,1,331560), (8,11,0,-616248),
   (7,13,0,-1296000), (7,10,1,4561920), (7,10,0,-8501760),
   (6,12,0,-13483584), (6,9,1,47892384), (6,9,0,-89742816),
   (5,11,0,-114291648), (5,8,1,411062688), (5,8,0,-776099232),
   (4,10,0,-794271744), (4,7,1,2895657984), (4,7,0,-5513619456),
   (3,9,0,-4371480576), (3,6,1,16191498240), (3,6,0,-31166954496),
   (2,8,0,-18666132480), (2,5,1,70745425920), (2,5,0,-138467543040),
   (1,7,0,-59982446592), (1,4,1,234729695232), (1,4,0,-470305916928),
   (0,6,0,-116336922624), (0,3,1,483971272704), (0,3,0,-1010752598016)] / 4701849845760

omit [IsUltrametricDist K] in
lemma rowF0 (w H t : K) :
    evalJet (model w H 1 (-2*w/3)) (path w t) (t^2) 0 7 =
      seriesF0L w H t + t^7 * seriesF0H w H t := by
  norm_num [evalJet,Finset.sum_range_succ,model,path,fac,Nat.factorial,
    seriesF0L,seriesF0H,ev]
  ring

lemma boundF0 {s : Radius} (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) :
    Bnd s 7 (evalJet (model w u 1 (-2*w/3)) (path w x) (x^2) 0 7 - seriesF0L w u x) := by
  rw [rowF0,add_sub_cancel_left]
  exact (ht.pw 7).right (ratBound hw hu ht.le _ (den4701849845760 c))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

def seriesG0L (w H T : K) := ev w H T
  [(7,5,0,-809), (7,2,1,3834), (7,2,0,-13644),
   (6,4,0,2331), (6,1,1,-6552), (6,1,0,22680),
   (5,3,0,-6216), (5,0,1,19656), (5,0,0,-39312),
   (4,2,0,15120), (3,1,0,-30240), (2,0,0,90720)] / 90720

def seriesG0H (w H T : K) := ev w H T
  [(13,19,0,-1), (13,16,1,3), (13,16,0,-9),
   (12,18,0,-84), (12,15,1,252), (12,15,0,-756),
   (11,17,0,-3276), (11,14,1,9828), (11,14,0,-29484),
   (10,16,0,-78372), (10,13,1,235368), (10,13,0,-706356),
   (9,15,0,-1306368), (9,12,1,3937248), (9,12,0,-11829888),
   (8,14,0,-16601760), (8,11,1,50404032), (8,11,0,-151810848),
   (7,13,0,-172277280), (7,10,1,528698016), (7,10,0,-1598014656),
   (6,12,0,-1502883072), (6,9,1,4668679296), (6,9,0,-14169333888),
   (5,11,0,-10928421504), (5,8,1,34396016256), (5,8,0,-104886980352),
   (4,10,0,-65454915456), (4,7,1,209374212096), (4,7,0,-642513586176),
   (3,9,0,-322338465792), (3,6,1,1052514570240), (3,6,0,-3257151657984),
   (2,8,0,-1257373974528), (2,5,1,4210622631936), (2,5,0,-13172798306304),
   (1,7,0,-3560208132096), (1,4,1,12352514162688), (1,4,0,-39292372353024),
   (0,6,0,-6338790162432), (0,3,1,23526663487488), (0,3,0,-77223530151936)] / 394955387043840

omit [IsUltrametricDist K] in
lemma rowG0 (w H t : K) :
    evalJet (model w H 0 1) (path w t) (t^2) 0 8 =
      seriesG0L w H t + t^8 * seriesG0H w H t := by
  norm_num [evalJet,Finset.sum_range_succ,model,path,fac,Nat.factorial,
    seriesG0L,seriesG0H,ev]
  ring

lemma boundG0 {s : Radius} (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) :
    Bnd s 8 (evalJet (model w u 0 1) (path w x) (x^2) 0 8 - seriesG0L w u x) := by
  rw [rowG0,add_sub_cancel_left]
  exact (ht.pw 8).right (ratBound hw hu ht.le _ (den394955387043840 c))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

def seriesjoint0 (w H T : K) := ev w H T
  [(4,10,0,-28416), (4,7,1,531072), (4,7,0,-208200),
   (4,4,2,-1990656), (4,4,1,3939840), (4,4,0,1645056),
   (3,9,0,134051), (3,6,1,-1555776), (3,6,0,421704),
   (3,3,2,3110400), (3,3,1,-3211488), (3,3,0,-6988896),
   (2,8,0,-190536), (2,5,1,863892), (2,5,0,1908972),
   (2,2,2,1119744), (2,2,1,-20663424), (2,2,0,7750080),
   (1,7,0,-444264), (1,4,1,3918564), (1,4,0,-15286212),
   (1,1,2,-16329600), (1,1,1,41477184), (1,1,0,-6749568),
   (0,6,0,1801980), (0,3,1,-16031520), (0,3,0,24779520),
   (0,0,2,48988800), (0,0,1,-44906400), (0,0,0,-4082400)] / 587865600

def seriesjoint1 (w H T : K) := ev w H T
  [(1,4,0,2), (0,3,0,-3)] / 54

def seriestail (w H T : K) := ev w H T
  [(2,5,0,256), (2,2,1,-3456), (2,2,0,-1224),
   (1,4,0,-525), (1,1,0,3528), (0,3,0,-1344),
   (0,0,1,18144), (0,0,0,1512)] / 90720

def short (w t : K) := -t+t^3*w^2/12

omit [IsUltrametricDist K] in
lemma remainder (w H t : K) :
    trial w H t = short w t + t^4 * seriestail w H t := by
  norm_num [trial,short,seriestail,ev]
  ring

omit [IsUltrametricDist K] in
lemma atSlope (w H t : K) :
    seriesG1L w H t + short w t * seriesF1L w H t = t^4 * seriesjoint1 w H t := by
  norm_num [seriesG1L,short,seriesF1L,seriesjoint1,ev]
  ring

omit [IsUltrametricDist K] in
lemma atValue (w H t : K) :
    seriesG0L w H t + trial w H t * seriesF0L w H t = t^8 * seriesjoint0 w H t := by
  norm_num [seriesG0L,trial,seriesF0L,seriesjoint0,ev]
  ring

variable {s : Radius}
lemma trialBound (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) : Bnd s 1 (trial w u x) := by
  rw [remainder]
  have e := ((ht.pw 3).right (powBound hw 2)).dv (den12 c)
  have f : Bnd s 4 (x^4*seriestail w u x) := (ht.pw 4).right (ratBound hw hu ht.le _ (den90720 c))
  exact (ht.neg.add (e.weaken (by decide))).add (f.weaken (by decide))

lemma jointSlope (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) : Bnd s 4 (seriesG1L w u x+trial w u x*seriesF1L w u x) := by
  rw [remainder,add_mul,← add_assoc,atSlope]
  apply Bnd.add
  · exact (ht.pw 4).right (ratBound hw hu ht.le _ (den54 c))
  · exact ((ht.pw 4).right (ratBound hw hu ht.le _ (den90720 c))).right
      (ratBound hw hu ht.le _ (den9 c))

lemma jointValue (c : Chart K) (hw : ‖w‖ ≤ 1) (hu : ‖u‖ ≤ 1)
    (ht : Bnd s 1 x) : Bnd s 8 (seriesG0L w u x+trial w u x*seriesF0L w u x) := by
  rw [atValue]
  exact (ht.pw 8).right (ratBound hw hu ht.le _ (den587865600 c))

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

variable {T : K}

/-- The ratio is read to degree six using value and slope estimates
at the same approximate location. -/
lemma predict (fw : Fixed c w) (b : Branch F G x T R)
    (first : Bnd s 40 (F.J 2 - (-(2:K)*w/3))) :
    Bnd s 7 (R-trial w h T) := by
  have bt := b.bt
  have hy := pathStart c fw.le bt
  have hq := (hy.weaken (by decide : 1 ≤ 2)).get bt
  have ch := (Fixed.nat c h).le
  have tv := trialBound c fw.le ch bt
  have fitF := modelFits (a:=1) F fw b.norm.f
    (by rw [b.norm.slope,sub_self]; exact Bnd.zro _ _) first
  have fitG := modelFits (a:=0) (b:=1) G fw b.norm.g
    (by rw [sub_zero]; exact b.norm.low)
    (by rw [b.norm.curv,sub_self]; exact Bnd.zro _ _)
  apply b.transfer hy
  · have e := (useJet G fitG hq (bt.pw 2) 0 8).join (boundG0 c fw.le ch bt)
    have f := (useJet F fitF hq (bt.pw 2) 0 7).join (boundF0 c fw.le ch bt)
    have v := tv.mul f
    rw [mul_sub] at v
    exact (addError e v).get (jointValue c fw.le ch bt)
  · have e := (useJet G fitG hq (bt.pw 2) 1 4).join (boundG1 c fw.le ch bt)
    have f := (useJet F fitF hq (bt.pw 2) 1 3).join (boundF1 c fw.le ch bt)
    have v := tv.mul f
    rw [mul_sub] at v
    exact (addError e v).get (jointSlope c fw.le ch bt)

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section
variable {s : Radius} {F G : Column c s h w}
variable {D U X Y v R S : K}

def fourth (w H : K) := 108*H-8*w^3+9
def sixth (w H : K) := -(4*fourth w H+117)

omit [CharZero K] in
lemma fixedFourth (fw : Fixed c w) (h : ℕ) : Fixed c (fourth w h) := by
  simpa [fourth] using (((Fixed.nat c 108).mul (Fixed.nat c h)).sub
    ((Fixed.nat c 8).mul (fw.pow 3))).add (Fixed.nat c 9)

/-- The fourth coefficient is unramified, so smallness promotes to
the full base precision. Then the sixth coefficient would force 117
to vanish in residue characteristic at least 41. -/
lemma incompatible (fw : Fixed c w) (nw : ‖w‖ = 1) (sc : Scale c s)
    (sz : ‖z‖ = s.r) (h : ℕ)
    (q : Bnd s 7 (trial w h z + trial w h (-z))) : False := by
  have hp := c.large
  have u21 : ‖(21:K)‖ = 1 := by
    simpa using (natUnit (c:=c) (by decide : 0 < 21) (by omega))
  have u13 : ‖(13:K)‖ = 1 := by
    simpa using (natUnit (c:=c) (by decide : 0 < 13) (by omega))
  have u117 : ‖(117:K)‖ = 1 := by
    rw [show (117:K) = 9*13 by norm_num,norm_mul,den9 c,u13,one_mul]
  have f4 := fixedFourth fw h
  have l4 : ‖(4:K)‖ ≤ 1 := by simpa using (Fixed.nat c 4).le
  have l6 : ‖sixth w h‖ ≤ 1 := by
    rw [sixth,norm_neg]
    exact addBound (leftBound l4 f4.le) u117.le
  have u : Bnd s (4+3) (z^4*(21*fourth w h + z^2*(w^2*sixth w h))) := by
    have le : ‖(5670:K)‖ ≤ 1 := by simpa using (Fixed.nat c 5670).le
    convert q.left le using 1
    unfold trial sixth fourth
    ring
  have v := atLayer sz u
  have w2 : ‖w^2‖ = 1 := by rw [norm_pow,nw,one_pow]
  have bz := oneLayer sz.le
  have l := (bz.pw 2).right (leftBound w2.le l6)
  have p := (v.weaken (by decide : 2 ≤ 3)).sub l
  rw [add_sub_cancel_right,Bnd,unitStrip u21] at p
  have f := f4.lift sc ((show Bnd s 2 (fourth w h) from p).sm (by decide))
  have qq : Bnd s (2+1) (z^2*(w^2*117)) := by
    have a := (f.left u21.le).sub (((f.left l4).left w2.le).left (powBound bz.le 2))
    convert (a.weaken (by decide : 3 ≤ 40)).sub v using 1
    unfold sixth
    ring
  have bad := (atLayer sz qq).sm (by decide)
  rw [norm_mul,w2,u117,one_mul] at bad
  exact lt_irrefl _ bad

theorem noFrame (m : Frame c) : False := by
  obtain ⟨F,G,R,S,n,a,b,e⟩ := normalizePair m.jets m.errs
  have aa : Branch F G m.a m.t R := ⟨n,m.side.size,m.side.ax,a⟩
  have bb : Branch F G m.b (-m.t) S :=
    ⟨n,by rw [norm_neg,m.side.size],m.side.byy,by rwa [neg_sq]⟩
  have f := firstObstruction m.base m.scale aa bb e
  apply incompatible m.base m.unit m.scale m.side.size m.h
  convert (e.weaken (by decide : 7 ≤ 9)).sub
    ((predict m.base aa f).add (predict m.base bb f)) using 1
  ring

end
end CubicHeat.Hermite
end
section

namespace CubicHeat.Hermite
open CubicHeat.Lift CubicHeat.Poles CubicHeat.LiftBridge CubicHeat.Contact CubicHeat.Pivot CubicHeat.Block CubicHeat.Mid CubicHeat.Band CubicHeat.Place
variable {K : Type*} [NormedField K] [CharZero K] [IsUltrametricDist K]
variable {c : Chart K} {x y w u a b z : K} {n h k i j d t : ℕ}
noncomputable section

/-- The gap and all branch data are derived, not supplied. The quotient
may be one and the remainder may be zero or p-1. -/
theorem noUnit [IsAlgClosed K] (c : Chart K) (cov : Covers c.U)
    (cube : c.scale^3 = (c.p:K)) (lo : 1 ≤ n/c.p) (hi : n/c.p < c.p)
    (a : Hit n x u) (b : Hit n y u) (ne : x ≠ y)
    (hx : ‖x‖ < 1) (hy : ‖y‖ < 1) (hu : ‖u‖ = 1) : False := by
  have hp := c.large
  have dec : n/c.p*c.p+n%c.p = n := by
    rw [Nat.mul_comm,Nat.add_comm,Nat.mod_add_div]
  have le := Nat.mul_le_mul_right c.p lo
  rw [one_mul] at le
  have two : 2 ≤ n := by omega
  have ex : Hit (n/c.p*c.p+n%c.p) x u := by rwa [dec]
  have ey : Hit (n/c.p*c.p+n%c.p) y u := by rwa [dec]
  obtain ⟨m⟩ := fromContacts cov cube (Nat.mod_lt n c.prime.pos)
    lo hi ex ey ne hx hy hu (rawGap c two hi a b ne)
  exact noFrame m

variable {F : Type*} [Field F] {A B V : F} (p : ℕ) [Fact p.Prime]

/-- Unit heat exclusion at an arbitrary given embedding. -/
theorem unitExclusion (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 1 ≤ n/p) (hi : n/p < p)
    (ha : Contact n A V) (hb : Contact n B V) (ne : A ≠ B)
    (hx : ‖f A‖ < 1) (hy : ‖f B‖ < 1) (hu : ‖f V‖ = 1) : False := by
  obtain ⟨chart,e,cover,ec⟩ := localField p large
  have cube : chart.scale^3 = (chart.p:PadicAlgCl p) := by rwa [e]
  exact noUnit chart cover cube (by rwa [e]) (by rwa [e])
    ((transport f).mp ha) ((transport f).mp hb) (f.injective.ne ne) hx hy hu

theorem heatSmall (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 1 ≤ n/p) (hi : n/p < p)
    (ha : Contact n A V) (hb : Contact n B V) (ne : A ≠ B)
    (hx : ‖f A‖ < 1) (hy : ‖f B‖ < 1) : ‖f V‖ < 1 := by
  have l := Nat.mul_le_mul_right p lo
  rw [one_mul] at l
  have two : 2 ≤ n := by have := Nat.div_mul_le_self n p; omega
  exact lt_of_le_of_ne (atContact p large f two ha).2.1
    (unitExclusion p large f lo hi ha hb ne hx hy)

/-- The initial valuation estimates with no input condition on heat. -/
theorem initialBounds (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p)
    (ha : Contact n A V) (hb : Contact n B V) (ne : A ≠ B)
    (hx : ‖f A‖ < 1) (hy : ‖f B‖ < 1) :
    (p:ℝ)⁻¹ ≤ ‖f A - f B‖^(p-1) ∧ ‖f V‖^(3*p) ≤ (p:ℝ)⁻¹ ∧
    ‖f A‖^(3*p) ≤ ((p:ℝ)⁻¹)^2 ∧ ‖f B‖^(3*p) ≤ ((p:ℝ)⁻¹)^2 :=
  localInputs p large f lo hi ha hb ne hx hy (heatSmall p large f (by omega) hi ha hb ne hx hy)

/-- Equation (1), including V = 0. The two small locations remain a hypothesis. -/
theorem contactLaw (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p) (nh : ¬ p ∣ 2*n+1)
    (ha : Contact n A V) (hb : Contact n B V) (ne : A ≠ B)
    (hx : ‖f A‖ < 1) (hy : ‖f B‖ < 1) :
    ‖f V‖^(p*(p-1)) ≤ ((p:ℝ)⁻¹)^(p-3) :=
  nonunitLaw p large f lo hi nh ha hb ne hx hy (heatSmall p large f (by omega) hi ha hb ne hx hy)

theorem contactValuation (large : 41 ≤ p) (f : F →+* PadicAlgCl p)
    (lo : 2 ≤ n/p) (hi : n/p < p) (nh : ¬ p ∣ 2*n+1)
    (ha : Contact n A V) (hb : Contact n B V) (ne : A ≠ B)
    (hx : ‖f A‖ < 1) (hy : ‖f B‖ < 1) (nv : V ≠ 0) :
    (1-2/((p:ℝ)-1))/(p:ℝ) ≤ Real.log ‖f V‖ / Real.log ((p:ℝ)⁻¹) :=
  (heatAlternative p large f lo hi nh ha hb ne hx hy nv).resolve_left
    (unitExclusion p large f (by omega) hi ha hb ne hx hy)

end
end CubicHeat.Hermite
end
