import ScaleBoth

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Filter Topology Polynomial
variable {K : Type} [RCLike K]

def box (k : ℕ) (x : ℕ → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i : Fin (k+1) => x i)

lemma boxLe {k : ℕ} {x : ℕ → ℝ} {M : ℝ} (h : ∀ i ≤ k, x i ≤ M) : box k x ≤ M :=
  Finset.sup'_le _ _ (fun i _ => h i (Nat.le_of_lt_succ i.isLt))

lemma leBox {k i : ℕ} (x : ℕ → ℝ) (hi : i ≤ k) : x i ≤ box k x :=
  Finset.le_sup' (fun j : Fin (k+1) => x j) (Finset.mem_univ ⟨i,Nat.lt_succ_of_le hi⟩)

lemma boxLt {k : ℕ} {x : ℕ → ℕ → ℝ} {M : ℕ → ℝ}
    (h : ∀ i ≤ k, ∀ᶠ n in U, x n i < M n) : ∀ᶠ n in U, box k (x n) < M n := by
  have g : ∀ᶠ n in U, ∀ i : Fin (k+1), x n i < M n :=
    eventually_all.mpr fun i => h i (Nat.le_of_lt_succ i.isLt)
  filter_upwards [g] with n hn
  rw [box,Finset.sup'_lt_iff]
  exact fun i _ => hn i

def size (p : K[X]) : ℝ := box 6 (fun i => ‖p.coeff i‖)
def gap (p q : K[X]) : ℝ := size (p-q)
def dst (p q : K[X]) : ℝ := min (gap p q) (gap p (q.comp (-X)))
def noise (k : ℕ) (p q : K[X]) : ℝ :=
  box k (fun i => ‖(record p).coeff (15-i) - (record q).coeff (15-i)‖)

lemma sizeAt (p : K[X]) {i : ℕ} (hi : i ≤ 6) : ‖p.coeff i‖ ≤ size p :=
  leBox (fun j => ‖p.coeff j‖) hi

lemma noiseAt (p q : K[X]) {i k : ℕ} (hi : i ≤ k) :
    ‖(record p).coeff (15-i) - (record q).coeff (15-i)‖ ≤ noise k p q :=
  leBox (fun j => ‖(record p).coeff (15-j) - (record q).coeff (15-j)‖) hi

lemma sizeNN (p : K[X]) : 0 ≤ size p :=
  le_trans (norm_nonneg _) (sizeAt p (Nat.zero_le _))

lemma dstNN (p q : K[X]) : 0 ≤ dst p q :=
  le_min (sizeNN _) (sizeNN _)

lemma noiseNN (k : ℕ) (p q : K[X]) : 0 ≤ noise k p q :=
  le_trans (norm_nonneg _) (noiseAt p q (Nat.zero_le _))

lemma noiseMono {k l : ℕ} (p q : K[X]) (h : k ≤ l) : noise k p q ≤ noise l p q :=
  by unfold noise;exact boxLe (fun _ hi => noiseAt p q (hi.trans h))

lemma gapUpper {p q : K[X]} {M : ℝ} (hp : size p ≤ M) (hq : size q ≤ M) : dst p q ≤ M+M := by
  apply le_trans (min_le_left ..)
  unfold gap size
  apply boxLe
  intro i hi
  rw [coeff_sub]
  exact (norm_sub_le ..).trans (add_le_add ((sizeAt _ hi).trans hp) ((sizeAt _ hi).trans hq))

def PowerBound (K : Type) [RCLike K] (k m : ℕ) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ p q : K[X], Sext p → Sext q → size p ≤ M → size q ≤ M →
    dst p q ^ m ≤ C * noise k p q

def Stable (k : ℕ) (α : ℝ) (P : K[X] → Prop) : Prop :=
  ∀ M : ℝ, ∃ C : ℝ, 0 < C ∧ ∀ p q : K[X], Sext p → Sext q → P p → P q →
    size p ≤ M → size q ≤ M → dst p q ≤ C * noise k p q ^ α

end S4
