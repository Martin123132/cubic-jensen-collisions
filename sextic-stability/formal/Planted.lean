import RawShift

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


open Polynomial
variable {R : Type} [CommRing R]


theorem planted5_3 (x : R) :
    r3 (8*x) (8*x) (640*x^2 - x) (0) - r3 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(0) := by
  unfold r3; ring


theorem planted5_4 (x : R) :
    r4 (8*x) (8*x) (640*x^2 - x) (0) - r4 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(0) := by
  unfold r4; ring


theorem planted5_5 (x : R) :
    r5 (8*x) (8*x) (640*x^2 - x) (0) - r5 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(0) := by
  unfold r5; ring


theorem planted5_6 (x : R) :
    r6 (8*x) (8*x) (640*x^2 - x) (0) - r6 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(0) := by
  unfold r6; ring


theorem planted5_7 (x : R) :
    r7 (8*x) (8*x) (640*x^2 - x) (0) - r7 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(471859200) := by
  unfold r7; ring


theorem planted5_8 (x : R) :
    r8 (8*x) (8*x) (640*x^2 - x) (0) - r8 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(-2654208000) := by
  unfold r8; ring


theorem planted5_9 (x : R) :
    r9 (8*x) (8*x) (640*x^2 - x) (0) - r9 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(754974720 - 12079595520000*x^2) := by
  unfold r9; ring


theorem planted5_10 (x : R) :
    r10 (8*x) (8*x) (640*x^2 - x) (0) - r10 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(4348654387200*x^2 + 131383296) := by
  unfold r10; ring


theorem planted5_11 (x : R) :
    r11 (8*x) (8*x) (640*x^2 - x) (0) - r11 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(4969243607040*x^2 + 13271040) := by
  unfold r11; ring


theorem planted5_12 (x : R) :
    r12 (8*x) (8*x) (640*x^2 - x) (0) - r12 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(37108517437440000*x^4 + 155147304960*x^2 + 207360) := by
  unfold r12; ring


theorem planted5_13 (x : R) :
    r13 (8*x) (8*x) (640*x^2 - x) (0) - r13 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(-24561199978905600*x^4 - 566089482240*x^2) := by
  unfold r13; ring


theorem planted5_14 (x : R) :
    r14 (8*x) (8*x) (640*x^2 - x) (0) - r14 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(5488871567523840*x^4 + 100435230720*x^2) := by
  unfold r14; ring


theorem planted5_15 (x : R) :
    r15 (8*x) (8*x) (640*x^2 - x) (0) - r15 (8*x) (-8*x) (-640*x^2 - x) (0) =
    x^5*(4334274836692992000*x^6 - 636643002286080*x^4 - 766181376*x^2) := by
  unfold r15; ring

theorem planted5 (x : R) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 15 → x^5 ∣
    (raw (8*x) (8*x) (640*x^2 - x) (0)).coeff (15-i) - (raw (8*x) (-8*x) (-640*x^2 - x) (0)).coeff (15-i) := by
  intro i hi hi'
  interval_cases i
  · simp [raw,coeff_C_mul,coeff_X_pow,r1]
  · simp [raw,coeff_C_mul,coeff_X_pow,r2]
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r3 (8*x) (8*x) (640*x^2 - x) (0) - r3 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_3 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r4 (8*x) (8*x) (640*x^2 - x) (0) - r4 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_4 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r5 (8*x) (8*x) (640*x^2 - x) (0) - r5 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_5 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r6 (8*x) (8*x) (640*x^2 - x) (0) - r6 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_6 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r7 (8*x) (8*x) (640*x^2 - x) (0) - r7 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_7 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r8 (8*x) (8*x) (640*x^2 - x) (0) - r8 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_8 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r9 (8*x) (8*x) (640*x^2 - x) (0) - r9 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_9 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r10 (8*x) (8*x) (640*x^2 - x) (0) - r10 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_10 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r11 (8*x) (8*x) (640*x^2 - x) (0) - r11 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_11 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r12 (8*x) (8*x) (640*x^2 - x) (0) - r12 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_12 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r13 (8*x) (8*x) (640*x^2 - x) (0) - r13 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_13 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r14 (8*x) (8*x) (640*x^2 - x) (0) - r14 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_14 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^5 ∣
      r15 (8*x) (8*x) (640*x^2 - x) (0) - r15 (8*x) (-8*x) (-640*x^2 - x) (0) from ⟨_,planted5_15 x⟩)


theorem planted9_3 (x : R) :
    r3 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r3 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(125500000000) := by
  unfold r3; ring


theorem planted9_4 (x : R) :
    r4 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r4 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(0) := by
  unfold r4; ring


theorem planted9_5 (x : R) :
    r5 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r5 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(7087612500000000000*x^6) := by
  unfold r5; ring


theorem planted9_6 (x : R) :
    r6 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r6 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(494164093750000000000000000*x^14 - 55220000000000000*x^4) := by
  unfold r6; ring


theorem planted9_7 (x : R) :
    r7 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r7 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(-31185495000000000000000000*x^12 + 1273140000000000*x^2) := by
  unfold r7; ring


theorem planted9_8 (x : R) :
    r8 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r8 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(-34884896493164062500000000000000000*x^20 - 5124202650000000000000000*x^10 + 120812400000000) := by
  unfold r8; ring


theorem planted9_9 (x : R) :
    r9 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r9 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(6567081764838134765625000000000000000000000*x^28 + 2028049440750000000000000000000000*x^18 + 48874311000000000000000*x^8) := by
  unfold r9; ring


theorem planted9_10 (x : R) :
    r10 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r10 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) =
    x^9*(131864908744160156250000000000000000000000*x^26 - 100833691134375000000000000000000*x^16 + 323885520000000000000*x^6) := by
  unfold r10; ring

theorem planted9 (x : R) :
    ∀ i : ℕ, 1 ≤ i → i ≤ 10 → x^9 ∣
    (raw (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4)).coeff (15-i) - (raw (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4)).coeff (15-i) := by
  intro i hi hi'
  interval_cases i
  · simp [raw,coeff_C_mul,coeff_X_pow,r1]
  · simp [raw,coeff_C_mul,coeff_X_pow,r2]
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r3 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r3 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_3 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r4 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r4 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_4 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r5 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r5 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_5 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r6 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r6 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_6 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r7 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r7 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_7 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r8 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r8 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_8 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r9 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r9 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_9 x⟩)
  · simpa [raw,coeff_C_mul,coeff_X_pow] using (show x^9 ∣
      r10 (-31375000*x^7 - 50*x^2) (20*x) (1 - 62500*x^5) (49500*x^4) - r10 (31375000*x^7 - 50*x^2) (-20*x) (62500*x^5 + 1) (49500*x^4) from ⟨_,planted9_10 x⟩)

end S4
