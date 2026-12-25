import RegularSix
import ExceptionSix
import AlignSix

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000

variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [CharZero K]
variable (f : R →+* K) [Place f]

variable {a b c d A B C D s t z : R}

theorem residueTen (roots : ∀ x : K, ∃ y, y^3 = x)
    (near : Near f s t (a^2) b (c^2) (a*c) d (A^2) B (C^2) (A*C) D) :
    (f (a^2) = f (A^2) ∧ f b = f B ∧ f (c^2) = f (C^2) ∧ f (a*c) = f (A*C) ∧ f d = f D) ∨
    (f a ≠ 0 ∧ f A^2 = f a^2 ∧ f b = 0 ∧ f B = 0 ∧ f c = 0 ∧ f C = 0 ∧ f d ≠ 0 ∧
      f d^2 = -21*f a^4 ∧ f D = -f d ∧ ∃ v : K, v^2 = -21) := by
  have h : Ten (f a) (f b) (f c) (f d) (f A) (f B) (f C) (f D) := by
    constructor
    · have g := near.r3.zero
      rw [g3_eq,g3_eq,map_sub,sub_eq_zero] at g
      simpa only [r3,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r4.zero
      rw [g4_eq,g4_eq,map_sub,sub_eq_zero] at g
      simpa only [r4,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r5.zero
      rw [g5_eq,g5_eq,map_sub,sub_eq_zero] at g
      simpa only [r5,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r6.zero
      rw [g6_eq,g6_eq,map_sub,sub_eq_zero] at g
      simpa only [r6,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r7.zero
      rw [g7_eq,g7_eq,map_sub,sub_eq_zero] at g
      simpa only [r7,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r8.zero
      rw [g8_eq,g8_eq,map_sub,sub_eq_zero] at g
      simpa only [r8,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r9.zero
      rw [g9_eq,g9_eq,map_sub,sub_eq_zero] at g
      simpa only [r9,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
    · have g := near.r10.zero
      rw [g10_eq,g10_eq,map_sub,sub_eq_zero] at g
      simpa only [r10,map_neg,map_sub,map_mul,map_pow,map_add,map_ofNat] using g
  rcases algebraic_classification roots 0 h with (u|u)|e
  · obtain ⟨_,g1,g2,g3,g4⟩ := unique_F u
    left; simp [g1,g2,g3,g4]
  · rw [Sextic.flip] at u
    obtain ⟨_,g1,g2,g3,g4⟩ := unique_F u
    left; simp [g1,g2,g3,g4]
  obtain ⟨t,l,v,hl,hv,u,q⟩ := e
  obtain ⟨_,g1,g2,g3,g4⟩ := unique_F u
  have vn : v ≠ 0 := by rintro rfl; norm_num at hv
  right
  rcases q with q|q <;> obtain ⟨_,h1,h2,h3,h4⟩ := unique_F q <;>
    refine ⟨by rw [g1];exact pow_ne_zero _ hl,by rw [g1,h1] <;> ring,g2,h2,g3,h3,
      by rw [g4];exact mul_ne_zero (pow_ne_zero _ hl) vn,?_,by rw [g4,h4],v,hv⟩ <;>
      rw [g1,g4,mul_pow,hv] <;> ring

theorem normSix (roots : ∀ x : K, ∃ y, y^3 = x)
    (sn : s ≠ 0) (zn : z ≠ 0)
    (norm : f a ≠ 0 ∨ f b ≠ 0 ∨ f c ≠ 0 ∨ f d ≠ 0 ∨
          f A ≠ 0 ∨ f B ≠ 0 ∨ f C ≠ 0 ∨ f D ≠ 0)
    (aa : Tiny f (z^2*s^2) (a^2-A^2))
    (near : Near f s t (a^2) b (c^2) (a*c) d (A^2) B (C^2) (A*C) D)
    (last : (¬ ∃ v : K, v^2 = -21) ∨ Tiny f (s^5) (z^4*(r12 a b c d-r12 A B C D))) :
    Aligned f z s a c A C ∧ Tiny f s (b-B) ∧ Tiny f s (z^2*(d-D)) := by
  rcases residueTen f roots near with same|⟨ha,hA,hb,hB,hc,hC,hd,hd2,hD,r⟩
  · have nz : f (a^2) ≠ 0 ∨ f b ≠ 0 ∨ f (c^2) ≠ 0 ∨ f d ≠ 0 := by
      by_contra! h
      obtain ⟨a0,b0,c0,d0⟩ := h
      rw [a0,b0,c0,d0] at same
      have x0 := same.1.symm
      have z0 := same.2.2.1.symm
      simp at a0 c0 x0 z0
      simp [a0,b0,c0,d0,x0,same.2.1.symm,z0,same.2.2.2.2.symm] at norm
    obtain ⟨g,hc,he,hd⟩ := regularSix f nz same (by ring) (by ring) near
    exact ⟨alignSix f sn zn aa hc he,g,(hd.weaken (dvd_pow_self _ (by decide))).left _⟩
  have k : f (r12 a b c d-r12 A B C D) = -237120*f a^6*f d := by
    simp only [r12,map_add,map_mul,map_sub,map_pow,map_neg,map_ofNat,hb,hB,hc,hC,hD,
      zero_pow (by decide : 2 ≠ 0),zero_pow (by decide : 3 ≠ 0),zero_pow (by decide : 4 ≠ 0),
      zero_pow (by decide : 6 ≠ 0),mul_zero,zero_mul,add_zero,sub_zero]
    rw [show f A^8=(f A^2)^4 by ring,show f A^6=(f A^2)^3 by ring,
      show f A^4=(f A^2)^2 by ring,hA]
    linear_combination 11840 * f a^2 * f d * hd2
  have j := last.resolve_left (not_not.mpr r)
  rw [mul_comm] at j
  have small := j.of_unit (by rw [k]; exact mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero _ ha)) hd)
  have zs := small.pow_lt (by decide) (by decide) sn
  have a' := aa
  rw [← mul_pow,show a^2-A^2=(a-A)*(a+A) by ring] at a'
  have al : Aligned f z s a c A C := (splitSmall f (mul_ne_zero zn sn) a').imp
    (fun e => ⟨e,zs.times _⟩) (fun e => ⟨e,zs.times _⟩)
  refine ⟨al,exceptionSix f ha hA hd hd2 hD hb hB hc hC ?_ ?_ ?_ ?_,(by rw [sq];exact (zs.times z).times _)⟩
  · have h := near.r4
    rw [g4_eq,g4_eq] at h
    exact h.weaken (dvd_mul_left ..)
  · have h := near.r5
    rw [g5_eq,g5_eq] at h
    exact h.weaken (dvd_mul_left ..)
  · have h := near.r7
    rw [g7_eq,g7_eq] at h
    exact h
  · have h := near.r10
    rw [g10_eq,g10_eq] at h
    exact h
end S4
