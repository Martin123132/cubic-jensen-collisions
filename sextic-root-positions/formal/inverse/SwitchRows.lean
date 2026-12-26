import Certificates

noncomputable section
open Polynomial
namespace Sextic
set_option maxHeartbeats 2000000
set_option maxRecDepth 5000
variable {K : Type} [CommRing K]

def leftD (l m w : K) := -1 - (10*l+(-20*l*m)^2)*w+10*m*w
def rightD (l m w : K) := -1 - (10*l+(-20*l*m)^2)*w-10*m*w
def midD (b c w : K) := -1-b^2*w+2*c*w

lemma first6 (l m w : K) :
    (10*l)^1 *
    (r6 1 (-20*l*m) (5*(l+m)) (leftD l m w) -
      r6 1 (-(-20*l*m)) (5*(l-m)) (rightD l m w)) =
    20*m*120 * G6 (50*l^3) (40*l*m^2) (10*l*w) := by
  unfold r6 leftD rightD G6
  grind only

lemma middle6 (b c w : K) :
    r6 1 b c (midD b c w) - r6 1 b (-c) (midD b (-c) w) =
    c*30 * M6 b (4*w) (c^2) := by
  unfold r6 midD M6
  grind only

lemma first8 (l m w : K) :
    (10*l)^2 *
    (r8 1 (-20*l*m) (5*(l+m)) (leftD l m w) -
      r8 1 (-(-20*l*m)) (5*(l-m)) (rightD l m w)) =
    20*m*180 * G8 (50*l^3) (40*l*m^2) (10*l*w) := by
  unfold r8 leftD rightD G8
  grind only

lemma middle8 (b c w : K) :
    r8 1 b c (midD b c w) - r8 1 b (-c) (midD b (-c) w) =
    c*90 * M8 b (4*w) (c^2) := by
  unfold r8 midD M8
  grind only

lemma first9 (l m w : K) :
    (10*l)^4 *
    (r9 1 (-20*l*m) (5*(l+m)) (leftD l m w) -
      r9 1 (-(-20*l*m)) (5*(l-m)) (rightD l m w)) =
    20*m*400 * G9 (50*l^3) (40*l*m^2) (10*l*w) := by
  unfold r9 leftD rightD G9
  grind only

lemma middle9 (b c w : K) :
    r9 1 b c (midD b c w) - r9 1 b (-c) (midD b (-c) w) =
    c*5 * M9 b (4*w) (c^2) := by
  unfold r9 midD M9
  grind only

lemma first10 (l m w : K) :
    (10*l)^3 *
    (r10 1 (-20*l*m) (5*(l+m)) (leftD l m w) -
      r10 1 (-(-20*l*m)) (5*(l-m)) (rightD l m w)) =
    20*m*720 * G10 (50*l^3) (40*l*m^2) (10*l*w) := by
  unfold r10 leftD rightD G10
  grind only

lemma middle10 (b c w : K) :
    r10 1 b c (midD b c w) - r10 1 b (-c) (midD b (-c) w) =
    c*90 * M10 b (4*w) (c^2) := by
  unfold r10 midD M10
  grind only

lemma middle7 (b c w : K) :
    r7 1 b c (midD b c w) = r7 1 b (-c) (midD b (-c) w) := by
  unfold r7 midD
  grind only

end Sextic
