import Secants

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


variable {R : Type} [CommRing R]
set_option linter.unusedVariables false

theorem lo0 (A b C E d Z Q V W l p H : R) (hl : l^2 = p*H) :
    ∃ r : R, (p*A)*C-(p*E)^2-l^2*((p*V)^2-(p*Z)*(p*Q)) =
      p*((A*C)+p*r) := by
  refine ⟨-E^2 + H*Q*Z*p - H*V^2*p, ?_⟩
  try rw [hl]
  ring

theorem lo5 (A b C E d Z Q V W l p H : R) (_hl : l^2 = p*H) :
    ∃ r : R, J5 (p*A) (p*b) C (p*E) (p*d) (p*Z) 1 (p*Q) (p*V) (p*W) l =
      p*((180*A + 72*Q)+p*r) := by
  refine ⟨180*Z*b, ?_⟩
  unfold J5
  ring

theorem lo6 (A b C E d Z Q V W l p H : R) (hl : l^2 = p*H) :
    ∃ r : R, J6 (p*A) (p*b) C (p*E) (p*d) (p*Z) 1 (p*Q) (p*V) (p*W) l =
      p*((-720*E - 90*H)+p*r) := by
  refine ⟨80*A*Z - 720*V*b - 120*W*d - 270*b^2, ?_⟩
  unfold J6
  try rw [hl]
  ring

theorem lo8 (A b C E d Z Q V W l p H : R) (hl : l^2 = p*H) :
    ∃ r : R, J8 (p*A) (p*b) C (p*E) (p*d) (p*Z) 1 (p*Q) (p*V) (p*W) l =
      p*((720*C*W - 1440*C*Z)+p*r) := by
  refine ⟨-900*A^2 - 1440*A*Q - 2520*A*W*b*p - 1800*A*Z*b*p - 2520*A*d - 8640*E*b - 4320*H*V + 540*H*W^2*p - 2520*H*W*Z*p - 900*H*Z^2*p + 540*H*b + 720*Q*d - 4320*V*b^2*p + 1080*W*b*d*p - 2520*Z*b*d*p + 540*b^3*p + 540*d^2, ?_⟩
  unfold J8
  try rw [hl]
  ring

theorem lo9 (A b C E d Z Q V W l p H : R) (hl : l^2 = p*H) :
    ∃ r : R, J9 (p*A) (p*b) C (p*E) (p*d) (p*Z) 1 (p*Q) (p*V) (p*W) l =
      p*((-2880*C*V - 4320*C*b)+p*r) := by
  refine ⟨1680*A^2*W*p + 1080*A^2*Z*p + 12240*A*E + 9000*A*H + 12240*A*V*b*p - 1680*A*W*d*p + 3360*A*Z*d*p + 27000*A*b^2*p - 2880*E*Q - 5040*E*W*b*p + 12240*E*Z*b*p - 5040*E*d - 2160*H*Q - 5040*H*V*W*p + 12240*H*V*Z*p + 80*H*W^3*p^2 - 840*H*W^2*Z*p^2 + 1680*H*W*Z^2*p^2 - 4320*H*W*b*p + 360*H*Z^3*p^2 + 27000*H*Z*b*p - 1440*H*d - 2160*Q*b^2*p - 5040*V*b*d*p - 1440*W*b^3*p^2 + 240*W*d^2*p + 9000*Z*b^3*p^2 - 840*Z*d^2*p - 4320*b^2*d*p, ?_⟩
  unfold J9
  try rw [hl]
  ring

theorem lo10 (A b C E d Z Q V W l p H : R) (hl : l^2 = p*H) :
    ∃ r : R, J10 (p*A) (p*b) C (p*E) (p*d) (p*Z) 1 (p*Q) (p*V) (p*W) l =
      p*((12960*A*C + 864*C*Q - 6480*C*d)+p*r) := by
  refine ⟨-4320*A^2*V*p - 37800*A^2*b*p + 7200*A*E*W*p - 8640*A*E*Z*p + 4680*A*H*W*p - 37800*A*H*Z*p + 12960*A*Q*b*p + 7200*A*V*d*p + 4680*A*W*b^2*p^2 - 37800*A*Z*b^2*p^2 + 9360*A*b*d*p - 6480*C*W*b + 12960*C*Z*b + 8640*E*H + 5760*E*W*d*p + 7200*E*Z*d*p + 25920*E*b^2*p + 2916*H^2 - 6480*H*Q*W*p + 12960*H*Q*Z*p + 2880*H*V*W^2*p^2 + 7200*H*V*W*Z*p^2 - 4320*H*V*Z^2*p^2 + 25920*H*V*b*p - 2520*H*W^2*b*p^2 + 9360*H*W*Z*b*p^2 - 2520*H*W*d*p - 37800*H*Z^2*b*p^2 + 4680*H*Z*d*p + 29160*H*b^2*p - 6480*Q*b*d*p + 8640*V*b^3*p^2 + 2880*V*d^2*p - 2520*W*b^2*d*p^2 + 4680*Z*b^2*d*p^2 + 14580*b^4*p^2 - 2520*b*d^2*p, ?_⟩
  unfold J10
  rw [show l^4 = (p*H)^2 by rw [← hl];ring]
  try rw [hl]
  ring

theorem hi11 (A b C E d Z Q V W p : R) :
    ∃ r : R, J11 (p^2*A) (p^4*b) C (p^2*E) (p^2*d) (p^4*Z) 1 (p^2*Q) (p^2*V) (p^2*W) p =
      p^2*((12960*C)+p*r) := by
  refine ⟨12960*A^3*p^3 - 10800*A^2*Q*p^3 - 10080*A^2*W*b*p^7 + 38880*A^2*Z*b*p^9 - 10080*A^2*d*p^3 - 10080*A*C*W*p - 21600*A*C*Z*p^3 - 30240*A*E*b*p^5 - 10080*A*Q*d*p^3 - 15120*A*V*b^2*p^9 - 15120*A*V*p^3 - 3600*A*W^2*p^5 - 20160*A*W*Z*p^7 - 7200*A*W*b*d*p^7 + 38880*A*Z^2*p^9 - 20160*A*Z*b*d*p^9 - 10800*A*b^3*p^11 - 10800*A*b*p^5 - 3600*A*d^2*p^3 + 1440*C*W*d*p - 10080*C*Z*d*p^3 + 38880*C*b^2*p^5 + 19440*E*W*b^2*p^9 + 19440*E*W*p^3 - 15120*E*Z*b^2*p^11 - 15120*E*Z*p^5 + 38880*E*b*d*p^5 + 720*Q*W^2*p^5 - 10080*Q*W*Z*p^7 - 10800*Q*Z^2*p^9 + 12960*Q*b^3*p^11 + 38880*Q*b*p^5 + 720*Q*d^2*p^3 + 38880*V*W*b*p^7 - 30240*V*Z*b*p^9 + 19440*V*b^2*d*p^9 + 19440*V*d*p^3 - 2160*W^3*b*p^9 - 3600*W^2*Z*b*p^11 - 6480*W^2*d*p^5 - 10080*W*Z^2*b*p^13 - 7200*W*Z*d*p^7 - 2160*W*b^4*p^15 - 12960*W*b^2*p^9 - 6480*W*b*d^2*p^7 - 2160*W*p^3 + 12960*Z^3*b*p^15 - 10080*Z^2*d*p^9 - 2700*Z*b^4*p^17 - 16200*Z*b^2*p^11 - 3600*Z*b*d^2*p^9 - 2700*Z*p^5 - 8640*b^3*d*p^11 - 8640*b*d*p^5 - 2160*d^3*p^3,?_⟩
  unfold J11; ring

theorem hi10 (A b C E d Z Q V W p : R) :
    ∃ r : R, J10 (p^4*A) (p^8*b) C (p^2*E) (p^2*d) (p^8*Z) 1 (p^4*Q) (p^2*V) (p^2*W) p =
      -6480*C*(p^2*d) + p^4*((12960*A*C + 864*C*Q + 8640*E + 2916)+p*r) := by
  refine ⟨-4320*A^2*V*p^5 - 37800*A^2*b*p^11 + 7200*A*E*W*p^3 - 8640*A*E*Z*p^9 + 12960*A*Q*b*p^11 + 7200*A*V*d*p^3 + 4680*A*W*b^2*p^17 + 4680*A*W*p^3 - 37800*A*Z*b^2*p^23 - 37800*A*Z*p^9 + 9360*A*b*d*p^9 - 6480*C*W*b*p^5 + 12960*C*Z*b*p^11 + 5760*E*W*d*p + 7200*E*Z*d*p^7 + 25920*E*b^2*p^13 - 6480*Q*W*p^3 + 12960*Q*Z*p^9 - 6480*Q*b*d*p^9 + 2880*V*W^2*p^3 + 7200*V*W*Z*p^9 - 4320*V*Z^2*p^15 + 8640*V*b^3*p^21 + 25920*V*b*p^7 + 2880*V*d^2*p - 2520*W^2*b*p^9 + 9360*W*Z*b*p^15 - 2520*W*b^2*d*p^15 - 2520*W*d*p - 37800*Z^2*b*p^21 + 4680*Z*b^2*d*p^21 + 4680*Z*d*p^7 + 14580*b^4*p^27 + 29160*b^2*p^13 - 2520*b*d^2*p^7,?_⟩
  unfold J10; ring

theorem hi9 (A b C E d Z Q V W p : R) :
    ∃ r : R, J9 (p^4*A) (p^8*b) C (p^2*E) (p^4*d) (p^8*Z) 1 (p^4*Q) (p^6*V) (p^2*W) p =
      p^6*((12240*A*E + 9000*A - 2880*C*V - 2880*E*Q - 5040*E*d - 2160*Q - 1440*d)+p*r) := by
  refine ⟨1680*A^2*W*p^3 + 1080*A^2*Z*p^9 + 12240*A*V*b*p^11 - 1680*A*W*d*p^3 + 3360*A*Z*d*p^9 + 27000*A*b^2*p^13 - 4320*C*b*p - 5040*E*W*b*p^5 + 12240*E*Z*b*p^11 - 2160*Q*b^2*p^13 - 5040*V*W*p^3 + 12240*V*Z*p^9 - 5040*V*b*d*p^11 + 80*W^3*p - 840*W^2*Z*p^7 + 1680*W*Z^2*p^13 - 1440*W*b^3*p^19 - 4320*W*b*p^5 + 240*W*d^2*p^3 + 360*Z^3*p^19 + 9000*Z*b^3*p^25 + 27000*Z*b*p^11 - 840*Z*d^2*p^9 - 4320*b^2*d*p^13,?_⟩
  unfold J9; ring

end S4
