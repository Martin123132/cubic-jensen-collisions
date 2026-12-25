import Rows

noncomputable section
namespace S4
open Sextic
set_option maxHeartbeats 3500000
set_option linter.unusedSectionVars false
set_option maxRecDepth 7000


variable {R : Type} [CommRing R]
set_option linter.unusedVariables false

def G3 (A b C E d : R) : R := 20*A

theorem g3_eq (a b c d : R) :
    G3 (a^2) b (c^2) (a*c) d = r3 a b c d := by unfold G3 r3; ring

def J3 (A b C E d Z u Q V W l : R) : R := 20*Z

theorem sec3 (A b C E d Z u Q V W l : R) :
    G3 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G3 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J3 A b C E d Z u Q V W l := by unfold G3 J3; ring


def G4 (A b C E d : R) : R := -45*b^2

theorem g4_eq (a b c d : R) :
    G4 (a^2) b (c^2) (a*c) d = r4 a b c d := by unfold G4 r4; ring

def J4 (A b C E d Z u Q V W l : R) : R := -90*b*u

theorem sec4 (A b C E d Z u Q V W l : R) :
    G4 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G4 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J4 A b C E d Z u Q V W l := by unfold G4 J4; ring


def G5 (A b C E d : R) : R := 180*A*b + 72*C

theorem g5_eq (a b c d : R) :
    G5 (a^2) b (c^2) (a*c) d = r5 a b c d := by unfold G5 r5; ring

def J5 (A b C E d Z u Q V W l : R) : R := 180*A*u + 72*Q + 180*Z*b

theorem sec5 (A b C E d Z u Q V W l : R) :
    G5 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G5 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J5 A b C E d Z u Q V W l := by unfold G5 J5; ring


def G6 (A b C E d : R) : R := 40*A^2 - 720*E*b - 90*b^3 - 60*d^2

theorem g6_eq (a b c d : R) :
    G6 (a^2) b (c^2) (a*c) d = r6 a b c d := by unfold G6 r6; ring

def J6 (A b C E d Z u Q V W l : R) : R := 80*A*Z - 720*E*u - 720*V*b - 120*W*d - 270*b^2*u - 90*l^2*u^3

theorem sec6 (A b C E d Z u Q V W l : R) :
    G6 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G6 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J6 A b C E d Z u Q V W l := by unfold G6 J6; ring


def G7 (A b C E d : R) : R := 720*A*E + 1440*A*b^2 + 720*E*d + 360*b^2*d

theorem g7_eq (a b c d : R) :
    G7 (a^2) b (c^2) (a*c) d = r7 a b c d := by unfold G7 r7; ring

def J7 (A b C E d Z u Q V W l : R) : R := 720*A*V + 2880*A*b*u + 720*E*W + 720*E*Z + 720*V*d + 360*W*b^2 + 360*W*l^2*u^2 + 1440*Z*b^2 + 1440*Z*l^2*u^2 + 720*b*d*u

theorem sec7 (A b C E d Z u Q V W l : R) :
    G7 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G7 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J7 A b C E d Z u Q V W l := by unfold G7 J7; ring


def G8 (A b C E d : R) : R := -900*A^2*b - 1440*A*C - 2520*A*b*d + 720*C*d - 4320*E*b^2 + 135*b^4 + 540*b*d^2

theorem g8_eq (a b c d : R) :
    G8 (a^2) b (c^2) (a*c) d = r8 a b c d := by unfold G8 r8; ring

def J8 (A b C E d Z u Q V W l : R) : R := -900*A^2*u - 1440*A*Q - 2520*A*W*b - 1800*A*Z*b - 2520*A*d*u + 720*C*W - 1440*C*Z - 8640*E*b*u + 720*Q*d - 4320*V*b^2 - 4320*V*l^2*u^2 + 540*W^2*l^2*u - 2520*W*Z*l^2*u + 1080*W*b*d - 900*Z^2*l^2*u - 2520*Z*b*d + 540*b^3*u + 540*b*l^2*u^3 + 540*d^2*u

theorem sec8 (A b C E d Z u Q V W l : R) :
    G8 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G8 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J8 A b C E d Z u Q V W l := by unfold G8 J8; ring


def G9 (A b C E d : R) : R := 360*A^3 + 1680*A^2*d + 12240*A*E*b + 9000*A*b^3 - 840*A*d^2 - 2880*C*E - 2160*C*b^2 - 5040*E*b*d - 1440*b^3*d + 80*d^3

theorem g9_eq (a b c d : R) :
    G9 (a^2) b (c^2) (a*c) d = r9 a b c d := by unfold G9 r9; ring

def J9 (A b C E d Z u Q V W l : R) : R := 1680*A^2*W + 1080*A^2*Z + 12240*A*E*u + 12240*A*V*b - 1680*A*W*d + 3360*A*Z*d + 27000*A*b^2*u + 9000*A*l^2*u^3 - 2880*C*V - 4320*C*b*u - 2880*E*Q - 5040*E*W*b + 12240*E*Z*b - 5040*E*d*u - 2160*Q*b^2 - 2160*Q*l^2*u^2 - 5040*V*W*l^2*u + 12240*V*Z*l^2*u - 5040*V*b*d + 80*W^3*l^2 - 840*W^2*Z*l^2 + 1680*W*Z^2*l^2 - 1440*W*b^3 - 4320*W*b*l^2*u^2 + 240*W*d^2 + 360*Z^3*l^2 + 9000*Z*b^3 + 27000*Z*b*l^2*u^2 - 840*Z*d^2 - 4320*b^2*d*u - 1440*d*l^2*u^3

theorem sec9 (A b C E d Z u Q V W l : R) :
    G9 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G9 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J9 A b C E d Z u Q V W l := by unfold G9 J9; ring


def G10 (A b C E d : R) : R := -4320*A^2*E - 18900*A^2*b^2 + 12960*A*C*b + 7200*A*E*d + 4680*A*b^2*d + 432*C^2 - 6480*C*b*d + 8640*E*b^3 + 2880*E*d^2 + 2916*b^5 - 1260*b^2*d^2

theorem g10_eq (a b c d : R) :
    G10 (a^2) b (c^2) (a*c) d = r10 a b c d := by unfold G10 r10; ring

def J10 (A b C E d Z u Q V W l : R) : R := -4320*A^2*V - 37800*A^2*b*u + 12960*A*C*u + 7200*A*E*W - 8640*A*E*Z + 12960*A*Q*b + 7200*A*V*d + 4680*A*W*b^2 + 4680*A*W*l^2*u^2 - 37800*A*Z*b^2 - 37800*A*Z*l^2*u^2 + 9360*A*b*d*u + 864*C*Q - 6480*C*W*b + 12960*C*Z*b - 6480*C*d*u + 5760*E*W*d + 7200*E*Z*d + 25920*E*b^2*u + 8640*E*l^2*u^3 - 6480*Q*W*l^2*u + 12960*Q*Z*l^2*u - 6480*Q*b*d + 2880*V*W^2*l^2 + 7200*V*W*Z*l^2 - 4320*V*Z^2*l^2 + 8640*V*b^3 + 25920*V*b*l^2*u^2 + 2880*V*d^2 - 2520*W^2*b*l^2*u + 9360*W*Z*b*l^2*u - 2520*W*b^2*d - 2520*W*d*l^2*u^2 - 37800*Z^2*b*l^2*u + 4680*Z*b^2*d + 4680*Z*d*l^2*u^2 + 14580*b^4*u + 29160*b^2*l^2*u^3 - 2520*b*d^2*u + 2916*l^4*u^5

theorem sec10 (A b C E d Z u Q V W l : R) :
    G10 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G10 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J10 A b C E d Z u Q V W l := by unfold G10 J10; ring


def G11 (A b C E d : R) : R := 12960*A^3*b - 10800*A^2*C - 10080*A^2*b*d - 10080*A*C*d - 15120*A*E*b^2 - 2700*A*b^4 - 3600*A*b*d^2 + 12960*C*b^3 + 720*C*d^2 + 19440*E*b^2*d - 2160*b^4*d - 2160*b*d^3

theorem g11_eq (a b c d : R) :
    G11 (a^2) b (c^2) (a*c) d = r11 a b c d := by unfold G11 r11; ring

def J11 (A b C E d Z u Q V W l : R) : R := 12960*A^3*u - 10800*A^2*Q - 10080*A^2*W*b + 38880*A^2*Z*b - 10080*A^2*d*u - 10080*A*C*W - 21600*A*C*Z - 30240*A*E*b*u - 10080*A*Q*d - 15120*A*V*b^2 - 15120*A*V*l^2*u^2 - 3600*A*W^2*l^2*u - 20160*A*W*Z*l^2*u - 7200*A*W*b*d + 38880*A*Z^2*l^2*u - 20160*A*Z*b*d - 10800*A*b^3*u - 10800*A*b*l^2*u^3 - 3600*A*d^2*u + 1440*C*W*d - 10080*C*Z*d + 38880*C*b^2*u + 12960*C*l^2*u^3 + 19440*E*W*b^2 + 19440*E*W*l^2*u^2 - 15120*E*Z*b^2 - 15120*E*Z*l^2*u^2 + 38880*E*b*d*u + 720*Q*W^2*l^2 - 10080*Q*W*Z*l^2 - 10800*Q*Z^2*l^2 + 12960*Q*b^3 + 38880*Q*b*l^2*u^2 + 720*Q*d^2 + 38880*V*W*b*l^2*u - 30240*V*Z*b*l^2*u + 19440*V*b^2*d + 19440*V*d*l^2*u^2 - 2160*W^3*b*l^2 - 3600*W^2*Z*b*l^2 - 6480*W^2*d*l^2*u - 10080*W*Z^2*b*l^2 - 7200*W*Z*d*l^2*u - 2160*W*b^4 - 12960*W*b^2*l^2*u^2 - 6480*W*b*d^2 - 2160*W*l^4*u^4 + 12960*Z^3*b*l^2 - 10080*Z^2*d*l^2*u - 2700*Z*b^4 - 16200*Z*b^2*l^2*u^2 - 3600*Z*b*d^2 - 2700*Z*l^4*u^4 - 8640*b^3*d*u - 8640*b*d*l^2*u^3 - 2160*d^3*u

theorem sec11 (A b C E d Z u Q V W l : R) :
    G11 (A+l*Z) (b+l*u) (C+l*Q) (E+l*V) (d+l*W) -
    G11 (A-l*Z) (b-l*u) (C-l*Q) (E-l*V) (d-l*W) =
    (2*l)*J11 A b C E d Z u Q V W l := by unfold G11 J11; ring


def G12 (A b C E d : R) : R := -2700*A^4 + 5760*A^3*d + 30240*A^2*E*b - 9180*A^2*b^3 + 840*A^2*d^2 + 8640*A*C*E - 21600*A*C*b^2 + 14400*A*E*b*d - 6120*A*b^3*d + 5920*A*d^3 + 12960*C^2*b - 20160*C*E*d + 2160*C*b^2*d - 12960*E*b^4 + 1440*E*b*d^2 + 6885*b^6 + 6660*b^3*d^2 + 420*d^4

theorem g12_eq (a b c d : R) :
    G12 (a^2) b (c^2) (a*c) d = r12 a b c d := by unfold G12 r12; ring

end S4
