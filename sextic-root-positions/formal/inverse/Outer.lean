import Profiles

noncomputable section
open Polynomial Filter Topology
namespace Positions
set_option maxHeartbeats 2500000
set_option maxRecDepth 6000

set_option maxHeartbeats 14000000
set_option maxRecDepth 10000

/-- The positive even powers, with h^2 stripped. -/
def outerE (h z : ℂ) : ℂ :=
  38569*h^28 - 3631316*h^26*z + 617104*h^26 + 120806400*h^24*z^2 - 18606400*h^24*z - 1542760*h^24
  - 2141942704*h^22*z^3 + 225244360*h^22*z^2 + 41116340*h^22*z + 1272777*h^22 + 23534679600*h^20*z^4
  - 2045164960*h^20*z^3 - 339811100*h^20*z^2 - 35290180*h^20*z - 385690*h^20 - 175619275344*h^18*z^5
  + 17156606100*h^18*z^4 + 917873120*h^18*z^3 + 334443540*h^18*z^2 + 10857620*h^18*z + 38569*h^18
  + 944559360000*h^16*z^6 - 116931086400*h^16*z^5 + 3140732900*h^16*z^4 - 1567569500*h^16*z^3
  - 105228100*h^16*z^2 - 1162900*h^16*z - 3798190310400*h^14*z^7 + 593897400000*h^14*z^6
  - 39449782800*h^14*z^5 + 4718325600*h^14*z^4 + 478262200*h^14*z^3 + 12964900*h^14*z^2
  + 11652823296000*h^12*z^8 - 2223755208000*h^12*z^7 + 196052202000*h^12*z^6 - 12830058000*h^12*z^5
  - 1030593000*h^12*z^4 - 76349000*h^12*z^3 - 27491802624000*h^10*z^9 + 6191304768000*h^10*z^8
  - 650859768000*h^10*z^7 + 40057470000*h^10*z^6 + 95412000*h^10*z^5 + 278662000*h^10*z^4
  + 49720055040000*h^8*z^10 - 12878265600000*h^8*z^9 + 1569433320000*h^8*z^8 - 115298280000*h^8*z^7
  + 5619150000*h^8*z^6 - 678330000*h^8*z^5 - 67908741120000*h^6*z^11 + 19860318720000*h^6*z^10
  - 2762638920000*h^6*z^9 + 243019170000*h^6*z^8 - 16521660000*h^6*z^7 + 1133910000*h^6*z^6
  + 67931136000000*h^4*z^12 - 22121164800000*h^4*z^11 + 3452457600000*h^4*z^10 - 345016800000*h^4*z^9
  + 25272000000*h^4*z^8 - 1296000000*h^4*z^7 - 47029248000000*h^2*z^13 + 16842816000000*h^2*z^12
  - 2889561600000*h^2*z^11 + 312444000000*h^2*z^10 - 22896000000*h^2*z^9 + 972000000*h^2*z^8
  + 20155392000000*z^14 - 7838208000000*z^13 + 1446336000000*z^12 - 163296000000*z^11 + 11664000000*z^10
  - 432000000*z^9

/-- The odd powers after removing h^5. -/
def outerJ (h z : ℂ) : ℂ :=
  308552*h^24 - 13931480*h^22*z - 385690*h^22 + 258958340*h^20*z^2 + 14714520*h^20*z + 77138*h^20
  - 2456748000*h^18*z^3 - 234843600*h^18*z^2 - 2325800*h^18*z + 13699454400*h^16*z^4
  + 1940865200*h^16*z^3 + 29143000*h^16*z^2 - 48979656000*h^14*z^5 - 9393072000*h^14*z^4
  - 187393000*h^14*z^3 - 130500*h^14*z^2 + 116530416000*h^12*z^6 + 28590084000*h^12*z^5
  + 812532000*h^12*z^4 - 826000*h^12*z^3 - 184304160000*h^10*z^7 - 56978280000*h^10*z^6
  - 2410140000*h^10*z^5 + 6320000*h^10*z^4 + 186312960000*h^8*z^8 + 75688560000*h^8*z^7
  + 4713030000*h^8*z^6 - 12690000*h^8*z^5 - 108864000000*h^6*z^9 - 65469600000*h^6*z^8
  - 6028200000*h^6*z^7 + 10800000*h^6*z^6 + 27993600000*h^4*z^10 + 33566400000*h^4*z^9
  + 4935600000*h^4*z^8 - 3600000*h^4*z^7 - 7776000000*h^2*z^10 - 2376000000*h^2*z^9
  + 518400000*z^10

def outer (h z : ℂ) : ℂ :=
  z^10 * W.eval z + h^2 * outerE h z + h^5 * outerJ h z

theorem smoothW : Good (fun _ z => W.eval z) := by
  simp only [valueW]
  exact ((Good.const (-4031078400000)).mul (Good.arg.pow 5)).add ((Good.const (1679616000000)).mul (Good.arg.pow 4))
    |>.sub ((Good.const (326592000000)).mul (Good.arg.pow 3))
    |>.add ((Good.const (37584000000)).mul (Good.arg.pow 2))
    |>.sub ((Good.const (2592000000)).mul Good.arg)
    |>.add (Good.const (86400000))

theorem smoothOuterE : Good outerE := by
  unfold outerE
  exact ((Good.const (38569)).mul (Good.par.pow 28)).sub (((Good.const (3631316)).mul (Good.par.pow 26)).mul Good.arg)
    |>.add ((Good.const (617104)).mul (Good.par.pow 26))
    |>.add (((Good.const (120806400)).mul (Good.par.pow 24)).mul (Good.arg.pow 2))
    |>.sub (((Good.const (18606400)).mul (Good.par.pow 24)).mul Good.arg)
    |>.sub ((Good.const (1542760)).mul (Good.par.pow 24))
    |>.sub (((Good.const (2141942704)).mul (Good.par.pow 22)).mul (Good.arg.pow 3))
    |>.add (((Good.const (225244360)).mul (Good.par.pow 22)).mul (Good.arg.pow 2))
    |>.add (((Good.const (41116340)).mul (Good.par.pow 22)).mul Good.arg)
    |>.add ((Good.const (1272777)).mul (Good.par.pow 22))
    |>.add (((Good.const (23534679600)).mul (Good.par.pow 20)).mul (Good.arg.pow 4))
    |>.sub (((Good.const (2045164960)).mul (Good.par.pow 20)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (339811100)).mul (Good.par.pow 20)).mul (Good.arg.pow 2))
    |>.sub (((Good.const (35290180)).mul (Good.par.pow 20)).mul Good.arg)
    |>.sub ((Good.const (385690)).mul (Good.par.pow 20))
    |>.sub (((Good.const (175619275344)).mul (Good.par.pow 18)).mul (Good.arg.pow 5))
    |>.add (((Good.const (17156606100)).mul (Good.par.pow 18)).mul (Good.arg.pow 4))
    |>.add (((Good.const (917873120)).mul (Good.par.pow 18)).mul (Good.arg.pow 3))
    |>.add (((Good.const (334443540)).mul (Good.par.pow 18)).mul (Good.arg.pow 2))
    |>.add (((Good.const (10857620)).mul (Good.par.pow 18)).mul Good.arg)
    |>.add ((Good.const (38569)).mul (Good.par.pow 18))
    |>.add (((Good.const (944559360000)).mul (Good.par.pow 16)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (116931086400)).mul (Good.par.pow 16)).mul (Good.arg.pow 5))
    |>.add (((Good.const (3140732900)).mul (Good.par.pow 16)).mul (Good.arg.pow 4))
    |>.sub (((Good.const (1567569500)).mul (Good.par.pow 16)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (105228100)).mul (Good.par.pow 16)).mul (Good.arg.pow 2))
    |>.sub (((Good.const (1162900)).mul (Good.par.pow 16)).mul Good.arg)
    |>.sub (((Good.const (3798190310400)).mul (Good.par.pow 14)).mul (Good.arg.pow 7))
    |>.add (((Good.const (593897400000)).mul (Good.par.pow 14)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (39449782800)).mul (Good.par.pow 14)).mul (Good.arg.pow 5))
    |>.add (((Good.const (4718325600)).mul (Good.par.pow 14)).mul (Good.arg.pow 4))
    |>.add (((Good.const (478262200)).mul (Good.par.pow 14)).mul (Good.arg.pow 3))
    |>.add (((Good.const (12964900)).mul (Good.par.pow 14)).mul (Good.arg.pow 2))
    |>.add (((Good.const (11652823296000)).mul (Good.par.pow 12)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (2223755208000)).mul (Good.par.pow 12)).mul (Good.arg.pow 7))
    |>.add (((Good.const (196052202000)).mul (Good.par.pow 12)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (12830058000)).mul (Good.par.pow 12)).mul (Good.arg.pow 5))
    |>.sub (((Good.const (1030593000)).mul (Good.par.pow 12)).mul (Good.arg.pow 4))
    |>.sub (((Good.const (76349000)).mul (Good.par.pow 12)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (27491802624000)).mul (Good.par.pow 10)).mul (Good.arg.pow 9))
    |>.add (((Good.const (6191304768000)).mul (Good.par.pow 10)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (650859768000)).mul (Good.par.pow 10)).mul (Good.arg.pow 7))
    |>.add (((Good.const (40057470000)).mul (Good.par.pow 10)).mul (Good.arg.pow 6))
    |>.add (((Good.const (95412000)).mul (Good.par.pow 10)).mul (Good.arg.pow 5))
    |>.add (((Good.const (278662000)).mul (Good.par.pow 10)).mul (Good.arg.pow 4))
    |>.add (((Good.const (49720055040000)).mul (Good.par.pow 8)).mul (Good.arg.pow 10))
    |>.sub (((Good.const (12878265600000)).mul (Good.par.pow 8)).mul (Good.arg.pow 9))
    |>.add (((Good.const (1569433320000)).mul (Good.par.pow 8)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (115298280000)).mul (Good.par.pow 8)).mul (Good.arg.pow 7))
    |>.add (((Good.const (5619150000)).mul (Good.par.pow 8)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (678330000)).mul (Good.par.pow 8)).mul (Good.arg.pow 5))
    |>.sub (((Good.const (67908741120000)).mul (Good.par.pow 6)).mul (Good.arg.pow 11))
    |>.add (((Good.const (19860318720000)).mul (Good.par.pow 6)).mul (Good.arg.pow 10))
    |>.sub (((Good.const (2762638920000)).mul (Good.par.pow 6)).mul (Good.arg.pow 9))
    |>.add (((Good.const (243019170000)).mul (Good.par.pow 6)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (16521660000)).mul (Good.par.pow 6)).mul (Good.arg.pow 7))
    |>.add (((Good.const (1133910000)).mul (Good.par.pow 6)).mul (Good.arg.pow 6))
    |>.add (((Good.const (67931136000000)).mul (Good.par.pow 4)).mul (Good.arg.pow 12))
    |>.sub (((Good.const (22121164800000)).mul (Good.par.pow 4)).mul (Good.arg.pow 11))
    |>.add (((Good.const (3452457600000)).mul (Good.par.pow 4)).mul (Good.arg.pow 10))
    |>.sub (((Good.const (345016800000)).mul (Good.par.pow 4)).mul (Good.arg.pow 9))
    |>.add (((Good.const (25272000000)).mul (Good.par.pow 4)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (1296000000)).mul (Good.par.pow 4)).mul (Good.arg.pow 7))
    |>.sub (((Good.const (47029248000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 13))
    |>.add (((Good.const (16842816000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 12))
    |>.sub (((Good.const (2889561600000)).mul (Good.par.pow 2)).mul (Good.arg.pow 11))
    |>.add (((Good.const (312444000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 10))
    |>.sub (((Good.const (22896000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 9))
    |>.add (((Good.const (972000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 8))
    |>.add ((Good.const (20155392000000)).mul (Good.arg.pow 14))
    |>.sub ((Good.const (7838208000000)).mul (Good.arg.pow 13))
    |>.add ((Good.const (1446336000000)).mul (Good.arg.pow 12))
    |>.sub ((Good.const (163296000000)).mul (Good.arg.pow 11))
    |>.add ((Good.const (11664000000)).mul (Good.arg.pow 10))
    |>.sub ((Good.const (432000000)).mul (Good.arg.pow 9))

theorem smoothOuterJ : Good outerJ := by
  unfold outerJ
  exact ((Good.const (308552)).mul (Good.par.pow 24)).sub (((Good.const (13931480)).mul (Good.par.pow 22)).mul Good.arg)
    |>.sub ((Good.const (385690)).mul (Good.par.pow 22))
    |>.add (((Good.const (258958340)).mul (Good.par.pow 20)).mul (Good.arg.pow 2))
    |>.add (((Good.const (14714520)).mul (Good.par.pow 20)).mul Good.arg)
    |>.add ((Good.const (77138)).mul (Good.par.pow 20))
    |>.sub (((Good.const (2456748000)).mul (Good.par.pow 18)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (234843600)).mul (Good.par.pow 18)).mul (Good.arg.pow 2))
    |>.sub (((Good.const (2325800)).mul (Good.par.pow 18)).mul Good.arg)
    |>.add (((Good.const (13699454400)).mul (Good.par.pow 16)).mul (Good.arg.pow 4))
    |>.add (((Good.const (1940865200)).mul (Good.par.pow 16)).mul (Good.arg.pow 3))
    |>.add (((Good.const (29143000)).mul (Good.par.pow 16)).mul (Good.arg.pow 2))
    |>.sub (((Good.const (48979656000)).mul (Good.par.pow 14)).mul (Good.arg.pow 5))
    |>.sub (((Good.const (9393072000)).mul (Good.par.pow 14)).mul (Good.arg.pow 4))
    |>.sub (((Good.const (187393000)).mul (Good.par.pow 14)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (130500)).mul (Good.par.pow 14)).mul (Good.arg.pow 2))
    |>.add (((Good.const (116530416000)).mul (Good.par.pow 12)).mul (Good.arg.pow 6))
    |>.add (((Good.const (28590084000)).mul (Good.par.pow 12)).mul (Good.arg.pow 5))
    |>.add (((Good.const (812532000)).mul (Good.par.pow 12)).mul (Good.arg.pow 4))
    |>.sub (((Good.const (826000)).mul (Good.par.pow 12)).mul (Good.arg.pow 3))
    |>.sub (((Good.const (184304160000)).mul (Good.par.pow 10)).mul (Good.arg.pow 7))
    |>.sub (((Good.const (56978280000)).mul (Good.par.pow 10)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (2410140000)).mul (Good.par.pow 10)).mul (Good.arg.pow 5))
    |>.add (((Good.const (6320000)).mul (Good.par.pow 10)).mul (Good.arg.pow 4))
    |>.add (((Good.const (186312960000)).mul (Good.par.pow 8)).mul (Good.arg.pow 8))
    |>.add (((Good.const (75688560000)).mul (Good.par.pow 8)).mul (Good.arg.pow 7))
    |>.add (((Good.const (4713030000)).mul (Good.par.pow 8)).mul (Good.arg.pow 6))
    |>.sub (((Good.const (12690000)).mul (Good.par.pow 8)).mul (Good.arg.pow 5))
    |>.sub (((Good.const (108864000000)).mul (Good.par.pow 6)).mul (Good.arg.pow 9))
    |>.sub (((Good.const (65469600000)).mul (Good.par.pow 6)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (6028200000)).mul (Good.par.pow 6)).mul (Good.arg.pow 7))
    |>.add (((Good.const (10800000)).mul (Good.par.pow 6)).mul (Good.arg.pow 6))
    |>.add (((Good.const (27993600000)).mul (Good.par.pow 4)).mul (Good.arg.pow 10))
    |>.add (((Good.const (33566400000)).mul (Good.par.pow 4)).mul (Good.arg.pow 9))
    |>.add (((Good.const (4935600000)).mul (Good.par.pow 4)).mul (Good.arg.pow 8))
    |>.sub (((Good.const (3600000)).mul (Good.par.pow 4)).mul (Good.arg.pow 7))
    |>.sub (((Good.const (7776000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 10))
    |>.sub (((Good.const (2376000000)).mul (Good.par.pow 2)).mul (Good.arg.pow 9))
    |>.add ((Good.const (518400000)).mul (Good.arg.pow 10))

theorem smoothOuter : Good outer :=
  (((Good.arg.pow 10).mul smoothW).add ((Good.par.pow 2).mul smoothOuterE)).add
    ((Good.par.pow 5).mul smoothOuterJ)

theorem oddOuter (h z : ℂ) :
    outer h z - outer (-h) z = 2 * h^5 * outerJ h z := by
  have ee : outerE (-h) z = outerE h z := by unfold outerE; ring
  have ej : outerJ (-h) z = outerJ h z := by unfold outerJ; ring
  unfold outer
  rw [ee,ej]
  ring

theorem firstOuter (z : ℂ) : outerJ 0 z = 518400000*z^10 := by
  norm_num [outerJ]

theorem limitOuter : outer 0 = (fun z => z^10 * W.eval z) := by
  funext z
  simp [outer]

def priceW (z : ℂ) : ℂ :=
  -2 * 518400000 / (derivative W).eval z

theorem priceW_ne {z : ℂ} (e : W.eval z = 0) : priceW z ≠ 0 :=
  div_ne_zero (by norm_num) (simpleW e)

theorem branchOuter {z : ℂ} (e : W.eval z = 0) :
    ∃ y : ℂ → ℂ, y 0 = z ∧ ContDiffAt ℂ 1 y 0 ∧
      (∀ᶠ h in 𝓝 0, outer h (y h) = 0) ∧
      Tendsto (fun h => (y h - y (-h)) / h^5) (𝓝[≠] 0) (𝓝 (priceW z)) := by
  have hn := nzW e
  have d : HasDerivAt (outer 0) (z^10 * (derivative W).eval z) z := by
    rw [limitOuter]
    have hv := ((hasDerivAt_id' z).pow 10).mul (W.hasDerivAt z)
    simp only [Pi.pow_apply, e, mul_zero, zero_add] at hv
    exact hv
  have hs := simpleW e
  have b := signed_root smoothOuter smoothOuterJ oddOuter
    (show outer 0 z = 0 by rw [limitOuter]; simp [e]) d
    (mul_ne_zero (pow_ne_zero 10 hn) hs)
  rw [firstOuter, show -2 * (518400000 * z^10) / (z^10 * (derivative W).eval z) =
      priceW z by unfold priceW; field_simp] at b
  exact b

end Positions
