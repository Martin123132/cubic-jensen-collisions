import F03Orbit
import Mathlib.Tactic.NormNum.Prime

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit Finish CubicAppell.Census

theorem trail41 : Trail 41 3 :=
  Trail.start (n:=41) (p:=41) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail42 : Trail 42 3 :=
  Trail.start (n:=42) (p:=41) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail43 : Trail 43 3 :=
  Trail.start (n:=43) (p:=43) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail44 : Trail 44 3 :=
  Trail.start (n:=44) (p:=43) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail45 : Trail 45 3 :=
  Trail.start (n:=45) (p:=43) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail46 : Trail 46 3 :=
  Trail.start (n:=46) (p:=43) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail47 : Trail 47 3 :=
  Trail.start (n:=47) (p:=47) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail48 : Trail 48 3 :=
  Trail.start (n:=48) (p:=47) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail49 : Trail 49 3 :=
  Trail.start (n:=49) (p:=47) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail50 : Trail 50 3 :=
  Trail.start (n:=50) (p:=47) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail53 : Trail 53 3 :=
  Trail.start (n:=53) (p:=53) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail54 : Trail 54 3 :=
  Trail.start (n:=54) (p:=53) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail55 : Trail 55 3 :=
  Trail.start (n:=55) (p:=53) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail56 : Trail 56 3 :=
  Trail.start (n:=56) (p:=53) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail59 : Trail 59 3 :=
  Trail.start (n:=59) (p:=59) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail60 : Trail 60 3 :=
  Trail.start (n:=60) (p:=59) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail61 : Trail 61 3 :=
  Trail.start (n:=61) (p:=61) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail62 : Trail 62 3 :=
  Trail.start (n:=62) (p:=61) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail63 : Trail 63 3 :=
  Trail.start (n:=63) (p:=61) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail64 : Trail 64 3 :=
  Trail.start (n:=64) (p:=61) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail67 : Trail 67 3 :=
  Trail.start (n:=67) (p:=67) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail68 : Trail 68 3 :=
  Trail.start (n:=68) (p:=67) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail69 : Trail 69 3 :=
  Trail.start (n:=69) (p:=67) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail70 : Trail 70 3 :=
  Trail.start (n:=70) (p:=67) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail71 : Trail 71 3 :=
  Trail.start (n:=71) (p:=71) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail72 : Trail 72 3 :=
  Trail.start (n:=72) (p:=71) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail73 : Trail 73 3 :=
  Trail.start (n:=73) (p:=73) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail74 : Trail 74 3 :=
  Trail.start (n:=74) (p:=73) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail75 : Trail 75 3 :=
  Trail.start (n:=75) (p:=73) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail76 : Trail 76 3 :=
  Trail.start (n:=76) (p:=73) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail79 : Trail 79 3 :=
  Trail.start (n:=79) (p:=79) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail80 : Trail 80 3 :=
  Trail.start (n:=80) (p:=79) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail81 : Trail 81 3 :=
  Trail.start (n:=81) (p:=79) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail92 : Trail 92 3 :=
  Trail.start (n:=92) (p:=89) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail100 : Trail 100 3 :=
  Trail.start (n:=100) (p:=97) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail112 : Trail 112 3 :=
  Trail.start (n:=112) (p:=109) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail116 : Trail 116 3 :=
  Trail.start (n:=116) (p:=113) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail121 : Trail 121 3 :=
  Trail.advance (p:=59) (r:=3)
    (Trail.start (n:=121) (p:=113) (d:=8) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail145 : Trail 145 3 :=
  Trail.advance (p:=71) (r:=3)
    (Trail.start (n:=145) (p:=139) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail154 : Trail 154 3 :=
  Trail.start (n:=154) (p:=151) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail162 : Trail 162 3 :=
  Trail.advance (p:=53) (r:=3)
    (Trail.start (n:=162) (p:=157) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail170 : Trail 170 3 :=
  Trail.start (n:=170) (p:=167) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail176 : Trail 176 3 :=
  Trail.start (n:=176) (p:=173) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail186 : Trail 186 3 :=
  Trail.advance (p:=61) (r:=3)
    (Trail.start (n:=186) (p:=181) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail209 : Trail 209 3 :=
  Trail.advance (p:=103) (r:=3)
    (Trail.start (n:=209) (p:=199) (d:=10) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail232 : Trail 232 3 :=
  Trail.start (n:=232) (p:=229) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail261 : Trail 261 3 :=
  Trail.advance (p:=43) (r:=3)
    (Trail.start (n:=261) (p:=257) (d:=4) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail290 : Trail 290 3 :=
  Trail.advance (p:=41) (r:=3)
    (Trail.advance (p:=71) (r:=6)
    (Trail.start (n:=290) (p:=283) (d:=7) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail324 : Trail 324 3 :=
  Trail.advance (p:=107) (r:=3)
    (Trail.start (n:=324) (p:=317) (d:=7) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail342 : Trail 342 3 :=
  Trail.advance (p:=113) (r:=3)
    (Trail.start (n:=342) (p:=337) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail352 : Trail 352 3 :=
  Trail.start (n:=352) (p:=349) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail392 : Trail 392 3 :=
  Trail.start (n:=392) (p:=389) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail407 : Trail 407 3 :=
  Trail.advance (p:=101) (r:=3)
    (Trail.start (n:=407) (p:=401) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail442 : Trail 442 3 :=
  Trail.start (n:=442) (p:=439) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail495 : Trail 495 3 :=
  Trail.advance (p:=41) (r:=3)
    (Trail.start (n:=495) (p:=491) (d:=4) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail529 : Trail 529 3 :=
  Trail.advance (p:=263) (r:=3)
    (Trail.start (n:=529) (p:=523) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail552 : Trail 552 3 :=
  Trail.advance (p:=61) (r:=3)
    (Trail.start (n:=552) (p:=547) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail667 : Trail 667 3 :=
  Trail.advance (p:=83) (r:=3)
    (Trail.start (n:=667) (p:=661) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail704 : Trail 704 3 :=
  Trail.start (n:=704) (p:=701) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail715 : Trail 715 3 :=
  Trail.advance (p:=89) (r:=3)
    (Trail.start (n:=715) (p:=709) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail784 : Trail 784 3 :=
  Trail.advance (p:=71) (r:=3)
    (Trail.advance (p:=389) (r:=6)
    (Trail.start (n:=784) (p:=773) (d:=11) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail962 : Trail 962 3 :=
  Trail.advance (p:=137) (r:=3)
    (Trail.start (n:=962) (p:=953) (d:=9) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1001 : Trail 1001 3 :=
  Trail.advance (p:=499) (r:=3)
    (Trail.start (n:=1001) (p:=997) (d:=4) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1276 : Trail 1276 3 :=
  Trail.advance (p:=67) (r:=3)
    (Trail.advance (p:=317) (r:=8)
    (Trail.start (n:=1276) (p:=1259) (d:=17) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1332 : Trail 1332 3 :=
  Trail.advance (p:=443) (r:=3)
    (Trail.start (n:=1332) (p:=1327) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1445 : Trail 1445 3 :=
  Trail.advance (p:=103) (r:=3)
    (Trail.start (n:=1445) (p:=1439) (d:=6) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1520 : Trail 1520 3 :=
  Trail.advance (p:=41) (r:=3)
    (Trail.advance (p:=379) (r:=4)
    (Trail.start (n:=1520) (p:=1511) (d:=9) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail1666 : Trail 1666 3 :=
  Trail.start (n:=1666) (p:=1663) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail1702 : Trail 1702 3 :=
  Trail.start (n:=1702) (p:=1699) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail2002 : Trail 2002 3 :=
  Trail.start (n:=2002) (p:=1999) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail2025 : Trail 2025 3 :=
  Trail.advance (p:=337) (r:=3)
    (Trail.start (n:=2025) (p:=2017) (d:=8) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail2432 : Trail 2432 3 :=
  Trail.advance (p:=347) (r:=3)
    (Trail.start (n:=2432) (p:=2423) (d:=9) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail2738 : Trail 2738 3 :=
  Trail.advance (p:=547) (r:=3)
    (Trail.start (n:=2738) (p:=2731) (d:=7) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail3250 : Trail 3250 3 :=
  Trail.advance (p:=191) (r:=3)
    (Trail.advance (p:=541) (r:=4)
    (Trail.start (n:=3250) (p:=3229) (d:=21) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail3627 : Trail 3627 3 :=
  Trail.advance (p:=151) (r:=3)
    (Trail.start (n:=3627) (p:=3623) (d:=4) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail5292 : Trail 5292 3 :=
  Trail.advance (p:=43) (r:=3)
    (Trail.advance (p:=661) (r:=4)
    (Trail.start (n:=5292) (p:=5281) (d:=11) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail7106 : Trail 7106 3 :=
  Trail.start (n:=7106) (p:=7103) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail9802 : Trail 9802 3 :=
  Trail.advance (p:=239) (r:=3)
    (Trail.start (n:=9802) (p:=9791) (d:=11) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail13312 : Trail 13312 3 :=
  Trail.start (n:=13312) (p:=13309) (d:=3) (by norm_num) (by decide) (by decide) (by decide) (by decide)

theorem trail13456 : Trail 13456 3 :=
  Trail.advance (p:=1223) (r:=3)
    (Trail.start (n:=13456) (p:=13451) (d:=5) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

theorem trail17577 : Trail 17577 3 :=
  Trail.advance (p:=101) (r:=3)
    (Trail.start (n:=17577) (p:=17573) (d:=4) (by norm_num) (by decide) (by decide) (by decide) (by decide)) (by norm_num) (by decide) (by decide) (by decide)

end
end CubicHeat.Cert
