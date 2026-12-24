import C02Digit

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

def digit125at109 : Dig := ⟨109, 6, 494, 127, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, 0xf71d965657c4723ba5e5913854c3a1b352e149813dae97f6f8c2d051b2feb0a7d3f14bb82776d4a808786cd2031073c9345ea01, 0x1d64f1b131042fe79016210a092bd2acd8a967b91bc4c63947394a559e61a7241f21e5143b1e7e6a03f24b315d2da08d0e1371⟩

theorem digit125at109_ok : digit125at109.ok 109 125 = true := by decide +kernel


end
end CubicHeat.Cert
