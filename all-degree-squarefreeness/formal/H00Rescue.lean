import F04Rules

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit

def row4at47 : Low := ⟨47, 3, 16, 11, 99, 0x3ff,
    [0x441f2c,
    0xbc,
    0x1844d],
    [0x0,
    0xfd79e,
    0x7e5,
    0x1142],
    0x37d8374⟩

theorem row4at47_ok : row4at47.ok 47 3 = true := by decide +kernel

def digit51at47 : Dig := ⟨47, 5, 167, 58, 0x1ffffffffffffffffffffffffffffffffffffffff, 0, 0x27afa683b9990e50c4e0458136c16a0c63, 0x244c4d446eedbacbe9918b1463287cf393⟩

theorem digit51at47_ok : digit51at47.ok 47 51 = true := by decide +kernel

theorem certified51 : VerifiedRow 51 :=
  rescueOfCheck 47 51 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at47 digit51at47 row4at47_ok digit51at47_ok

def row5at47 : Low := ⟨47, 3, 19, 11, 121, 0x1fff,
    [0x3c7f857,
    0x230797ca1,
    0x14985b,
    0x7da60fa],
    [0x2faf91e316,
    0x9e393eb,
    0x215218e69,
    0x35dd15,
    0x5d12e96],
    0x110c6cf41a1c⟩

theorem row5at47_ok : row5at47.ok 47 4 = true := by decide +kernel

def digit52at47 : Dig := ⟨47, 5, 171, 59, 0x1fffffffffffffffffffffffffffffffffffffffff, 0, 0xcee76c6f4db8be722c5a92dc84f0cd8a, 0x4f5be080450f61113ab514a93075e12a37⟩

theorem digit52at47_ok : digit52at47.ok 47 52 = true := by decide +kernel

theorem certified52 : VerifiedRow 52 :=
  rescueOfCheck 47 52 (by decide) (by decide) (by decide) (by decide) (by decide)
    row5at47 digit52at47 row5at47_ok digit52at47_ok

def row4at53 : Low := ⟨53, 3, 16, 11, 99, 0x3ff,
    [0x31fa4a,
    0x66b,
    0x78b3],
    [0x0,
    0x73db20,
    0x48e,
    0x1ccda],
    0x12cffd3f⟩

theorem row4at53_ok : row4at53.ok 53 3 = true := by decide +kernel

def digit57at53 : Dig := ⟨53, 5, 191, 61, 0x1ffffffffffffffffffffffffffffffffffffffffffffff, 0, 0xe29108bd83c3fd0e32749b3b28075d4b47b0bcd0, 0x1c7fc0bd0bfe3a074875767055b9f979b2e9bbe⟩

theorem digit57at53_ok : digit57at53.ok 53 57 = true := by decide +kernel

theorem certified57 : VerifiedRow 57 :=
  rescueOfCheck 53 57 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at53 digit57at53 row4at53_ok digit57at53_ok

def row11at47 : Low := ⟨47, 6, 37, 70, 1610, 0x7fffffff,
    [0x11d07266afa0e2f7a360b94d09c6ffbdfbd464be65667a7b96d5bf4ec9f6af5ceb,
    0x29dcf227500b700e11095c9d3966bf7f4800e95ae9e8db734ea70e8eedb84c5793d,
    0x8f9af78fe3a6ffafbf4bc0217787d5cfae5558456e12a3b4c8b1668aa9ef0922,
    0x20c731fd38f0db14306932eee27fa8a78b44478c50a206b956bb4cd42581573e57,
    0x7ed992a99cdeece4fc4db832c7fccb0407cf86a765c771e4afbf3b064fca94,
    0xaac6096e236033dbed0d77946f756f6aa3e4a3a9a34c3799dfd910a526ac74f6,
    0x1270fcd0ae1174b6c83e2da48152fe46ab6b81801fe68a9c6e38a61edc52f7,
    0x17c879c3ee94e0b5141bb04e70d09c442fbb82859390ab15b6e37a0ead7c0b3,
    0x11264bd6243b4bb25ebd3f3584f6d4e57a29a7747e09b6c6ff387803627f,
    0x1271050c79eb3add370d118e91d4fe1ee24a335c2e983bca52095c933fa793],
    [0x3d7cbbf0d0d1d598235e2ec7c0988f3e50030b28ed3dd767b5d2a0b86f97502be0d0,
    0x1d371f1132d12623fcd700d4c8eaa22cca7b509396cb494c1a12191d894a2f09c2,
    0x191e5ab8bbff5ba106c8f62673294f668b5b6b4665378041ce7fe5ac1b5e8acc750,
    0x518172d9f011fb98c55800e3d2035cc85b9e28572447186082cbca224eff2049,
    0xef6ca6218998bb8572c8b13f1625ffd0a8c8afb006feda18a74a2514e9de2bae2,
    0x34d9c3885d03a1e1b9cba06b3e2cbbb963917badb0dd5e1c8eadd3b2bb82460,
    0x87d7cc7c31cb233319c269364a6407f76d36a3123e4d32f39603d983d7237078,
    0x2b2eb5884f6839858d150af68613e962577b69e9f4cbd4118e6f2a6a690eb,
    0x377e41a29a541bbe8e693e4224e7937bf574026014785169ed3a2b634e547ca,
    0x61ff5dd28d919369f7de32c595f9bd4da960b6070c5fc3a779eaa973a6a0,
    0x2b2e5197eb96218fcd9785e881d2cb8813c33cd7fd121aff63416919b051e],
    0x4eb001666519f10bb57dc37f8057143010877792e0cfea074156cee0a8063022fd573883c7⟩

theorem row11at47_ok : row11at47.ok 47 10 = true := by decide +kernel

def digit58at47 : Dig := ⟨47, 5, 195, 62, 0x1fffffffffffffffffffffffffffffffffffffffffffffff, 0, 0xe1cd8bc008c6692b5748361dd90cad610d5e, 0x527ee31c7d2a0fafd0b1dbcebe17ec40956cde4⟩

theorem digit58at47_ok : digit58at47.ok 47 58 = true := by decide +kernel

theorem certified58 : VerifiedRow 58 :=
  rescueOfCheck 47 58 (by decide) (by decide) (by decide) (by decide) (by decide)
    row11at47 digit58at47 row11at47_ok digit58at47_ok

def row4at61 : Low := ⟨61, 3, 16, 11, 99, 0x3ff,
    [0x115143,
    0xd58,
    0x1dfa9],
    [0x0,
    0x3e57cd,
    0x131,
    0x196fc],
    0x25f67bf1⟩

theorem row4at61_ok : row4at61.ok 61 3 = true := by decide +kernel

def digit65at61 : Dig := ⟨61, 5, 223, 65, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, 0xd0708e5b8c29ea8a3f9454b6501345e202aa20479ae73e, 0x17db6d05ffcf531b79c83f99924fdb19c4969485bad0e⟩

theorem digit65at61_ok : digit65at61.ok 61 65 = true := by decide +kernel

theorem certified65 : VerifiedRow 65 :=
  rescueOfCheck 61 65 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at61 digit65at61 row4at61_ok digit65at61_ok

def row7at59 : Low := ⟨59, 5, 25, 36, 540, 0x7ffff,
    [0xe2b2fb7655d5f82915f5862,
    0x758dc44593d91c9aa942d69e4,
    0xd20bc8bd1e3faf75faa458,
    0x39dabcd3c9e69eec0e7f24f2,
    0x10abf1c1f0ee65370eb7e,
    0xa90f94f23f982dc6aa4ae4],
    [0x907eacd60a8285dab0de3a680d,
    0x421e91f1630b39b18095b677,
    0x5713e67bca2455adeeaf3a0e4,
    0x5c373d5c25b6678505ba3d,
    0x38ac8ea3e0c68cced2522d62,
    0x414c2aa0d5603f41bb553,
    0x853353b9fba9d0b6bec547],
    0x23d0f3d99a2ed45ac72f612b46c1b9⟩

theorem row7at59_ok : row7at59.ok 59 6 = true := by decide +kernel

def digit66at59 : Dig := ⟨59, 6, 229, 98, 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x49e2a2c76fe87fbeb6b1ce8994c0a2c38a81af3330a781, 0x2e3490194221b5975444cd977d240e7dae3615ec9b6f6d8f1⟩

theorem digit66at59_ok : digit66at59.ok 59 66 = true := by decide +kernel

theorem certified66 : VerifiedRow 66 :=
  rescueOfCheck 59 66 (by decide) (by decide) (by decide) (by decide) (by decide)
    row7at59 digit66at59 row7at59_ok digit66at59_ok

def row4at73 : Low := ⟨73, 3, 16, 11, 99, 0x1ff,
    [0x239da2,
    0x131b,
    0x3e73],
    [0x0,
    0x15848e7,
    0x1b6,
    0x5b126],
    0x5d18cb24⟩

theorem row4at73_ok : row4at73.ok 73 3 = true := by decide +kernel

def digit77at73 : Dig := ⟨73, 6, 275, 103, 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, 0x1f3069e15642c55598ddf4d77ac8d57b59e998751dd44f9cc41280ca9a, 0x12c00f3e350d3ebd9bc0b5847a5b836a8fcab534dd9b4fb1d3525b86⟩

theorem digit77at73_ok : digit77at73.ok 73 77 = true := by decide +kernel

theorem certified77 : VerifiedRow 77 :=
  rescueOfCheck 73 77 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at73 digit77at73 row4at73_ok digit77at73_ok

def row5at73 : Low := ⟨73, 3, 19, 11, 121, 0xfff,
    [0x74cb4888,
    0xef681ea1d,
    0x1999473,
    0x54a22894],
    [0x53af0f40e5c,
    0x6c55de8,
    0x1d7177d209,
    0x17be77,
    0x26ee7c26],
    0x14185a53cb0a6⟩

theorem row5at73_ok : row5at73.ok 73 4 = true := by decide +kernel

def digit78at73 : Dig := ⟨73, 6, 280, 104, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x188173fa50f827c9c3fc5dc2a9122e7d664627dcf8b2e1796e21135544, 0xa6f2d9e0b6e46c1d9276da770feb34b639c3aa56f858320f63b387faa898⟩

theorem digit78at73_ok : digit78at73.ok 73 78 = true := by decide +kernel

theorem certified78 : VerifiedRow 78 :=
  rescueOfCheck 73 78 (by decide) (by decide) (by decide) (by decide) (by decide)
    row5at73 digit78at73 row5at73_ok digit78at73_ok

end
end CubicHeat.Cert
