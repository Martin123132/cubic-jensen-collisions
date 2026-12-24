import F04Rules

namespace CubicHeat.Cert
noncomputable section
open Polynomial
open CubicHeat.Global CubicHeat.Frontier
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096

open Orbit

def row4at89 : Low := ⟨89, 3, 17, 11, 99, 0x3ff,
    [0x18e0257,
    0x1214,
    0x79d4f],
    [0x0,
    0x1b90940,
    0xcdd,
    0x3247a],
    0xfa8fe488⟩

theorem row4at89_ok : row4at89.ok 89 3 = true := by decide +kernel

def digit93at89 : Dig := ⟨89, 6, 346, 111, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x208204607c70c10856212f5a8e23127b6774c928c61e70c2328d7d70fafec5eb6d9215b3cf7, 0x877ce05661b1c973e6591441c491ca0df1a8d927a2c3306939048cc832eda7b37ca1cb784⟩

theorem digit93at89_ok : digit93at89.ok 89 93 = true := by decide +kernel

theorem certified93 : VerifiedRow 93 :=
  rescueOfCheck 89 93 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at89 digit93at89 row4at89_ok digit93at89_ok

def row4at113 : Low := ⟨113, 3, 17, 11, 99, 0x3ff,
    [0x40acb3d,
    0x1d22,
    0xf9650],
    [0x0,
    0x478e087,
    0x14bf,
    0x66e01],
    0x33a100c3e⟩

theorem row4at113_ok : row4at113.ok 113 3 = true := by decide +kernel

def digit117at113 : Dig := ⟨113, 6, 456, 123, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x8b9bb5df03ddf8a06692e2eca956c9125f84a921adb8d291ff2626c360d056f20ff3cfc9f9a89a94c0b84809f46aaf5e9cb, 0x1aacac7473c752e90b969d72d1d93965ef23c58b3a4dd99475e0ef16508c69e0f589c3acbbf28a8e419e5644037c51237⟩

theorem digit117at113_ok : digit117at113.ok 113 117 = true := by decide +kernel

theorem certified117 : VerifiedRow 117 :=
  rescueOfCheck 113 117 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at113 digit117at113 row4at113_ok digit117at113_ok

def row9at113 : Low := ⟨113, 6, 32, 69, 1311, 0x1ffffff,
    [0x1b92c5821324fc966fe29ecfb2a23f83d1f36e6afcbc85a22f4,
    0x9e38e7336b540f9e627c5126a4b20387d37f943ef9499ce052824,
    0xcb043e3699413240ec4e01102fdb3c1b3fd684a855dc093c3,
    0xc10308790ee2d02c364a832f833f5ebb5344476f9d4d14eed9f,
    0x52eb8f9b9a48cdee833ffcbbe58870c104ea7da2b7b5e124,
    0xa3f97f7ff3c80f7dd39310c366f747d2ff4e13abaa0eb8089,
    0xedf2f941ade191e1b48b4a60e47c40018b50051ba3ab4a,
    0x3862bfa7be4d10d4b8a6023b5a47fe6df2c53d0233ba85f3],
    [0x34615801125848b04a78a134a89cffe1971dd8a6fb1c62725b783e1,
    0x599cdc5496346860d5d73a1844e66256a70b665d5b8ff6d8995,
    0xa44ec832c4228cd2af4792066a9409568dfed3db01bc6a232e3f8,
    0x1308642e5f9aadeb8b888e0e85319ff57d94e5501924ef89a8,
    0x71bd3c8c500837acd27f52ab6793f44f1ad4f2e0848da2544f5,
    0x2a034c51371065139ed664d5b1cc926faafe4674991365f9,
    0xb39761d6b436cdb14b35908676cbe3ba90df190345b79c768,
    0x2d15cd4b08de0f0c7dc62838131d6d4f1771360c4f6ecf,
    0x448c1ffc5e5d85346b8ff15a2b02d712a5120e1a6e93ff87],
    0x3685457eef155e77984c8419d88dce49ef1f602965fe893edb7980a227b6⟩

theorem row9at113_ok : row9at113.ok 113 8 = true := by decide +kernel

def digit122at113 : Dig := ⟨113, 6, 479, 126, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, 0xa1798b09d197d47874bb1b6976de01a7df25df2eabfccc7ebbdbc2f184e23d883b18eb68719cb57fa1fd45ee92ebc69fb2, 0x1451a800ecf0fcd92920bd8f23a2f4eab48c399f3bedbd0ee61c4db7feaa1e9cdd1c093f783547b693a4640c62f927480b74e81⟩

theorem digit122at113_ok : digit122at113.ok 113 122 = true := by decide +kernel

theorem certified122 : VerifiedRow 122 :=
  rescueOfCheck 113 122 (by decide) (by decide) (by decide) (by decide) (by decide)
    row9at113 digit122at113 row9at113_ok digit122at113_ok

def row10at113 : Low := ⟨113, 6, 35, 70, 1470, 0xfffffff,
    [0x1b802c94d6befa44efaaa202b73607d6d10f13a4be7c3f0ab75c6ba483e0aded431b9,
    0x61e96280872d8124e56542b3090a73e3c71d27ef8ed41703b0de09d4d4838c1ef,
    0x11f608996da0b1fdc26c0e9f563d5ab84b637b30f59a6d3dae222a9e683e1909b69,
    0xfaa008834b73d6b9e30eb8f4744b30f0b8cf5868825063c8d9fa1d17d1bdd3a,
    0x4c4b7a6c4f798abb7c16e5ac9a4d9d3899783f25be39b9214631a2ba40ba01a5e,
    0xf17911cf8b91d8291965898f8d88fbd9681afc61af7efe526e96583e2e590,
    0x1fb0357860503f29e7fd659c6481e606b5431f8f01681a2b64e499ad817eb24,
    0x1e7e9b5058a38f50c444f9c4e8eb82f165799e415b451fbe4dde14893280,
    0x414360a5f3c23748a77ab514ee645a8ed86288fbaf9471955e9b6a94a07f4],
    [0x13a51b980dbfa7a7c0fb6d1c763c655023a91e4930752983973f62486219e105a9a,
    0x168bad0c63e7e100f25043c37e66e57016614f7f7c3296ee5adc34fc09b5506e26989,
    0x210fa51134312b59e8511f80c9c0c358ae92fefb46363a7e374de142b2784d461,
    0x1792ecdcc804c89d4894de3d4f0c4b3f464e6fe9bdd2ab777caea1d643ba7e193a4,
    0x9b8f74cb4150c0983794fcff402266157d60b92e64db039c75c8ff3316ca5f8,
    0x8a9a2b655bbabbd40738b12579319e44027026013bc9b783cd21a5810f12e6be1,
    0x1efff9db4f08248491140421211eedbafa39eba066de8f9863ad4257e29e99,
    0x2291b36dcd9970346b5554d197ed24466f90358eb16a285d27486bd11028d12,
    0x49ed1b48a6d7595770417ab97bde7d465b84d62415eb409aa3c2f5df18ac,
    0x2a03558f29891d3db4b7ae1a7b96e46faeaa28d10bfd136decbe5eeebf2678],
    0xc56fdaaa875afe9ebb0ad61ce7d7a6fb18f1e22fc736e807d7cbdf8d0ad7fa9205ee9634f66⟩

theorem row10at113_ok : row10at113.ok 113 9 = true := by decide +kernel

def digit123at113 : Dig := ⟨113, 6, 484, 126, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0xe08327153b3f3ebd5c26c3ef42d8000f5359f89aaad8f5207f66d091bed857cc3f1c9eac60d5be9ea4c07f16786121ca67bdff21, 0x92d23474d3133997a82f862ee5009a1788146bc4e84b0f898ce67c92097679538b73168965bf5f9016c2b12a36ea1f5f7a5713⟩

theorem digit123at113_ok : digit123at113.ok 113 123 = true := by decide +kernel

theorem certified123 : VerifiedRow 123 :=
  rescueOfCheck 113 123 (by decide) (by decide) (by decide) (by decide) (by decide)
    row10at113 digit123at113 row10at113_ok digit123at113_ok

def row11at113 : Low := ⟨113, 6, 38, 70, 1610, 0x7fffffff,
    [0x9f08cef9650ea8cd176dc831467ec15ddf81971bc8ebd2540d68456a3f5e00c18d380bdc51b8f975,
    0x4ef9402b7f546f8a623a6df66070caf10f6e7be5aa2b818e184cfa90174c5fd14f1f4b6e2a0ae9eb31,
    0x314229a3d44624b4c970b19bc0df562173ddb8eade227a5c85d07ede61409b6aae6fed9f2e93253,
    0xa8f963e05c27367cdadfd4cf38201c4fac4681fb206f55ac9fa5761f53c3f7233f382ac2d5f1f769,
    0x72c8668016468d6a317cf86817563cb59b753d3534eec039b04040f5a0fd7721cc42624820f00,
    0x2b28e71eeda7fed12b296fb542f2c417f744823a5bfa82c26ca064fb339d56b3b80a5961460e89b,
    0xc09f2ba651ff154d064c238a13692d684861c9ed015cd01a99241be713fa26da86b4e6d8cb,
    0x42f4e4fd8133036715d4bc280d2a7da5edf6e39630146b74786083565ae16555ca5154bccde58,
    0x1a40461068e6b8fcae0769de192a36ca8605fac28a499fa44931f99efc8514a52ca0ac2984,
    0x9a18dd2c220375e6da656a4c72a7b615dd999367aa45bcc46a1772606539492eb4bd34543c],
    [0x52a169ac901fa1030868bd377a23a970a2b6d72637301efd813b3116c49853f375ec5223a39b57305d0,
    0xdaac1bee5fbdee05816f2e66cb3ac516f5d6a022cab88ba6da1b79a50807eedbc63f8915ff467c3a,
    0x4059557d328af18b95137a2362996a4d580e477338d36663f6f90d91cc5b1479724a06a3040629eeb2,
    0x1a456c5c66f5748decf8a2e4e9a15bac8ff3d996d7125cbcb480526d705370606647cbbbb3427f8,
    0x9f08d2bc8088abbf88aa0f4fd6f5ec6471740c16dd06e65773d84a43d28b03f4c9f37e5cea50c1e8,
    0x2fd37f316a0abe58b8134be6393ae6f0b495b0978fb47ccbf6f2dd34d2b48598a961c7647ca51,
    0x2a38b53e56fa0bd56862e1fc04a39cb6b096f0ee1e6905a34653a22ed85db143b1e6f5092ecb4dc,
    0x10409f2d2814d40627cfda70654133fb8e2eb465f4111fcf560a7ad347e79c0ef72d0245bdcc,
    0xaa0c91aa1eb22a37ea74c50c224d4beefdd0190633a2d8e386d43253c25d87492dbee4e9d4a6,
    0xc45f1aa99b1225b57683c6d3cbf1a3680293ee51644f37f70ef91e841a9615564139e4beb,
    0x106725bc6003045bf38be2fcf479550b5ddd3edf9634a93600beb724520d48ca6b2ad7a981c3],
    0x4502b2d6794c674fb616dfd0d1c407f2ce8762a814e6083dd91ce551015ea254efaea5be56d4e2d38dc1dd5fac⟩

theorem row11at113_ok : row11at113.ok 113 10 = true := by decide +kernel

def digit124at113 : Dig := ⟨113, 6, 489, 127, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x468892898ea21691204194e02b64792a9e17c183162f256d7a0823fded81e98b69fe05ce468c075b0105ffdf4af24d8f19f75, 0xde335a98a9f483bc6d516a63c69dbf94cf9aafe51a1acb1c0bcca6ba1399ecad6d6470e4e94d7c6db4958d2242f4b3b8febeb67⟩

theorem digit124at113_ok : digit124at113.ok 113 124 = true := by decide +kernel

theorem certified124 : VerifiedRow 124 :=
  rescueOfCheck 113 124 (by decide) (by decide) (by decide) (by decide) (by decide)
    row11at113 digit124at113 row11at113_ok digit124at113_ok

def row13at113 : Low := ⟨113, 7, 44, 135, 3645, 0x1fffffffff,
    [0x13b8d8326fe4b275a8eeeef373a906f590ffaab73199aaa1ab04b1a2bec6d68001fa61ac76adbb127951a4a94469259af2101080446a0b0efde,
    0x8f27f2d11ce5056830ca4c6a37e42a9b04a7e5aff05f9d01a377b84dca44d7bc3d78a350f5e6a3807e6e6e507caedb64ad9cc78b7256a45c9a19,
    0x3fead06addc171e959e991346e853895a0e51892b0fa360159840fe07a29848caedc09751c5a28b562eb6c1d3c11f7b6935137dd1bbf125eb,
    0x13fef6f2837514a6b7b3e02fca2bd10ca685a1bc731071e75779c6780cf5956be5f08ac454a893df397186579d12b26d07a6dbf7e413f99c7e1,
    0xb3f3a91f35eb7c0ceab13e6879ad6a3a0a544768be490f670a7c47f10b0de24d62bc6280a4a827b27355778d7c6a1ac971292a2afcb10a,
    0x1f071e62d68b734e37b1956b02f550118352d1740ba78eacf231a66fe65ba0578afbc3e2862e8cf3ad0eafd088de1f44fc1ccfb384e8103ee,
    0xb25b9a3c9b210d764d91a643f911c38c80b3a9c71c7c39b141f57f53fab2e9e16165abfe365ca818efd50ce13b354294d694ef9a7fde2,
    0x966d5be4faab2cd724a1c434f5f87e9251c592ff2b5138f1d749e999bfdd2a2b2f227bb67d1d4e82d0af3768009c9c521d82d54056f3de2,
    0x185a2e34a093b4f10f9a778ac640f7a735a1e476ed8c21e7b7d52348158f348bc1aed1f49a5b24b7cf948f9c0caa7e75caa403205045,
    0xd2351be7d1b29337673b4253ce814867182b8351481779056873f2a2a59c9766bad335b654f622a284453d95a3d6e2c31bead3ed9c3c3,
    0x1058e51c5b5cfd3cb91d39ac0676710a56022c8c79c95da05569a5300c9628eb5f540b5ce6711884c9e612268669821a95ac34d6c,
    0x127d5bf09675cbcdda8bc6271ce25f41ff0dd1abf5bbd0f7924283b3989dde6cca9aab547fc8782e2167f97542c58b3bf8bd5669570e],
    [0x445041b861137073613fa12779d580fd24f73f40cc836d89850e8dd3bc5347004a0b19fba3aa2f6fdd44a1bfa26866b81266d6b2e48b2e1d67843e,
    0xaaecb1e19d9ca51df6cf556a7c81fab315cc4535905214eef3b52870b6adbd4075a5f2eee662d15df83361c96d4c7823773eb96092ab4eeb90,
    0x343b8f1976cf8296bb98bcca78311f6356b38cff68aa0730cc68c710ebfa66d491009cedbbcca3ad6db3c7869767de121b065535499817e73047,
    0x2f2989e1044144897dbbd945684460fb17d72b83868b0338c114d3eddd250fcde9e97e0c790319aeb8df3b98922183cd6af7f2e713baa081a,
    0x12a05ad4fd585f003b87a24b08a392c14abbd49125a644e5e51a5f7c2b2f8bf492f93ea48221a78d1c957a988e1dbe1398ee032d024b33281a2,
    0x70782c74c641ed8ebbca25eb2030442748705c4b083bba691c55b78f9bd7a0e10dc4699af03a616423acfedc1a56fddbc594dbd1f3d4e9,
    0x249ce177aee4ce1ba8a5a60bae29525372d5abecb8a627717e871e347a4f6f9dcdbe466091d7c4ec0456d9e8a946b265d183f219c62f3d9e7,
    0xc577b769b8a1fa64b8a3af53f3e0eaa702be18d491ab952a22b84cfa61533fd01d489f5def6df9f47e2b4a22ec2420ca2d6d8c8ad159b,
    0x95057548974a13e9e1c30d89a192ac26348197cb5ceaa605220c9d7cb9770401ff0455f8af562335891373605bed1ad4afab62eb2cc129f,
    0x1a9b6aeb187bca41212e6f9f8e02b9d0cb339bc85e2f0884673dff5282339e825d1ce29baab9bfb6b8d50f0d5ed4d7c9900a89b5bfc6,
    0x164b80c0451544368ebc69eee75da2fed43a4f4574bba3d2a0eff877753d2f2e132de4122122c3c581389a5434abe5cd2b035af618c17,
    0x726d13a568da4ebcdb03949988a3816da2d0a83e91ef43ac9299a1da3a905b9409a62a698952e767d4aee88b7ce6fc68eccb6bd1a9,
    0x20783d8d8517d1affefc2cd7f75b715dbecfb7f248caea0cd6ce86dc5e94be808bf8eef455f09eb3dd4b24107f71b355338984636137],
    0x1250c47ffa4b133e4533b7b6d4ee27f4b38e81b9cea70e7761cbdf010450d0d575fd8baf1ed10b652e848673aa5b3c7df92107439d3c06864891e00a02df57a⟩

theorem row13at113_ok : row13at113.ok 113 12 = true := by decide +kernel

def digit126at113 : Dig := ⟨113, 6, 498, 128, 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x73ba5d61fa97144aa076f3c3afd4d61c00039c3de878ce3a1cc3da467537bbe1406a47d5f556cc5c183a79087b5f0aac9b0ff6ba, 0x15a57dc109d4068aaf594e0920521cb696d7a94b91c562c887071a88608188833a61c85fa8607714ae8fba464874593509e2f4ac9b15⟩

theorem digit126at113_ok : digit126at113.ok 113 126 = true := by decide +kernel

theorem certified126 : VerifiedRow 126 :=
  rescueOfCheck 113 126 (by decide) (by decide) (by decide) (by decide) (by decide)
    row13at113 digit126at113 row13at113_ok digit126at113_ok

def row9at139 : Low := ⟨139, 6, 32, 69, 1311, 0xffffff,
    [0x72b0f851a8da9649c349551c9368b41a4d3b11485be16933443fb,
    0x7f833f2a77b2125b55be8109231b8159ea8679a4b121e8784ad7461,
    0x1f6ed7ac35b6c71076e4abe6e6a102a5216ab27a32587b53d5b4,
    0xaec46cb1c4b6db6ef071a10635ad4c52cf2bf4d6e784c6a8a6033,
    0x8f91cc3468b6026eec56a88b68ede3784c79d5eccedd1173b7,
    0x1ecde7f0afe576f1fc2742aec59abcffbfa3583ba62a971f5cf0,
    0xf75b4dd7d0cd900fd8a3ae098657adb6b19727ae24c20704,
    0x31c9463a0a6c9e1a6db0b58202bf100e2f8aab400e5610f75e],
    [0x2eb195db5d2c943bc0c4a5de9758c9d1d34e874c1edb31932e9a221b0,
    0x29a4ce76295a58f721109ddf791c07f4f78f482cd81ffe1efbc855,
    0x9d2aba722e8577ba8897dc60bff3f29349b7b26f9008b7e1099aca1,
    0x38944f4635e89a43ff2f2463dcaac29a7b6363882f98e67d902d,
    0xcf894636c8314fec164f132697f1943e04f282c783399a0a6acaf,
    0x115e094145c59fe4eadfa4e9ba8d82219f8693ebd80f729efb,
    0xf167c3fe42d909fc4717262825b54c2fd5016beb2d67054fe52,
    0x310b826e60d55ce65bcbe88380d3ef097e72f54a860ef9bf,
    0x6f268cdc1286d88f40c7e13c90259e0e2a8ad27af6696a730e],
    0x359c4441af5e6581ec4890502ce54e7e3efd82b53e92fa28e811d6b95e775d⟩

theorem row9at139_ok : row9at139.ok 139 8 = true := by decide +kernel

def digit148at139 : Dig := ⟨139, 7, 606, 203, 0x3fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x26db2d6c916ef122ac30a121b2fa4af8f72245885ee6008fd1c8ebd3c268651978f0b72fb69290a7a3be9543d1f3a5619c2bae43fd708fdaa9b29bb02383f86, 0x618e358979cd05a1783976db97b1f92c73d811d50057bc015f1cf1677af205785745958f6306bf1e0444d128938e67fd12dea4b54eed41fd65a8466eba0f5c37f3⟩

theorem digit148at139_ok : digit148at139.ok 139 148 = true := by decide +kernel

theorem certified148 : VerifiedRow 148 :=
  rescueOfCheck 139 148 (by decide) (by decide) (by decide) (by decide) (by decide)
    row9at139 digit148at139 row9at139_ok digit148at139_ok

def row4at151 : Low := ⟨151, 3, 17, 11, 99, 0x1ff,
    [0x120f1a81,
    0x2529,
    0xf4eec],
    [0x0,
    0x10d3e4bc,
    0x33e8,
    0x253a1b],
    0x4998783ba⟩

theorem row4at151_ok : row4at151.ok 151 3 = true := by decide +kernel

def digit155at151 : Dig := ⟨151, 7, 640, 206, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 1, 0x9aa143ac597f065bbe6fd1ed16ad3fd1ed54c3acc3abbbe1e4fe16c73c32349956a6a08d0c0bd9ef318fa999401faa711167a6af60d091957290078e238846c024a56072c, 0x34465178b3fc3991c640ddd1ec24953b74028ae7676a3172a227b0b603b1d807a1e1b7574a9bf3b4b50c411f0d017bed1e1fed0680ddd892493f3dc22536930cd0ec5650⟩

theorem digit155at151_ok : digit155at151.ok 151 155 = true := by decide +kernel

theorem certified155 : VerifiedRow 155 :=
  rescueOfCheck 151 155 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at151 digit155at151 row4at151_ok digit155at151_ok

def row5at151 : Low := ⟨151, 3, 20, 11, 121, 0xfff,
    [0xd12a92984,
    0x8b5e58cdcf8,
    0x1629cf80,
    0xdeb93181e],
    [0x5c501b37dfc7a,
    0x5347796fc,
    0x1921cfa5920,
    0x8d30438,
    0x45b8dc96a],
    0x10b158e510a0412⟩

theorem row5at151_ok : row5at151.ok 151 4 = true := by decide +kernel

def digit156at151 : Dig := ⟨151, 7, 645, 207, 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x3b5de26b0779c3b7f2e1c2a38731a971d872b858f1e2fbd8e8d33773b5baa29bb5abb821edb442385a525e1da382a2233f240def3dbd10a3f51b86f38d52ebbeec0043cd57, 0x385c22f787823262a27b0e96df2ec266a1b5aef5e3b09555913fcaf42047c926b68b10c6429026590e446a862e4b6af69f3fd5312894b0388fd6652300c95cc802456acdc35da⟩

theorem digit156at151_ok : digit156at151.ok 151 156 = true := by decide +kernel

theorem certified156 : VerifiedRow 156 :=
  rescueOfCheck 151 156 (by decide) (by decide) (by decide) (by decide) (by decide)
    row5at151 digit156at151 row5at151_ok digit156at151_ok

def row4at167 : Low := ⟨167, 3, 17, 11, 99, 0x1ff,
    [0x2a794a6a,
    0x922,
    0x4416a0],
    [0x0,
    0x9b75aa1,
    0x63cf,
    0x2fa97],
    0x79b21dfb6⟩

theorem row4at167_ok : row4at167.ok 167 3 = true := by decide +kernel

def digit171at167 : Dig := ⟨167, 7, 720, 214, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0xbe26f66bd498e1eee283147b3746afde7ad1ff930753347c85d281a5636c1ed74fb2acdbb9906925f65e9d8e86195458175ff7ff4a11009975209bfa1d813c331fad18c06d1435d7fbceb76eb5e56, 0x23fc8d1018eabfe47bf2be967862ba44f5be82cb846585a7773e681975b91befcb8d37bc1b08c6d8056591b534932e37d2f0915f6a3c2f0190246261de7e6d230ad846101f56b76cfa3b3fbdbe5⟩

theorem digit171at167_ok : digit171at167.ok 167 171 = true := by decide +kernel

theorem certified171 : VerifiedRow 171 :=
  rescueOfCheck 167 171 (by decide) (by decide) (by decide) (by decide) (by decide)
    row4at167 digit171at167 row4at167_ok digit171at167_ok

def row6at181 : Low := ⟨181, 4, 24, 20, 260, 0xffff,
    [0xba750163863a19d084b72c,
    0x2d36218ebaffc102f5,
    0x3471a70fa363429f42510,
    0x49efd1e9b73c35d94,
    0x32dcdeafbb406462087],
    [0x1ff749f7382eced29fab,
    0x37cbbbf8830febd6e325b46,
    0x7d09a3549b7ce46e4fe,
    0x26f557d2b214e47a2430c,
    0x6ae89b554e7e13db7,
    0x4d00268dd3cc51bac35],
    0x87937eb591b590b28b4446f202⟩

theorem row6at181_ok : row6at181.ok 181 5 = true := by decide +kernel

def digit187at181 : Dig := ⟨181, 7, 802, 222, 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x38b8b9658646fcfe72ce31a0029021b93f1df7863bc89cca96629890b6d18f385c5d871a8fbd0cac38b145202beaffa3a516c27e15af4338ce9a5a92631ff06b7410389637dc0b84c26705b4bf923f304cba0184e6ada, 0x474fb059779127a79b6b0096833db6fcea721bdb9d3a54aef0983274f74328417564db28cd8713cb6ea64bc527b93821576a7900ee2f704807889cbd2e81101398299a2fdc92ce113020bac55ffd6f74d9728ecfcb⟩

theorem digit187at181_ok : digit187at181.ok 181 187 = true := by decide +kernel

theorem certified187 : VerifiedRow 187 :=
  rescueOfCheck 181 187 (by decide) (by decide) (by decide) (by decide) (by decide)
    row6at181 digit187at181 row6at181_ok digit187at181_ok

def row9at181 : Low := ⟨181, 6, 32, 69, 1311, 0xffffff,
    [0x19336cbe0589c0c81c2ba492b56984d7699538d43f7cf070a5dde7da9,
    0x13303b8a1681ce141f454bc3e67ab671099b7f3e1913c9ad8a1e6d92938,
    0xd75adc7f9d687530fcf871d1e71254ee152727718bb605108ad394,
    0xa38a98f8d479e2cefcb2b1bc0023571b61c89331fd8709422af8ead4,
    0x12af3277f5bb080c0d04339c94e7502a457c13b99c03fd1c3c8b5,
    0x1de91030d57d2d65b80b3a676dd3711f426f8ff74f7435ea9f0768b,
    0x54c3a5f36371e21f807e633212d421985a4923304665030d281,
    0x2504253fc9f953715fecef0cae6723e755e19ec0a8fd5dd3f0591],
    [0x3c9c32536cf57482605704225134755697445219f8fd92458fb342de15ac,
    0x1552e60a32778cafbed97a29a411f33bfc0fe91bfd571da8b9b74f8bf,
    0x8d8bb2aa66f81e8c0dae7293aac443b1bf36d42331a413b6c3327cd9a8,
    0x2fdb532dce3ed68a24267a0e00b4e2705e2268dbc43979642f0064,
    0x1b7deb335451d7b54c3f9ef29fea4eea4e1da7df10ef3d90f1d3a1e35,
    0x2d1fdf5ef206fd886495ca0b292a436894ba4a0f0ecb67229616c,
    0x1f67eaf0b32ca22a7fd3d1e24c458af673aeb0630a1a995e28f3c9d,
    0x57c1924459e22e47e58e8782a704c84907235149c8ae2ccfa4,
    0x1acaecdbf08f001a73414972aeea3df31c14d6a80b763faf49f4d],
    0x4fb5c4ff4af428578a003cf5a41c013f8f14a1835b28f8fc7385d8b7c05dd72de⟩

theorem row9at181_ok : row9at181.ok 181 8 = true := by decide +kernel

def digit190at181 : Dig := ⟨181, 7, 817, 224, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x2790a7982bc8e813ec0e33f6027af6939ad3247847dc4e4f844cd4e09b7dbf2608e403a3808f4686c027570a7ac1895f6ba18020f74a87b1050bd309205df2aff5bff07c2fbd67c450abff63bcfeeed52be761d57e8fa, 0x9a0694af39ae523575568d31b9b5193ce63ce2d68866729e52c4902947f33afb0c74e29f48c0e9550980fb2cdba6914115e3d6c9dd6fc448eee47e11d2e3e02848b3a3cad31a2ab214ab322b2243f6e8f6b86fa731077c0d⟩

theorem digit190at181_ok : digit190at181.ok 181 190 = true := by decide +kernel

theorem certified190 : VerifiedRow 190 :=
  rescueOfCheck 181 190 (by decide) (by decide) (by decide) (by decide) (by decide)
    row9at181 digit190at181 row9at181_ok digit190at181_ok

def row11at199 : Low := ⟨199, 6, 38, 70, 1610, 0x3fffffff,
    [0x2f825b056aeb874cf3543cf794c094ebfde3c2e460546dab00b80278ae8888d91b536c426f78193d43c07a4617,
    0x477e9d151d17a52019447d9efd82967e3d0a65f03af4cf0c19bc2674f0ab5c364a0962dfa055ea2eafa8b31c7057,
    0x2d723d4b41d616966bd7a9a2bc6de5cb4254e61e0a579bd41ed91876cb37c1c62c90575ec588a67ffdbcb165,
    0x922ea67e4fbb8234807699e2883135c98cd92e94e536a4a2d846118ebcb7568893b19a0b014767da6adab0c3b,
    0x8e2074fa8262585798a350470108842e3c1d2fb7a8445db2b842fd71b5646d5ef76266680b327d7f33ac7a,
    0x1b6ca981d412250566d03bcb6fc5cfaedb5286ff66fce7d233285c252bfcfbf9329e1262017934e6a6019261,
    0x4b359806f85b24dd18068654f0d2a7238fba7dbffd9acde52ebbeeef1a8c59920e7c12a91cbd0ad4988f,
    0x32664b88ccf23e353834b2840fcc5cf57e85f6c886c5c13f672cf65d5262973ad7b96280ce45c03527f635,
    0x3a627a668f2f0e091068cb3d39fdaeeaefc8f5c5dcb5c94f161d6767b5d59ec912b08f3e8b6e65cb8f,
    0xe054cf28ec4b186d092b2950b042729db626b5562020b08f9fc10a4f68c189f3d5792a6931a77143d95f],
    [0x33e5356ae22e222aca5be2587fd221de47579ea316b1c021c63588a562fd13f57b8f6bf7d59f1aba8cec79710098d3,
    0x4d5ace4c1551bcd13d5ae99d7156129a3908c397d1a698072c59de6733f9a84bb8bf9cbe31eeec6b2fb0b26750,
    0xa6a9b4cbfe92a8a918b3fb421ebba200ada3cec11a5204b09188df64171d7b8c88d7d0dfd87b7ddbe1a6f85ee08,
    0x8534598558e434a7be7672e994cc0bcfb176f8845ca2ffe5bc23254fa7c7b09e5236b69241cd9ef57bb7560f,
    0x523a3a25b998ee35801b00381bb10d7f4bd6ab8b74398abe1449646572833e67a803f0b90371a6b0b89bdd8479,
    0x7cfdade6f81b4bf94dbd3d12c3c48574d05360d4a2ce25ca7fbb26907658f27d2966a78524cebaceacc296,
    0x5630eec0183b0dae55ebd68e25b006c807712ba2fc95e34b9bdaf0da6026b07ac74aafd5ed92c730e41ffed7,
    0xb6d622d8a4c2a41b547659ded7a4a753a614bb7746256c851018e2d2b4c4d4fc2a6aec95e31fc599c1bc,
    0xb168209563c56eacab1f73fc7af22ea80debcc98413a614f648f78d6ab6e11301bf7f1423ae43f910d1bf,
    0x11192e2963f049a68ea0a6d722d3d0abeca04e2b68d4d8433331e65317d89f0731c9ba157897c9bc8e0,
    0x21b6ec1f97ff0f83908467bfa8fc33b539484df29647e0b0a72c71bbae2dbe63f34b0f5b789b3cf688ea],
    0xb6c4a8ebe4815fd6d7c6ed4d9af69ff515f0fd82a153903b18b45ab2b1b7acb9ac462dd1091899270116765cea0deec05cec4⟩

theorem row11at199_ok : row11at199.ok 199 10 = true := by decide +kernel

def digit210at199 : Dig := ⟨199, 7, 921, 234, 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x3778e0d60625171a4a8cc4a9469901e3b96a9fa6a2a70c851fd4329379a1214c64d30d489b78cdc4251c8306c1b922236002e49436c0d274b6402a1318e4dec49763c123d342443778620cc6c44fd31dd0d49661ce4057e25b87f434dc4a7ea976bf8, 0x1b29a02c809ef950752eb34a70cf1d418691b3afc351cbd9fc9245657d8551f57c7d38e734b86c41026ebafc2c9589277045b52bed06a2338c527fa2e1f962a6166cd9b1a4947484dc085d5bba09c13b70e34aa87681afae362a5c25c4543f3df64b73436⟩

theorem digit210at199_ok : digit210at199.ok 199 210 = true := by decide +kernel

theorem certified210 : VerifiedRow 210 :=
  rescueOfCheck 199 210 (by decide) (by decide) (by decide) (by decide) (by decide)
    row11at199 digit210at199 row11at199_ok digit210at199_ok

def row11at211 : Low := ⟨211, 6, 39, 70, 1610, 0x7fffffff,
    [0x3ba6bfc064b167b4ac29ce87233da582140b5b027025d730e544bda8c59049bc10993282e38c99c6a04f609eeae,
    0x5c4d41aac525b3e5e184d7b6d30cdffdf17b19c97b86de9e93a908c2e2ffb900b90160ed12dfcb75d0a1449d2734a,
    0x147ba51db155e039142fdcf10129c6ad77966860c0ed8173abae15839140b9d8758424fe86a082be6ad92bd59,
    0x1a72fec6d3af4e2defe887f01847c40ee717fb13c19b639278983638084a013e539de42796aaccbe2e81c8c24dd,
    0x52d68671e08a5e9695c2fee83b11c4843c4c8da03bd960ff8c99f030477af11ed912c7e6550c8a0c1962eeb,
    0x8eb2b941d6e1633aaa8ec25161ceef62300db28534c0c4245fce446aefd3f0aaf31bea38cb9408e27d475d376,
    0x6f8f762683ee75bc29fa9facf4390f63496715973748497968d6c7ba7aabe5bde9514458e321badd8ff4b,
    0x7de9eb19d34408b6b51cc2d2125237b6e2933ad55e223b1f7c8f302e4763b0d8a47468cb99eb0ae751b6ae5,
    0x666de103f45241aaf696ac11b009d062c724a6ee51b4fb2ff40c56c69a6a592b3f868fd29262e96d250,
    0x3d4ed77f026b47bc9a2238f118acf8d89e770c6c8003782ceab92bbfc4b7abb0036b9021675845eb11540],
    [0x45320e56d5fbdde8fea80e4829bb19a27189c23f8d1de7b58f3b836790401c60966539baa10113a440aa0dd88e21250,
    0x29a4b67c0adff34b852f23e28c96f4bf7deab4f630a6adeb3b1a10e1000f879214ad3bd16dc09aceacdc13eef39,
    0x20ee89f2617c2ea839f5b626003041e34f03cb8a2e0ae27cf50ccf725f66e6ab99cd2d2240ed31e1721440300502c,
    0x42e93d4775dec370e479a837ae04703111f358aa2c642541252e06b0155177e6bcfe46e46e3e2b775e001f069,
    0x2d95288b796dc1f83f9a9632dc2ceedfa77f1eac975eb87725bd43574464e4a2e17679db9a247ccc4a6941df1b1,
    0x80661d625dfef536d238813bc13f9ff3e00e758c13cb03efd09cf84dd408a769567ffef01c0ab3c201efe93,
    0x76cd2317aa866eaf4f3deec687541438fc484870ec6621ae058018d3b9082973f13f06273b6ed2529aff7e755,
    0x64813f1e1ddc0bf5ae96b9113519a4a4aedad67e6dfc8d934e605ac177fbd48ab86cceda7428e66ca8585,
    0x43ed5a12e68a4ae9a940f57af7457017f5e8727371ee8f775a364f46eb7851b887b9ece6ffd77f93e21c027,
    0x9adcfc76481003b1f69def9ed74d39b58ca1f0cf3c56f06258764e9d332684a05c0c656ff4f292e2637,
    0x96c1dd0cbd59b76efd60236166dfc4796e95a2a4bc105afcaa5682917db6bb1ecdce90046e332f8a7c205],
    0xd689941c98c932b8470f2ed23b998b7d7744de97890ff228d837e731ca0eace9ca0692cdfe2a88a3fe72ebf0991525ddb5a69b⟩

theorem row11at211_ok : row11at211.ok 211 10 = true := by decide +kernel

def digit222at211 : Dig := ⟨211, 7, 984, 240, 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff, 0, 0x1d6b73fc018cc409b0e81d3555d4698aefb454e530e876ec106ccc6630370f2f1196afb49c66f0e1e42234adaeb56a05a7b41cae02378a942aac5567c3b497e24df10064f4403dfc151eaf173e7a0420efd5652787550bd95a645f226a0bb86f592412a41c83fac04af, 0xf4d3caefc14d7d843fa7aeb8cb71150d52aa4af0bf63cdbec4171d8c59ba0a762ee306331460a47a3c23be7e87fa821ba56d1e665f8099ddbf0cae34bba4c4d936ce02bbe611a48737256e4fcf43d4907c9884100411b50695cb7de17b977364f281ab37828f4b022c39f9⟩

theorem digit222at211_ok : digit222at211.ok 211 222 = true := by decide +kernel

theorem certified222 : VerifiedRow 222 :=
  rescueOfCheck 211 222 (by decide) (by decide) (by decide) (by decide) (by decide)
    row11at211 digit222at211 row11at211_ok digit222at211_ok

end
end CubicHeat.Cert
