import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,30⟩
def factors := Factors.ofNum 5188 9459 5841

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨452,65538,0xd5c3b4da361594f000000000000000000000000000000000000d7259e5dfbe07a4000000000000000000000000000000000000d7531b1a4d0c3e800d906cf5003cd27300d3fee6348a7d3ac00d95ec7c9168aed000d55516c6efe107400d9d384ec4092c6100d5c43690134bb8100db3663a0e4c6b8900d7274135917e4e500db92f54b13b181600d75f3b1b7925ceb00dba22adb7f8dd8200d10b020dac5ffcf000000000000000000000000000000000000d9026fd4ad94215000000000000000000000000000000000000d94fcef76537c04000000000000000000000000000000000000d9832255c5b71e300d74b127eb535ca000d72478fcf3016a200d7b9dacc273e2f300d7866cd31a42d0d00d926523425a4c6500d902bab778867ea00d986431af23fafd00d951b29682a175600d9f72a361a3587f00d991226a203ac2700d9e63a0606f3e2900d303dc26e8bf149⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨691,65538,0xd966da4c3efeae500d928bd7bc041d0800d9850ced75e597900d93ef1e47bb4cec00d99427bf890b5eb00d941452fb038d2800d9829935b0c2cb600d91c64f5658bdc900d921219257aa3d600d7194c15307face00d3513046c1bbb8a00cf1660ba0475b50⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69644,0xd7876d864493ce500d78d1cb0e1d157400d790d86714807eb00d5bd0513986037e00d5e53c266ef9dd300d5fc262481eb61a00cf555373910aeaa00d1eb89a2ec7fe8300d34cd8ab19a037400dd433d44c3b4a2800d91a1c1b653cba300dd273e8ab8e106d00d7faacd89ab21d100dbf1d74ad16f0e500d7936385cc056cb00db6ee7b9e235b9400d705583edbf873e00d988b904ce2116b00d38223775763bd900d31d2961ca1990b00c94193db1c7a70500d7882ad840fa9f800d78dda02de3828600d79195b910e74fd00d5be1c0b05053c900d5e6531ddb9ee1d00d5fd3d1bee9066400cf59fd28d032b0500d1edde7d8c13cb100d34e0318696a28b00dba064058de255900d91a9446fc1e17500db7d9493241d97600d7fb8b08c2be6d800db42c04a6d82df000d79420d7c86c3dc00d9de021d097e49200d705e3ba924af6400d900c9cb495523900d3834de4a72daf000d15b60255e994f300c94886be461dabf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,77371,0xd56362f116be6ea00d568ff21187cda20000000000000000000d35c7c2436a829400d37bbca63be673f0000000000000000000cbe8024b8141be100cf2b0f427d38e9800db8b09ee809597600d74c0b94f658a3c00db42d087a2fdf8200d709362d0d2057800d9deb1cd07ce0da00d56cddc781d3b2000d931d1a229bfcd300d3904e227aedf2500d713532b6e201c100cfbba304b0e8d9200cdb9d61069176fb00c57003efcb15b650000000000000000000d564c9185b376e800d56a6778bfd1f390000000000000000000d35e1a7bc425e7c00d37d662c7db82910000000000000000000cbeef3ad3a1f8e100cf2d2786971366e00db00471c745e87800d74d373c9ed8c5300d9a49d673daaa6600d70a2d83d7f602d00d938e668317cf1100d56e479cf2b83e700d791d7c9dfe3b2c00d391fec14e8e9cc00d56b6f0697ff66900cfbdf38a5ec5e5700cd22ab0a03dca6b00c550abf5706c913⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨568,82793,0xd310bb8990e6dff000000000000000000000000000000000000cfe940b6b4792df000000000000000000000000000000000000c98b1e63b802c5a00d96e9657901f6f100d52c59dae46962c00d916db5b7e00a3000d3bcb19bfb06ee100d77b5d8e36cd08000d314a579c63155000d5b45cc873e7ff800d108b5976fccc4f00d350469a637dc4300cba453db612f28f00c9fbba242e1306700c14b44473dbad5a000000000000000000000000000000000000d3124dc17ae8088000000000000000000000000000000000000cfec2116eda3e03000000000000000000000000000000000000c98b5f4b64fa94500d7dde2bcdf632b800d52dfd57a2c192600d76d49cff9d0ac300d3bf2b3323ccc7a00d5f2c856a3d3a8300d3163af340cb4b000d5209e1786a103400d10a34554a82a7700d1bff490b424dab00cba52fc8ce1788700c95418f1d65ce8900c137271b564f5c9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨641,87012,0xd574ef6440b215600d1cd69614cc730900d50e22dd1221cf300d141d306b76b14500d357a97fedd42f900cf6ec37404c40dd00d168efc104387fd00cd2fce1030c9e2f00cdd92a350e0e8d100c732ec854274e5900c546f5f159de91c00bbd8669fd835333⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨526,90913,0xcb8eb8142e012b100cb9bb286f8470f900cba4389dc61ffb800c7d8c8f3bdabdcb00c9175a36409a4fd00c92fd49260360b448bf9a36d1f2c71d300c30e00365a71dfd00c36d02e4769f82300d38640eaf33160e00cf341a71d4871b500d30b7018aa93fdc00cd967675ed40f3400d13bf492029b2fc00cbaa07424c7482400cf29c84d77394f800c93f5cfaa2a794b00cb40760f0f1f9d000c3a72893396acde00c19de19b8a0f9e600b92bb13644ac26200cb9227432556cda00cb9f21b5ef9cb2200cba7a7ccbd759e000c7dee959a264c5700c91a6a6932f6c4200c932e4c552927f948bfb978cc33287ee00c313316d208a6f700c372341b3cb811b00d36eec6544f2cd900cf3643fca8174bc00d1fa2c0a6768c6100cd99656428c24aa00d12cb09d75e94b100cbad767143ca24c00cf1eafed90d482200c9426d2d950409200cb3de6e978f745500c3ac59c9ff835d800c194aeca9a22e1500b9368cea409c7ef⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨582,93986,0xc7becf741d8c09b00c7ccfb56f6fa9a00000000000000000000c50e9ec6a7ce70100c53e3aba2b4fe420000000000000000000bd36bb8bc99dcf600bf5850eb55aa15200cfd7bf76917cdf200cb6f633598be7b000cf388ec235d2d5a00c9d3bd43c55a1cc00cd645e3cf3c05ca00c7d6daa2f0a310400cb4a4f34987811b00c55e03d0c02dd7d00c7843184391083b00bff669694dab28c00bdf7f536d96fc0c00b5662af1ac027d00000000000000000000c7c6ca0b8fde3f500c7d50a432928f670000000000000000000c5154d574c3092400c54528296e7fc5e0000000000000000000bd5275a2f7bd84b00bf658ffaa87abb900cfbc97883314a2700cb74d51aaed1c5100cf288a4389c2ea700c9dafbd5f24948900cd53cdf4395dac500c7def76918d1d5200cb3ddab45c7808500c5651925150345400c77bfe7e156634800c10251851cfac3300bded05fd83785e800b57544604f604e6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨635,95478,0xc3fb8ef935ce33b000000000000000000000000000000000000c14f30a3413ba8c000000000000000000000000000000000000b9f38f6ec0fec0100cd0c8e942cfe67200c79f8c66bb0ab4400cb5eda4407b3cda00c704f3e2c0396c200c98bae54d67dae500c5041d1c9255a9500c76ed6f14a2ea6f00c17f236639d291a00c3b9cb6d211731700bbec4176f0ecc3d00bb1c48ca0820c8c00b163e677b577839000000000000000000000000000000000000c50a4567b700a67000000000000000000000000000000000000c16516c7306cb6b000000000000000000000000000000000000bb26ef9f733762b00cfbc5f0b7e5313900c7b0bfa277aea9a00cf22457c008f55d00c710361a1ffc79600cd475bfed86482c00c510af2897c2ebf00cb2f7f7c286b90b00c1958db2ed69e2600c76d82b90d3c7c300bd0daa12c87719400bdd665110b62ff500b1a71bd9756a5fe⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1473,96116,0xcbee389c34c71c700c3ee26404655cc400cb409d8548ff08800c3356dbfa23c85100c9662886ecc18bb00c133b959067252f00c745a9c606ba9d100bdb9786d2995e0300c372a0c9cfb1eb100b7ed401f64805cd00b9cf5042f9ac26600adabf640c1cb6c6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨856,114507,0xbf1acd03d4d240a00bf25dd36808dfac00bf2d2151ca590a800bb11ad548cc957400bb43c0819ae2c8400bb6048b2a72acd948b1e5507b0c4c83500b51754cf8ddc40700b578078b3883cb300c927f9c093a123600c369f119b58cf3a00c742295875d6c6100c1791c6b85a4e7e00c52a83290899b1e00bf321499002b83d00c1bf069b1b905c800bb7263ad09e184d00bd974cac482e66800b5b335a580b80f300b3fd339a5dfd3c600ab0da1258c5f4ac⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,112157,0xbb29ae294f161d100bb3470c9ed0b2b80000000000000000000b735c0a68685ec400b76d18dacdfe8b80000000000000000000af46ce91d586d4300b15a54d442e0a0c00c524b2dbbada57d00bf61e62d075fd8c00c345358670f8ff800bd79019d7a4840a00c135db8fb82f33500bb3bf4ee096382600bde682bff063aab00b7920d4b2c8051500b9f1637ac457e4400b1fc1711963180600b113525b18cdbb400a7220805d44152e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,110659,0xb74971e36fec317000000000000000000000000000000000000b37b35d02985f71000000000000000000000000000000000000abed6c34af75f3800c12d072f70e164d00bb6b7aab328fc9800bf538eced03950700b989f6dc053e9b200bd4a7e0aabb9d8900b75268c38e2b3b100bb0a5380efcccc100b3b2b3efd0d608e00b718b6ae45d6f3000ade3e85b6cb28ab00ad2b3564fa67dd900a3126975a934b57⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨359,109975,0xbd41e61b9bb14ff00b782a70e161440e00bb6d1031abe117900b5a5441365c395c00b96440c98c17c2a00b36971e64c2c5c800b71b53ad05fbb9000afb866177f89aad00b318de3e0b7599f00a9734cede08c66000a920c5433586a5f009dbe71308b49d7e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,110715,0xaf5aba3356334dc00af6784780b0bf2d00af6feaea2c81a9400ab4ee1cd03453bd00ab8d283bb5bc00b00abb0a40383d616648a1e2e19e4fc726b00a54088c4e4ccd4000a5b37913914027300b95d0fb1113894c00b39e84ca805104500b787c918468849400b1bd97e95f96c5c00b576761af9a963900af75a3ffc39919b00b31da047726b1b700abc728414e262d400adfe0e3b0bb33b900a5f9d0ff55abddb00a50cc3d8b2eefae009b1cebfb00318e2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,111631,0xab71420b25cf9d200ab7e27c2746461a0000000000000000000a776ce331327f6000a7bb31ffd0374b800000000000000000009f6a19d055b4bbc00a1906055b09218500b573bf46e0f68be00afb47a69d9396f600b39e65647c77d3200add271e84bd1cef00b18b829226b388100ab8728082fff77800af33d972b98a39200a7e8e016b56034600ab316faec3e777f00a3273dc3ec1c28900a14176c7490a49e00974d67babcf6bea⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,111784,0xa79820729044381000000000000000000000000000000000000a3c84c917bda6440000000000000000000000000000000000009d1a2205170e7a000b18cc3f23565f7c00abce70298bb114000afba88d32c6deaa00a9ef507532e63b500ada8ef49c9ab7b400a7a31157326715500ab4fa78014f445800a5063bc90a0c69b00a757754d8a20452009f19dc84b8b446c009d6b13457ff2df1009340622d2a5271e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,111883,0xadad186aeb3d59f00a7f0506f60bfc4700abddfc6a9936d6e00a7096adf22a4b6c00a9c95d4ec7c730d00a3be02cbeca6a8c00a7637e1a95adabb00a10897b00dcbf8600a3573d0843694a20099aee67adf5df71009961cad01ba6e24008f0588505ebeb4e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,112920,0x9faa78caa6a67d5009fba41210d7908c009fc49eb50c8d53a009b92438df123395009bdd180c7feef53009d03dd943857558489323154b4bc80c20095796fd404537290095fed337e85ebc400a9d1811b855473300a50a110e2edac6e00a9000d46633cd0d00a318384eaaab10300a5df3216a5e239e009fcbae927cd93ae00a365437c863745f009d1164bf56ae78d009f372578eeb4f240097283ada4a161c200954c3100fce392f008b56724bee82aba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,113882,0x9bc5933f541e1b7009bd5754bce7e475000000000000000000097c30d412ec037100990a9bff85a58ee00000000000000000008fba1ea6fd6f0070091dcf7aee72795700a5ee12b02d3c36000a1176b26ffcb17a00a50de8986d67761009f249ad53445a1b00a1f8b34fe9028fa009be08b2205d6baf009f80a9d60bbce300099260cf94302a28009b75d8bfc7e589e00935d4eec1a6cb9a009191bdb4211ce8900879539e4dfc495d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,113957,0x97f58c9ed2f56310000000000000000000000000000000000009513a8f04e8a8510000000000000000000000000000000000008d5a5a10389ff5000a306b400fa19b1d009d274b1fa59633100a11f70c26cd79e9009b364194bc4cede009f0ec029cf71356009901809b169dd64009ba3cc3179287e500953ca10545ff1840097a6af7057ef036008f52610cb720785008dc8c63cf0c06c300838a4161f6c6ee6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113929,0x9f1b657d20115d400993c889142144e9009d3616b06ac78b500974c942ce46c677009b2396b9b59fd81009512bf5e816097d0097be1e66c3db6f5009141ab36a4de3e70093aa325aecbd3d3008b094d7a231fd970089ae839014f5c23007f337c1d5c34ca3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114570,0x910b4b1029d1e3d00911499d4a73b32200911acff84e28d0e008d009916017c764008d2c784740e1c9a008d454580e3cf0f400838b4517e6faafe0085f7592e2d15de1008748421024ab5b6009b3092a9dcd1a4f00955365e32815ff700994a619a5a528b200936087aea9d8b5c0097319ff4e714b2500911eed028d4717b0093c3ff2b8484986008d54dbaecad0a88008f8cc403f988a3a008778d4be7ec901600858cfd6c034a3a1007bb26ce0fe7b26f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114884,0x8d172443351b68f008d20b926cb9fcf9000000000000000000089162ac7e16c205008947a1d1ecd671500000000000000000007faa24cd96d4cae00831cb78389e40e400973982431503e4700915c636b8fe7fdb0095533d2e8f3da78008f696d70349015500933ad3e1e489210008d2751169e01f97008fdd133027903bf0089681f5d8e97fbd008bcde3e1ad7be680083a34c376cbe912008132022bace5a6b0071d60aff68ca4e6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114601,0x8925dfc8857c6830000000000000000000000000000000000008539d15502ec4590000000000000000000000000000000000007bbe29bf45d64bc00933d023639210e5008d60351bc3ad2870091582d7a76adca6008b6f1c26a3ab109008f41858741a025400892ddc3a3ec5bb3008bec4bc4f45197400856b3a49af5fe970087deb3c07596fe5007f51e98f91f9bb400778389d71ea72f60069b3ee5d3d462f6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114604,0x8f417627464d96600896522b79c799be008d5c4dc52aacc30008772eca62d63184008b4264838a7217d00852ba9d4763b4740087dd844a5fdae63008147fc00b94719100839bf1492bf1788007904427f97b1ee5006dc190a1399863200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116104,0x7feae799683009e0081034eb4c23a42200810b26f9dd77562007b5f9879b42f7e1007bcf58281b28758007d032e20944f227006f41967baf5fcb100738940ec0604cad00750d2d45ede72eb008b3f6d5ab1089e9008560e71ca63aa820089536f96e7ceac600836556087ed09e600872d2cdab407d670081107f5ed4efd3b00839806cee44d8e8007d148ef45bc8c34007f0b1e25822a3a900753811668f08b570000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118438,0x7bb4da517ed8047007bcc2eeac94714d0000000000000000000772a32799d31a84007792a444b151a6e000000000000000000069e477984334770006f9582c5a16c16100872bd83c8166d890081486d41eec3240008537a84d6f00cf8007f4456255201f1200830cd2956799ae1007bdba3fffd4aa89007f65562e43e0c990077d2f878eddf7ba007b0053270a49048007141cb743ec25ef0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120185,0x7787e530aaaa6a8000000000000000000000000000000000000732696d568f52a900000000000000000000000000000000000065f391419c66bcf00830d364987f6421007d24fe3b1ce4ab2008113acf47bc4816007b1cc5b6e5bb679007dd3ec484e93b3a007798ef410fee4ef007b3495785549fed007381ffa573ca8590075d483db439ccaf006be4c7650a41e230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121441,0x7dd566e00beae710077fc88fe2d28f2b007bdb21762e7f98a0075e7c673d3e349500798c5b8a27d3bd0007355139ff0bf0df0075fab2ac8c5fa43006f1c734279c7c660071698d33e29334700632a9c55bed06620000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15734606548332481364733284361378266911987305320959539117462881

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
