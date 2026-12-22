import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,53,26⟩
def factors := Factors.ofNum 4808 7882 5322

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨228,65538,0xd5cd3bc8f975987000000000000000000000000000000000000d72c37bfcb6293c000000000000000000000000000000000000d75cf115c6e9d6000d90c462663cb42b00d504bb06c7ecf2a00d9661460ce0092f00d55c265ea8dc38900d9dd5c64c56a61600d5cdbd7ed6abbb900db3d319350821a200d72dda97610067d00db9d0d38945842600d7691116f30366300dbb3d62e7075aef00d19619cd040b191000000000000000000000000000000000000d7b606b57b2d72c000000000000000000000000000000000000d91cf1d56c39420000000000000000000000000000000000000d94a6b1ea3d893e00d7199cc59f7589500d5ef83b11794b4d00d777d9b3c26755400d74abf1a8da107200d7f4d58ba54f27200d7b68382c69499800d94c5708e6f3f2f00d91e84d3795dad200d9addf31cfa8c0b00d95615a9c496ec600d9a7b593add616d00d34ce8bf590aad1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨386,65538,0xd9368c8f3a8e19b00d90062cdc70757b00d95178181fbbac900d9145759ca355d700d96029ed745eedf00d917f7e069865ba00d9542f857d2c8e500d7f69ba4703d79700d9064b40257743700d70ad6a55913bd700d3c3edda1a2bc7200cfb87023aff3bee⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨440,69229,0xd76758fb1d2fb7200d76c4d12d1032e500d76f8deba22539b00d5ab024f00f2a0700d5ce8b82bea73a800d5e2caf8ed8e49000cfc83c7c0d9ff0100d30a3ff80e3327800d35cda035bc46b100dd20450b8c99c5900d7f823a9ab8ea3200dd0962c585e903f00d7c8d368e5e477900dbc55042ca685ea00d771c5555f5540500db55f03bbfc10de00d5efa43615bedf300d9820e03e55c8fb00d38f679170fcc1100d3b42859598705a00c9e27d26becce0700d76720086e5f00800d76c1420223277d00d76f54f8f35483100d5aaacf3d936c3c00d5ce362796eb5dc00d5e2759dc5d26c700cfc6bb2cc1f5db600d309dfa43b48a2400d35c79af88d9e6000db354e650ddaedc00d7f7db9f929a2cc00db1da11f589d94e00d7c890e43c5e6c900d9e95235220626d00d7718c62b08489a00d972a3f24af267f00d5ef4edaee0302800d7a34def586944900d38f073d9e123be00d1b75198251cedc00c9df3ff446d9211⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨639,76584,0xd55b2aeb50d9cee00d560447759201e40000000000000000000d3666c50dcb610a00d3836477020524d0000000000000000000cd51af9db99996600cf5affc7a92f86900db717c5cb4d795600d737b37767112e000db31c173fae2f4600d5f908e9843864300d9cdf94dc7d847d00d563c88b949c86400d92fc8fab57190f00d3966d2fd6deb9700d72044f31afcfc900cfea63221ecd6b000cf4728215eeee5f00c71fea952562f740000000000000000000d55a8715b4d88a100d55f9ff92c5b6ee0000000000000000000d36547722c7be0500d3823c2c69243010000000000000000000cd4aa65a08ab98400cf575d7a2ba1a2200d98f301f0e54e0800d7374f051e9b09100d94ba39de3b281900d5f8520273cebce00d7f69b33d86901400d563239a90278b300d74c058ce0744a900d39542b96bfdc6400d53c1fa2774b91000cfe6aeac0830b3d00cd5a85e6323b2c800c5f1f39352d7cd3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨542,81802,0xd31af11b092649a000000000000000000000000000000000000d10b107ba93915e000000000000000000000000000000000000cb1b61de466255600d96a552d291233000d52a3dc18f86bd900d917aa9f5a001f700d3c0d122677c82d00d784774e79e69d700d31eb08585df7fe00d5ccaac38b4007900d11e94a9cb7f6a500d37795eb1ec725200cd021c2d4d2c37300cb8a9a5ccdc36e100c31d04872e0f31c000000000000000000000000000000000000d31992384ac54a7000000000000000000000000000000000000d108b4a3ba59311000000000000000000000000000000000000cb0e5be07920f2700d7893eefd48036b00d5296b75e0c110e00d730eb80e74a77700d3bf4ae1a225bad00d5a900eb0bd0e9500d31d5036e80d73a00d3fad675caeb8d600d11c302453e9bd600d19f933737a5e9600cbf6671bd65d2e300c9a5b99f5474e8c00c1ef507edfd756d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨499,85935,0xd544e21b3bd4f9300d1df0c9567d470800d3de0c5fd135b9600d153a7029dbc8d800d3373091becad4b00cf8ddf65e6d319b00d152c3beab99c6b00cd5ac58661290e700cddedf0bc8c4b6e00c7b0c8e8fdefb0f00c5d6528f3dfb55c00bdbdc094c76ce69⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨388,89653,0xcbd0aca4645c00c00cbdec0e7361661300cbe800142673e2a00c92cebdd0db231e00c95df4fdd91607c00c979e597bcff58f68c15b4f5fce0949600c395a347e05e33c00c50dce015c85cfd00d3aa8464cd845df00cf529d6c4a6affb00d3294238252f8b600cdc778c551a553300d1687d391d1fc6800cbee4cd1ce59b9600cf62f3812762fa100c98ba0607e3fca600cba95d23aa38eb200c536ccf28749fbc00c37af627a6f359e00bb359c82ec0bf5600cbd46d9bc3e47c500cbe281de959edc800cbebc10b85fc5e100c9306b23d157dd000c96174449cbbb3000c97d64de80a504368c16feabe364ba9800c39c9cfd8d06f7100c5114adc32da31600d36201dac7a8bed00cf54e9b2a5b5fff00d1f0776257dda1b00cdca9df7b5f409600d12e971167183f800cbf20dc92de234d00cf2cfd00f90921f00c98f1fa741e575900cb711904d5e533600c53a49cd5d9e5d700c3455e4c944766800bb4007e11873c56⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨462,92404,0xc91944dc673d2b900c92153c90b9115c0000000000000000000c57964d1915f7d100c5b23ab358c41a60000000000000000000bf1cb6758fe501a00c115053836d184b00d11278dd24d878900cbae7c66997e74600cf734c3f8423a4f00cb18af0b427013500cdb527e01a6adaf00c926ef6c3eec47800cbaa471abd0ada500c5d8179696f542b00c91447237d0f3d200c186d503a656b5c00bffae08df48fcde00b78deaf9a28f5640000000000000000000c91dde371afd75700c925f84032d084c0000000000000000000c58167354c6859e00c5ba84dd692a0010000000000000000000bf2bc237c618efb00c11da6d48d73ea200cfc89866d4e4ead00cbb48ff047dd23500cf36c0ba4c5cd8f00cb1cc577f1182ff00cd6f80d848c76db00c92b9b754dfc20d00cb692ed490689eb00c5e08f4c58cc60500c7da2b58b95b2bf00c1901eefa3e1d3500bfb4cbeee5d5e1c00b78dee8d3fcdef3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨552,93572,0xc559a6064270df5000000000000000000000000000000000000c1f5f5d1764ce73000000000000000000000000000000000000bbe119a91ccf68b00cd4fa100823752900c905d67e508266700cbc12659d5ce4dd00c752133c3cccc0a00cb06894ac445d3200c56147ef33c8b6800c90089a9646287300c318fb72e50cf2a00c55196776f16fa800bda352e7789695c00bd32faf730edc5100b3b2403251986ea000000000000000000000000000000000000c56ae37570a5801000000000000000000000000000000000000c30abe96882673a000000000000000000000000000000000000bd11e25a2ee695000cfeabe190e6584000c9113eb6371af6000cf485d319d371b000c76134b852989ed00cd7fde9e221b58500c5729c54e1270ce00cb7719487d9750300c3290d0c4d2e31e00c7ed9b51819e49000bdc753996368d5900bfc0da938ebaa8400b3e6ed28f5d7bd0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1223,94026,0xcd26df8082adefd00c5522d369732b2c00cb8891816eea63800c3b3ec3e77757ce00c9c75718075760f00c1c70510fd4450900c7b51c2505f3f1000bf6276f9cedba4d00c5112772e9eb81200b9e2d61cd51a20200bbe6dc37bf4f9b600b11debca65e6e57⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨704,106555,0xbf7b451035a4ec600bf884a73be6957500bf90d7b9ff1b9a000bbae5aa25e8661c00bbf36af89b87a2100bd0d627e30b9bc168b50ec293ce9ada000b713ce27e780eae00b76b8755ce73c3000c932712fd3539f800c38e140c0b293f800c767e4d63208a2b00c1c1d78021d5c9a00c56dcfb57b4b9bb00bf96ab43b9ab83e00c33298c8a5d4f2900bd19decc148d9fb00bf4b636189d585500b7a13750d9794e300b7310b8b69519df00ad9ece8c02db5f9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,105439,0xbbbe05a4e85d01d00bbcbc290882db8a0000000000000000000b90fae00e08c47900b937f746c302f050000000000000000000b1933dfe2b4fafe00b3725e556303f3900c559dab2901886700bfbbb656c11db0500c39aae7af87d04200bdfbd11d264fe6f00c1a9100c499531700bbd55671c2946ec00bf71865a93cde8b00b952cbb072d967d00bbb6a45114ae5ec00b504ab11b26f73a00b37f3c08c72095000a9dcaaafd91acbb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨336,104539,0xb9112e5305940ca000000000000000000000000000000000000b56a228b71cda01000000000000000000000000000000000000af43d7838fd070d00c19128c1332919c00bd00826a084021a00bfe1346180eb79c00bb29134a538fbaa00bdf991e2c6b386900b9176c51b85856700bbbf67b21947f3600b594e12ea3d2fb100b90d20df49947fe00b1141f1a8ce41e000afb971fba33c43100a5fb3c0036d4e12⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,104254,0xbddff76696878c200b930c8fed027e3c00bd205bc7aa86bce00b761658ab07b73c00bb2e64e795fb33500b54a7e8e0626e3200b9072c1814b646d00b1c8bfcb97e102300b52aa9c402ccace00ad0181ff622334200abd477d1a26dd0900a1dc329e5211bf6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,105190,0xb1635b1003eabe100b16f0cf47b422ce00b176bb4207d269500ad8eba0e677025400adcf505f879880900adf41d66bf50a8e68a5b42c90912b6e900a7e4b475d9ccdbe00a94210d9f10aebc00bb225753b2efdd500b56bbaa7a1b098b00b958ad54e9b1c8200b39f92beef1d97300b762065e9e0b93f00b17bf6e30ee73a700b529395f77977e300af05bbd2f28174d00b13a1b6b528b25000a972d9df91cc9d300a9079953ff8e6d0009f4bedd6c063efa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,106050,0xada52fda34177dc00adb1ddb0199cfc30000000000000000000a9f5226cb53294200ab2017b0f9f0a0d0000000000000000000a3622856bf0834e00a5493e1ed0aa29100b757242f3c94aa800b1a96854f928e2a00b594b893f5bcff700afe371e68fde18b00b39f6f2115ca0d300adbab33196f7e6700b163c81ed75618e00ab39169918532b300ad9acb7354cd57500a5d0ddf38f9fc1a00a559128de4068d8009ba0586a596330c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨296,106112,0xab01f97a739167c000000000000000000000000000000000000a74da5e249e3f2c000000000000000000000000000000000000a123559e247e32600b396f126f787fca00adf539ded2c161700b1e091d29f9a21900ad1d9d084b270dd00aff04f5af50002300ab07cf8bfc2bb2e00adae2ad887bfc8500a775561ec1735e900a9f88173e1490e900a1f065f8ce0ba5200a1a0f39e5ef42940097ccf0ac8dd9810⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106216,0xafe9633f589999500ab2b202fbd74cf900af207e8dcbc0aee00a95436c0c2c98b000ad289b4aa5b55b400a737c51311d48bf00a9f98d65c28eb8500a3a5a043b8735bc00a718f910da61123009dd4c051e00a673009dbdbdf86b2153700939600fa0e4b283⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106933,0xa3529e9c9facd2e00a35d2e752fdbed700a3643ade5db836f009f7dd1e1210dde1009fb7531e2111a5d009fd7d55681273e600979d7dc3b2ca3240099dcd23ca45202c009b3211215a15fe900ad23d9ce0cf182c00a763cc61812a9c100ab54d5d748f070800a58fd3da21f7e4000a958c9fb5a1b8cd00a368e5ce561892a00a71d5cde63855a2009fec4372dd7fcd600a32bbe0885e9ba3009b5cfa44a7f363e0099cc98d8557431b0091271d496b69595⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107249,0x9f84095705d9341009f8fb2e2ca7d6a400000000000000000009bc79a7df51dd5b009d05f446a69139c000000000000000000093e9225c197077300971c487fdcc67ab00a94a4c494623eeb00a391864b2a9773000a7809dc30f6b92b00a1c27034941924d00a585f9b05f9e664009f97b4210e5f19d00a349a61674fff80009d1c5669c039268009f760fd3ab0b9fd009796162f0f37a1200958a3084eb946a20087dc07014a7578f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107056,0x9bb86f2fa7d8935000000000000000000000000000000000000990fd270269074d0000000000000000000000000000000000009108c7c1437673400a56b7d05c779535009fb9addbcc5a4b900a3a83f0633c7d28009df119e819acbcb00a1afc687e3b788d009bc2de9d8db9b3c009f6e14edc8c2558009933a6526091ad5009b96d3aec2a06c3009356ced4d5dadb9008d6243c19c8a29b0081200e7b69be104⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107320,0xa18f0d13198f5f6009be45bfba41ba4e009fcf327922c82a1009b0e763df712bb1009dd04847247070b0097de5fbdb508ec4009b7917c317a52f10095270c3d4cfc0c000976d6eac02479cb008d36431e19f8d140085130e2aa7297a400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109141,0x93a07b8900ec2720093b699b6d23a9540093c31fa882ff655008f4f3b05f442b9f008fb3c1e3409af00008fe53fa4dc3e7d100837f5f766f32aba0087d4ceb63e43509008940e478759e1a6009da8ae8edd94a560097ffd1a8745fcce009be15943ec6468f0097154da9971e3450099cbf9c18dadeb60093cba81f9f405af009753dcc9d8cf75d00910241e48fba7950091fb4e8f3af77640089740627cfbc8db0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111746,0x8f83f6d44e6403d008f973ac5b8611aa00000000000000000008b2e08beb6a957c008b8d92fde3309c500000000000000000007f20c5d121040bb0083e36b6be77ab600099a5df1ef4459330093f7544da5773470097d1d4ff07b29f3009308d0abea0f8b50095aeb030dc579e1008fa4017b8a248df009336d0ec06328e8008bc8719c6d2ea55008dfa2fd9a49f21000857f9e9c51560130000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113623,0x8b6b48c8cb5065600000000000000000000000000000000000087370b3908ed12a0000000000000000000000000000000000007b29c5fe2cbc11400958da8758db325d008fd7091e2c689280093afc8d33c71342008de6efb74ffcb060091882e2a5ade20a008b79d6c5a90f150008f188360624b68000878c34af3e824560089dd125723ee010008120f561f529f1a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114896,0x916acb844dd691b008baba88d2459bda008f8518dc6e3e56e0089b3f80637284fa008d5b0ad486f3cb00087493d64d525e8b0089dff3c2bfb2e9e008332d2ae1dc398a00857784e328b7d0c007763fb34d88d0060000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 35914727325388057711497493267822096474461447332594917109742881017

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
