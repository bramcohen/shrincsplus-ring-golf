import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,32⟩
def factors := Factors.ofNum 4599 6896 5001

private def p32 : Recipe := ⟨0,65537,0xd10eb97e3864cb500cfb128c9f3d478900d30eb97e3864cb500d1b128c9f3d478900d50eb97e3864cb500d3b128c9f3d478900d70eb97e3864cb500d5b128c9f3d478900d90eb97e3864cb500d7b128c9f3d478900db0eb97e3864cb500d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨110,65538,0xd75bdee2c6dc26000d75cd4217350bf800d75d75335094f3800d799149980a4fbb00d7a0bca52565c5800d7a51973c874cf600d7392ca4bfac10400d776eff2446f6e800d798758c7ed9a2100d9b81d15dc00ec600d5a985c9f364d6500db1e3719a0cb43500d714141a41b9c0900db6e75e969a63ce00d75de2efab9d94300dbc8682e884a9a400d7a7de23582c97b00dd08fe1e54cae9800d7acf98f9957b4b00dbc2db0ea94381400d1e2d2f78f95eca00d75a0a4627a1d3000d75aff84d4166c800d75ba096b15aa0800d796c58d9bf11e000d79e6d9940b1e7d00d7a2ca67e3c0f1a00d73664b83375bf700d7742805b8391db00d795ad9ff2a351300d794a9221f5251e00d5a75ffffd4eef600d9074bb43c3629700d712aa468b196aa00d95148ce66139b800d75c0e530c6341400d9a414d7bdc5a8300d7a58f177378ba000d9e4ec58d93e75700d7aa31a30d2163e00d980efa8a155de300d1ca4e0e3943225⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨168,65538,0xd78b74eb5a2fea600d78d8f27e23a2ba0000000000000000000d7469215ea4a40a00d7500bea54c1e340000000000000000000d3ca33ff9cdd37900d5325abe552d4ec00dbb054df43c296e00d7899a43b236ca900dbc64640508fb4c00d79a28c8fbac89100dbc7f87776d7bd700d78efee125fd74800dba598cac1f447900d7562137d8a35a300db39d584f68632400d5689adf1fc6ad900d73cd43f0fe1f1a00cf9968c4a9684d10000000000000000000d785f4ae424232e00d7880c353f39c8a0000000000000000000d73fefdf1b6d59e00d7495ddaea9b9dc0000000000000000000d3a83451867b6b000d520ed42d90daf100d992a2e107f8b9300d78550ff8ebb9fe00d9a7cb77766643d00d795569a1d1738f00d9aa28aea308f7800d7897a16015b5c400d98b0fe53fcf61300d74f6ba40c56ce600d925af02b17a73e00d556ea49850a25e00d51c4727897c98a00cdfda7aa2685224⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨132,70477,0xd7076afabe3f816000000000000000000000000000000000000d55ae583693b72c000000000000000000000000000000000000d1c5a086adce98c00dba7e0b33ad9eb500d77101cfe27763f00db813efd0f2c43f00d74a2b6e6f36dfb00db460fb146df34500d7092f2cef100f400d9ed30479e62b5500d5669ae1940be6800d92058bca590a7200d323fd1b9e2154b00d3ebe475b56d63600cbac1ca6cc800b7000000000000000000000000000000000000d5fa08e548e83fb000000000000000000000000000000000000d544313d52617fd000000000000000000000000000000000000d16ee66485bcb4700d98e516d3fbb16100d7682fc58be7f0b00d96b1dc66a2ca0700d7409c111fbdc8000d934289591d00aa00d5fd85a807574d000d7d3ccde5d44f8e00d54fb728755206f00d7116f345c86ad800d1ed9003bb710b300d1bc582a5e5cb4000cb19e36cc351743⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨247,77333,0xd90005398a6b2aa00d5b1311036ae80900d7aa20aaed3037a00d55b6a4d50196dd00d74566d4293cfd600d3e351ae672b38200d5b6acd20a6c53200d30ef233ceefb2500d3b9434ef9a176900cf352f23e28510f00cf04d67fd78875600c74120be5c989d8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨457,82337,0xd173c515f84ebca00d17c523d1854b7200d181f002f962e7a00cf3ed86e04fa2a500cf6528ad1d4c56800cf7afd480026c9c00c9082c2af542fd200cb346dc9832258800cb942395449fd7500d7f5f833bdfc12800d39c13cab7ad59d00d7809928b9cc41e00d33396d892b992b00d708bb785e9cb2500d185c38e848695d00d537170764f3a7e00cf88d79c0ee2e9c00d300071d778003000cbceb6e2d78023500cb94e39632de68b00c3497206f74709400d1728ba03efa59400d17b18c75f0053c00d180b68d400e84400cf3d72e02356bd900cf63c31f3ba8e9c00cf7997ba1e835d000c903d5e180db2fe00cb3242a4c8ee71e00cb91f8708a6bf0b00d5dcdd7d1c077b400d39ae3b98863e1300d56f13883dd8bdb00d332b0f03e56a3100d3fb2f59019906a00d1848a18cb3232700d32bde7046a7aca00cf87720e2d3f7cf00cff1c6f9bd97ef400cbcc8bbe1d4c3c900c972db0e40f336a00c3440680a693b5a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨497,85728,0xcf18cdf760d566200cf1ebbf8626c9580000000000000000000cbdf7e949174dc500cd094ea4cd473bd0000000000000000000c5d031692cabe7a00c7b6809cb0dbec700d5a008bcc374e3200d1503d0c7d9802300d53220e9dca070a00cfe16533e3f24d600d393cd8a5b5017900cf22d881e728a4400d1ca16b65cef60f00cd1a3a8ceaf91d600cf739e57187eab000c92e50d56c7b9bf00c7dd096ff351ef900bfa28da3a30a5210000000000000000000cf1685cc388547a00cf1c702d63871590000000000000000000cbd9a2dd7284a7b00cd06527415781930000000000000000000c5b9b8eafac66c200c7aa995f39d71f800d38c57999aaa09900d14e24a477157e400d3250d90f9e05d200cfde2a81e2c0b4900d183cbcf7d4be9500cf208a3ec6fde3200cfba3e84faef84500cd173543e24fd0e00cd68c7447358c1f00c92828e38d7dca500c5be811e4efcba100bf667d51d36695c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨528,87699,0xcb997d02d4bdaba000000000000000000000000000000000000c961b56f26c6196000000000000000000000000000000000000c39ec2fccc3fe1d00d33d0398f8bbcf400cdfbf41110ef24f00d1c81e7a0cc254400cd632556eed957500d1250ea383c182f00cba04494e5b47b600cf41fb42d0ed25e00c9804196ceb431100cbee339dcf51b7b00c559b2cd260a70800c52fcf48a766c6300bbd6f70641bf108000000000000000000000000000000000000cb92fc520d9c76c000000000000000000000000000000000000c9593261b93853b000000000000000000000000000000000000c37e62c0051a52000d12e7aa54ccf47900cdf642cae7a44ef00cfb55ec59c2851e00cd5ea7f850e03bc00cf19eb1dc4f2cef00cb99b93f728d57d00cd376f7d7fb312f00c9778e194a9c50700c9e0f8e50136e0e00c548131e95e0f4f00c31de0fe83b1ac200bb85dce3763dd4b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨436,89332,0xcdb4ef9386c9e3400cb64f5cfd338ab100cd35cc08719da1800c9e6ab67ad0295800cb844c7e3815d0600c9113932e95e27400c99a4d4cee20bba00c5ce508fe86a82d00c722bf6f624296100c13de634f288dd800bf613a2c4fd1d2600b78bc0ea439e232⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,91273,0xc5414ccb76c3ede00c54af7e12ff400b00c5515171cfe8eb200c1ad530ba34218500c1eeb2d54f7c6ee00c309f954120e69d00bb1975fff808c0e00bd3c3b52d17eba700bd9ea3c30c910b800cd30b88d6623fac00c7e0527dd94fcd400cba1ec753270d8200c73dfc5c0a5b94d00c9f4563f488405e00c555a4ee5ba183c00c7ecb87b4b7c49d00c315cadfce8d1e700c5352499857e3c300bddaddbe6ed5e8400bd4c57d9d41a4e000b51e2a84efe475d00c549aff5b9ebf3200c5535b0b731c05e00c559b49c1310f0500c1bcf4a472ff7a100c1fe546e1f39d0a00c311ca2079ed1ad86bb4790a11a464b600bd4d04ed71f217a00bdaf6d5dad0468b00cf526270c514a4700c7eafad14a7244f00cdd017dc84eb5f400c745208c844981400cd15ce333b1f6dd00c55e08189ec988f00cb11939e55358e700c31d9bac366bcf600c7574b8c9b4596500bdeba7590f4945800bf710eee5c90d5f00b53a0c9d58c49c6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨724,92724,0xc1940a405e7bab100c19f288ef2d20210000000000000000000bf1d3e23e2371ac00bf4441cdf55ed130000000000000000000b7f274a97b8b2aa00b9c98172516f60100c9854499f010d1800c530d43f14fac1d00c90715c50c30b0d00c38dd7e7ced06e500c73786d15ea954c00c1a6e52ded7030800c535a1d2e19b39400bf5e364a23f681c00c1a5e115f237d1b00bb3a132544ad4a800b9d3cae833f1ad400b1772dd967b21c60000000000000000000c1ab2c44004ee7500c1b67c39c1e01df0000000000000000000bf341eb1c63287d00bf5bc2c385953ae0000000000000000000b9377be46978e2d00bb047ccc7a58cb400cbb04596119e2d400c53f127ea24ebca00cb242624b8f171c00c3a15b0920c21ce00c959f12e2fe679b00c1be5aacc69d8a600c757d69b7597a7400bf761d093cf28ed00c3d47c5ba6e20c500bb5b644a1bbe6c700bd03bc5555775c000b1e93d2fb90a2ec⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨791,93038,0xbf0472738b40e1f000000000000000000000000000000000000bb8eb5f7d33c32f000000000000000000000000000000000000b5b9ab750dea96e00c5e797d09eb03d900c17d4918b114c0400c5490901fe95f7500bff188cd7acac0f00c386c5a5897c37d00bf09d696020a3a100c188619471af23a00bbb93b7973f987700bf0fbdaac9d501100b769d2bdbfc6a2f00b72baadd1e1c02c00adb4d4ecbc8fa2d000000000000000000000000000000000000bf1d96b3abb2317000000000000000000000000000000000000bbc2bc01da6a0a9000000000000000000000000000000000000b72226fbe6778a000c90ebac7115c12e00c19aa0ef512301b00c76d6288befdf8a00c10d55a8d7a238e00c5b1f12b3b1478d00bf2333595078c8b00c3b3ba9c1fde44f00bbeede9e501d03f00c12dc2d6cff111200b7b5b166128b3ff00b94cc5d55b978b000af3726e26c89456⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨857,93027,0xc55327db10eb1c300bf0a82b1540e86300c3c99a9942d478300bd5eda4405470ab00c30f05c22ad97a200bb7c0ea3894d2b200c10cc8eb54e948100b93cc0ee3528b6800bd6484ad5697ea800b3fb734f20c159b00b581fd7302b92d200ab67e2f776211ce⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨516,102245,0xb9366786d91e50a00b93fec3936f90fd00b9462c9383421d200b589d6c76c6a32f00b5c24e686e6633b00b5e27b0730c226b00af267171a9e79a500b1233b0ed60cec900b17b6b19795494b00c1b1f89f09b72ba00bd1f0f083b0706b00c10a85f32de6e1900bb54b023a98518700bf1f27ac275b82500b94a6ee2c4d440c00bd0376a7f0e57d700b5f6e5b11f5fe5d00b93bfe5a871b5f100b1b163d3280ecdd00b164495e287452d00a9101cfc02db9aa⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨314,101799,0xb59092636478b3e00b59b618c880ac140000000000000000000b30eb694a8f429b00b3315594d6e38620000000000000000000abd8bf137fe5fea00ada10e18c2106b600bf104f90ac15e1500b9646cfd083ce7700bd5034e17c5339d00b7a9caddc1a620b00bb6e50194f1209100b5a2e79af1c114b00b953ff284fd919400b348569cebba01100b5bc5cf7b3b4ff000af1dba350a2841600ade46d01678a4b500a5563c5ee835f6a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨369,101352,0xb30a5caa39d0060000000000000000000000000000000000000af81522cbb4e389000000000000000000000000000000000000a99841502dceb3900bb5d5b92894390a00b5c6a3a14c14f1500b9b1b97b1e3c07f00b51164cca2166ed00b7dca8087e92b2200b30faa15d75dd9100b5be60fe1b56da000afa7f3011606ce800b3235fb10f0cea300ab48561c1f3060700ab33ff690b4418d00a18a9d7b8de85b8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨444,101458,0xb7ca0ac1c3e769800b327452471e33b500b71ba5736ce734b00b161f3ec144c45400b5359ce3f3cc55d00af5bddaea03d09700b31bf4a9a4279e600ad032c9344d0abe00af5ddeec9b9d4d700a755cc814a5cf4300a768c5a1d237365009d9c1e46f8fb6b2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,102620,0xab9674c3de53eba00aba2c4061be501100abaad9ae33cca3d00a7f0ba070f244b800a91d031d59c77db00a931e4e860b29ba86a15185fd2a5fd1300a358767bd58676900a3c244e2796bf2800b52d355f0affa2300af7e6c204b5251100b36fbf496ac181d00adc2ca0eebd2bc700b1888caecc0a61000abb05bb9424fd8a00af5b98deabd85fe00a93f25280483ee500ab937d06cf103e000a50182fe6560ad300a3b022d340f016c009b33a0ef08908c1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,103589,0xa903d0aba30c8d400a90adcdc963938b0000000000000000000a5510e2de8601b600a57d6a10e86543c00000000000000000009f1ddfc3a926aba009ff350c1981df0600b1818b4d2ab37ff00abe3ed53c5dd58c00afd314ffbb04e9600ab1b53b21abc67500adf18b8b2e2bef700a90fc46ec52036400abc02e7cddaa72b00a59ae7f1fa6bedc00a918df1e8e3ed3d00a155d0731446e3600a12dc96b66ac72a009797f066b984994⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨342,103738,0xa5564d9c5757998000000000000000000000000000000000000a1de8b9f2c5a0460000000000000000000000000000000000009bf4c0043ded4af00adeed94099c539400a9343e383c8bdd400ad2bd6c4c192c4200a7698f99413bef400ab40dd706380ce900a55d32363be7ecf00a923ac93ef7101700a307c51d0a0afa100a570b83e171ce7f009d8dbafbf17ae68009d852dcda00d4280093e34a3e94ac8d0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨404,103955,0xab4258f9cd5757100a58df53b7253e9d00a9858f2c764bef500a3d14dc4e3e4a2200a79e8c83adcd8be00a1bd894db78f59f00a57295703efa4e2009f43915963d5a1000a1be9b3a78819ab0099a8b34fa0029fc0099d3c3af4ea072a0091066a720bd5604⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨273,104985,0x9f05d26906d4efa009f0db46def6cf0e009f12e1ce846a189009b3c06501ffb08a009b69c7769c95458009b83d974e31485a8693ba7807437abd00095b76619062265200971d6f15938c8a800a7a66ba73c45abf00a30134e9305c20f00a5f84f9353cb18a00a1287b2fd0a7ac900a5075a7a0cce17e009f1668c701918b200a1c963d65d8d1c4009b9464888ca5e11009f06b159a498f7a009745a9fb64b18d00097250bb12bee926008d981a3399a0b0c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,105704,0x9b52ae3f382161e009b5bbe14568fe2e000000000000000000097b47f24af23cae0097ec5aac0c2f4a60000000000000000000917e044d1828a890093465336923a39e00a50eb8aafcf6d95009f4697528787d2600a341a89a845490f009d773382081dcb600a15092a8d330580009b620c5cbf203ae009f2abe8c7b79dd5009908bcf48df6289009b73d7b3dd74d6a0093b9e836356657f0093a182846ae89f5008b14e62e77fa639⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨309,105604,0x97c4b16b56dd331000000000000000000000000000000000000953b17e2c16bc1a0000000000000000000000000000000000008f5446c1d6cc57a00a15de68f1f4f14f009ba3ac18e220467009fa0e55f8afed330099e4434f410ce13009db7862c070e7ad0097cda0f0873fa93009b8aef6be60871200955a3f6b840470d0097f1742f24d9dbe0091087a99883e0a30091141d7d520d21200874fc2283179ebb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105627,0x9dcc88926d10ebb0099121af3b34c146009d121fc8a9d89b400973bebdda8ef373009b200905477f4a000952b5717fb64cb70097fe7d31ad5b9520091b19b0292053c8009533ec1a4f5ef48008d2394294cd77ea008d5122ce1f1c35100835b6474c9e921b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106212,0x91576ecf870195200916192dc22c16e0009168575529788a7008d9a27e2178d26c008dd54b63b6c7030008df6ba10b7676ac0085943c5971d592500890d0e0c86093a6008961394996e439f009b23014a027621a0095590e1029056f9009956e228b91585a009388a4933b76c24009761ed6dc9a6bfc00916cd2a161035bc00952ff8f4b4a0a53008f05de6371f30500091585b947fba2760089969b8643badd10087fdd176b603d50007bd22b005148d2f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106819,0x8d932a94a5b00ef008d9ec5efd5eb75c000000000000000000089e8ce9c4044465008b183174dd99b3d000000000000000000081705481056f32300851dc1a129cd612009756022b43c5d22009194131e41be9c6009590d464483b8da008fc996d4cd4baaa00939c5a187156d03008da6bae8691d003009164dbd79dd4257008b2fa1af2127928008da1338b4dc2db50085b04cc8a41d7c300815888d79c11e040075476b7c2160dff⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107143,0x89d76bc315954840000000000000000000000000000000000008722f5a115ff6f70000000000000000000000000000000000007d751f9683f2a6c00938d3d94a88416c008dd4b23820aaa680091cf97ecaedea02008d081abeb96b54f008fd94b67f3cd8360089e20ed823538c5008d92061a3ff61a5008748c6e70791e260089b92d63699d34000814f0a65f49d85000794452fbdd3310200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108217,0x8fc3db16cbcb38e008b09764338c502f008f03f4f4fa8cd63008925e3994163487008d0206fdc69c98100870133b5d1436f100899bd7489633696008334799343d5f1600857accfbffb9c090079b1a326183a8650000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110914,0x81b6b9b6ef4b3900081ce825b01c5d190081dbf9c383b81a5007d413053587bf16007daa4a5653c9180007dde08abd53b8c500710be90150a23790075479d2898b5b9f0075c07ea46881b57008be72071a8718c800871b3b854ebab34008b0f332f2f3c1f900852d2081a4b7e0d0087fa75b827a7a7e0081e526c1fcbd33100856769db3e1deeb007dfeb911209077b007fd588eb9caaad1007703fab4f4471120000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114456,0x7d8744d0e03af30007d9bbf3f26eb7ba0000000000000000000790787a526711ff007968f7c93e600ae00000000000000000006b939a4463bb775007151d34193a16c30087df785b99c78ac0083130e19eb8a73f008701b3e6e13e7ba008118fd8151e17f80083cb5f142d125eb007da952c0945149b0081384e85e06c3c90079a4f808ec29cba007bb8ac22e34dd9a00730c15226c028cf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117226,0x795a8735797e35800000000000000000000000000000000000073fbfd5f1ada1b500000000000000000000000000000000000067a02eb1a85e23e0083b6e20ed2a7f04007df255e5bac9f3c0081cc2aba6d7a7fe007bef7fe46c6f55c007f8e6e6c731e1dd0079699f9cac264cf007d092bf4fde06310075527f6676fbfdc00778b5a324cdad40006d93dcbf4f32b750000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119197,0x7f7eb039f05c56a0079af5ac55a26c0f007d8a0c9df3eaddf0077a448d488e6225007b4cd11f097fcba0075281261d25637b0077aaa6f1ea92a25006fe401c4b0c7aa900732d554c47e8f240063f189583e217e50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 996293812835005957276190719374326800186890273060515084822375088

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
