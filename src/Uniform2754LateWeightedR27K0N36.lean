import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,36,27⟩
def factors := Factors.ofNum 5217 9570 5878

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨474,65538,0xd5c25cad629103f00d5c31b10d6fd1d80000000000000000000d722a0a987c6c3100d72534b58cbd7c30000000000000000000d73eb10aed0137500d75280e069c77a500d90676b00c2e11f00d3fe3afd3387f4300d95e5189bc965a500d554a474290e6ed00d9d2e5f7de23adf00d5c39cc6b43340a00db35f69f21896ce00d726d78d225b50500db9256f6499bc5800d75ea0e195e10a700dba121a341973c500d102d914b2bcd890000000000000000000d904c10e149ff0e00d90530431c38b540000000000000000000d950591d344c03a00d9535c307ed87d40000000000000000000d96ff3f9971c61c00d98718f4ed2fbe700d74e841d165189300d72797b8c58bb3400d7be737c2e5b08800d78a96faf083c4600d9296117f0fbac800d9057c06de96bc700d98a4c94b03d9d500d955457c78112de00d9fc4800458071100d99543184bc45b600d9ea9cb562bc11c00d1fd671bda08ce5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨609,65538,0xd7198923d892126000000000000000000000000000000000000d5ec27bd9467d22000000000000000000000000000000000000d39fb1f44ba573d00db1bb998e69f03300d704ab21c69788b00db33377df6ed21300d718452e4e54ea400db3ea541507ae8d00d71a75a57496d5900db2ff4d228ae67c00d5f4792f366af0000d9c70c85d3473cb00d3f21fe5eaf76d300d5181a9daea03a400cbf55b9ce2e44e0000000000000000000000000000000000000d945fb061f7d684000000000000000000000000000000000000d91ca8708de6948000000000000000000000000000000000000d5dcfe5441afba300d96e063b29b179800d92e080853d15f100d98ce8e18b4785f00d944a991b5ac5ff00d99c6255829e64600d9470f5048d0b8900d98a76630d6274f00d9218442f59076900d926f4690da7c5700d71ea4f22aef36d00d357ea8a1f77fa100cf18da0e6e4d3fb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨487,69640,0xd97079b4bb4ab1100d91ecff2f8d35b100d951f4a5ddcece400d901c6b690c453300d91e4e04eb08cd500d79af624b3c4c7d00d7a94137a60866e00d709ee723b3c89900d5c76473e07af0800d35be8aac6c27b300cf4f312bb5ef9b200c96eeebaec230f1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,77563,0xd55d38baa7aecc100d5647e24fb6b0f700d56944ab37843ea00d33e07b6ddd9e5f00d363a26e001386c00d3790f99cc0147646cb729de179a94e400cf1eccd2607987900cf8a7f6b8fcc36200db91f21acf7e18900d7518ada858f40a00db470eaa864cd3300d70c23e1bbcef2d00d9e07e04d7a8dbb00d56c8591043af2000d92ccc34cf16b2c00d386a84b2c790fd00d7039acf4dc0b2400cfcc68db17a4e5d00cdcdb6f1649c9db00c556161867c710b00d55df11aa72c75800d5653684fae8b8e00d569fd0b3701e8100d33eec2d83c6a8500d36486e4a60049200d379f41071ee09b46cb7c901c27de2ea00cf204a9c56b869600cf8bfd35860b17f00db07dd298a2698900d752232465828ce00d9af4e5f0ff684800d70ca0816675c8a00d93e05d426fc73a00d56d3df103b89b700d790a7dd1f2dd2e00d3878cc1d265d2200d55cad1fdef18fd00cfcde6a50de3c7a00cd28869d76f640600c55b483bffe9a18⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨571,83164,0xd30911c116aabbc00d30e7e805dbd2880000000000000000000cfc2d049d9b735300cff5652afe83b730000000000000000000c9187abe999164900cb5eecaf8b9c21a00d96ed60b6632b8100d52c0a40743b0e400d915cb900b8872700d3ba2dbdce3490600d7787d03656abcd00d312403b83fb8dd00d5b257b90f01b4f00d10b6f6f19e48a900d35a726d43fe85500cd0740373ef1afa00c9f333d0db90a4800c17d712ceb42dd80000000000000000000d30a2d579cc98d500d30f9c38a36820b0000000000000000000cfc5127a0b2637d00cff7b9ac1704f670000000000000000000c91d3bd785f55fe00cb61704b05f324a00d7e3f937231f51b00d52d27a52eb951900d77049f8288cda000d3bbdfed4596ebe00d5f4e50d598bd8800d3135f679a312aa00d5229909ead539100d10c9f7f5a8e97a00d1d2b8c1b23641e00cd08a60139d11a800c9524d895931da900c17cb93e29913aa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨609,86769,0xcf7110aec2a8453000000000000000000000000000000000000cd30382f77797a8000000000000000000000000000000000000c5c832cd06628d400d71cddb6209f6b300d1ca4ff8d39561900d59cb155e404dd900d1422c7d721a8ec00d5092406573079200cf77657161c1f7100d31e92407d864c800cd4dd819b26e70300cf9c284a9c179c000c7ec3f162405f7b00c718f0eb94c2f0a00bd691ed8ea162f9000000000000000000000000000000000000cf7357f04a59983000000000000000000000000000000000000cd3248daee9df53000000000000000000000000000000000000c5ce223a37242a000d578f33df58661400d1ccf11eb06786600d5127b518210d1400d1441094ec9225600d361fecb441fdcd00cf79b2037c7f7c900d181085b2f30fba00cd4ffe0d6501f7a00cf173203cbe4c7100c7efd1128f1825000c580475a322355b00bd6105431a524af⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨661,89629,0xd307a64a887e2fb00cf3e229de0e015500d172784888c6cfb00cdada38013390bf00cfc6a86a34adacd00cbd5d988ac1d38f00cdcb2fc9f32a46700c972bd6c6beff9200cb2088a02dcdb0400c36756a619615f800c1782a901e430ed00b9071345999cf39⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨542,92616,0xc7ec77e602db71a00c7fd183013d8fe600c90401cc66ded9c00c51c159b0ae189500c55082634f8135800c56e615dd8b811a46bbdbbbf50970d8000bf3b41c66aad80000bfaa7e21be1e78e00cffe1afde59514900cb8fad75f7d3e8f00cf56e5e8c54c63f00cb024408f1c52cf00cd8bfec4e94e61600c907ba0b91806ad00cb6c3d85736fd4600c58155dd72eedbb00c77dcd9031a9c6f00bfee91e62d6cf2300bdd89c7095548e500b55514a6ab1d83000c7f0b88666a395600c900ac683bd091100c906221c98c2eb900c51fc83e851f3cd00c5543506c9bee9000c572140152f5c5346bd0018cb9aebdb300bf4151ac54edcee00bfb08e07a85ec7c00cfe42cbb13035cd00cb92784faec834a00cf47a2eea1b84aa00cb041f7b0273f6c00cd7c84a3077addb00c909da5bc3647cb00cb621ed80483c0b00c5850880ed2c8f300c77ea5a3a4b6e5800bff4a1cc17ad41200bdd33224ac15c7f00b55e019e4124500⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨539,95083,0xc50eb742b77fa6f00c51794d35c9b4560000000000000000000c1411bc62b5868600c17adae423333e50000000000000000000b96efa6e3185b4100bb90e8d14cbfa7000cd284685f4b567500c7cb3e25d7a99ce00cb83e504ce598f300c72099bd28671e000c9b3fb7b603e9aa00c51dc2b4b57a2c000c78de1743d9af6400c1a16b946b6b6b700c3cab5ab0ac677400bd24ebe4ed3fcc200bb28a570c19b5fb00b1983fb9de54d040000000000000000000c51958863e3764300c52242ad36521f20000000000000000000c1533bc69c433c400c18d46c90cf964b0000000000000000046b9d13da9544211200bbb4e58f4e19c2a00cfee4025d789de900c7da08b18e6f1ed00cf438b9eaa3e23900c72a3d170c68c8200cd6ba7db409f37e00c5287921e840f8c00cb4bdff57d02a9500c1b407a1f1cb2a800c77e9cd7d2d4dab00bd377c89e8626da00bdeede7d69fa42600b1d7eb4636b83df⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1204,96202,0xc12f72b86bfd265000000000000000000000000000000000000bd8a83f9f3a2519000000000000000000000000000000000000b723b2065a3086900c948e6c4c086ce200c3fb4fc30762d9100c7aa48965bf386100c33bdb4cfe03d3e00c5dc193006fffaf00c1373c2757e7e0600c3b496b9a17d72f00bdc44f7883b306f00c10353ab40bae3500b91dcc29e9a91b600b7452f7c9fb657100ad90b656794b768000000000000000000000000000000000000c14673b192c9fd4000000000000000000000000000000000000bdb457eca71d046000000000000000000000000000000000000b78c797df19fd7500cd1256bc4cb671100c50d2a098a7fa1d00cb6390dbaa6277f00c3505f4b50e0c0e00c98d1de25756b3d00c14e6d000fe67bf00c76c295885fb2b300bdef45f53be4ce000c3b09cc3dfabc4e00b94f6723d2c233500bb0f3d43eb178f500af1b8359a35ef6e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1348,96623,0xc92bd907fc547e000c12fa668b74041c00c782dd1ffef907400bf7b1af86c9aa8300c5ad2339f18fefb00bd77fe0f3910a3700c383054c008b47000bb0e4269db0d4cf00bfb415ef1354a7800b5405947e7ecbcb00b708feacc285a9d00ab0f6492a910854⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨780,115631,0xbb626f02307b21800bb702de25543f6e00bb7934fb1e7d25900b759a8fbac0078500b797a83b4a1798900b7bafb73d51679b46af2cf44dc804ba900b166e3000d2edac00b1e53163309f5be00c580dfc85a2bdcd00bfcbe49f924b5d000c39f0bd96ac231f00bddafd4bc0e3faf00c17dbba35721dd000bb7f5b84062d44900bf1d0b45543b36d00b7d165f4c6deb4900bb078ca6e918bc100b3193f2699d5a5d00b1417302586f6b500a74b26ca310b52c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,113085,0xb77961e1e762b4600b786d288cf98ee50000000000000000000b38c1b1a83425a100b3d12c9f8f0385e0000000000000000000ab98070bcae471900adba3be0cad513200c17e09fbef8a13900bbc4770bf92df2000bfa5513b9b615d300b9decc19435008f00bd8f73f2f699c5300b790358f38d993300bb396457f08df8e00b3ff465722a8a5100b742f772a07c65600af4632a30e7ec9000ad5b5c14ffc2efd00a36ce1f68b91caa⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨311,111447,0xb3a608d03e8eafb000000000000000000000000000000000000afe75bd5afeb2c9000000000000000000000000000000000000a935ebd301dff4700bd8c6ecd80207ab00b7d53c2bfd2a68100bbbc515de25557800b5f9b38f304adc300b9ae95a004dcb4100b3b151aa60bbeb400b75a4a5d9ae4b6b00b1168c7baf9c43100b36d1b69de6753800ab349433de5977300a97f2fe754a399c009f59b1835c09030⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨333,110750,0xb9ac181b18ef92000b3f851250d6d9a100b7e24e4d351cbf700b3110ce83f5688600b5d422e38a6f17f00afd296022cd69ef00b3728d88d96fd9a00ad1b65b995731ba00af6d0606b3380cc00a5d50f2877e654e00a5744bc47cc25b4009b177d40153195f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,111564,0xabc2536cd2d947a00abd2d62601c68d700abddae23b50977500a7af6b54f95ee8100a7ff914bbd4ebe500a9169e136d9106e469f37b972ef193de00a1993cb4c87ae8000a3153807a9a2f4f00b5d41f8f2950c5700b110ba5d627fac400b504c71539cee6200af2315cf781a06d00b1ef169f93d70d200abe5116750466ce00af76e87674a80e900a9251b5ff7526a300ab4b324025fe04c00a341a69e6c4460d00a15f0a49233267c009774c15704e2148⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,112557,0xa7e0d0e977138cf00a7f18747c0ad8e90000000000000000000a3e412f514a610c00a51e10235812fd500000000000000000009bda86e5803c68c009f023d86eedcb4000b1f4ca4d284262300ad20acc19fe416400b114dbaca893a1200ab3202a11c2d7cc00af061f28a33178400a7fd30e3f3ba2a600ab949ae6b8c2a0f00a53b78124cc314800a78ddc2c5283b8e009f7ab9db0fd0295009dac04931abf7940093b98dcf9a9d514⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨264,112733,0xa50a457eb1ddcad000000000000000000000000000000000000a127d1395aed6ab000000000000000000000000000000000000997478ac55a258300af0bad30f0ed0e700a9329b71e8f42ed00ad2813ee33ef4c300a745b1897a6800b00ab19fd03b73fba200a51160e577baeda00a7b9f9b76eaf98000a153bd2988832e700a3c18a0a262d4a5009b6e1dafffb54160099e684bf21fa38e008facd95e3e12f52⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112788,0xab218ff34fb740200a54984457bd0c1c00a9400a105cde46300a35dbb1f455d9b200a72ffddaacabd1d00a123da66872299500a3d5a708c4dcce5009d58ef2714d060c009fc49c8bc3c94e400971d6e17cdfa3b30095cb2c80c69cac2008b4c807c799f01b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113483,0x9d135ac6f999911009d1d3de4ecee756009d23d708d35732f0099038b35e31d69d00993296b9167364600994d2f2b641e389008f0b55d9d9170730091ce9304db6ce1e009339ae5e2c5651600a7320ca311dd89c00a15ad42bcf2b09e00a54e84c5660a67b009f6ad74283b977400a337373cfb246a8009d2835a2d3aff39009fcd1ccff24ec0100995de5f274f7725009b8e0d9caec549c00936df06a95c0c0f008fdd4d66d74693a0081a47eda110364e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114173,0x99147d445376fe000991e79c0b98eda900000000000000000009508ab0cc9c5c2d00953c8524f060555000000000000000000089a50775edcae6b008dd21c0348675ce00a332c922698c996009d5a51f09f7b62300a14d7885fe60609009b688d7456b8e23009f35989df9142380099255a4073b4dc6009bd1b199989c46500955e9cb49b179520097b29e476cec19a008f72b22ea465dec0087506dec7dac0cf007957a93fbec7aee⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114295,0x951b5089b22abc00000000000000000000000000000000000009120119aa0f1a4e00000000000000000000000000000000000085a02fd281d9cf1009f311f219e991e400995844cf53a0000009d4b7e6ee8a7afa0097666d6c43a8deb009b340143708db670095236c9436139620097cfbb5885d3979009152929ce13b3db0093ad705e31e647a008b0f3df1e1ab67b007d5c033384c88b400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114692,0x9b2dd85395c197700955410cf10a99a50099460c3b4556be100935f49dc93d045000972a912b89fa30f0091169bbf3722bfc0093af3763408023a008d20e6dd87b88f9008f5af4fb1e58f6d0081e3af50dd3a1220000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116571,0x8baffd114d735fb008bc9c0741cfa686008bd856c85229c1900871586872e9b86e008777f5528df9e1e0087a86b2953f02c000792ad4a12110b9b007d6d6cc72ae4fde007df441c87cb7d05009722192b1e992db0091448bed6b30c7d0095321efd2bd9c8d008f4549e5fa1815600930ad9c75f5b3f1008be247474ac676d008f5b1db3f2a01c70087c70892a5765ed008983d4fdedd29e6007f21fc01f3e0fa80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119377,0x87682578dd5747c00877d333a722ee3b0000000000000000000819a91ca32abced00832697e27d039f1000000000000000000073c22f08e40273c007978d093c9f5ccf009304fdc47a5b880008d20f7cf116211600910c17ae6cef7d5008b18ccf9976d8b1008dc28836d83519e00878b23148a86f75008b1b0801fa2b7e200835d8ea1dfc5543008552444a748e456007b2b05da12a9db80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121779,0x832a7a65d6e239e0000000000000000000000000000000000007d6a94fc55312950000000000000000000000000000000000006fd037244a91506008dbbcf1a03978fe0087e7133c69e7186008bbe3b2d9963d970085ce22d773f43a400896cecb3f8b71860083393fa5618fd040085bf75569bebd60007f00d3ff2197af800811bd8e2aa881400075c279300550f500000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123795,0x89690c15df918040083895a4831202cb0087645e2e55e481d00816d4ffaba0788c00851b9be1284c030007ddb46bba80020900814d55556eb897f00794813474bdce37007b9c53308dcde41006d157abb9d21b270000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4067132864555423334334063568828112671532535375172255673450435024

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
