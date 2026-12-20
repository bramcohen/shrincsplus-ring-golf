import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,27⟩
def factors := Factors.ofNum 4280 5233 4452

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨55,65538,0xd5cfde9a9dabefb00d5d09cfe12180940000000000000000000d72c05cb3879d2100d72e99d73d708b30000000000000000000d74cde75cb5395100d760ae4b4819d8200d90e390b9c5e05d00d506997973bafe800d968adf15c4f66c00d55ea548088626600d9e0e0dd144a0e200d5d11eb3ef4e2c600db3faadaf47862b00d7303caed30e5f500dba0e86614d0b6100d76cce4c743368500dbbb4b79f7036e700d1d09d90f282a490000000000000000000d723f6657cd5dca00d7247003f4cc8a50000000000000000000d77965b712108b200d77cb0fbad280100000000000000000000d7a1419c6c5c72f00d7ba91531c157f000d578a6c8a36a6ad00d54ac456e81031900d5f6b0e8ced83c500d5b990378c0c2d100d74ef6c2ac02a2f00d724c2dfa94387800d7bcbd97719674400d77ec8173abdf4d00d92016387cac62800d7ca0ef69b7ce7a00d91e81678cb22f700d1faaa5b9e14dff⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨71,65538,0xd73065e25097e20000000000000000000000000000000000000d70ffd816237acb000000000000000000000000000000000000d5076cc7eaa7eda00db2ea89a122add600d716335f425a70800db48e446162f08300d72c59f85cb324c00db577f97a3d235800d731593341bcc1300db4c9c886a5acfe00d71444d10c7603d00db04bee9fcbbb2300d531f9d77a1fb5a00d712bf06d79520d00cf3baaf3638ae05000000000000000000000000000000000000d77f2237822c332000000000000000000000000000000000000d755eb6487389d7000000000000000000000000000000000000d547c49c5881a2700d7aaf144d61ab7000d75e6e4b0f61d3900d7d093bb8d4a02d00d77a3f0d4f5aa7800d7e5f7a1581d0d200d78059131b415e900d7d7b30514c0b0100d75b62bfbea8e2b00d77124014474a8600d57e217409bc9a600d371f3f88e87b3300cf7fac1d021beef⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,69015,0xd7c0ef870ad3d0500d75dd6feb041e3a00d7a0d7014f13f9400d73f01f0a2eded700d7688db3875667d00d7053d15d188c3f00d716589f6e1a6b900d5661c4db0f59ed00d547212fa984d5800d31bd6892659d8300cfcdc76a21d401000cb367cfe42138bf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨336,76182,0xd3ee9963a99c56000d3f7d7e7dd0d0a000d3fdea2a7f6af9300d1f1f70d89f6dd800d3124d537209fab00d320ba911fe8bc100cba110b650264b200cf0a271e3640c6200cf6204520b75b9500db06db38c4f698700d5bc3d25d6c5f7700d9b562e01eea91800d569f449accd15900d94c7b8463567e900d50106895c69e1e00d7b840a8caf33cf00d329e22a47aff8f00d5a8badf18e068500cf97ca58fc74a6200cf581f72a9304e900c5cf6142245b21800d3eb9320a40556a00d3f4d1a4d7760aa00d3fae3e779d3f9e00d1ee048e3edbad300d3105413cc7c62900d31ec1517a5b23f00cb921e00e22147c00cf066a70dabf85400cf5e47a4aff478800d778f3a43624be700d5b9d4b4677d53800d73ad710173444f00d567f5eecee5a3f00d5e0231186850ef00d3ff06cfb33cc4600d53f6a3157ff61c00d327e8eaa22260d00d33577275fd736600cf940daba0f365500cbd53d05a06c1ed00c5b8617754a39d3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨478,81279,0xd1a024c1a0da28300d1a7a02a3d404f60000000000000000000cf84913d615a8db00cfa96b1d953c0750000000000000000000c94dee0f2fdbc3d00cb5f3769150064700d906ce0432cb9d700d3b194377742f8c00d798fe6f37242e000d3495c559e3fffc00d7200cd473bbdc000d1acccefc066b5c00d55f0858f946f4300cfc1bb10481114f00d331d717943a2da00cbf4860be77c66b00cb47faed0dc084c00c31c32a90a08cc10000000000000000000d19a58b06271ca900d1a1cb2530183460000000000000000000cf7d25dff63810e00cfa1d73e9f4e1b60000000000000000000c933396ab79b6db00cb50b66a9a4184600d57a9113c0b91bf00d3ac94dc6bffd9a00d527db5086f420100d3455d52ec679ad00d3a201055ae1ef300d1a6f1d14e9751400d1ffe0ccd99795900cfba0d7d2e64c5b00cfbfff9d501260000cbe550b5d0b399200c7d0a3ce75f749b00c1db5ec55f492c9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,84843,0xcf3c27e00373c2a000000000000000000000000000000000000cd1a2cc7af1d684000000000000000000000000000000000000c71e93bc5febc2200d5c016f08cab89400d16baa58ae1333f00d54d534df02fd5900d107470232406be00d3bc1a1e7b2f25000cf40eb856d9761200d1f81cdd6e21b0700cd3149909c53dbb00cf88a0445abc36d00c906f814ec245c600c79114d7b9c77ab00bf21a87cba96828000000000000000000000000000000000000cf342db6882db14000000000000000000000000000000000000cd1044307750bdf000000000000000000000000000000000000c5fcc55c2d4a5d400d343afb5f38315100d1648a6dd01a57100d1e3e24def2b1e100d101aa3584a4ae800d143702c75c908a00cf38e3e3f0e8cc700cf713bf94c59eee00cd27221ebd8d41800cd21679ac3a01c600c7e9ee403fea01700c51de7734574da400bdd52c45d5b3508⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨446,87893,0xcfedbe8175dc28100cf088e97211071900cf637685f533e6f00cd6df22606225ea00cdc384c1159a61100cb9f367d2cd957000cbdf20b4b7aa30e00c95befa51f5cdfc00c94a43649236ed200c39719727cc857200c1431fad9f63a9800b97d2d4c16d7281⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨305,90987,0xc7d5cdeedc4566a00c7e47f46a73c15300c7ee259e52b31b300c526dc7c21a0b0b00c5580fc4ded1b6000c5741863dd09d9676bd3fecf2227269600bf7d4f09283840f00bffb5448d73365500cfc440a96aad07000cb64d08afaa164300cf36472d9fc79ff00c9d7e581fef22f200cd711a8e6451df700c7f4b8a56ed57d500cb631cbb80d596900c585e26a9e5204100c79ae790849876200c1243a37f89d0b100bf5684d18c5fe1700b7158635d24bb3a00c7d6f6f18fd0c5a00c7e5a8495ac774400c7ef4ea1063e7a300c527e9648ed230500c5591cad4c0335800c575254c4a3b59076bd45fab8aa84fac00bf7f4b184593f0d00bffd5057f48f15400cf24a85deaaf32b00cb658e2dcbba5ab00cd9416cbaac6cf300c9d8e411e93135600cbe33bf69de714300c7f5e1a82260dc500c9d5d600164c46500c586ef530b8383a00c71697182b0b52700c125383f874ae3000bdcb2efd5ae685c00b7184fd9c0e4785⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨369,93376,0xc5169084d3dfd8000c51ecc97329ac820000000000000000000c16c2205fbf595100c1a497a6dc681760000000000000000000bb17c486af525bc00bd05994859f46a900cd199ec1733ec2000c7b7b0ea564911f00cb78b0693e5c59200c71b2d83a10476a00c9b53909e38671b00c524884d54ebdc100c7a2e71dca861f000c1ca390161640f300c508b6a5cd2657400bd70a1be8eeff6000bbed85c4dffebaa00b37f1cda2fbaec90000000000000000000c51d5a2f98e687c00c52599b11da090c0000000000000000000c177fd43d276b3500c1b08873ab3b1bc0000000000000000000bb29325be171a2c00bd11ff7cf18d5d400cf40b5123cc58fc00c7c103f4eecf51a00cdacf8a559cc1a600c7213f960f9c23d00cbf1e81c8ae2b2700c52b57be352cbe100c9dd0b41a50a0c800c1d6377c542c4a000c72d743f804791900bd7d37d62e9e49900bf19029eed9ac6d00b37c89701a20617⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94317,0xc1513f777af5d85000000000000000000000000000000000000bde1042e0a9c7bc000000000000000000000000000000000000b7d50d213c9f45200c9504c6ea868f1200c5056f7abcac4cd00c7be2dc4dc7909300c34e628c0e64afb00c701f9d2595717900c158e86745e61b400c3f1b484e6ab0df00bf0e09b9900372300c142820a4fb4be400b98e391d7c7aaa300b928429d36a1db200af884d0309c1475000000000000000000000000000000000000c1624c8f8ac3c1d000000000000000000000000000000000000bf00dbda5d6e49c000000000000000000000000000000000000b90ea9f6b69138500cb7ef98a6438c1f00c5107a9dc559a1600c9fc1b0f1732b5e00c35d29756d1451c00c925c806d34d76000c16a123d015807600c71b644d7c677dd00bf1eb86ee96b54c00c36f4526ce14cc600b9b8295a4d3801a00bb51611c189f02000affeea656b77f6a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨911,94584,0xc7c438290d4e97100c149634fa96bb2700c72b1dad203297800bfa6002adf55a6700c55849e0b0fd40300bdb4e29f2d66ce700c347c3cc6c97e3200bb517c5d8a6cf6900bf96c675fda5adf00b5cd818959aa1a700b7634d9232b3ea300ad0b872a4ea38e9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨526,100072,0xbb15ac30e92fdbd00bb1e7ddd224806800bb2448a38122fa500b7551b03482503100b7893644d80d9bb00b7a6e6cb8954fa376afd26f46bcbf57300b1d8365d9e6dccf00b336bf0921033bc00c37339d155a4f7100bdfa056353f753a00c1cff91267dbd2200bd30bfa0bfa59c400bff84f69a2ea07300bb283ad7e1afdf000bdc4ba48e61a69b00b7b9bdd1005b17400bb089c76400356100b3646d335afcc6200b30cce72ddf877500a985fb33db168d1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨313,100965,0xb7575972b97c87800b761228aab159360000000000000000000b3bf4faad54673700b3fd6aae711e91c0000000000000000000ad6582e25104e6900af45986c4e669c700bfcb14f2bd1e1bf00bb33cc54524e37700bf1cec0cfb5f40b00b970da5aabc6ff500bd35d4612952cf500b767f30e20b35d800bb1be217123513000b5135e3ec6b885300b7666ce70dd4dde00afc6517307b9b0a00af5aefbdd60ee2200a5da44b933a856b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101029,0xb3b58ac5eeff34d000000000000000000000000000000000000b132a9b0771c811000000000000000000000000000000000000ab29e2d4562bdf700bd1c5efd4e1445600b77a5a6d86c4f9c00bb615dd56adfe9900b5c6948eca536c800b9824a71614ef4e00b3bed6b7aa541a800b764f15a723aa0100b15455d1cde4bbe00b3c4536e5f076fe00abf1424c56676ba00aba0d3448a7577000a30538b64f1057d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,101275,0xb965b67828c500900b3d74a91b5ed60200b7baf9cbca3690800b319f4237716d4800b5e0b8aa25035e300b112052512e4ec800b3b2e7f1bcee6e200ad8d7a10db547ae00b1037ec2a83031400a7e59b985193dec00a7d34b1d5025f74009f00ae3307621e9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,102470,0xad31c0f6feac5fc00ad3b73443ae345f00ad41d1923f6eba400a969360c3e954fc00a9a16ab4809e24d00a9c1712a6ac68bc76a1c226f449d108700a3d83493e50f6d900a53743acdb3901b00b5c31ab984c235800b1249a694acfcff00b5133d26b142ff300af581c7971c71ff00b323e357e44ab0000ad462849785489300affd08a54f708bd00a9d5c39d640774d00ad1c18f67a8c17800a56543905606a7d00a512b4d1c568fb9009b7a24a71988788⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103439,0xa97692b5f28a9cc00a98157bcd05c87d0000000000000000000a5d5c66921fc5a700a70c1d0c17a3ed200000000000000000009f731d8a9e3424800a14b3543627304b00b3146505686ef3300ad629fd230ba85000b14eb16f4138ca100ab9e50770540e4c00af6247df546d3b700a988d7a74a286d600ad3ab09f23b076d00a7223a36200779e00a97e44169e72d9400a1cc84c8a3f491600a1729327c4b647c0097e6ae34681b136⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,103562,0xa5d9cd36ded3252000000000000000000000000000000000000a342063f73f508b0000000000000000000000000000000000009d391b29f88447a00af5377a33f2af7e00a9b073686708eb500ad9b572713b364100a7fa5e4d871fa0a00abb5ca4bd58c11300a5e3fb2b9340f5700a98936a418174f600a365d413d89142300a5e43365324dab9009f0035abb41f554009dc3eefde78ad780095120fcee8edcd0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103722,0xaba738b81499b8600a70b3726bb7d0b500a9ffb6c579d8d7d00a538192b2789f6700a90efb808bb31d400a327ec8225d285c00a5ded1797b64f27009fa390dd6e08d7b00a3185696a190f36009b00f920c999644009b00b9583938da0008ffe2584a54905f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104416,0x9f4e0d66c29f877009f5813d2772d150009f5ec485b570449009b8e024f15232a8009bc73b9db840469009be7952c133f1930093e41bd8e1db7a600970d15b47824b3d00975743a4164e80700a9054584c703e9a00a34909bc097171d00a738ffe4e73a08900a17be427db85b7300a5467c1fe66124d009f6332b9dabd83a00a318da3f34bb170009bfbe9ba3e9a66c009f397de9ec265eb0097864febac798a2009716076d374e531008d7971c4a6c05ab⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104680,0x9b8baa7a0a1e30c009b9704a8b6cb83f000000000000000000097eb0ea924392af00991833e351517b7000000000000000000091284d10806ac19009347f6e9cb08b8a00a531692d3af4814009f7f99bfb5736cf00a36cf3d2b00728b009dba4e5413a587c00a17daad17e7da67009b9ecdadf70dbcb009f4f1b83ad50d3f00992ee8ca2755bcd009b912c9d82106370093cee76722603900091eeb0daa7c8d9400855dd321e1e5662⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104492,0x97cd030d93ad3b1000000000000000000000000000000000000952ac1d6e3438430000000000000000000000000000000000008d45906b7ebae9100a15a0355bd1182c009bb26a07699899b009f9e5bf28eabbcd0099f65e9c1bcd87c009db2978b5ae15380097d76f7f461daaa009b7dc499dc4596800954fd09dae106dd0097bc2269b8f4aff008f8e967339721e40089f67d8a79311a4007dcf4b7157d7c40⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104837,0x9d86637aeeb4fd90097e96b1f0cd12d2009bd05e3c5872cac0097186437bac234c0099deac19c52ca340093ffcc0f1aed2e600979188c495ecb12009148e34aabc13890093958c616044ac700897e641c741fdba0081adf4cd5d9f88b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106752,0x8fc73c2b86a84b9008fdee5f481b2082008fec4be485e0843008b7e7cfc6d4e09b008bee8b78774b6e1008d12db2eb0691d8007fd87f94614aaa1008520e5b2a19cd2200858b7e1dda56d430099a957ab9c91b6700950899143df48c50097ed554c4adf981009325b926cebf46d0095e4036baf96c4c008ff56cfb87e7323009370e7469c1347c008d244843b41a602008f2107cf5c0eb7e0085ca82dad692c260000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109418,0x8baf595de9da46c008bc43665f5ed4b40000000000000000000876062a72735b960087cb9eab018cb9900000000000000000007b63e7e22e55357008129e6de0f9bfba0095aeecbe38fcd6c00910945207702e810093e65f7d9c8ae77008f1d9e7f7cc8e460091cd24104800674008bd20d93eacc0b7008f56f79df9621b2008906da755080a5f008b247106fed9b0b0081d8cd68766ea460000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111309,0x879a71068ee7965000000000000000000000000000000000000837020a5500bb90000000000000000000000000000000000000776effba54117a900919d5c4273a9365008bf92c60374197d008fca96a4bae1489008b0b14fa80199c3008dab03142302afd0087aa67156c53dec008b3a9f4bc57641d0083d06ba3961d65e00871686ea6c61a95007d642281d83d05f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112578,0x8d7f73c7b8b52250087d251e7a0d9776008ba415cbfe5b86f0085e61d21f44c59c00897fef4cdde0c040083797919bc18ce30087111be39d4a429007f6db37fee699ef0081b9589498a76e10073b6bd223d2fe010000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13572004445645624375106145498241828175249511001449173727391233909

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
