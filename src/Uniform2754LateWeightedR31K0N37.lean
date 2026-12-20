import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,37,31⟩
def factors := Factors.ofNum 5188 9459 5841

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d529131ed952ed000d529131ed952ed000d529131ed952ed000d729131ed952ed000d729131ed952ed000d729131ed952ed000d929131ed952ed000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨452,65538,0xd5c2f676c27797f00d5c3b4da36e3b180000000000000000000d7230a51f77734000d7259e5dfc6ded20000000000000000000d73f4b44d107f8400d7531b1a4dce3b400d906cf500436e0e00d3fee6348b57a9a00d95ec7c9171c4f800d55516c6f07710d00d9d384ec415ad2c00d5c436901419d4b00db3663a0e55041300d7274135920bc1400db92f54b146e70c00d75f3b1b79e7cb700dba22adb80912ae00d10b020db4aea980000000000000000000d90201e9daf047200d9026fd4ae0b1ff0000000000000000000d94cd4d5a4ffd1e00d94fcef765db13a0000000000000000000d96c42135d0c8e900d9832255c6971b800d74b127eb5bb00600d72478fcf37f85f00d7b9dacc27f553500d7866cd31af00ec00d92652342622c4d00d902bab778fd7d400d986431af2ecede00d951b2968344c8c00d9f72a361b2385300d991226a211abfd00d9e63a06083a89700d303dc26f256ac2⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨583,65538,0xd71a818b60df225000000000000000000000000000000000000d5ee4d0f1964634000000000000000000000000000000000000d3a4156deea259600db1c8c3e988dafe00d7056e080cdd98700db3426c1c1e1a5f00d71922822c597c400db3fb415b76631a00d71b6e5a852c9e600db3126459d6571000d5f6a130c0f9b0c00d9c9b57216c131000d3f6a0723eaff8700d5221df7b09975c00cd070d57b31cc6c000000000000000000000000000000000000d9433a12af7c440000000000000000000000000000000000000d91a818906494b6000000000000000000000000000000000000d5dc3f5ba823bc900d96ad371f744d0b00d92b52f6e3574ea00d9897ed6ffe97b300d941ce1da078fd400d998f285cdc4c9100d9444b81fd4f1bf00d98767c5206166b00d91f507b645591e00d9253872173f5ac00d71dc74815797b700d36021a5ebe05bf00cf232aed226d88e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,69615,0xd96e00adc9add0400d91ce3ec24b826a00d94fdb30f52c69800d900336a7a24dd200d91cc4f7710868900d798e87e1f4186700d7a7a6e532194c000d7093f766d689df00d5c777ab1856be600d35e0782371256500cf5b7e3e9c0a14300c97f7dbf7d6d798⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,77506,0xd55d284f6b36b9900d564646cdb01e1c00d56924d763b911400d33f6bdea0b8bea00d364edd75b3fbbb00d37a4ce9e53c14848cb7d2ee9314914c00cf225cd31f4045800cf8eb776a960be100db9081ac1860ad500d7506c1d3a041a800db463047e1ef26d00d70b88b1e21fbe000d9dfe94373b13c900d56c6193d9b29e700d92d295c5e70ae400d387dca8f78243d00d7053a1f8ca2c0f00cfd107bdc88beca00cddff5ab5ae707200c564bab900e7a5c00d55dd5b741b4eeb00d56511d4b18016e00d569d23f3a3746600d34043261545dd100d365c51ecfccda200d37b243159c932f48cb869bab8e339fb00cf23c6833469ace00cf902126be8a25600db03db28de8d8f500d750fb3bd33f08f00d9a923b2652729200d70bfdd2e6dd5b200d939ebdd376aeb400d56d0efbb030d3800d78c6c0800dacd900d388b3f06c0f62400d55aa97bf9c3a7f00cfd2716dddb554000cd3095eba2e7b2200c569d59ab03af1d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨559,83082,0xd30a4c52302b39800d30fb71ab97985f0000000000000000000cfc6f6f0a6babf200cff997dde0136730000000000000000000c921db6bb9e214500cb65245f46b1dee00d96f06f195b1a3f00d52c4ef534b80c300d91644d9c01955a00d3bb2a481b2733500d779c7a95001dd200d313776b6c3dc1700d5b4ee8ad5cb05a00d10d8c26fdd8db000d35e04c1d3b69aa00cd0b10d144556ab00cb03a17f1dbc65000c18ebef7e789fe80000000000000000000d30b55ed7c48ea800d310c2b74d02bc20000000000000000000cfc90ed17bb345900cffbc10104dd8430000000000000000000c925bb39a24810900cb676004db2a6b100d7de934cb590ad300d52d5b9050623e700d76c9a8329485c200d3bcc25cf5fc49c00d5f0b999fed956300d3148465b1526fd00d520e48cdf7e94c00d10ea6326a2091c00d1d1ef2fc783cc600cd0c50bb4697b6800c95baf2e0da55df00c18afaf14fdf0c6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨597,86676,0xcf746955d2e1dcf000000000000000000000000000000000000cd344694e8f1fe7000000000000000000000000000000000000c5d88cab7f1e49200d71e43dba5366df00d1ccc118667e29500d59f3bfa947ae9b00d14456f99e025a800d50b3d5dab6e48c00cf7ac245757c8a700d3218d64eb7536100cd5205da00be9df00cfa23d3f941620d00c7f707d83c3a9e200c7252a6136f022100bd7ccf11fa4d89a000000000000000000000000000000000000cf7684b2f4a363a000000000000000000000000000000000000cd3622bcf0020d8000000000000000000000000000000000000c5dcbe8b2d1e5bb00d57661110dad34100d1cf386bc458db800d510f11edee0f1600d1461afb5229f9b00d3609e3dd7745a200cf7ce29dbe6aac600d1807771e099b1500cd53f5d59d29d7600cf17f421f2d57a400c7f9d3b9757cbc900c58c3d51104b51700bd704e5578f15ba⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨648,89532,0xd306fc380ea1c6400cf41057099cc51f00d171fe6223904da00cdb21dcabe0dc3d00cfc6e4e58d95ba800cbdbcbfda4140b300cdccac9ef08742300c978f010ac4750700cb2313bd7e4d4af00c3737effd186d0b00c186b4710b4e17800b916f054135feaa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨530,92515,0xc7f546aef8978d500c9030e6c5bc6a8d00c90895d1b63f78a00c52317e3da7ae7c00c55865088881c1300c576c3d98d93bbb48bbf2ae5f10dc17b00bf475be8f5ef24800bfba5bb784d128900d10255ababbd8cd00cb94ffc7b6648e600cf5bc34d6f5f87000cb0618ccda84c5b00cd926af5697a72c00c90c5a1e72ffbf600cb735fc8880de3c00c58a0978356303f00c78880ba4c0c70a00c1005e8fd50bd1100bdf2ce7a3ce307700b569937cec858c800c7f99c759e3336f00c905394fae947d900c90ac0b5090d4d800c526dff910807a000c55c2d1dbe8753700c57a8beec3994df48bd0c34ec506ae0600bf4da3dd721e0ac00bfc0a3ac01000ed00cfe6621f566a36200cb97d73735bf08700cf498ce0fe440a500cb07fcdb587bcce00cd7f7e5dfd8cbd900c90e8501c5cd94300cb6608b9d25ffe300c58dd18d6b6896300c785db2e7cea51500c103828a132344400bde8c8a94eeaffd00b5747433ce425e9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨536,94962,0xc51512ef33b74ee00c51e14d8acc4b160000000000000000000c14b40818e29be000c18625232dcfe240000000000000000000b9818963c2b815200bba2127c8227d8d00cd2d7127956417500c7d37efc972f60200cb8b44706c829ae00c726506f22be3ca00c9bd565b6881dce00c5245bf0d37bbaf00c797f950f2e904e00c1ad784d5adda1500c3d9ee0228a5d5500bd30c442c9a114a00bb3971f73b1686800b1b32049403b8a10000000000000000000c520087e3e4cd1600c529173ca47faf00000000000000000000c15e03b90b9c18900c19935f74171e5a0000000000000000048b9e74be99dc354600bbc7c0a8f1c096c00cff2c8f3975915e00c7e2b4713423e8500cf47046333061dc00c7303b64048b29400cd70710e27fa50a00c52f6712cac8ddd00cb51879864b7a0b00c1c0ba615303d1600c78818d5713912e00bd4432e796e8a4600bf0352b596b6a6d00b1f61a558b9193f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1193,96058,0xc1385143f12593a000000000000000000000000000000000000bd9907f6ea6babd000000000000000000000000000000000000b733a263b4119c100c95055d6050b31e00c5038cbefa4dda300c7b4b230455752800c343dccc2e2fad300c5e90a3daee05c300c14042c7f3b546800c3c23ca0646295d00bdd42a4a97eae2700c10d3af6ae3980400b92b16c8948e94300b759ff63f62fced00adac88335aa3170000000000000000000000000000000000000c15031d91c388f7000000000000000000000000000000000000bdc4ab4bcee5709000000000000000000000000000000000000b7a1589fa33008a00cd1642c3ccb43f000c51393e3c14b84c00cb694adbc79e3ab00c35918a7dba7bfa00c9949925004a46c00c15854a989b37ee00c7747ec0828d40000bf007cd9901fc9f00c3bd7c489c5875100b95f4b511e10bdd00bb1e4136e79195800af2fa753fd54d22⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1334,96465,0xc931cd461942b5600c138b35a42805a200c78b4c087fb94a300bf874531e6b75e500c5b7b7418c335e600bd858365eda884500c38e2651035ef6800bb19c7bb26705b400bfc39ce61ce5c0c00b55267239d0bd6500b718e6b0988c9f600ab24e42758b016b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨770,114970,0xbb6c2963431034d00bb7a2a595c1748500bb835cd95fc51df00b7673975d559e3e00b7a725d17c9319d00b7cb920199b9b9348af4163941c83ae000b17ac70d143a05200b1ff75dcf2f5c3900c583267b2aa10dc00bfd15765c61788d00c3a405348668b8e00bde3b39699d529100c18518e98fbe20200bb89a0f448da96c00bf250a5c3eddd4a00b7e2aecd33c6a2b00bb1239ef80d27b300b32854ead7e6e2000b1587be1a94839f00a768b294afb706c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,112513,0xb7865cefc5d7b5100b7942063b004cb60000000000000000000b39e3f73b20b07900b3e5b04d8ba0c090000000000000000000abb4a903e2be29a00add47fe9b7ea78e00c1838d6b268048100bbcda9513c86f3c00bfadb218fe111b900b9eb545daa5f5e500bd9a066bd5691ba00b79dbceecf2969000bb4423f58f025bb00b50aaebdbfc7dc000b7518a963e77cfb00af58cd84303c55c00ad760da07e2a8ff00a38a3fd49d04fe8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,110932,0xb3b6ff41f48fdb8000000000000000000000000000000000000afffc2271d35785000000000000000000000000000000000000a94b5fbe7c2d7a300bd952ef80a2398500b7e23a21b442bee00bbc858c1eee962300b7053398b3d1d8600b9bccf07e7f7c8a00b3c29d5b26f5e1700b76826ae36a140800b1240fcb8efaad800b37f0e55013530c00ab476554cf7ddd300a99aaa5787ab61b009f742864ae267b8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,110286,0xb9b851ba79d3ca300b504accb8f74fb700b7f24107d7abfb500b31b94b09e2f3c100b5e61825421ec8300afe769b2395c3f000b3830c866d896f200ad2a4831447fccb00af80254bc3b083800a5f421e948a411400a58c651bec27523009b2d5583b1a2b23⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,111152,0xabd7a7cecefcd1900abe8e732d9408c000abf43b19db474ef00a7c656f9cbd18f300a90d594b2b8e73000a92561bc6cf9fa4489f477a2f4abb13d00a1b0e15b69d502c00a325d99499b79ba00b5e3ca9fc59961100b11b183d5bdeb5200b50e85f266da69a00af2f5a8720074cd00b301ea196c232e900abfbf2c8fa3867a00af889444823c10e00a934a1daf9988bf00ab5d10b9f19ba6300a35539b07b257b900a170a205c1fa5b300978153d5981cfda⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,112220,0xa7f852bc8f2418a00a904e7acd7504480000000000000000000a3fd8577ff5eeba00a52d1c091ef8ea200000000000000000009bed0a2808e11a8009f0f0c3ce4b462600b303f43c5a314b300ad2cb567c2fe79200b120499b8014d8500ab3fc3ec21c175500af11dbd4f586f4a00a90b01977b72a9300aba83f0e4e2dd7600a54c110df93529e00a7a2b532f72196a009f8f3037f006a75009db9efb1d094b500093c4a3d78ed2151⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨290,112486,0xa51774390f0fede000000000000000000000000000000000000a136d60cb17b6fa000000000000000000000000000000000000998158929c9330600af16ffb17c4608000a940533dba1483900ad3542a1d8d92de00a755033d2fa4bb200ab273484dbb65c900a51ee667bb376d500a7cf9d77c9c165100a165129e0c8758300a3d7d5910a75803009b7ea77ab1db70f0099f5d05b69e5286008fb6686f3cde933⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨312,112638,0xab2ecc2902c485500a5590f34ddc5daa00a94f12ee147079e00a36ea9207dd240200a73e9a80a5ed5be00a1323fd8fec032700a3ec5b1fee14f21009d69995c129e259009fd94ef79759c3b009727760c332cf250095ed6ebcf467bf7008b6a7e41eac53b6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨267,113679,0x9d262b99cebe6a0009d3101dcc387d53009d381feb018f87d009914eeb334fff8a00994810952f3e3ec0099653304f3e1e16488f978e4869e1d7c009305176bc281fc60093608db6d546e8800a7497a05a91551500a173414249ef28800a5681e7545798d4009f84898add1fa4200a34efb9a35fb3c0009d3cf945b4fc3d4009ff106803f39dea009977afe031e7af0009bb05d668c37de50093988774df447600091d7402cd0609d30087e693b44b432a3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨224,114598,0x993a77b528cdd46009945678a41aa63100000000000000000009538c3d9665d7a7009571137262b1e7700000000000000000008d39346daed5077008f4ce406d2181ae00a35eaa5aa8a3db5009d8745b2fecd37800a17cdb123201bff009b9763c425f56d0009f623a66db718ef00994d09823a704f1009d0cea1331c6208009596aecb3319b6500990542e1f108583008fe54da84a8e946008f20f498fbd3184008522dd0dd941e58⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨245,114603,0x955db8f4e65cba40000000000000000000000000000000000009180cc0f332fd2800000000000000000000000000000000000089ee59162d27a9e009f7628ecf3c6fe800999f3d589d19349009d973accd03ceb10097b217402fb620d009b7de679cbaa294009567057f29abe990099272f432c846a50091b923083b5082400952962ffff1a213008bdb98d2819bb53008b4b660ef47fef100811e941acda1a71⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114499,0x9b95498ff02cf080095bf52ec1b62a040099b96df8db372870093d3febcff165d600979da1d3d48a523009181ac3a3f7f63600953bdc68da0afa8008dc444840e09a3300912ea3b74bbc3c900877cc53f074bd5a00873cd9ca3ebc46f007bc900b6edf2bc9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115081,0x8d6eec04e69a0f6008d7bfccb29f55e1008d84b4ed8d1dd79008958d891c1e469e00899687abde2025e0089b966b527da8b4007f6c7ec63c707a30083368228e2bf3520083a46c8922dbe440097ae225a8bcca5a0091d8f96c5497aa80095cfd6f8555ff48008fe862a1f012b2d0093aa6018fe328bf008d8a7b1e009136100913902a0a6420c10089cf50ea79606f2008d0e54609e5af460083ea232bdc366df0081531f5c1da685d00732f8d01eeb0a2c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115685,0x8973756fa3b5bed008980b933e1f5a270000000000000000000856326de73de0080085a77c1b229f6f200000000000000000007b210d8fa2a894a007f3984690010a510093b198169aa8740008ddb189420a93e00091d164d1b8d306d008be8aadba197dc7008fab5ca94b69796008989db33e1b7831008d3ec961ab56e020085d46721617dcfe0089291140c5e72ed007ff17d7234b74350077f2a4be4cefc3b006b01ec908357b7a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115753,0x857f97bb3d7e3f80000000000000000000000000000000000008184d0f5500fe9d000000000000000000000000000000000000771df6e39cdbf80008fb25c3a2f695a70089dbcb5fb851e30008dd22e533c5443f0087e99ae4be1ea6b008bac8cfe411ec4900858a6d3ef85556500893fd845f0992540081c7ad740e27a63008526c7c97124a9f007b6cf561d4dee44006f0d594bd4f341300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116152,0x8bb0fbd7e7f06440085d9964d9a237260089cdfd7c6de051f0083e373154fda7e80087a2661c351db1300817baf3fbe69ea500852b410e9c762fe007d87403a9a9ff01007fddf68b0fafe9800734c57bb2ba39ad0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118092,0x7d282344f35645c007d39b1549c8e4be007d43a1e1ed7f0770077794c1da2d3fa10077fe9a127cb2f320079201d75d04076c00699aa81164721ca006df62bd5c00e3b1006f57bac1647e7cb0087a30425ed58cf80081c70cb1cb6a68b0085b495c55f2fe7a007fc280fc4457514008378294a5504d6c007d4a67b04ba27f7007fe42d81cd69ba2007934d87186dde23007b0c7bf8001619c006f8e7fff79db2020000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120990,0x77efada4b3ec6510079063b4975826c4000000000000000000073189a29698e3bd007391abe9eb279340000000000000000000653552eaf128258006b02e96161413e100837b164e99a335e007d975bdfd90be9f00818048f3c5ff008007b86c16dfd4a941007f3ee8ed3c82fc900790fc2853149af7007b8c249c1d8fec60073dc2f25a00e8780075d63667c1e55a7006b9aebb5c20c1e40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123467,0x739c42d3f0697100000000000000000000000000000000000006df218b4a79562d000000000000000000000000000000000000613ef713601f2dc007f43bf77583ad47007958cb7bfe79828007d4121a48fc3b13007742d352b465cd8007b034c7b098b7f20073b08388aa8773b00773a55a8c00e7db006f5f921e31f559e00718c19c037cf62300673585de5cdd3750000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125523,0x7b0869e467693e90075178965e37758d00790174aa27267070073002db5664aeaa007594a0699e0ef11006f497b00e04ed200071d651b1ac897040069c41ded18039ca006d208b80116844d005d7d50c4b52355f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 24440064085167644196731695612207062283284936069832133643161244

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
