import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,30⟩
def factors := Factors.ofNum 4280 5233 4452

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨55,65538,0xd5d09cfdaef1ffd000000000000000000000000000000000000d72e99d6fa2e51f000000000000000000000000000000000000d760ae4aece064400d90e390b66c5c7600d50699793dde16200d968adf113a49f300d55ea547bf7798c00d9e0e0dcb1a142400d5d11eb38c2823000db3faadab18060e00d7303cae8fcc26100dba0e865b9edd8400d76cce4c18f9f4600dbbb4b797bb4b0200d1d09d8d14f50db000000000000000000000000000000000000d7247003b576a62000000000000000000000000000000000000d77cb0fb573a35c000000000000000000000000000000000000d7ba9152a78968500d578a6c858b2a4e00d54ac456a33fa6f00d5f6b0e8698f85500d5b990372eb605400d74ef6c2674207e00d724c2df69eda3500d7bcbd9714404c600d77ec816e4d029900d92016383d567e500d7ca0ef626f0d1000d91e816736c464300d1faaa56add72b6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨156,65538,0xd7a07e16dc44da200d757d051145cd2000d7c503b24c63bdf00d772fce6a5b2c9200d7d99a02e385da900d778b722c27193100d7cb531e32a954300d754011922a676500d76678ab78d64b000d5727fac25f153d00d35bfbce9ad9fa700cf65ade79253054⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69066,0xd5eaf05eba6d07100d5f19aaba2d36ac00d5f5fb51dc28e9e00d528177a6774a1b00d540218de2a5f6400d54dd410166849000cf589419b488a3300d17f9a3db17819700d1f24b0276e2eef00db85c006cda753e00d755016c3cafc4100db67df90d94719c00d7360cf475f532f00db34d5915aa87e300d5f8f6cf85e1aef00d9d5e7dca9c23a700d556852adedd74d00d90e5bbb671dad100d31c3e05ae96ea100d358fab2c6225fb00c96543370d2fbf700d5e7ffff0276def00d5eeaa4beadd42900d5f30af22432c1a00d525df4561a605300d53de958dcd759d00d54b9bdb1099ac800cf4e584e4aef2ea00d17a7c57fcab5f300d1ed2d1cc21634a00d91599dfd07513800d75327739e3aa3000d901170a4fc9dfa00d73456e979e2fa700d7ba7e7a8f09f5800d5f6066fcdeb86d00d751f593f47c66200d5544cf5d90ed8600d58564605091c2b00d319af12d4308cf00cfcb335e74244af00c94fdaf2fad587e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,76316,0xd3e26fe41385d1500d3e9628865f7d870000000000000000000d1f978e36cc520e00d3109f80044d6040000000000000000000cbf150cb5b7a9c100cdf44fa9b92f52200d9fa3e1eb05f6e000d5ab8d32502044600d9a4bcfb67c763300d55c0d5e73c6aef00d93fd5bb68de7dd00d3ee2c98fe082dc00d7a87cbfac8129f00d31daedee26e9df00d598b62ac20542f00cf5f035e31657cf00cddf6813a964b2800c5a621edba14dba0000000000000000000d3dbd13eb365a6200d3e2bb3000d16c40000000000000000000d1f0305a2bc8e4900d30be4748cc76810000000000000000000cbcbbbbf17c4b2400cddff1ab1c3790000d76b077bb1c46fb00d5a69e57c3a9b4700d72ee0a84e5e5ea00d557d620c60a5ed00d5cdd5a9dc4fe9f00d3e77f5357f8b1000d533d4948020e9500d318e55f602aff800d3294602623666600cf5458e82e708bd00cb507695aff546f00c55709799a8a4d4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨486,81547,0xd18e34f8498f94b000000000000000000000000000000000000cf7bc96a9a3b283000000000000000000000000000000000000c99e227844d3ab900d7f78a83ed1ff6a00d39ef97ac7b204600d786468002ed40400d339ab3999e88ef00d7108aca47bb61c00d1936323db173d200d5457ff0a0e24ff00cf96ec0ed9b47cb00d30c1a75e3057ee00cb7478c4f5ab18e00cb1fcf4303a640500c1a083544a30ff7000000000000000000000000000000000000d1842666f52b436000000000000000000000000000000000000cf6e84c7bf3f243000000000000000000000000000000000000c96f8b9705e3e6000d56abc6705bc1aa00d396cd8e4f6aacd00d51a6a31262bf5000d332f368dbba1f200d38bc78c946af9f00d189457ebb4491900d1db4ee6a2deecb00cf895a9e433dcbc00cf89a0b18c531ea00cb5a844d80d07c300c797ffa3e2af70b00c14fcaa5fe67fd2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨441,85782,0xd32f423134c959500d1489037eeb4adb00d1bfb1cd59dce7900cfd2a49e156311300d124b2651b3b3fa00cf11a4c56c2c1cc00cf40704c416c85600cbdc8f6dc4fc54400cbc8f4247b9f7db00c722dab0e34712f00c3c7d3f31c8a85d00bd12b72cf9d99c5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,89626,0xcb3eed8fb26853200cb489c73e64ea0200cb4ef88488dd64b00c799f1cd425044400c7dd554778a352500c901dd77c3306fc76bfc3147b2a18b9a00c30f0dceca4771700c3691705d7387d400d325576cd02830600cdd1b74cdd3a73500d198d8991777c8d00cd3920495a52d3f00cfef60d2f5f316900cb534db51d73dee00cde646be539a57900c90e0c3dd81d7f800cb20264b22f0c8400c3a03155916667300c1e600693f89d9a00b98c6a65ee0359500cb3fb6746bacb4100cb4965589f9301200cb4fc1694221c5c00c79b65b18cb72d700c7dec92bc30a3b800c9029769e863e4676bfcbbd741d3c1b800c31078cdb3923e900c36a8204c0834a700d17b3eb3ff20fba00cdd2aed765a116b00d109e9b6f63fd0a00cd39c93ba33f6e600cf43e1b2bb62eb400cb541699d6b83fd00cd413e3f043dc8200c90ec62ffd50f4100c985f08a9d74af600c3a19c547ab134600c1452e7d6e8dff200b9906ff4ae4d8a4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨417,92490,0xc78047fc900c5e300c78b59b4159f9950000000000000000000c3ff0bb68ca7db300c5266ea66e0a0a50000000000000000000bd7aa1d040b699c00bf72fe4c9058c8000cf7944f43b78faa00cb27ac41bfdc3f600cdfda665ba0fe6c00c980e7006521c6500cd2b47e300843a000c7930dcf892a64a00cb227e1fa2697e000c5405b889afc71a00c774f4ccaa197f000c105d6654bd0fe400bf4fa32bd13f29700b70568b2fdd5eaf0000000000000000000c781f1310feb08100c78d078dde906e70000000000000000000c500abc38c0cc0800c527a376fd2f5f70000000000000000000bd79535ba88d9c700bf741ce151da9e200cde8d6041fe951c00cb28e95ce581a0400cd4c400a887952900c98282703c417e600cb87fca64d1532500c794bed392ab72700c97f8b73bd92af600c54199ced7e551400c5f3037359b06e100c10687e673b917b00bdc4504ede3183800b5f42847a318008⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨460,93732,0xc3d602a69937ed5000000000000000000000000000000000000c152e1d914cea1f000000000000000000000000000000000000bb42080f817759900cbcbcdf9b890a6800c76660a1716873100cb33051671aca0c00c5cd999f5a2e28600c965d0d9826ae9400c3e07639f93fba800c75c1540a3efac300c17bd101008d42c00c3c702244f9167600bd1959cbc653f7b00bb9abda361a251b00b32a79cb00d67ac000000000000000000000000000000000000c3e1ba5ea547b52000000000000000000000000000000000000c15cf97f3540a37000000000000000000000000000000000000bb5413a2b0b4aea00cf05cfb424bb3d100c76e9e5cbd9658300cd5da1e337239e900c5d83ab82adfb0000cb977a7e32cccfe00c3ec367d699514e00c98c6513c4b088200c186024ebf7a30000c703149434de46e00bd234fd51aeed5000bdd3bfc576c761000b325450540fdc48⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨977,94197,0xcb394efcc7098f700c3be9b864e45e8f00c9a03ba2d0a969000c31e8177836a6cb00c7e176cd571b44e00c1288e0c9a054ca00c5cca52cad5ce5a00bdc6e99d547ed7600c31eddecd7ab16900b92721d059c80ac00bb0388f4ad0be3600af56f21e82c93f6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨589,100030,0xbd74b485406ad4a00bd80ad82039dfa100bd888a80ff4c3e500b9c20e6742b1d1200bb04257fa0a86b200bb18280c0b3501100b32b2a2aee1bfd600b53108527fd49fc00b5907f2ed6a67fe00c5f3dea3bc461fa00c155c1f9e802bb900c53846ee223b20e00bf9b3d2f02f401900c35288da4389e3b00bd8de5f1d1c979500c12d9c5bc389adb00bb24daa1f494be600bd58f1d998eb40900b5caebf8175355200b556b0cd00b187600abfa8974635004d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨314,101157,0xb9c71454be7706a00b9d443ff326232a0000000000000000000b723cbc231919e300b74d435bf431b9a0000000000000000000afce7a49471c4b500b1a54ab20f8d1f300c333810b45ac5e700bd9c9cbb5269c8f00c17caa1d90afb3100bbecc1da1af510b00bf9bd79a122f6c200b9dd7325562e71b00bd761b83c8834e100b768dd1ecc6d2df00b9d183cc84b317900b325406b9821def00b1c12238df3df1f00a9307ee6a661f18⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨371,101311,0xb71ef04efb4da32000000000000000000000000000000000000b38e0cd5133eb3f000000000000000000000000000000000000ad809541ec3f72e00bf78ec10afb7b8500b9f59efa183774700bdd2ce1881a4e3100b92c293743c352d00bbfbbdfb5b4689a00b7252483323e0d500b9d20a285d9104500b3baaa82b49a82a00b724d98f8c7a72600af414d8f0a59aba00af0b9a12dcb151f00a54f4ac81f45392⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨451,101522,0xbbd513a8b8c5ad100b7351695003c39f00bb21a4637104c9500b570aec98c0019d00b939283c591ce0200b364a6531f997c400b71a174a338352100b1012e11fb7026800b34f25e437684a500ab3887eb115f20900ab2a9646e62536000a146a63dd7ebeaa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102643,0xaf8b233f665e50500af97c213b685ad200afa00bfe4993b6900abd0ab25f6f9d2300ad0cb37c86b593200ad216c25be4c6f876a51d4b1a595e1f600a72d8c2a081e4be00a78e4b2e8bec86c00b92514a6e7224f100b37c585f7e5458000b764f50b70e566900b1be56a35a9cc9800b5799200398b86a00afa5b1a4037df1100b348374202209ca00ad2e924b8b22c3300af6cd1ef3d5e92900a7c980cd807e31e00a75aa26d4a75ab4009dd97ad5ab95797⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,103559,0xabe191a2554a50900abef855df063ff30000000000000000000a92c8c0313684b200a9576ec4d020c670000000000000000000a1d51d02af87d9d00a3a4073c965030b00b564cb94044d10c00afc9ee115b91a4c00b3af7620557ee0300af0b1735c51659c00b1c7d3ddb49805800abf93cdf5b4126300af93dc73f1fd70800a973fab0721469800abe87ac5b009fc300a52503ba13627de00a3d19ee41262495009b2fc22d1809d01⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨342,103659,0xa92f3359dec5fb8000000000000000000000000000000000000a59a3ebbe4889b80000000000000000000000000000000000009f89fccddc8556a00b1b3fcaa039ffb000ad15cb0770cdc2700b107d875adb0b1c00ab44d83b092c41200af185293c11953300a935c3eadd227f700abf6497afbc7bc500a5c8531bd4eb5dd00a933d71f6944f9700a143bbc145c7e5900a119f49d7c4415f009755c6d1dca91be⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨408,103817,0xaf0ec0c8445e23400a955fe468f3807e00ad470129636e6de00a78eeb31175a57400ab59bd20a5d9a0000a5796017720dc2300a930a43153a139a00a30a67f71162ded00a562fddd512019c009d438cbaa4debfe009d41e072d06930200935ab8f0083265d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨268,104832,0xa1a575893532b3c00a1b2d01d90c348900a1bb95573ac9dfc009dea8c7542c5278009f1af220bf35933009f306917061e2ea76973544b4f3193d300993fa14f600f32d0099a3c9879843b2100ab5287e8219763d00a5a5c40db08a12d00a993e2191d375ba00a3e4e745a71955400a7a2d5b12a66e1100a1c18eff67167e600a565cc5d42f01ee009f3e07feec5d97000a18a6173c4c4d300099e1158eb5b7662009984de9d968515b0091044ab7cdb7ed4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨247,105562,0x9f03f479dca01d4009f0b6010e1b98f900000000000000000009b42c032eda0681009b6f8b53b7d542300000000000000000009503b1bdc3486bf0095c70e6ff54bdaf00a79dc60da347c5000a1feb6fd067e7d500a5eb3a550d1264300a12490c65d22cd900a3fe5751b8562d3009f108adeb40832b00a1bdff408f1f9de009b8d5963f8ad65f009f0c17b126bc58e00973a28406bcb46700970ac2473d0b69e008d55917cafbec58⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨307,105463,0x9b4bedf673c9abf00000000000000000000000000000000000097bf6922b692eff00000000000000000000000000000000000091bb1f2ddb411d500a3fd992aec3304d009f38be64e5899bc00a32f5e39926c8b3009d67f68f82490dc00a13db304238a704009b52f90645259eb009f1972584552b250097effd4f27789e7009b57b551541f28d0093643fdee0c7bcd00934b07eb51f7da2008988e3447fee1d0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105459,0xa13fad140fdf5bc009b857c9593dc4b6009f7c67235d13fc30099bfebd22edb50d009d8d2c2b21be9730097a3557a406a4c0009b5adf4652bd1350095272f91e8bab630097945e6c51f62f6008f6f3ee5a5d4d2b008f7f414d9d4bf1100857a63ae0105185⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106050,0x93cb4697d9e50ff0093d97b4bd3e3d200093e2f63fbcff51b009108fc5258cb2350091313ed9aef3b9500914801580ddf7e80087cc47522c951c5008b46a96e1da829e008bb0ac57e358b32009d82f0badf93fb10097d598c6da38bba009bc7b015f21f61200970a86f075798310099d32ac140af3e20093e93d73ff96e6c00978ad5c7076471c0091564f030de7d530093adaeef0e220bb008bf3e91302e0cce008b0a6f3ab8dbe2c007dac036013955e0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106643,0x91043329b9b455900910c15eb0dd027100000000000000000008d315f5d0fa57d0008d61041015511f0000000000000000000083926549e5658b80087550b8297591590099b61cd9128d59f009508e7f71691a86009900a875f31092200932b5a0f255195b0097067046d63e54f0091117f4d908e19b0093c00e2d573f048008d803ef18af6d8d008ffc561663d2964008905b3edbef19460083360823f4a12a200770a6fe955339df⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106885,0x8d27866b54b34640000000000000000000000000000000000008964814fd41c34c0000000000000000000000000000000000007f94380e7ccc2620095eb23e07c499f0009128aa0dad16aa200951eddfe33686e8008f4e23ec7008423009323cf7c5d0a3c2008d2e8c81d941d14008feb5de56616554008995e3f01068625008d089876d5d154d00838eb6ef50cb0a4007b007cd972ad1ee00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107768,0x930ed57e4eee607008d460ebcdc6d8430091389a3cbdbadb9008b69a9e3b5a8440008f3627ab5c53c5200893b40429e800c5008becd415044d6ca008574f38f11fbd7f0087bf5db5c17fa9b007bd5c6a994ce1230000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110247,0x850732df87ecbda008515c647862edeb00851e070381cead5007f7b82b425d8560007ffa948776936a400811c91c93bd47d80073223cc88b97675007762eab25ecd6960077e5df223700151008f1ccbbab043cd300895395085da16cc008d3ec0ffb851c4600876a8190c0c2471008b2a323f4ac8567008523a69686fb82b0087a6126a0d4a4b6008130548d6910e2800830d55d2efdf715007919a5486ae57550000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113610,0x7fcd98a2a198375007fe6667178477f200000000000000000007b2ee5818ce7834007ba3f6c297ba99500000000000000000006db53d000937b8e00736dfaa64a1312d008b12d1b0add685e0085437b38d219cae0089295d7118e40a100834c47b7a7edb8b008709e486c3090a2007ff6d6b20e349ec008368ae62ad4a7ff007bec0a63fc98265007df010c4311eb3d0075226c972324fd50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116310,0x7b91b8ad604ea92000000000000000000000000000000000000771daad65703ae500000000000000000000000000000000000069c2ddd015967410085ee7671a1ae1e70081200a8b17c2a6a008504fece745ea70007f200011250c0530081c5444cddb55b0007ba3c94626d5a5f007f2c85a2d5c530e00778277fba9c039e0079b5cdf71838f01006fb5850549ea0730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118301,0x81a7b99c79fab56007be9fc2eecb8725007fb7191d779561e0079dfc7240ec9648007d739d5353c3a0f007750f9b4feadfd40079da1f85c606bc300730ce3daeb4cba8007549eeaace714f300670d801050272580000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1448946689048134538866508100559215016287197152576761997311867276

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
