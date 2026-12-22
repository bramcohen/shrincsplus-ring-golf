import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,30⟩
def factors := Factors.ofNum 4294 5322 4478

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨64,65538,0xd5cd98b9b0173da000000000000000000000000000000000000d72c7cb18778f11000000000000000000000000000000000000d75d71755b4a19f00d90c825c92436b000d504f085f8b28e200d9666289163c75800d55c6bb55b4456e00d9ddc4f2606e47100d5ce1a6f8d4d60c00db3d7e175a5c91a00d72e1f891d16c5200db9d9746284a7b000d76991768763aa100dbb52c27f33400400d1a06c4f3151870000000000000000000000000000000000000d727d70080f2635000000000000000000000000000000000000d780eff4dfe709d000000000000000000000000000000000000d7be941a8f8eebe00d57ca0c51bc1af100d54eac34201fe8a00d5fbfcf50091fb000d5bec3dcd400d3a00d7527514f37e40400d7282b44f7389f000d7c138c60f3b11d00d783102a3cad3b800d922a2bbea82ec200d7ce5530157ba2d00d91f0a08e68a20200d1cc0832ddf6594⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,65538,0xd7a289955becc3a00d759a7de9d5459200d7c6db9ee5ee04500d7749b986fd382800d7dac62266fd1b500d7799aefc7b8d7600d7cae84efcfd87200d75333fcdbf90b100d762840540c1a4900d5695cfb5765c7600d337680f911f39900cf3274964a01597⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69207,0xd5e3a26813f88ff00d5ea50bcca6200000d5eeb408aca296c00d51f8763846bf0d00d53782f6800e5ae00d5452d355f1ce9200cf30d664f48759700d166858529aecdf00d1d662549f1c41b00db83bebc15c938900d753038d67d355c00db650e3b7cc00f800d7334a5d907db9700db3113f4a24bad700d5f1b15405bea1400d9cc9b62cbda5e900d54dd911d769ae000d904730c918100d00d30d6c25fee701000d328a6708e310d200c93041dfca97f4400d5e10cba0ac338100d5e7bb0ec12ca8300d5ec1e5aa36d3ee00d51d97315002b4200d53592c44ba51e100d5433d032ab3ac500cf28107282a122a00d162228bf0bbb2900d1d1ff5b662926400d918e8c6893f8ee00d75160e17d3072100d903784eef084e200d731c7eaa9292b300d7bcaf5af5e6d9e00d5ef1ba5fc8949600d75113e940b658800d54be8dfa30071400d57de68449c104800d30b3aa9626d73400cf921e38ca8024300c91f2a02aae1adf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨586,76579,0xd3d19b633ad46e800d3d8792d49e3e340000000000000000000d1dfe36c466d9a800d303780f5ab8c2f0000000000000000000cbb2178abb6cf0d00cdc9aeac77e1c1f00d9efb316779be9a00d5a21d62e1bb7a900d99a3ba4a4bbd8e00d552c110f68587200d935e969af943b900d3dd351199831ec00d797723159ef9ab00d3104c5606e058d00d581c3084168ebb00cf45bd476b7029b00cd99348af6bf59e00c561dcd25dbca570000000000000000000d3cbe7c20fad76a00d3d2bde58dd59c30000000000000000000d1d7fedffe1f91b00d1fee3caacb1e040000000000000000000cb930cefbecccc300cdb8cf79df4e28b00d7699a0c1e1f2da00d59dd18fba7cf3600d72c6fe653530ae00d54f18d2fe9d12b00d5c74f59f54b7a300d3d7749381d44be00d52cac7e220082500d30c398ce34fb5d00d31d9f81bc9aedb00cf3ce3d5ba5184000cb24766b06e20d200c523c9ebf3754e7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,81871,0xd178dff5b8a01d3000000000000000000000000000000000000cf61b917798ae21000000000000000000000000000000000000c964ef1a0369a4400d7e42604c978a2200d38e5e0a8e9594e00d775721dc3b4e5c00d32b82be5c9794d00d703077513652f900d17de80c5f67ff000d5325828f837f9800cf7bf293e2bb30500d1efc06ccde7a3200cb4ead3e7ba16bb00c9e2fe412fd981700c153d8115cf0072000000000000000000000000000000000000d1706882ae9de8e000000000000000000000000000000000000cf56b622d57619d000000000000000000000000000000000000c93f55b3ab635fd00d562ccdbc9d82c000d38762eb7b1330900d512ef89954702900d325cdbfb09f7fe00d37eb9dfd9cc42200d1756394cc862b200d1c737a3c4ecead00cf70adf22b25a9700cf727c8e01c8a5500cb39a6e8f5f1bc300c75c9593eb681e700c116c860c4d6b3f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨463,86131,0xd3232c3372a8a8400d136aef598fee8d00d1abb005ea3e4c300cfb6e52a773b3ea00d1158e293a7775400cdfe34a9338db7300cf2c705218994f000cbb527fa014413200cba29ac5a37d2a400c5f43b121eb162c00c379b8848aaaf2700bbb0e89a9346ceb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨321,90030,0xcb2298d2066010800cb2b9fc1063448100cb318d82536b3b800c76b63f5807ead600c7a93502093c87900c7cc6de7ab139e76cbf6ef3a76d388c500c1c92d26137711100c332035ed5c1eca00d310d47e6130da200cdb05a9957172c000d17a31fad554a9100cd20e29d1ea651300cfc66d6c8b7be4700cb35978ba33893e00cdb7f345e17215500c7e2c7b4577378700c9f863461175ecd00c36165dcd421b4400c182af9951c5b6e00b93027028e9c15300cb234ef259a2e4a00cb2c55e159771c400cb3243a2a6ae0fb00c76cb01d38d6d8500c7aa8129c194b2800c7cdba0f636bc976cbf765faa689d08400c1cb95cddfc044800c33337b2bbe686500d164351b65bbad200cdb13dad96a403e00cff0dec011e59d600cd217ceca393b8300cf2c1f12276c21a00cb364dabf67b68000cd25b6429891b5800c7e413dc0fcba3600c95999bc29773c700c3629a30ba464e000c105a19eb77429900b9335277b057939⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,92992,0xc755b4cfc8f7bf500c75fdebc4430ca00000000000000000000c3b874f17c886f900c3fed3894c73d9e0000000000000000000bd2c7fb9a9ecb1900bf3239d4c26cba700cf57e9b8892ed2000cb0cec4c1b9f79200cdcd89e7e0206c500c95b6c96aa779bd00cd0c4ba39ef2f0a00c766f21c564755400cb00547984cf6a400c516df7554b9a6900c73f68a19c181e600bfb4ac72db533ce00bf03dfcb8eb199c00b5857634b7b229d0000000000000000000c75737804bfcb3800c76165a2f6553bd0000000000000000000c3ba98adf7faddd00c50088f368459d50000000000000000000bd2d508cb1e200900bf337b34025ca5d00cdc20add77ff15600cb0e0b7b29a3ec200cd2febc1bf896e200c95ce13b255c87e00cb630272752db5000c7687be197acfb800c9560bc7d58edca00c518071702f437a00c5b077fcb92c7dc00bfb627f17a2299800bd61f135a58c68c00b57e32784c98584⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨452,94325,0xc397c6aa94e4542000000000000000000000000000000000000c11daee882d2b67000000000000000000000000000000000000b9f76159f3d4c8600cb99c35389bd4e300c73e864d991314800cb0f8b0bb2b1e7a00c596b9b9a96ef7500c938f1932454de500c3a13272df9535a00c72b87c8bb5530000c14225d7ad00a2900c37d1255cdedfdc00bbc7ff829e04f1a00bb3be5d8c9e563b00b1b7a5e75a12440000000000000000000000000000000000000c3a18f82e1a2525000000000000000000000000000000000000c12610674e0c7d9000000000000000000000000000000000000bb0b835fe6b747300cdd7165efa4a73100c74579249b9408e00cd382e8ae2e027800c59fa7686f542b100cb67c73a79b4d1c00c3ab030f167b83a00c9585b8af5de5fb00c14a9ed459675d500c5b61a24454fabd00bbd8daaebcf6bb700bd6b2caecb9c88200b1b59e408a828aa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1007,94844,0xcb131703c83114a00c3827623a98835300c96a88dbce38c6900c1eb5e8246551b800c79e7ee1d35b95200bff4fda2965127a00c586013eb7f4cf600bd76929aba51ec800c1d802bc0ab03ae00b7c88eeb9dfbf6900b982ff73bbbc75000ade4818ee49fe17⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,100975,0xbd34250410aa80800bd3e5b73e2b73e300bd45108a3cb014200b96769db92f761900b9a1a00044b617900b9c2cb09fcea4986cb1bf27f55eafc8c00b3cd779cf33611400b530d0a3d00706800c5ad7d4d0f9de3000c123f1768c337c300c50970bae34abf500bf5b1b223bf05e800c31b7eaf357917700bd49a2614c75fce00bfee8ca8df86c4600b9d7d725b12586500bd100fe9f5dfe7f00b55e274696e388d00b3f5c03552ab49900ab5ef03d163eb70⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨304,102109,0xb96d68d82a0f1a300b9786e6ed32b8610000000000000000000b5c4575a738439000b703fe56b095d860000000000000000000af522ebbfb5987f00b137c0927cdd93600c3008acd085549200bd565023653622600c13a304d69d803100bb93ebc3b8cebf400bf4ee37071444cd00b9801c8c150de9c00bd2a045abdf952b00b71a85e2dfceb4900b966a4a8929bdbe00b1b6d4f652ac7cb00b13e00b1474d7a900a79db74ca35744d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨361,102256,0xb5c0392fe5e0b35000000000000000000000000000000000000b32d62ed19d22ba000000000000000000000000000000000000ad121e4572aade900bf313513c942cba00b99408247457a2600bd760454c2e50ef00b7dddf9edc874c700bb90fd1bc97d4d900b5ca5bd4b6cd71e00b9691146eae65cc00b3512cf2907fb4000b5b8ae49be0529700add2f459f9aafad00ad70ddf79f3bd9f00a3ba2d28454d227⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102428,0xbb70c61924c2e0300b5e39f18cc14a3b00b9c2dae763bc64f00b51d397eb6686ce00b7e0d10573ef33700b30f3031834b29600b5a92899d64238800af7c90659d134d500b1ea4eac6ac1bb500a9b54a0c9b5935a00a98b4b63eac82f4009f9eef11aabc7f5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨314,103524,0xaf23a3c15bf011b00af2d3c6761d5c5100af3389dc3e283c000ab4c97530d61ed300ab8267bd55b28a100aba1115a5e55f696ca374fa48cfd9c2600a59b601d5368f6200a7115ee7455297100b7bfdb58c3b16bd00b3214217514b5e100b70e13ecb95195900b14fbec5826696a00b519cdf2f5e96a400af37d518f0a3d1000b1e0b17723167f300abb4866faac2bbc00af02503147cdf0600a73acb13d2b97e200a5bbb2de7e60798009d21a2f4176afd4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,104432,0xab5a0a523d58fe000ab647201a8027060000000000000000000a7a27d0c51907f700a7e10ceef9f52610000000000000000000a12e82303a7091400a31787fc3e5a78d00b509426ffb706cd00af52d56845de7e100b33db35707a5a6d00ad87063a229b90000b14b31b7e948cb800ab6bb1e656aff0000af2020c26152d9b00a9055c768ae014c00ab5231780ece68900a38aab99af0a2b300a3238ec431130fa00996cc055ac4b3c5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,104520,0xa7a8a3eea60d052000000000000000000000000000000000000a51716d663bf77c0000000000000000000000000000000000009df24585ffc4f5c00b13b5e10207b13600ab9006563262b7900af7a1beaf77255b00a9cedf140f9871900ad8c8735a447ea600a7b239baa80d71e00ab5d14e428faba300a538313bec3df0900a7a01e841f3decf009fa66163bee4f62009f5ea45ac9a207300959394d66dbba17⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104651,0xad7cd790f8cc23f00a7df18514e9b2e300abc7c495513a4fb00a714921f3fe37d000a9dbc55a704c3fa00a5016a95c6c2e9800a79bd826235d7ec00a161e2eb11ccab300a3d19fa16d429eb009b92bfee0cac01a009b7d67f0cdd2050009187fbfe3672429⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,105679,0xa116b9fc5f399c200a11fd5e0816607000a125d16579472e0009d39c36e5c5fdbc009d6bce1d93b34b7009d885178004b2b16c956857a352bc2d4009783efee06d46e10099004e3d9dd5ba900a9cf2bb134e1e7c00a51f5a4ef7425da00a911b6b8b5d1c8400a346e225f36d8a100a7180aa2b6e569900a129e4cf6f9b66b00a3d517cfdc4c12a009d9a69606687e00009ff2103eace4fe900992674d69a281de0097bb0f9058dd59d008f1b75b85a2ecd5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨241,106456,0x9d4de347d741746009d57ceed37b2344000000000000000000099907964d2f231d0099cb02a6ae24da90000000000000000000932aa8eb286113100950d39d7a0b302a00a7133bec4a0c03700a152397c79b851f00a54390d04e48e4d009f7f3cf3121b4b200a34b7c83c00f8f1009d5eb83935ad94300a11c0adb724ef130099f1fd405b2dae9009d4a6e46f89825c0095781fc97a2196e009529816f3c8a563008b6d2e9e5bb5593⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,106378,0x999e6882939718c000000000000000000000000000000000000970ec1dc62201940000000000000000000000000000000000008ff2f82fdfea88200a3491f8d3d29c13009d9238c334eb77c00a183f9f884bc6ac009bc9cea7b28b870009f90b236ed6a0930099a79c04e8be848009d5c56031f3440400972df4fbc58225d00999ce4e4898e27200919ce920ea235cd00916b3bd979d564700879bb1653ce5fd5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106352,0x9f908ff3b8025c00099e62b4f7681496009dd80e7ce0e55b600991488e318d7b1e009be63d54ec28a7a0095fceb13bac0f7e0099a0c4da696bd4100935c62e8c8f01950095d6db1339b929d008d96879b8d5e31f008d92d5e099cecd700837bcb23f6a4fe5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106943,0x930eb726deb625a00931755f77e94ca000931d16af22a01a1008f2e7a0d122bb4f008f5dfe18fb4d431008f78daaf388f0db0085e09d88ea087dd008962614166c17650089d7bb3333e227e009bd7ea4f7b1569f00971d45737756c3b009b1334081de95d00095404b1a683f4c20099164544bced781009320e5f6b36b96d0095cd159344d888f008f89bc48f3ccd640091e3c5bf12f89c3008b111495274026f008909a88cfcf25ef007b82b3bda91a50d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107535,0x8f2bd9ee4203662008f353e45f7a9b3500000000000000000008b551152fcdb4a7008b8c83c3142e5ab0000000000000000000819aab146ab165000856ec547be99e10009904e970879fab000933a52d1dc0bb4b00972ec8f291115db00915f60d3abb07aa0095317babba4816d008f3bb15e2dd761b0091fff99ac056fb9008bb0e19269d098e008f19f9f1a1d7db300871baa3de5161fc00811a004183a92190073be754a6a59285⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107733,0x8b4e3b294a5d36900000000000000000000000000000000000087894638afd64ee0000000000000000000000000000000000007d9ace935a3156f00951ded8c23ee0d9008f582badf11ae4300934b11e87a423cb008d7fd5a4492a26b00914cc9760d7279e008b567299322c8fa008f13e77c4f410350087c20fe3b571585008b22c0381f2c6c40081ac3afe31d3b070077adf4472df4c2e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108504,0x91351cfa525c79b008b72f64ba5c6650008f6220845239015008998137005eaf03008d5bed6b771dfc100875f671ffbc2342008b110699a14e68500839827302964a950085e7324e1ed010b0079dd6eb45aafd490000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110860,0x83217f158435cb2008331be64e201cef00833af168add3576007d9a22450f6321d007f12993d78d1f68007f34d490d03ad95007126f7bd00e514f007568b38341251ed0075edca54ca840f6008d3fdcc2440a3c700877c6037135bfda008b63d466345967a0085934deee3dd52000894a2ef5657ea82008341361177a31140085ce52e577b4ab6007f4a74d005ad0a6008120a20e5c3811f00771e3c63ebab0f50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114124,0x7df6b944b3089e1007f0915aa8e46a5500000000000000000007942377c5bcd0830079c1e62e6ed730c00000000000000000006bbc5d49099bb98007173f19ee74ce78008930cf1af35ad11008365f83994d017f0087482b612e7a89f00816da21cc22d7de00852366722d57852007f122d65fe3281f008187532cde806c2007b08408e7d2d869007d06e530318624a00732728530f68f540000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116785,0x79b128b51f73170000000000000000000000000000000000000752bffad77f9c0600000000000000000000000000000000000067ca36f56d1852200850f56b2797d707007f3b775b648874f00831d1dad4ed2577007d39baa43af6c6e007febbe46df946070079c5014110b3212007d428d60f92812a007599828ab6249440077cb838a6be674e006dbca67ac7e16cb0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118791,0x7fcc53f4ec08d4e007b09963030455cc007ddabd5a3de2ba300790296bd8b2eda3007b8ed47f75f16970075678282a65530c0077f713a35b18f1e0071184b210618a0f007357e820ffebec5006511e47f40153260000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 597473336301551388300418263739683877193165521524327036627335629

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
