import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,31⟩
def factors := Factors.ofNum 4932 8418 5500

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨282,65538,0xd5ca2ef7b23781500d5caed5b26a39ae0000000000000000000d72808210454c5000d72a9c2d094b7e20000000000000000000d746b14aca6ed9800d75a812047351c900d90af3f513a056d00d503747c52d479200d9645077c0b762200d55a719cf474ff300d9daf9ecfaeeb8b00d5cb6f1103d9be000db3b88dbf0c305200d72c3f049ee952300db9a8c7f585cb2f00d766a121734eacc00dbaf4d59dccf7f000d1726fcf1e58c760000000000000000000d7d12bb1e294c2600d7d1ef55f5671770000000000000000000d92c59157363bc800d92eff570d3d8410000000000000000000d94a763be24de6300d95ed1fd32d561700d72b481e8481b9300d707923bd68734a00d78f6e3314b49d900d75fda92aadaf2500d90a1c0f4857ff700d7d2749fe70788f00d961148f21b051b00d930adbcb56c02e00d9c84c7c0d7f78400d96b47a0673666200d9bf708ab06492700d3438f9914fdfa9⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨366,65538,0xd726796a91252dd000000000000000000000000000000000000d7048ba71c632cc000000000000000000000000000000000000d3dc2b92a5e76a800db2691162c9182800d70eb5f140a882300db3f9440713bba900d723b8c8bf67d6f00db4cb96236de8cb00d72769dda45647700db3ffed29d663c700d708c5f85874c0800d9eb718a2bab1f000d5180dd0a61fbb300d5a5f166cb15c2e00cdb7ab616ca643c000000000000000000000000000000000000d92aee8d14a749f000000000000000000000000000000000000d90831fd1f8bfa2000000000000000000000000000000000000d5de4da23524a3200d94e3d4d6871fa100d913034dd6a01e800d96b2121ed6e2e400d92849901ea521e00d97aaef8df494a500d92be5a2548fee500d96d2207e10abd900d90c8a2a3955c9f00d917facf771bb2000d71a47402179be600d3c87f420220ca100cfaf3f58d07a412⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨387,69295,0xd959b083d592b3700d90d261fd0a8c3100d93f38a83e0530300d7e7b2c096424ce00d911921e87d775600d78aa70b4bedfa900d79f2c5016a44c500d707c5b5d8da0be00d5d4712db71bc8100d381ace82f1516600d1036a01caf7ea000cb40f9317b5a8e3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,76793,0xd565923eef7850500d56c8dca80f10d400d57123ccb16359f00d35976ef361254700d37ec37d4fabfa500d39404203bbfd6e00cbf6f980a1ddd7e00cf59b680a82995b00cfd119f91a672bd00db894664867761c00d74b728dd0e630f00db4406f3db0183a00d70b14a1756663900d9e55d7f48fbd9c00d57443a4cc7b6bf00d939bf1f7e744c300d3a1808f062db2700d7210c2ba7b9eba00d10d1589229a3bf00cf7af5ee11dcb2c00c7133a525f2611300d565ba4d2229f9100d56cb5d8b3a2b6000d5714bdae41502b00d359a9fcb46d17200d37ef68ace06bd300d394372dba1a99a00cbf8681d412b9a500cf5a1227cffd06500cfd175a0423a9c800d9c5ded3c76eb6900d74b93106f7d6ce00d9777edeb6df09c00d70b2f5d6467e1900d91a2f7d1938b0d00d5746bb2ff2d14c00d76ecb53b58d57d00d3a1b39c848875400d553ee39119d10e00d10d435cb683f4600cda3f3124222b6200c714202db989da6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨497,82070,0xd32124cf1a3ca8f00d3269c2e49bc2860000000000000000000d1048eca2a7617d00d11ed8b000d106e0000000000000000000c9985e444be37a900cbc1a2a2561fad200d97b196a3080b5400d537a0e51e427f100d923a4911ac18a400d3d3773357b874c00d7945508ffd253d00d32a648823c83c600d5e20bd96c34c8a00d1303635b72bf3200d3963d7cd91ef7500cd44c119936f64400cb8b9f5d7a4ad5900c351e0b444d6aba0000000000000000000d3214412a1ccda200d326bbe861a09a80000000000000000000d10478db3b287fc00d11ec4ccf6526220000000000000000000c9940a331583f9100cbbf94d4c7ea88900d7b7888ef33343b00d537da36d6de3cd00d753adaa890f9a700d3d3c3494dac3c100d5d873dc3e46a7100d32a8493028359400d51b18ecbea640800d130239f1e64f5c00d1dfb7d01056d3200cd43c2d64e4618900c9d1ad78d40612a00c32f47825ff68cd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨538,85575,0xcfaa357a44f7a8b000000000000000000000000000000000000cd72664ca8f51ab000000000000000000000000000000000000c75d85e513392f200d737e0496952e0d00d1f884944df24ac00d5cb36868a2358b00d1691e7bde13c5800d52dc4c47eda6dd00cfb0ef8e750fb6b00d3509a1ae5dff4100cd92876939b103a00cfff1b695c69b8200c94c79a68df38cd00c7e01a0401c1d8500bf5464f8cd03fe5000000000000000000000000000000000000cfa9e1970351801000000000000000000000000000000000000cd712552b9edaf1000000000000000000000000000000000000c7533dab6a6eaba00d56aa659552d4c500d1f8cb0833c21eb00d50c4fd6bb0b58900d1692b890d4860b00d361ddbf6ce0dad00cfb09c5864dd9fe00d18d097b8ccb94c00cd9146c9c522b7100cf2f877eeff967c00c947313e6c181e400c718680adc3008800bf2e82a17d8f280⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨542,88442,0xd30c50b79d60c6000cf6f5e4de4be00b00d17f13c82fd97a200cdf8a8cb1a35afc00cfe117ce8273e5f00cd1bb87be9801a900cdf6da2fce0a07100c9d6571902f980500cb5223de28483b500c5109aac7d5a07100c32f7b74562b8b100bb08c40faf94483⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨423,91359,0xc93cef535668aae00c946f980b8f895100c94d9185916af5d00c58abc41f3bc00500c5cd3e91cb2205900c5f323ee02bbd9960bdac1ad37f29ce200bffac8f3823768800c151c76f44beff500d134ff96f783ccd00cbe6e8a7548fdef00cfa638dc7e085d700cb40891b3305fb800cdf3b6468b6bd3a00c9520f8ec80f34100cbde17b9afb7c9500c7059808539dfba00c912d219dc7f51500c1856ca0181cbeb00bfc9b241afe8c2500b76ab08de37b5b400c93fb7834c63ccc00c949c1b0aef3b6e00c95059b5876617a00c58fc3ad222767200c5d245fcf98d6c700c5f82b59312740760bdc810a4ebcb87500c10221dd5d619a100c15684d2e104e5200d10c4d600258fa500cbea770dcb22d0d00cf70ee071de34a600cb42ec13b6d7ade00cdb6effd57b4c2e00c954d7bebe0a55f00cba864a7d6d0a6800c7081bbdead3af200c7f409c6c2bbcae00c18a2a03b462a4800bf9bcc19b4226e000b7780f1ef3a6535⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨496,93625,0xc57441e3608ca3000c57f6aa164e24af0000000000000000000c1e29e9d89c44dd00c31750ed2c3e5ed0000000000000000000bb56a433b265e0e00bd55d63f340d34800cd7bc45fba1758a00c9283766647db6c00cbfa8942bc9363b00c77c633ec8cbb2d00cb24e4f1e35ea9f00c5872ff4190335800c9176662dbea60600c330a6fd1c356f200c55eca2be744fb300bde4d0a6907cdcc00bd2a84808b0b91e00b3c7e742b8005dd0000000000000000000c584470164fb2e200c58f80378c089540000000000000000000c1ff2de40a90f4c00c325cc2baf5415f0000000000000000060bba1504f4dedad900bd75651195f252800d12210553d9aa4d00c932fd960cf8aa800cf82e3a6c11873400c78a94f22439f8500cdbf6bfbc163cb700c59750c2acf38b400cbaaced76410b7a00c33f42fb03b081600c90bee5ad87c68000bf02a21a84a227a00bfc803089c675c700b5016187464f280⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1083,94513,0xc1be53fe54cd673000000000000000000000000000000000000bf3b504e26abf57000000000000000000000000000000000000b91eb139e77be2000c9c09fa67a843ce00c55c8c78c3927d900c928e9ca9dd917500c3bca7de3b08f9900c75630e46a3863b00c1c8a038897b3e100c54882a4b173c2f00bf62e062747bb1100c1a5b05d194d64c00b9ff6091a7cece700b96435f062f064000afd539e49171a1a000000000000000000000000000000000000c1e3f7d86626066000000000000000000000000000000000000bf5f8664afb1634000000000000000000000000000000000000b97cc15d95725f100cd56a7f09fc3d0c00c574aa2427bd0c900cbc58fa313c070300c3dd21bf861561000cb055d07f64161d00c1ee8b3a3e04fc200c7f5d411b552e6000bf87f57f708c20300c542155c9bbb64d00bb2efac086f4bde00bd101252c311abe00b15061cf844a7b9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1180,94790,0xc99061ead8bb32500c1c39ad5d415ac200c90825ee5cb9c2800c1215f59f4d122900c72ec84fd0f9ab400bf2bedc02bdf71100c51e491fd5135d900bbd0f5e0eaeb03400c15da6e881e00a700b74378bb032402a00b91b786d952ca3000ad66a7fd1900790⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨643,108949,0xbd095c62d4b85af00bd12a007c7063ff00bd18b5a895de45000b92700271ca2f8500b956a9dd1a4a08600b971d23b6a2f74960b1635daa848e4b800b36f8fdf3cc06de00b3e821d8a632e3b00c5ce3954870c44100c123eb5e743d73a00c5097cf4d06ca5600bf4298efc6766f700c307c7797df2f5000bd1cdadc33ef5f600bfb0dbb2a4b3f5c00b9830df4adf034500bbcbd07eaca2b2200b518f60a2a7b9d300b38fa1214d48f6700a9f65073b08a142⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨274,107231,0xb9348673c4ac65700b93e3223ade56240000000000000000000b5702f873c1139600b5a7a17928511460000000000000000000af01a8b0401f51f00afe37944db443a000c1fc62deda7bcad00bd3e4c2fa60787700c128c5fe301426200bb661878059a34d00bf2dcf954e9c6d600b944f086f94328b00bd01d5d77ec1d8400b5cc8f9dff8a18500b92c0169a6c726c00b15866457d6d59d00afe00022748a2a900a71c9499f11a16d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨310,106063,0xb57582c73caef7d000000000000000000000000000000000000b1e3ec74289f3a1000000000000000000000000000000000000ab95feaec6ef96400bf21fe8813fdb2c00b96a68ed48d700900bd56bf33e24c2f000b79d6d676a2372300bb6264a2840ea3900b57e36962815da200b93427f9371725200b30f3b0865b769600b56a0094b12aebf00ad62ac77d461eb100ad134ba8fb353e600a3285ef3db2c85c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨410,105704,0xbb559e89237e47300b5a85c888cfe5aa00b99498457ce088200b3e4baeb3b24ab700b7a16135eaf8b8900b1bd09ac33d320100b56420a2bcfe0f900af2ba71ea00e49700b188178d55df6f800a93dcdff721a46b00a91698398d532f0009f0a9439c956d68⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨304,106708,0xadd412288ecaa2500ade3d1ae302356f00adee2978006516800a9faf059c17ed9900ab27d79ab5ec9dd00ab3ffc5248203da60a1f536ef429535b00a5236cb65e1f4c500a585cda81e2d6c600b796668d545a68500b1f1ed72ca28e8900b5db1f98471a76300b117e56784e1eaf00b3df2fc0903fa8f00adf53563a3901b900b18907716ed28b400ab4f4e6201ac18d00ad8f6718aa9e3f500a5c2030d602d4ad00a52be2c9f2d9476009b616e78376362e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨270,107700,0xab0f071c84f991c00ab1771965124ba80000000000000000000a73623a244efe4600a766b9cce476bc900000000000000000009f8d5e421abe05100a181d804ab0362200b3d763bdd59a0e400af1d912130c56fe00b31169d81ff6ff000ad3edce382884d800b1131849d37eb4200ab1d4f2cff8777200adcb82ce445211b00a7871c285d8519100a9fefd275152ed100a313e3a1525f71b00a17b8451ffb49cd0097ae25e525765d1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨287,107875,0xa74443f849f31ea000000000000000000000000000000000000a393d3f2e34e76b0000000000000000000000000000000000009d416817c07cdf900b111a1c083289cf00ab492941cc2baf300af3d7b118dc4a5000a9702cfb063944600ad41065db9695b100a74be0f156bda3b00ab0f22142ab4a9c00a3c67d07b5c72f300a7327c8feff1adb009f1d039f2441fc8009dc57acd70c85930093d264f708fd7a4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨378,108039,0xad415754bbd197300a77fa864716ccfc00ab7407027fe4e0a00a5ac05d3c570b4900a9763f1c51fc15600a37e732dc3f53eb00a73671236eb6ee3009ff2beb042f007f00a34b69c61e86ee00099fe6c789a243530099d1f6ec0eb4f88008faef4b16907383⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,109138,0x9f8f96de140cad8009f9d1f6aa5a4c54009fa602d555ebc2a009ba5cfefaa5fb0d009bec567f07482b2009d0a42de7cd9a0c6093a1c594006ecd50095dbd45c0061fbf00973ceadaddba91000a97af4d9a0f920800a3be7dcdb4ae1ad00a7b105b3e32397c00a1ea5b9a9ef1e1e00a5aa435723b1ac4009fac110f3dc242400a354d2373e00e02009d1702d39787a3e009f51669c348102000976d448647344d50095ffbfb84149799008d24052eebaef75⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨244,110040,0x9bcdcf4697ed3ba009bdc3686100708000000000000000000009902ce1525ca60e00992b3c84cd5fcf20000000000000000000914f2566cac3e1200933f1e58754176a00a5b41ec2f5a75ba009ffcac976c23ddd00a3ef23f4f31757e009f15e06512a87dc00a1e752e60e68cf9009be640a4a003817009f8e2742cf3df9f0099462f5f12f0f2f009bb1bf71792fb4e0093c51abc4dc3a370093475fbbe6c8c69008968b9cf87ed24c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,110054,0x99148f0bde5d8a40000000000000000000000000000000000009552cb74ffc8f5d0000000000000000000000000000000000008f1117263a0b83d00a1f7b7a51c89c86009d24052b0e916f600a11e7b29d40daa1009b4035f65e82af9009f1c070045c4c5b00991b0eb5af34fe2009bd6daae597452000957cfd19f16de830099060f3353100fa008fdbaa28df1feca008f8aabb24f59e3400858c16e3f6472fc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110048,0x9f271fef73ce9140099540b41c2bfd41009d4f8c8e4a785f60097749f775354df1009b4bbb2e21569f60095476d9f3e8486600990eed5a64cc1ce0091a59f307531c7200951e683119c7242008bb3a1784868cdc008b9a9c7dfd89c430081595b35ab6727c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110698,0x915c0dd6faf48d0009167257bf50b83100916e8c8528884cb008d751f168cbb9cf008daea02e01d7835008dcf225128aebbf008575beaa72d786c0087b5dd83f52db36008919cefdc6dd813009b58305f5efdbd800958ba061d15c3e0009983f38d4cdf1f10093acb37936d002f009779af84df5587f0091737378e8e4a1f00952b9fd1fa6b240008de390602e7fbf700912a60f01f3650a008941aff417e2ce70087a24f416ebca15007df43a6a4dc41b4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110969,0x8d87f6161d2bd37008d940a3abe3e5dc000000000000000000089b5c6c88eb4b700089f96aeb432fd54000000000000000000081b332523588ae100850299c89d0b50500977e1a008d2bb610091b6094950259bd0095adadb06932318008fda231bdda9d7d0093a39985528aaab008d9c55afd650b190091546d56e54a5eb008b12e2331cc837f008d6fde85a299b2b008573523823c5e6c00835ff8b113fffe900757aa270468e478⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110718,0x89b6e38b96b87c60000000000000000000000000000000000008702a9ab3b7097d0000000000000000000000000000000000007dd4426b28064d000939db1a304bc01f008dda1f4618e610e0091d2892a6483d3e008d019a3da379859008fc9bde9b32174d0089c18cb63c362c9008d75288c84d977a008725d2380952e9700898cc0777a0dbf2008136dd4537a4311007b2b2c1089f2a20006db7b1ab5122bf1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110916,0x8fbf9633e42d6d7008b00464ab51d1ba008df66d980d501530089149c22a8dc825008be6282eec705a70085d77500ca9970400897c683cec30d09008316eb41087eb58008561bdc043c36b5007b121834009f9ef0071bc19d64e8396900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112705,0x81962f3ecc348eb0081abfb8da04e3770081b8532444e2cdc007d39adddaef9272007d98b5edc186100007dc77f171606094007152aec2e95dcde00759e2873eda1d0600771b7c5320710c0008bd694c407d2a7200870b9eb84caf964008b0223a4ce632220085188bde96ae5070087dcc788407e4540081c0bc0569f8a6c008553ba2a2d22fbe007de50daf0c276bd007fe55f840359a4d007748a8211fceae10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115316,0x7d7766c4e806cef007d8a46d43d4730300000000000000000007917c52de3113e5007971d15ad2e273a00000000000000000006bfe386430c63200071ab111a7b8bb740087cee6caebe6394008304aeab15d46340085ef1eb8a26c836008109937654874800083bac1d2fb174e2007d96cac7957dc3500813460cb24b876a0079a94c825c6513d007be1352b3f8df0f007352e68c5189dad0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117211,0x795cf633972495b000000000000000000000000000000000000751e334687b9c4700000000000000000000000000000000000069070fc565f293e0083b0b251e5f7741007de3ea8613115520081c7427d5c36226007be47df20c40587007f900fe04bf097c00796b234e5a9b3c1007d143fb5618fbc200756e35214e183a20077c34ef5ccba976006dfe8c6ee9b08da0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118505,0x7f87b6c1062133e0079b3fcab26fcff7007d97272f0022ca70077ae88b5b5a6403007b5f6e2d3628f8400753a2352fcd46bb0077d57ae2483edec007119602da4bc2c600736224bbff64fe200653a7beeaab89160000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 56874777347773341759554080776339932858993958785201679871155933

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
