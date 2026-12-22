import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,28⟩
def factors := Factors.ofNum 4265 5142 4425

private def p28 : Recipe := ⟨0,65537,0xcf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨38,65538,0xd714174d83d4bd200d714ce2b64cb29600d71546456909d2800d75341a8bfa7b7800d758f72a999cbda00d75c37e9cd41ddb00d72f115d60f7ddf00d75d1f0ea46894000d7761ded138781e00d94f28f7268d35a00d544e2c7b210d3d00d9b9bb27f7efceb00d5abced29b1dbca00db20c4df648474c00d71598187729dee00db7430d21ff8d7700d75e4858379a91c00dbcc09c5b4ecce000d7856a164b96f6100dbbaa1f49a95de100d1afa37a9d8383d00d710c3e3f7c3bc900d7117ac1d8ba28d00d711f2dbdcf8d2000d74ee5684812e9f00d7549aea2207f0100d757dba955ad10300d72974e5b1bc8ed00d7578296f52d44d00d7708175644c32b00d5cb4b755fe2ff900d541224d3c173e700d72eba7ea42fb4d00d5a6cb1ad8602df00d78bcc33c801eda00d71244aeeb18de600d7fdc06302a823f00d759ec17c005c4400d93900594ed044700d77fcd9e9c5ba6f00d9191d9b3fa68a600d177a1e60ccc318⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨60,65538,0xd752babaa5ec7ec00d75464c86ca9f3a0000000000000000000d72077403827ef300d72837ade9e62ca0000000000000000000d3a112efb766a0000d514da0f4c4b21400db610ad96c37b0200d74309bf767351f00db7998253fbfd7f00d756fadb8c6a74000db830c39f7a109900d75587d0ef5369200db6ea1746a3f77300d72d30512a829a800db17e95f38339ce00d543dbe8207e48700d718b8b8029959700cf6daf162376ba90000000000000000000d748b541be26b3800d74a5a636ed52f70000000000000000000d7152aac523525500d71cd4baa0845e00000000000000000000d36ebbb8a2876b100d3f5a272ac70a2b00d7e9d0e44db69b900d73b116e7b8f7bf00d9065664ca79c7000d74e029bf0ce5e900d90d5cbb2c160dd00d74b7a11747fad600d7ff9bf511fcad100d721bf2b7beda4b00d786115e1257e1100d5294bad6dd549f00d376ddace7f132300cd76110e321d2f4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨46,69895,0xd5cdc268814ff5b000000000000000000000000000000000000d533147fcd6f27b000000000000000000000000000000000000d19202312aeefc300db6a88df4c8189b00d73ca50f090814a00db4cb9308234e5b00d71e2da1626bfec00db1c7e993b3487800d5d0c21ef34f9c500d9b26f593f8cb8f00d53d3348f703ad500d7ff883d793213100d30332e68c78ef900d3ad5405af4e29300cb65f0e4243bf10000000000000000000000000000000000000d5ada07b0a85ff0000000000000000000000000000000000000d51315c1c49b95e000000000000000000000000000000000000d126b04ecfde5ba00d7fbb7333cffa3400d72d7083d3f063400d7d35c936d14e8900d70e66b43c5ff1300d790b58839f430a00d5b08b019e5f1a400d73313250d363bb00d51ce2ef1ac61d200d5697bb7e920e2100d1955ba1ee4556700d1207b686aa4d8e00c9879c598433fea⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,77229,0xd74b8f9767d2aca00d56a9fea17f37f400d71506ac7e1b74700d5229bd3d82bb3900d5a8915edbe123200d3923b389487e3700d51eb52841476e600d1bbca1c624c6e500d31f5e8d9f81ab000cdd90b10bceb72200cd3fff0b2b925d600c5a25fb08fa1ead⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨383,82652,0xd12b9774875715700d132b553f6ca29900d13761e1c5e4ed800cdf04fe763c758100cf17888a2f57dda00cf29696614e0d6a00c76c2bf96ffd9dc00c9c3e29c3e4459300cb2b28d77e044c900d79de9a82630e7f00d3533bda46eff5400d73b64ceb6a510600d1f71983bbc457600d5adf9d7cd72cf600d13a91160b7480a00d3f048f61f0ec0a00cf34c1b59754b2e00d1886a5a2acc29d00cb57f80acb35f0c00cb0b752c257bec600c1aa24acd34315d00d1297b6d0a0bd0a00d130994c797ee4b00d13545da4899a8b00cdeb98bff000dde00cf152cf67574a0800cf270dd25afd99900c75e3fc525b9eb300c9bcec8219227fe00cb27adca6b735fe00d525473f8730f3900d3512764537db1d00d3c11f948cf7e8a00d1f3f90381e02f300d3335715cd2680800d138750e8e293bc00d16528e7b235c6300cf326621dd7175d00cf1d4c04d4e049700cb547cfdb8a504000c76e895e334efa500c199e4c7e26dfd5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨440,86349,0xcdb4ad99de2381700cdbe5233ac043bc0000000000000000000cb67ced7580f82600cb90a23f4fff8e90000000000000000000c539055e331dd8600c73753dd58fc53800d54dfa8a3657fff00d10d1ec22cd440600d3e72d5fc8eda3200cf7d6ade73e8f5b00d33d0bee3077d0200cdc5028dfa63fe000d16083ba23a970e00cbabb0b7c2615a400cf145c7c5609bdd00c7b4875d399a00300c737d3ab838101b00bf0aa6242eeea710000000000000000000cdadad0f897ed7d00cdb7452c60da3310000000000000000000cb5fadb04401e2300cb8850b4a2629f30000000000000000000c51ef292345e7ad00c7293801e0f494400d1daba1d6feca3400d1099d8402c1ff600d15bfea4b987e0a00cf782cc2261d50e00cfc67d4195a34be00cdbded049d71b7800cdfc30fb93303e500cba340785abdf7700cb91073a0c2a92800c7a5c38926a3b2f00c3b478089b3dcb700bdbe7d7a7d3fed6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,88473,0xcb33e189f02e1ce000000000000000000000000000000000000c901b1077548b9e000000000000000000000000000000000000c312942b7fdf23200d1eccae46dc996f00cd89667edb0894000d15f000b3e90e1100cd0fffd743aea9e00cfbcc3ef05f9d2500cb393c78af994ed00cddf44c115d7af900c9197fce6e9df8a00cb6462e8d5aa4e200c3dec24ab93a32900c3843d1fa982e3000bb21087c96fb481000000000000000000000000000000000000cb2b111a681ee29000000000000000000000000000000000000c7eeb23999150af000000000000000000000000000000000000c1e4d5c411241b700cf5ed06f6cf789e00cd80b836b12684000cdf6530ec4b154600cd097592e7ed11d00cd3f551b6c37e5400cb305b6f4abff3e00cb5a14bcb25f76200c90ee194ed7479600c90323288de381e00c3baee35b8914cc00c110f375c712b7900b9cce31a6b0787a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨426,90160,0xcbea42989fc487f00cb072c017610fe100cb5832a6053fae200c9627298a25cf4700c9a975eb0d60aaa00c78619280e7153300c7b8cb5bbfeb49000c53ecd2426aae0c00c52dacd85ef3d0800bf899694aa2578000bd43aafefd6281700b5928bb007b3001⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92183,0xc3b773a5c662cf300c3c5417b551836100c3ce52672af8e9b00c1174ffa746703500c14464956c98e8400c15e14435f27a9c82b947716bd2ba4b200bb79cf34d2444a800bbf3a5bd0d1494b00cbb33896fdbcd3000c7558e11a394e2f00cb26ee0788ced4a00c5be25e5d22945d00c95ae755c5db6f500c3d47fa18f295a800c74c4f64ffee37500c16e60f41d9ded300c38928f0370054b00bd1f1b4d4765c9e00bb65bbfdd3baf4f00b32d0bf311a056b00c3c0b2d710dbeb500c3ce80ac9f9152400c3d79198757205d00c11fa8135d1dfd800c14cbcae554fe2600c1666c5c47dea3e82b978944d2f32ba000bb8a3f925871b4a00bd020b0d49a0ff600cdc4b334ce1d90600c75b9e2df0b303600cd32c646c64563100c5c62b9ec2445d000cb68d5f02fb5a7800c3ddbed2d9a276b00c959a7f5465580800c176b90d0654e7600c598f31d1cb5d0200bd27537c0a7c7ef00bd7419f29d63cf200b345a97771ba4f1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93759,0xc108ac8bf8ade5a00c1106360fd5b5e40000000000000000000bd629f45a0281c400bd97163b3471bb90000000000000000000b71810bb8f4f21f00b909d7f794e182300c90b860e62a5a8200c3a0fc824cf10e400c764d919395fdd400c30c046f277aa7a00c59e5a9685b838200c115c268f2e692700c3900ffd6e1f3ed00bdba07fbb46a8d100c1031fb1431bf9600b9722ff5ec38cc000b7f6f93df0cd79f00af87a4c135b33140000000000000000000c114da2342d5a6e00c11cac5725994900000000000000000000bd79c5f898d2c0f00bdaee82eac8f8100000000000000000000b75420b504abdcf00b927d6b7d6b726b00cb164488a68bdf600c3b096284c55f7400c9732df144b5bed00c3168aecc25e32300c7aefea9e14706000c1221e04d68367400c5a02121d3b36ff00bdd2469ac826be900c30d87cf1995f1000b991bb5e72a460f00bb0596383ad09d300afefc2c3b1878e1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨707,94163,0xbd4776a6b7d5a5f000000000000000000000000000000000000b9df200e266b531000000000000000000000000000000000000b3e541a93c6d13d00c54192fba08926d00bff45525a33d1f000c3abf192e8c142500bf41481ed4601d500c1f22cc92cd021400bd4eb2a2af9d98900bfe6a491943798e00bb0b6a9e6784e0e00bd42fab8079741d00b59af9a740eceb100b53b42b4bde396b00abb8c1aec177447000000000000000000000000000000000000bd60c136201ce51000000000000000000000000000000000000bb08ceea4c66cb4000000000000000000000000000000000000b5333951fe4eb8600c74e7d2acb93a8c00c1098e4ab90dddc00c5bd215e972a45500bf567ff1b50491900c5031752d0926e900bd68392f87c9b4600c1fa2fdd8cf374700bb257dbc9ed570f00bf4ff359bba54d000b5e130fa019ee1300b747ebfa9023e2b00ad2e0f9e1f4d584⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨792,94146,0xc391db2ff98223e00bd485a0416b17da00c30b63355d2ac6f00bba8e19ad3b6ce800c136b7e2abd3bb900b9bfc055e901cbf00bf2c3c78ed5843700b765348d343a03d00bb7e413e927d15d00b305c204a67428000b36ea108197713100a94917ca38125f7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨477,99069,0xb724fb930fe7d7600b72ded28297508c00b733cce39df9df000b376091a000139100b3acccfd028c0fb00b3cc01541a2d98d82ad10c646a7b8eb000af10b78065813f800af6516cbca7e53f00bf77eb76fde64e800bb0128eb08ff59700bddb69808003ea700b939ee24b2cd70100bd06cd61dc15ffd00b737cd5f30c256f00b9e3677f93c198f00b3dfce71595046d00b7268872ec2fb8b00af98b9be7ac47fb00af42e5d41916e6800a5ea388cfe08bfb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,99929,0xb376bc80c6a7f8800b380ec67baf60060000000000000000000affa771d09f745500b11e7e007572d160000000000000000000a9afb12f9c5f81e00ab81f9488292e0800bbe0ef3ee1f373f00b74410066b5cc4500bb2e0b6dcafbabf00b58989f3ea2283c00b94de5a7e8901bb00b388037ef6698e300b738c4bcf7b3c3e00b13499de27aaf5600b398965a0423d1000ad0a4a0e39a6c1700abae56b7fc409c400a3345e25055e118⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100042,0xafec73d7442aab4000000000000000000000000000000000000ad6430e985161f7000000000000000000000000000000000000a771ff5d8cfb9ca00b9347fb030d7f7400b39c54b92eef56700b783a5de1e67f8100b1f594ad4183aa700b5ae399ce34819500aff6673763ff7ad00b3957711d6f9dfe00ad88f3d661e85d100b108abf4051c94700a92d519b37c79e800a90efd1e973ca81009f5f3f04775d878⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,100368,0xb59134565bca5f600b1095af31cbcbb100b3f5f18f7600b3a00af412212dbca52200b314325d31aa4cb00ad3da8caaffe22a00affd538d7861ee900a9d9d641a4208bd00ad3989019fbd7bc00a534047e4e6373300a53a472b3ae57b1009b6a268ba4c1db7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,101600,0xa96e7b9248e314400a979b9319456ff800a9811b22371cab000a5bfbffdf66e5fa00a7016071454434c00a714772f4489d72829f2d18c19ed5c9400a134b1b9360660b00a1940b12385fb6400b30524c5182f81e00ad5405a8caa928500b141d65b687eb0200ab945aef4d9dd1900af5a23480bad6f800a98622bcb303b5700ad33f75dfdf83c500a7209422d08055500a964c032dd6754a00a1ce65cb8c4ba9800a1788bfe1d5302800991044ff1445c40⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨288,102577,0xa5cf3d1e62f01e900a5dc007852737170000000000000000000a32caf7070a7c0f00a354fb4dc168c1700000000000000000009bf9ca07ae32c1e009dbd1f52ae67ca500af4a64b627742df00a9a94751f624dba00ad940189911b43d00a7f65f4d35d888e00abb1aa3f413fc2e00a5e4e2afe9e595500a988d355dee3f2e00a36fc7b22eb45de00a5ed036ad2d24e6009f317270587733a009f05173a816bbd5009566d2140cd070a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨347,102710,0xa32df6f3812f5760000000000000000000000000000000000009fa765ce3a4a0e000000000000000000000000000000000000099b7dec64b7d1b400aba31144f43969a00a70bb16ca47945500ab00591e2cee26100a53cdcafd919d1f00a9149240fe551eb00a334261886687c100a5fa2bea977839b009fd3a00f65f253600a34119fa6397eda009b6036f0701031f009b4d69480565d320091a2cadea147fff⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102895,0xa90dbbf433982ae00a3557a399b0509600a74930720d8f04300a1930d2f7fcc1d100a5615225cb20a63009f84c584735393c00a33e137d44430ed009d1b854548c3b34009f808ca788803540097713d464386039009788849029c8c52008d9864bb5f650b1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103585,0x9bc6132d67ffd8c009bd33ed388322c2009bdc08e5319de650099178197777490800993e2cd2fdd835300995409109d1fbd6009172800e186571500938dfdafb41e0d90093f893ed9c62e1400a557ae732237b3c009fb1ed4a13409da00a39fa07d2490c41009dfa66a1ddc0adc00a1b787f7b0c6dde009be1daf6216b65c009f81bb1ad9f291f009961c607b48bd96009bbe7e93753199b00951e170d027b2530093ba2f17b1bbcd2008b335c773ba389d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103838,0x99148adb15bf19700991c2b6749bdcac000000000000000000095628f94bc34cd10095923a3ac240c7d00000000000000000008dd37ceb53d6ff2008fef5af31eb409600a19d6c558ecf2db009d044d0e5412341009ff2afadabbc8c6009b2f5b2648a5afa009f084cf6f72561500992165689afedb0009bd8f96ecd73e9b0095b16bd0622d865009924048dd6034e5009159a6a9c857f58008f96e6d17dfcfbd0083421b9e24508ba⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103678,0x95494b251c8c04200000000000000000000000000000000000091b6ac09dbcfd740000000000000000000000000000000000008b049631623eb49009de019111c4e50400992e1f638f9e6bb009d2210f1b66408e009760f2bfe95a243009b3411079c3d9f40095507491b428087009913389bc544baf0091ea6e87108d03b00954877da97fcbe9008d2f7a601a659ca0087cc905052609e7007bcd1a748e2d783⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104099,0x9b1515e8aa232d900955c1ef8b6ec95e00994c388eaaec55f009392736da5da87800975a3004141d4b30091745bce9e8e1f5009526a4fb301b531008de91b6c21762b200913083ffdbdb8bc008732dbc12f17be0007fac5af1b94175a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106107,0x8d5167d322ae7c4008d629f2c7ffc939008d6c5ea1119078b008922bc1268008760089760eb11ab2f1300899f1427eb53a38007d7b2ac52aa60fc0081cfaa14296c3f700833d5f40b20fd48009733e3719fa541c00917fbd288ccbb870095678f854b5cf80008fad4ebe92e82aa00936435e1eb585bd008d7302fb58c55a0009113552a55fa9ed0089b8fe799d484b7008bbcd3bb6b041bd00836ff15605383e00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108836,0x8944ac4c29e793e0089540396fc971b3000000000000000000085114e520c596b2008561926a170bda70000000000000000000791d9ace774e372007dde1dc024084d200933d399e5cb2e68008d87237d9059c6a0091683e748e73185008ba82142f490688008f58a96f227829c00895e31a7eeccc2e008d03dbc2a2971e80085930bfa73461570087c7aff88cea8b1007f7b6939b356dde0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110744,0x853979a0bb7dace00000000000000000000000000000000000081211a85b6da7c9000000000000000000000000000000000000752681b44bb7fe1008f35081946ee31700897a343594c85c1008d58e282f25c719008792af5b279e783008b44069eaf1ff57008545584632884d10087e3d934dda6a6b008169af119b805bf0083b5fa22aa6edc2007b1dc9d9b5289880000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112021,0x8b22fc277bb22310085625aa83370eb80089409e8c2ccc14f008373df76a261fa3008727879c8574ab700812419d52b6eb4e0083a97527be7a0c7007d20ef7fe035424007f5cf18c885f0e800716013714f807c10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6556466092547273504152376626522747051482304011986047284398146688

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
