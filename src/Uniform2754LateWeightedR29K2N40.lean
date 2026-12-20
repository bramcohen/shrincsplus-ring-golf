import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,29⟩
def factors := Factors.ofNum 5109 9152 5740

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d51f6ed0d9a1c76000000000000000000000000000000000000d71f6ed0d9a1c76000000000000000000000000000000000000d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨394,65538,0xd7419756a688ae400d71bdfcb27ec41800d7ad3370531caa500d77af2cce523b1800d91de746619219700d7f646d39e0137c00d97b27bc5db6fda00d947db256793c2400d9e91c3df6f0c5500d985cab0dc5018c00d9da4c5452f281800d313704c71b66f6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨297,65538,0xd9385a6e526b04000d93a932f94c13b600d93c08ba52d295400d90250629418ac600d90de77b428a46400d9148217b0b52e600d32f1fd8441077b00d575e112afd2a5700d5ee8abfefec0c800dd3ec018d0aba7500d924d2430db17fc00dd5909f2d0f906e00d93abc457766a0900dd65acdb57a102700d93d07382ec592900dd54c2ae2a1e4ac00d918b2e4c91b71d00dbfcf60633e7fc300d71c31be98010b500d71d232cb9fa14200cd805065558e42d00d93915c30b51b7800d93b4e844da7eee00d93cc40f0bb948d00d9030491574863d00d90e9baa05b9fdc00d915364673e4e5e00d3336b144a8905800d57806b0b30eec400d5f0b05df32853500db89409c332d9ab00d9257345bd2bfab00dbaa4f35cfae29700d93b6df852b029000dbbab110335d8c500d93dc28ce7ac46200dba6f523999cacb00d91967138c4b29400db3bc099087dec100d71d448d999f2ed00d54ed45245eea1e00cd86086b2f0e86b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,69595,0xd78ed37a5053c2900d792dc86fa3f26f0000000000000000000d5e13f7f234124300d5fdb05137c50de0000000000000000000cff6518038926c900d1fac4ed30c742300dd42ca79f20f37400d919fd7e868a69100dd27592f40ac98300d7fb77d9f29c65000dbf39cf32d90c0500d795a11979a834b00db724bf5a9c61d800d708149a3776b4d00d98d7a3109351c400d364b1e6702b5d400d304a366711ce7e00c99bcc560b3c1cc0000000000000000000d7908be5f7bef0b00d794971d211c0640000000000000000000d5e2dfba8fe0d1500d5ff5efea5962060000000000000000000cfeeeee2d2d8b3200d1f7bce91a67a0000db924c27f287d6a00d91b3eb60574ec200db714b2ee7cad5900d7fdb9d03ebb9e200db3959803d5c31600d7975d29671686e00d9d2ab96525141e00d708f0863de12cb00d7f650457d95a6100d36361b2309ac7600d1411d0ecb96ad100c9730a17839a116⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨268,77431,0xd56d79cb06e3b90000000000000000000000000000000000000d3776b59778b39e000000000000000000000000000000000000cdb4f2dd621f97a00db9203c93a3feae00d7521b6583ce1fb00db484ba815052f600d70db557d624e8800d9e560c672c6a2c00d5716b42b683e8000d933332607ae66700d38ddec278a3da300d70c89ba6f6d08f00cf8258be9add9ed00cf2d6f1c12d476f00c59dad0f4103ad0000000000000000000000000000000000000d56e8ce8dbae5a1000000000000000000000000000000000000d3769667306d25a000000000000000000000000000000000000cda240e2f56e38100d9f8b0b917f8bd900d753fbe0319aa6c00d99def0f9c6c29b00d70efd9cef33d9700d9331e0a131f3c500d5728246d754bfe00d786fbb2ba1b13600d38d19961870fb600d557835c3887fc700cf790628e7037a800cd79f8a8387057100c573c1c0a1de70b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,83299,0xd7d3cd0326d0db200d53020ee755868f00d7637dec9df62aa00d3bdef98d281f3a00d5e0538400f6a3300d31009a376d063e00d51057f4c9e6cc200cff14be0135c12500d1938572a7bca6000cb499c17c29cc6100c97fbf4d4db30ec00c13f475d32a38d8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨467,87989,0xcf453182f8a7f7a00cf4ed1dacafd02100cf55245d5c652cf00cbaead9924755b800cbf4ffb911e6fef00cd0e888b4364db54ec3b73e5c5baf6e400c7218afbc9893e400c787937053f69ff00d71ae93475ea3e400d1c4a2efd887abf00d591f5ca765d54200d136a6977dc3f3b00d3f24106d9d32f400cf59730b73c885e00d1f63f71dd06a1500cd1b3f05a37c42800cf347c59d11822f00c7c6055ff159a7300c5e327ec073cb4a00bd72782ac6b510a00cf47fb30c1bd03d00cf519b8894120e100cf57ee0b257a39100cbb40ec2ebacdb600cbfa60e2d91e7ec00cd11392027009b44ec3d992539e7c00900c7272f648b782de00c78d37d915e58fc00d7035f79b32627b00d1c7daa244b1fd900d572b8b14b5d2ed00d138ea765bc32d400d3cdde5992f124800cf5c3cb93cdd91f00d1d6322df0af91900cd1def9a871802900cf27366feb0f3fa00c7cba9c8b34897000c5c56f7cff0a86300bd82e82cff317d6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨538,91391,0xcb8a2e675814f8200cb955fa96959cc40000000000000000000c90957fb59be6eb00c9320fe8a6ba6730000000000000000000c150f31eff7b6c700c372fea1827f7a700d375de816f2fab400cf268879f20376f00d1ff4690791473100cd8478a3165c2bf00d1307ccd1290c8600cb9d29039f8919600cf2bf7bd765994000c94d306f69cd66a00cb85f86ee6e72ad00c50e5949f8bef1000c321e10244fe54f00b9a86fc8f491ae80000000000000000000cb9134f945590e800cb9c76bc4dba9f30000000000000000000c90fb5459ee6e8c00c938a4671fc7c630000000000000000000c16f3865c6cfd3700c38170407e7967a00d357aeee3f94df600cf2af28637e864e00d1d8e3c4f8a623000cd8a8a6e6d7948f00d11ae10e2e7099700cba44b54f4b1d3200cf18dc831d7f59900c953e7f5acdc16600cb71c245b42733b00c5161a3dd3a3ebb00c312c200f6e276700b9b96f5775df8d9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨576,93080,0xc7ddf14f32e194b000000000000000000000000000000000000c5562bdec538ad8000000000000000000000000000000000000bf11b378023e26200cfcc8851e218d9700cb6814fbdaf50de00cf358919585364000c9d2ee325dd865a00cd6aed4444eb9ac00c7e899580ea324900cb61f40362e7b4900c580e76f15277fa00c7c8f84931ab53c00c10afaae286d79a00bf496761855441d00b5b0e9a008e71e5000000000000000000000000000000000000c7eb6fa4be7650a000000000000000000000000000000000000c56280d6719cbac000000000000000000000000000000000000bf2b74aa336eb2000cfa7e675e38897e00cb70b2bbf783d8100cf1ea4e8ff2b92f00c9dead5dcdf1f0d00cd5170ac08ee30600c7f63a92038ce1700cb4b6442e7da0f200c58db6ec1e9566500c7b06fb7dbdb29d00c118e49e402740100bf39d23be7ab76d00b5c98fea22c7d23⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨789,94029,0xcfbbca5c0db5fab00c7c1f259ad69b2e00cf26f19117dd02a00c720cc009fc0fef00cd541d196bc712f00c529522ecc92d3900cb4183ef3bc28f400c1bc9a162575ce800c77f76c56f5422400bbefaf1e4ad070000bf0a1b76f7d9a0500b1a74332c0c623e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1061,95050,0xc132df6dd97615200c13d64cf5acb32100c1444dbed956cd200bd6de27b6ed139a00bdacc1112109aa600bdd0938aae976794eb5b5d87fbef525400b7cda69e00c50b600b9338bf327637a900c950ca11da65d5700c50512baf16f6aa00c7b9d5cd274767000c349235de78c63000c5f2c3fa165989c00c14902e8d05dd2400c3c784f105dd83b00bde74ecbd42eef400bffacdb8af24ee800b962802f8a8a36400b7aa5420679a3cb00af4339f4edd736300c132df6dd97615200c13d64cf5acb32100c1444dbed956cd200bd6de27b6ed139a00bdacc1112109aa600bdd0938aae976794eb5b5d87fbef525400b7cda69e00c50b600b9338bf327637a900c950ca11da65d5700c50512baf16f6aa00c7b9d5cd274767000c349235de78c63000c5f2c3fa165989c00c14902e8d05dd2400c3c784f105dd83b00bde74ecbd42eef400bffacdb8af24ee800b962802f8a8a36400b7aa5420679a3cb00af4339f4edd7363⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨486,95851,0xbd5aa3c66862ee300bd65bff35e802180000000000000000000b9b40fb39d99e3900b9fb554935b85a80000000000000000000b32f5785b1bbf1400b52b036f871014300c57ab3b84357eda00c12481489174f9300c3ed20f797a4be800bf6e44f1add73d200c3158bc219945ef00bd6d7ec6873c9ed00c10224c6fdccd6000bb156e8fc5ce0e300bd3c936d532257f00b5ad16c1156d11e00b3f2a85a0010eac00ab687501bb505330000000000000000000bd5aa3c66862ee300bd65bff35e802180000000000000000000b9b40fb39d99e3900b9fb554935b85a80000000000000000000b32f5785b1bbf1400b52b036f871014300c57ab3b84357eda00c12481489174f9300c3ed20f797a4be800bf6e44f1add73d200c3158bc219945ef00bd6d7ec6873c9ed00c10224c6fdccd6000bb156e8fc5ce0e300bd3c936d532257f00b5ad16c1156d11e00b3f2a85a0010eac00ab687501bb50533⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨558,95827,0xb993dbd52fbc36c000000000000000000000000000000000000b715d85cc396263000000000000000000000000000000000000afda7d063a889fe00c1a73de1499da1000bd46f03baa7bc0600c11421e1cfdb89f00bb9ad624273753100bf38f4c383bc03200b99dbbbef8679c800bd272d734d37d7f00b73a85981a240d000b971f1b804cba8300b1b0141f2bf272e00b112be47d7d56b500a76ac806487771f000000000000000000000000000000000000b993dbd52fbc36c000000000000000000000000000000000000b715d85cc396263000000000000000000000000000000000000afda7d063a889fe00c1a73de1499da1000bd46f03baa7bc0600c11421e1cfdb89f00bb9ad624273753100bf38f4c383bc03200b99dbbbef8679c800bd272d734d37d7f00b73a85981a240d000b971f1b804cba8300b1b0141f2bf272e00b112be47d7d56b500a76ac806487771f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨706,95672,0xbddbdc0802579d300b96fd5afe75e70400bd36c56237d2e8b00b7ce7d424996eb900bb5f7d70dd7e70700b5cefbb209a1f2d00b946853decdc9b800b34f3e22180146500b582840cefc182100ad6ee86c7e1ae1c00ad1169dbcb2b64700a3340c3101aebea⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨385,113449,0xb39e28aff25ded700b3ae0e21fe65cff00b3b87ed404862be00af921c30072dc8c00afdbdcf53ed962e00b102f17b4f9d46c4ea73fbe00577065100a99281c1061012400ab101676f54d3e600bda8bc1b7d93eaf00b9032cd6016712600bbd2782387d598000b7109ad9978492900b9b4a4e7376ddd800b3bf9bb7b97955f00b749a087bcaed2700b11046cdccddb9b00b32bb08ef65156200ab3b705f0ae462e00a96083baa5b184a009f85cfa9a3ea812⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,111436,0xafb5602dca762f900afc50470971b3270000000000000000000abc75f0f618dce400ad0c675bc8493300000000000000000000a3dd019b7d4955000a5fcc7278dd5d7c00b9a535d7db9d86600b500aa9d2c04a9a00b7d6fc2595f984f00b3132b5ad3a153b00b5c37e88d39ac5600afcff0ab1f9460a00b363bbbaca1aa6800ad2797ec4a6128900af6b0a642d5220c00a7743f6da2e996900a5a247019e3ee93009bc702146a721b3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,110180,0xabe5238d7c348d7000000000000000000000000000000000000a917fbba5f3bce8000000000000000000000000000000000000a174a0aa279996800b5b4c6b43aacede00b10984b7a111bb600b3eec20d07bc9ec00af20f5d286e4b7100b1e364b36ddfd9300abf23e433a76eb700af869d2e4294abd00a940ccc7823336600ab9cdb35922f58400a36944238c1ef8400a1dacacd2bb2d870097bfb99aa33161e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨368,109586,0xb1d53cbfbfdf9ff00ad1bb4411b0708b00b10b0d89aac7def00ab363c62e0c5c8000af05a2ac2e0e20a00a90b5b14211851400aba22a99dd3195000a548266bc67fe9b00a7a2ba32c0062aa009f1dd70e7868292009dd279acc15f40100937add0d47bbae8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,110283,0xa5030a0585eb9ca00a50c7ff3cb1973000a512b69b6ea1f2c009ffcb243186383300a12cc029393779900a14730ab959567f4e978f3df025eedde0099f8db0ad1f599f009b54e960c76a85600adffcc40485f5cb00a931e9051daf2a700ad20793656fc9ba00a74a6077d565d0300ab1544fbf9e937300a516f24f44eb6f000a7aa8ed2c87520900a157f7b9370171900a3845fd07ca8a11009b8b1080c43615e0099c4b154b0b13ba008fe8630c2f6842f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,111068,0xa117756f779c20500a1210ee1b84f69800000000000000000009d21eb36b94d5a7009d55439207d19fd0000000000000000000952fdecc52245e0009741554f1420a1600ab129cac269084000a544cf4cf4f3a2e00a933e0ba61dad1200a35d4c04d06a1d000a7281ec13b7af2d00a127c1af33a210600a3d22c86d69374f009d778bdb7fa912a009fd851cbaec2e030097d4c09b446782b009711f9895becd4a008d222256824e752⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨297,111081,0x9d3974d1b71c8fe000000000000000000000000000000000000996689bafd3647700000000000000000000000000000000000091de3bb481ed95500a72842c17d414f600a15c15e2bfad59500a54ccb15642f791009f77c0be836208e00a34298a39593048009d41ac2635d9c4100a1022c64ae01c6c00999a267a707471b009d0dfd6a45af6560093cae2ba60e7bfe00933a12882110aa000891e785aa410cee⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111065,0xa344afae61d0748009d7accd18e860b100a16ca7e4169baf9009b98cd95573fc18009f60b888c87d20200995c21ed2c17c66009d164878e2668a10095a69012b9b6dbc009913a8dc02b8be2008f703b37a8e031d008f2b3fad15de3e80083c7ec6af696de1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111719,0x9557a9855ddd4da00956374b99c4240100956b53970df0fbb00915650af77e7dd400918ff2a17aee3080091b087574ac7332008917ed6a2f55771008b601faf227c6e4008bca6b6f0211eff009f6209a02bc7c6e00999c0b632067d1c009d8a1466451744a0097b77aeb574234a009b76e19f9344c8c00957089e5932224600991dea378ab0d560091c50112633860a0095050447b32e86e008d06eb2e2ae84aa008b189fd8243c779008143298ef9e15b7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112052,0x917675384ae9eb3009182b5c15a1841f00000000000000000008d8c55e046b440d008dcdb6f2fcf9b24000000000000000000085a66deb8fca04b0087cb5364b602dbd009b783f539a949c50095b5569553d65aa0099a26e4eb59b39a0093d2c88898b3a7600979092e587e49b200918b236670121f400953ac8d0a0713d3008df8a5917dfbb8b00914209cef96d8b800894350667d24446008766ea9ac3dc583007d8ef9f346cb783⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111478,0x8d9d862d72f68a500000000000000000000000000000000000089dbc6ccb9d6e0500000000000000000000000000000000000083135210aff94ce00978b95065fe2f1f0091cc191c644d3810095ba71e6f4fce4f008feec47fd5b77260093ac29b77a74419008da7fed60c95713009156b061cc9d702008b0f3a8b093daab008d676b957bb2c5d00852cf5ccffbbf8100830e5f6702702e10073cb32bbd345b3e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111127,0x939bff4edf5f2a5008ddf40f323b5f7a0091cd887298b3b9d008d01ebf6b42c4c5008fbd312d411d3b50089b5b571d0badb8008d5ce3ae79d0ead008705097186e147c00894e5573ad0f279007f4cb385ae9b3d8007962f2172bbcc60006bb3fabc04e1a29⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112130,0x857d174572d78f7008591541fda9c42900859cc98a50423f300813acd39895e00a008193bd90a525ed70081bf86d88823b030075a2f245d3885f10079f8acba4623885007b5914ca1a55c9d008fa82c575d6a2890089eb837d098183b008dd44781e0a39990089036ae757337e4008bb4bd2822b5acb0085a4984f72b31f500893ec3a7a4415d40081db305455ac4550083f4dc60318e630007b8fe928c4f911a006fb08cd67dc6b9b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113839,0x816c11cef2620d000817db29558f414b00000000000000000007d2be5f4109fe12007d81f2bb6c152ab0000000000000000000713b9173cf7fc3600770433d08c43c4b008ba17874a503ebe0085e09e43b923b200089c5615834683870083f2329a43930fc00879ecff20a1e1540081896350e63519300852cf3810e802ec007db6fe70c42d73a008102b1a7e8446e000779c8962bed92690000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114936,0x7d60bf958763632000000000000000000000000000000000000793fd69d1d22a7c0000000000000000000000000000000000006d45676f46764dd00878e21a05a201ba0081c875e7a80008c0085ac6b4a186c970007fd4c37c29dc2c7008384b2179a14053007d6e3a3b4586034008119c1a2598678f00798e0359c375c58007bf4492af7fee3500733710e5297fb630000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115720,0x8374a2e750880fe007da9f8d10b7b3b000818dbc76e04400d007bb145fa744033a007f63c567476229300794acd7500ac66d007bf2e77d7281324007540fde8c7440bf0077903afb780275c0069850357fd7ad900000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30963200715627825289173033281710147194485348334736452407063272

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
