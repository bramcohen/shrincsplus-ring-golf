import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,31⟩
def factors := Factors.ofNum 5476 10506 6188

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨688,65538,0xd5be28b3d8d580c00d5bee7174d419a50000000000000000000d71fc05d99db1b000d72254699ed1d420000000000000000000d73a88d8b8d068e00d74e58ae3596abf00d9040881e428fb600d3f98a0644fec2700d95b14182d8054200d551833e596012800d9ce8cdacf7c5d700d5bf68cd2a77bd800db32fe554112aab00d723f741346fa8300db8e11a40a3005500d75a78af61b03c200db9a2134d02c76e00cf97692c60d74ba0000000000000000000d91c195a2c8d09300d91c936fa2ac7a80000000000000000000d96e45a268d1a4c00d971942012ef4f10000000000000000000d98f90622282c6000d9a8f8dc9d17c9e00d76bd53434347d300d74219585c029ca00d7e595619fe135900d7adf96c885f39d00d9436c4af0669c700d91ce69c68cdb9700d9acb5735d7ae6000d973ad472e0048200db14026cdbf546300d9b885a81df652900db08668770414e400d1b625a4e5f68bc⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨855,65538,0xd712db029180d63000000000000000000000000000000000000d5dd7f8c562b2b4000000000000000000000000000000000000d3822c5a872ad6800db1602ff0412c0f00d5fec642c02eee200db2cbeb8f71eeeb00d7124a59f0f94bf00db3759dffd45b2d00d713c565b82418d00db27c979e760e7800d5e5be435d79da800d9b5104856e0cf900d3d3d1afdc49af100d3ac1832135621900cb5b2800661e5cd000000000000000000000000000000000000d95e0251ad0d30d000000000000000000000000000000000000d92fc78af2bcb23000000000000000000000000000000000000d5e7e5de3ff26b800d989bf8204f4e2c00d9457005ac3503c00d9aa94a1dba929500d95d6fb6d6b21cd00d9ba6795a6ec98000d95f2ee9f58a71300d9a57ea091ca9ea00d935110200043ec00d9372128c77efb000d7284d9b9fd645400d3202e1b3915f7e00cdac85bf3a5c2c9⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨544,69814,0xd986d021c25ac3f00d930331e23e21cd00d9653a223c8469800d9104dd17b255eb00d92ce12b991530600d7aed0a118be9e500d7ba0e7c0b21eed00d7122853941db3200d5ccc209a10ec3e00d3519a08fd859f000cf00cdd58e60ac700c90cbc7d8c910bd⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨430,77954,0xd56226a649331f000d569c5fd4d955af00d56ec792de5bab500d33878d1c9c5e9000d35f3d51c4a96da00d375542a0028fbb38cb3255c7c622fd600cf0a92e3bef95e500cf7314ae48c9e4100dba13513b59035300d75dbdb99c96aab00db51582d03d0c9000d713d5a2a3501b500d9eaba90c20693f00d57230b55df64a300d92e259480e4c2900d383588695020fc00d5f7a4490a10b1d00cfb30a394149f0800cd5f65e5d44924600c50ab897a2ac60100d5632cf5049cc9e00d56acc4c08ff05c00d56fcde199c556200d339ba43c28a71400d3607ec3bd6df5e00d376959bf8ed83f38cb3fd6e7d875c8000cf0c99335eafad800cf751afde88033300db2cc6bdda503c400d75e9681d3b5b7b00d9e8a1e1f74505300d7148760d7f7df600d964d176371a44500d5733704195ff5100d7ba517b91cf75b00d38499f88dc698100d5743b48e19a2fb00cfb51088e1003fb00cbf122c21c7f19600c50dfa7c92bd656⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨662,83728,0xd30409f232da12b00d309966fd1073540000000000000000000cfac762881e55f000cfdf5f9bb413ca90000000000000000000c7c37f354e2592400cb3b0282fcef85700d9722c95c4c2f4c00d52e014b73b8f0300d91610d95b79dc000d3b90761852a79d00d7746e0dd6ff30e00d30d6e8c27b0b3400d5a6461e82686be00d1008cf18abdbec00d346fd8b783a68900cbe32c961ed31b500c98582ab6fb19dd00c125231bd0331b80000000000000000000d305a005baf3dd600d30b2f8bc6a911a0000000000000000000cfafcdfe3802b0b00cfe2d136a42c31a0000000000000000000c7d4f68ec8ea4d400cb3f256e419258200d90c336fda5548900d52f92ae1e6026100d794f76fa274ecd00d3bb6d9db3e13c500d71032d62d5e7dd00d30f09b916f2a9e00d5367fffe950c8500d1024dec314ca0200d1e484a42615e6200cbe7b13631f784700c9205137e6adad100c127a0a2c85283e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨704,87406,0xcf5f431a0113158000000000000000000000000000000000000cd1939761909224000000000000000000000000000000000000c568da52de08b8500d716eab9cf8f20400d1bf79caca7371200d590a876907854a00d1379511b3836c900d3fcb17aadc3e5400cf65902eb80d85f00d30e51330eca21000cd36662edd1204200cf79a88894e1cc900c7adc4e26c630c500c5ab04e7d664b6b00bd02d50ff727f1a000000000000000000000000000000000000cf62a0375502005000000000000000000000000000000000000cd1c7d4d4652a0e000000000000000000000000000000000000c576013bdcc422d00d595636d74b1d0200d1c330982506ee400d524bd373ce116b00d13a4b31bc0315e00d37518451dbbcd600cf68f4e6484cf6900d18f2187e07ac7400cd39c90b493c71900cf1959f9ecdaa2b00c7b4e895ef76b3900c53fe24c3076bdf00bd0710378517a09⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨771,90292,0xd31339414341ace00cf2eaf757da014500d17f7d67643209d00cd9507a9687936100cfd0e11f22ec9f600cbb432a3f05731600cdccebf744ead2700c94ea1800239e5100cb16f0d3ab4132b00c31e13672b75fa700c127ad3473d7f9100b75e4e80f5e434a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨654,93318,0xc7b8dcb7a43ada400c7c84c28d8601cc00c7d26f5a909e14f00c3e4afefe26c81e00c521a99a439db5b00c53c9fc938d9a1200bb55152c2e29af900bde621df74c471100bf4b9f7959ebed500cfd8c6fc243a59400cb714db7ca5997a00cf3af1cc072550800c9d8524775dd3ad00cd66a5c854bc60c00c7d957713491e8a00cb423c07bbd266e00c54dbbaa043796900c73defa9ed732a800bf81d2081e407bc00bd428187c94660f00b3c020bb801619b00c7bc98721dda41200c7cc07e351ff83a00c7d62b150a3d7bd00c3eb0bddd1c3d7600c524d7913b4960800c53fcdc030854be38bb71cd5e2fe2f9900bdef9588da617e900bf50594e0cba74300cfdfbddf972b65a00cb73c67fd76be1800cf41c796e230bb900c9db9b00dd3bec700cd709b6b9606bd900c7dd132bae314f700cb4f55f8f88e25800c550e9a0fbe341500c75691615ebce3d00bf868bdcd10f02a00bd55f212a7ec9a400b3cbe3df58df847⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,95938,0xc3d1e2ede719b2300c3e1f8418909d9e0000000000000000000c1047821218e8a400c137769b941d4630000000000000000000b7fd65834a53caa00bb2b3614ee4449200cd0a0039c51a94f00c79acbe65b3ca4c00cb587d17190535e00c5fdca66b45b4a400c97c9bdba1c550300c3ed2f8a1224d2b00c751d868451896f00c1598e758387fcc00c36ff018f06a18500bbbcf2adbbdc54b00b989da9dc9c863c00b1047907a5145dd0000000000000000000c3e30cfdef9083200c3f3386b76679580000000000000000000c112b5abfa4183700c145f567f23351f0000000000000000038b94b23c11f7fa5900bb458adce10a03900cfda2386f924f1600c7a6ec83c917c4700cf33053c1de48cd00c706c51692dfcc600cd533647f66502300c3fe7ec2aef844300cb2d1986add4b2500c16836aa9b1ec6e00c747eb53ba040e200bbd82b860e7548500bd5f043eb05e00300b12a4f890098b07⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1307,97241,0xbff51b3028b2225000000000000000000000000000000000000bd33fc0b31f9d48000000000000000000000000000000000000b58ab8b51aaf0ce00c91cbf31fbc5c7400c3b53ed0b0c886d00c76c5629af58f7800c30c31b7153193a00c58efd9c288716000c1016ae6d872f9f00c36341232fa8cd500bd65d8b9b1d285e00bf9111611ffae2700b79f4675ad1c0af00b59f7b32e1f778e00abe890c055775d1000000000000000000000000000000000000c10c383422aaac3000000000000000000000000000000000000bd52f96ed585a70000000000000000000000000000000000000b71032b67a4e37900cbfb8d8cc816f8c00c3cdbf5f0aac2b600cb44b5aa96aea2500c31c41751c0d4d600c9639836b47ea4a00c1133c83d84af9b00c73c9d8583f1c9300bd85be6d012e11f00c365722537a870f00b7e3e720ed557b900b9724aa49133b6600ad550b7a1ac53c2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1515,97786,0xc90a6e98535a85f00bff2c92ecfedaf800c752f1de8ae735f00bf3249636f65d2800c57035a009006f400bd2744eb4f9e59200c3422036636c34700b993bf81c43cba800bf58c08e3b0435b00b3abcc9a3d75eb300b558c91695dd26e00a92e85f525114cf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨891,121382,0xbb2cfb83967570800bb39773fd23d3b000bb41aa1de8bfba200b70a75f5545a5b000b73d7b8b5456b6600b75a8ddb93f677238ad6ebd501a6d0aa00afe2fc0d0f9094c00b14a03d0a465fde00c587d7e6632013d00bfbc128ad0b4fd000c3919d7cf0a468c00bdb28f827e9107200c15bb6af5ed7fb600bb47400fac6872c00bde33d7f781a52d00b76d007ba4f2c9d00b9932b1be888ac600b1803104cf399bb00af7be0317d6e04600a5644a62cb6265c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,118142,0xb72ee6df148362e00b73a9fd1b69936c0000000000000000000b320b3a0c79c1dd00b358196ee7213110000000000000000000a9e06db5df6f3e300ad1f08536670ef200c16bf34912ba0fb00bb98b2d5b899c0900bf7f34c9e781d8000b99bad618f6da6f00bd57bce6e8a47ee00b742d1dd6e54e5100b9f90d849ee9d0200b37d1f63063411800b5db187a7f1b56300adb06f199ecda0500ab8945aca3d637400a17fb3e5c442408⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨312,116117,0xb341bc63ea8ca8e000000000000000000000000000000000000af545aaf0f85f12000000000000000000000000000000000000a7632f671e1c84e00bd62b39346554fe00b78ea4215921f5300bb7ca024df1349c00b59a3baac267e2e00b95e47f283a00b600b34b2a2cb556a6f00b7091c65f8002fd00af8ad06a332b9b300b301d1df63155d200a984926620765a500a7a21bb95e964b2009d573f53efdc653⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨346,115159,0xb969708cf65632700b394a35e7330eb100b786b866aa1b9f500b1a364d38339d0d00b569207b98314fa00af528b1f351e62300b30da88c288092400ab7c273a19848dc00ade9cd2f30ff11900a505b3ae0da154200a37cb6e3e20110a0097cf6f667917f6e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,115882,0xab34136a5cd538100ab400e39286397a00ab47ec6a37c235700a70cbfc33a41cde00a742814e5b9d22900a761227220d4333389d2696644299464009fb23155e5c509000a12a1ba7a697f1b00b5763738e97666000af9e63b3ecb108d00b39057ec3f31a2e00ada78f0086a603d00b169cb86642769900ab4d48ab91742f600af016d05a03150900a7749226e3d88b200a999040bc5f96c300a15bb0166d32ef4009f3a4dd8c2a6aed00952f921c802e68f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨253,116939,0xa736d5955f4ee6c00a7428756e714ac90000000000000000000a319d306fb77f1f00a3533ab88f4c832000000000000000000099abb34ce925980009d0559df5cd06b500b17b9588a2d61b400ab9fa55949326d700af92d17af2f6b7b00a9a5ae5af08149100ad6ab0116f2f02000a74ab25389066dc00ab069c96e1b9d8200a379a06c150f1bb00a5d2ea1889af40d009d89ade3489b449009b7101f0c82e6ce009159fb3501de971⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨280,117236,0xa3454cc31d88d290000000000000000000000000000000000009f46d481a64b8b90000000000000000000000000000000000009744cfeaade631e00ad800af4078debb00a7a18ae4f91654700ab9741609a3503a00a5a7f6d8e9c310200a9705e15c08bfb800a34ed7aee5b66cc00a70eabebb86d4d5009f7e619d859200800a1f589bdfa46fbc009964cc32347cd12009790eda09f97824008d3b8162c7652f0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨311,117394,0xa9887a51bd7061400a3a7a1e57c5af9200a79f891f539fe5600a1ad6c2d70128d600a5768c76f18ad2c009f50ce9508593c500a30f04865f45d30009b6b1951c0b7636009ddad8877cb96ee0093e474d718d38bb009370a420fdff4af0087af5ef1c3f02a1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨263,118475,0x9b2e8e71449493c009b3a79850d7cb33009b424d61499a015009700bea2bc3412d00973416d00cc5653009751582f788147b388d1aa7feed3e859008f96df615e914430091166b746f5ccb200a59201bccc38885009fad0accf557f6100a3a44fb2a9b3098009dac264728c97f600a17238a020a2612009b47a298bc75cde009f00242a594ac50009763e8ac3d9996c00998c6c24c06b4890091444f6c2c2381f008f346d634fa1734008522706154fc2a3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨212,119467,0x972fb11b0d1cd6c00973b3c2f8c751ec0000000000000000000930d8ffb88af8800093446578ea760b30000000000000000038899f77489afc98c008beec05cb102f2a00a1927f4d1b815c5009ba959978b9407d009fa1ff5674451480099a616f17d730d6009d6fe58e785a8d90097434c8f3b663dc009b0464fa49a229d00936912e01a0ac960095c5708d4d8a07f008d7253cd864dc71008b6e0872804089d00814e26b894da209⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨242,119539,0x933d57e98bdd9030000000000000000000000000000000000008f397f7ff141d5e000000000000000000000000000000000000873cdc4de78d0f3009d932920ad6483c0097a7c9548e2749a009ba3506288a12ea0095a5f754c0fa9fb009973e4424d98617009346b6a982737ec00970c27d79a2f206008f6e945bcbeac960091e8fa77c55b791008953ed9b2e40a8e00878f6deb06dc25a007d33df3d81521b7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119467,0x9999633cdf8a2f60093abf61bacfddb20097aa0134399cedf0091aa62baaff566a00957983fd7af0dc6008f48e381311922900930cf533b090a08008b5df5ab674427d008dd247830b36e7b0083d99300122073e0083654323662b0060077a8471b81df4b4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,120104,0x8b2c5e10725717b008b37825ff2720e6008b3ef1dd0b9bd4f008703f47962433cc008733af73d3685e300874eab17e796e5d007d3f86df03e9025007fb09e29d5e4e6200811ca94c7a5715800959edc5d1fa61d8008fb0b8752e955ee0093ac081d208f65e008daa2fc87dba5b1009174fe7377b115b008b43de69cc17a92008f001fc349ba2f000875fa035b944462008990446c0b881070081480376649c001007f2c291355afa74007526155e9fcf8bc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120426,0x87297b892c47296008734839805707aa00000000000000000008309f179ed7d92400833e4b2ab297b2c00000000000000000007945ff70f2a7c54007bdc4f51c9942730091948cc2d07fa6c008ba4cdb69625da8008fa0783bb831c5e00899e1220f3460c2008d6c4a73693096f00873c1ddad0812a8008b00bd209df6f01008360b888138b42f0085bf114d7ceacf3007d64c3d1c7c97c10079b0b56c83c4dab0069ea70f6e25545a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,120101,0x832b8b6c9f7e5840000000000000000000000000000000000007f21c27c0083240000000000000000000000000000000000000754fdb59c305058008d8582cb05ab40f0087951b9e45fb937008b927a920100bf0008590b749129890e008962c8f8c1ad08800833462a19e7d8ad0085fb030fdfc4729007f54b033ba6419f0081c22daa14ad596007918c90de8296f2006fb3ae44fcf0ee800617aae1fb9a73fc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119981,0x8978d5df93dfb4d00838814ee685afdf0087853023a1d67a900818332261acddda008554eb2b8d6a5b7007f25e0d2903aebc0081d9ce4043b1577007b281c78b4cfddb007d79e2900b49a170071873843b037e2100659e068bd37a9c400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121314,0x79cf8c72400c92d0079eab94f0f04e090079fa1c4e94bafd80075338f86f9d280b0075987325163519d0075ca1e90b6104580067e36851c061807006d27913f94d70fc006d949fb5354042c008567147423825a7007f73d3b121ad9d400836c8e7eec5609d007d66e9fd3735afe008133166b8307b3e007b024c215409946007d87df9592036490075e97f8e29b8b950077d79ca7e32e25b006dd518ec0be40b30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123466,0x75918104b791dd50075a7ead9ee563fc00000000000000000006ff73e227390a2b00715917498808e1f0000000000000000000636c1f7e5514bdc006930c7a3e7100c5008145767afcf2577007b4e712ac476768007f440db96a0a51600793bc94d12a976c007d0a4a02d2570600075b6c224490edf300794eb1b072eb6cb007192a5b02d6c14b0073b9c155d6638990069e3b7f1d86bfab0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125097,0x715f3aa040a858b0000000000000000000000000000000000006be3f5d6112f3160000000000000000000000000000000000005f7778e79bf1f08007d1baf7f0d12f32007721d55dfed8bb4007b16af415c41a9700750dbd86eb7eb370077c33e2e25320d900716f4678d7943f80075198e355a117ed006d42faae89fafbb006f8ba9971ef575800656c5b787efee980000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126336,0x77e1563b82eaf550071e9a0e385a56fd0075d39fdeb4e2437006fc1e2d1f025eac0073744496840b152006d2a3e4f4f3de67006fc2970753104d90067cc8c55b4c13a0006b2d39ff08384ad005bc0de55bc5597c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 954935032746891636437067970193079169593454815383135746785751

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
