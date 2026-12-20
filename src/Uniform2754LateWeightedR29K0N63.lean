import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,29⟩
def factors := Factors.ofNum 4272 5185 4438

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d345afa23d4f15e000000000000000000000000000000000000d545afa23d4f15e000000000000000000000000000000000000d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨51,65538,0xd5769da9c9a159d00d548bccc95d3b2600d5f3fb1d1e4e4bf00d5b6dcaa8746b1800d74d2e477012a3e00d722fedd82623d700d7ba78a46d5f68700d77c94979d2c20200d91ed61e662e44f00d7c7f1b6208131200d91e7cf83603cf900d30baf915c86985⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨43,65538,0xd77a76722fc9b7100d77d0977483580900d77eba4a972708d00d73fa7e784f81e200d74d1c280ebfb9300d754c6a4f30fc0800d30fab5c5187a4600d509dbaf216889300d5506db343b32d500db7db639008931200d75ed0d2b46c67500db9e6fcaf69379400d77a602aace06f500dbb00ac2f81844200d77fe12c246ff2f00dba077698536d3500d759a3f8007b27500db421ab228850c500d57b9e40a33b55000d71cc06bb5d393800cdbf8b35a0befbc00d776178709747fa00d778aa8c21e049200d77a5b5f70d1d1500d73b715512e84fd00d748e5959cafeae00d750901280fff2300d3027e1f746dbc100d5034510b2db94f00d549d714d52639100d90ac40d344162600d75b034603ed4a200d92208c6826415c00d77635edd5b138f00d92ed711874dcce00d77b8240fe1abb700d924aab2c43b64d00d7556d658e6b58f00d7c4479e07987e000d57507a234ae60c00d37a801aa5fbe1b00cda41ff43504a59⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨49,69138,0xd704536b2cffcac00d706c264d0aa99a0000000000000000000d54b2227e110fc400d55c6f31dd04c680000000000000000000d10739df1b0989600d1ab41de030775300db96ba8390634cd00d7641df6c9e481800db77c8a8c003f6700d743fda787330a500db430fc525e646d00d7086d94f22ff4400d9ed61c2008ec6800d567a8d14d3906d00d91bcdbc3699b3200d3167f989c78ef300d33e40534c5f2d500cb344bb063f064d0000000000000000000d5f9a2fee82357900d5fe74023275b890000000000000000000d53d7226168d11b00d54e93f3f562dd00000000000000000000cfb7b951acc08d300d17ddd25e14f1f300d91f0c436afbb1400d75bde6a7daa33200d90a020177ab2ad00d73bfb20be7b5ba00d7cab2d57fcb63300d700e0c90302ceb00d75fb61cbe2f59d00d559b223f7ff8c800d5954f21cc8f60900d1fe5c87bd4930800cfbb0dcc11538d600c9909acd7fd4831⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,76628,0xd50799f80d043be000000000000000000000000000000000000d32502cf3f6f933000000000000000000000000000000000000cf03e4da6fbd13700db10571d2d6799900d5cc53a8abc1f8f00d9c4c45bd523cb800d576add1c2edf3200d9584c6a0576eaa00d50a22af26ddaeb00d7c95ab9549a09f00d333a4fd5d339fc00d5bc22eca519a7f00cf793d91715b79200cfc127bd613a15300c77a5f89c9a8cb4000000000000000000000000000000000000d3edef0fb4276ac000000000000000000000000000000000000d3096fff88b56ff000000000000000000000000000000000000cd82f3140a6115400d7830791663f81a00d5b82e097c5e91300d742fc4485681f700d563f0b836956b400d5ecc7fe71e78fd00d3f2dfa47f7fb7300d548dbd1a93f00d00d317a987257cbfb00d3404c9cd58e9b900cf3196d74ef662c00cd3bf59c80f1e4f00c5c98f7fb1aa1a9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,82175,0xd584b8b0c06956e00d39f714a28b73c800d52f425d2c2e48900d3365b6ec97476600d3ab1c84a18bce700d187274227103c300d303a5b7b67fcf100cf7c684d74d143200cfbf2923a4643a000cb3e43bf1dda82900c980189a818690700c1d67198d96267c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨362,86475,0xcdff78f81399d4f00cf06a82e388c62000cf0b33c7a2a2f4c00cb7803b1057b83600cbadce6fe365e4800cbcc74d1ecd9b2c00c3de8bb6ac2415e00c72d28776c7f0ca00c78faddc5c5deea00d59b4b58d40ef0f00d14b31612849efb00d52a613b91999ce00cfd1b7dbb29ad9d00d37e1d3a205389800cf0e4c883f7570700d196b4a6d190a2600cbdfe7da70f2c0700cf1ad276399d91d00c7cbf99061f13eb00c744dc206a5dcdd00bf048742f31825300cf005c05f37fc8700cf0747b8223f3fe00cf0bd3518c55d2b00cb79492102d21f000cbaf13dfe0bc80000cbcdba41ea304e300c3e6d8ec7b12f2c00c72ebdf69c4438500c791435b8c231a500d507d5e8bb8c24400d14be27a410e01900d380e7ee9c72f4000cfd2b476f9a949900d1ef1c5d8a051b700cf0eec1229284e600d109a9b730bd4ca00cbe12d4a6e495c000cd771408f2b225100c7cd8f0f91b66a600c596facedf0335c00bf07c2d5825ea90⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,89450,0xcb5440b3bc222b700cb5cce89c3e372a0000000000000000000c7ff4f29c5aa14500c920ab3c49518ee0000000000000000000c19af2da7b3563600c39ce99cb12060100d325bf6bf7cafc700cdd2bd9d033758c00d19c2ef304104a600cd3d09a7eb42b3d00cffe6b4dc4a7af900cb62c0214936af600cf0ab327435749400c9369ab0ee42a6900cb80c261e89c05f00c5226bd951186bd00c38b03f27977caa00bb4b2f639f51c7c0000000000000000000cb55b951d58914e00cb5e4ad854a44be0000000000000000000c900caf8880c37300c921dbab834a06c0000000000000000000c19d46f0530df8100c39e4113a91277b00d179c348f1a26e700cdd4b578453febd00d10a836b95d4c8900cd3e5ec5bb8290f00cf4b4a094cff1e100cb643ef34f5847f00cd5c730269c414900c937d36755e699000c9fb1d025c46cbd00c5233dcd17fd47a00c3035c9cc5456a500bb2ce2fed9c9745⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,90868,0xc7c27b5542a6043000000000000000000000000000000000000c562c5400c83bae000000000000000000000000000000000000bf65bfa491dd49b00cf8a6b8766657d200cb375c1629b407700cf10a5dee24ab7400c9a0cd6505a425f00cd4cd32c91e8c2e00c7cb3d8dbdf65d600cb5761c5a6f8b2600c5877aa3282351400c7e4e97d539d80800c13b43d924f139300bfeb2c6b2afe16900b7672f9003f9a21000000000000000000000000000000000000c7c4e0e1c6df504000000000000000000000000000000000000c56426568b17ee8000000000000000000000000000000000000bf61e72e2e5643000cdfbcad585b8d2500cb393a34c06534c00cd60f423d0706d400c9a333f16512df100cbb06236fd8618300c7cdaa806e9fb4000c9c0ce8b0f2e7cd00c588f3ea39d0a6500c73f71f4f7f1b8300c1398d554ad48d700bf393255afafdec00b742a913587314f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨522,91810,0xcf22b7666a2a0c800c79d75cd2cbf57900cd8d527f92f3a5c00c7110759e80427300cbdc8b17200714000c525d98639765d000c9dbfea443c8ab800c1d7263be9f56f000c7378e3bce7f80c00bd2ed43b2304d6e00bf2fe9623bc38bc00b352506c4eddf49⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93085,0xc1485ecb23d0b9000c152c4ba702a5cd00c1599902c96ad6900bda756689ea6c1c00bde9f602cb6e1b000bf07f607bae09a800b724e22426650c100b92fc16a8ae723800b98d7f9741da5e600c94ba950be4bc1d00c503433e00b5a2d00c7bda14a6ebd37900c34fbfda871a9ee00c70429c5b6fdc8700c15e401aa7a0d0d00c3f2480c1a65e8c00bf1401649f5a5fc00c12e1b861b3f9fc00b9c6deac68a4ffb00b933d13dfa4e55000b113bd3578160a500c1485ecb23d0b9000c152c4ba702a5cd00c1599902c96ad6900bda756689ea6c1c00bde9f602cb6e1b000bf07f607bae09a800b724e22426650c100b92fc16a8ae723800b98d7f9741da5e600c94ba950be4bc1d00c503433e00b5a2d00c7bda14a6ebd37900c34fbfda871a9ee00c70429c5b6fdc8700c15e401aa7a0d0d00c3f2480c1a65e8c00bf1401649f5a5fc00c12e1b861b3f9fc00b9c6deac68a4ffb00b933d13dfa4e55000b113bd3578160a5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨407,93970,0xbd8e7e1a661eac900bd9a0d8c1c13f1b0000000000000000000bb107e50a2d5ec200bb37af369f329400000000000000000000b3cb6bd8a5c9dcd00b5a6a7d7f3fb0e900c591a6762669aab00c138b91825c17f300c50b8cef0d18d3c00bf91d409210670800c3372d6b8b36e7300bda21a608ff813a00c12eff9584d2dc000bb51c643416ed2600bd91fb391b3d91000b724d792f50879100b59e832bf8a092f00ad4b1b089c2069f0000000000000000000bd8e7e1a661eac900bd9a0d8c1c13f1b0000000000000000000bb107e50a2d5ec200bb37af369f329400000000000000000000b3cb6bd8a5c9dcd00b5a6a7d7f3fb0e900c591a6762669aab00c138b91825c17f300c50b8cef0d18d3c00bf91d409210670800c3372d6b8b36e7300bda21a608ff813a00c12eff9584d2dc000bb51c643416ed2600bd91fb391b3d91000b724d792f50879100b59e832bf8a092f00ad4b1b089c2069f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨478,93965,0xb9f2079ceaa04a5000000000000000000000000000000000000b77286a917416c3000000000000000000000000000000000000b181c69e7f274ad00c1e2cde2230e9b700bd77e97756c2bdc00c142391fc4468e800bbe4a7e9fbc017600bf79412946509f100b9fce67375f8ac700bd743f49b0c9da600b79c8699d981b0600b9f69b795843d5d00b343630908c6d3900b1f4428115747dd00a96fed49fb1b0d6000000000000000000000000000000000000b9f2079ceaa04a5000000000000000000000000000000000000b77286a917416c3000000000000000000000000000000000000b181c69e7f274ad00c1e2cde2230e9b700bd77e97756c2bdc00c142391fc4468e800bbe4a7e9fbc017600bf79412946509f100b9fce67375f8ac700bd743f49b0c9da600b79c8699d981b0600b9f69b795843d5d00b343630908c6d3900b1f4428115747dd00a96fed49fb1b0d6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨578,93804,0xbf23fb370132b4c00b9c6ff6f2d3be0000bd862f902ace6d400b9258a793628a3f00bbc81cf501c411d00b732c010f685c5700b9bc3e62aac115d00b3de2c2972e341b00b71dbb631eda59a00af3ab40d4202fba00af15c6c3eda2a7600a5663c79ab65d45⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨333,99539,0xb3856ec5ae4158700b391bf6330bc5b800b399d5ef5c37ce500afd9a2bf180d67100b111980e2adeef600b1268c69ab0d67d7ca92dd29cd05596b00ab3eb0cea652f3e00aba44b95c3d0b1900bd0124abe9d475000b75fe4a08bb6d5300bb42ed6749286da00b5a9d8f9a61596b00b96061e12c84d8c00b39f5895cdcbc3300b73c285d04f1b8700b133d8710eb658400b36b716746fd37000abe27a65c2f7c1100ab66017c505f5bd00a30614b961e10ba⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,100665,0xafde555af60182100afec097a1abd9850000000000000000000ad3486a27ee306500ad600b4cecc58930000000000000000000a5ef72ca777484000a7bee9f2336dd7a00b93d38bd203222900b3aca3e750464c100b78ab395b0e5bea00b3014c7f20805a600b5ad6405b3c2ec500aff59455b292f0200b3880e4922105ca00ad7d01cd5d9641200afe9c51eb07f8ae00a936d06235b25fa00a7e49a43f6d9db3009f529cb5dadcad1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100874,0xad2f607d766b95d000000000000000000000000000000000000a9a7cd12da590f2000000000000000000000000000000000000a3a55afb74ce19d00b587d3ed986a00e00b106878d6dcbb6600b3e772a698bbf4600af3b9f89c8f1c5d00b30a60d00b87e3c00ad35dde5ae7457300afeb75fa7b389d100a9d6bd9b0d5efdc00ad36e152d1de98700a55a65b7a60d5ac00a52b8d83058906b009b8084f9a5494ae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,101096,0xb1eb754b96e4bd100ad4613c73fc337600b130d96bbbc577100ab86cc6e1031e1300af4b615e435618c00a97c7065b66097400ad2c917ec32b5da00a7151530df39a0600a96997981c711a200a15ca701462000d00a1592185872fb8b009788fb985fe2d69⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,102136,0xa5ac8739d358df600a5b9fd8f137feb800a5c2d50307e1ad800a3014aa950760ee00a328790e2e06d8200a33ecc3caf6fcd37c9b5254b6bda7fe0009d5b6f6d2daf11b009dc75cf1fee335f00af364d07168921000a995bbe3aedb26000ad7c164e0a865fb00a7df117d8a2f75f00ab9513ee1d1a48300a5c8db1650f6c1700a96410853c5020700a34cf6e2eaf286700a5950e06f30e836009f04b5386adbe53009da0a4071d5241b00952a8c6bc2acd81⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,102896,0xa30a5e2010150ff00a311e3eef75f3cf00000000000000000009f553c9afe51591009f840031a19a8030000000000000000000991b2132dec21f70099f2b27e4a5013400ab7ef26f8bf11ec00a5efa2c1412332600a9d28b8023b4cb400a523738f53159e300a7f1df889e2b6c600a31720d50b11cbb00a5bf72aef5349b5009fa31c88c81dcf000a31568c9c261d1f009b56fb6f17a5fe1009b1f8801fe4f1fc009189297824cdddd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,102843,0x9f56cb0300d98980000000000000000000000000000000000009bdc78de08cdc0600000000000000000000000000000000000095e93e33001aa8600a7dc3c5518b6b0e00a3323401bd8dae700a722d0cec42b76400a169a00b0658a9800a538b5aca8cb0a9009f5dfa5a3ecb1f800a31cca7d35caadf009d07b3fc3ddfa26009f669baecb09e8d009788eaeae33c16700976bfebaee26579008dc7ffc40e1a28e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102877,0xa52db71a9fe0239009f80cf8cb7d5c9400a37028e21b78ba3009dc5eff8255349800a18a95038b7883a009bb4ae8b7ef9d28009f624528ea0f89a00993cd2ff72beb33009baa112c3f47def009398a591dae2af60093a967ed943380c0089bbac5a847e21f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103463,0x97e2272318bbd340097f0f24a8bacd0a0097fad1a5bf06a5100951eb8a8ed03ad7009549eeb38f272fa0095625c4d553a0b3008d05050a6f72fc3008f6df4a61f18285008fe3eb0a1f179ae00a17013d68d73de5009bd39aff84bfdcd009fbc750e9c8c286009b10365913fe901009dd3b26f7b37071009900adabc3d72cd009b964e67216ceb6009571b662d4eeec20097c80dfc0d3358c0091175e1d70a0503008f2b9f521e10a9900830390707223556⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104057,0x9512b41ecd3104a00951af57d0d08f3a0000000000000000000914c2a96da39eb900917f7a7af7d45fb000000000000000000087cbed6e4bb8303008b7f3d2fb1ee7a7009da36d83167a1a0009909778f84f0acb009bf7ca94fd63787009733a03ed922341009b084af1b847bae0095209f8916137590097cf88c4e87ece50091a11bc6d5e7e3d00950ecf68d3acc4e008d254d6de6c99c60087671c85ef70b44007b4a5641be00090⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104315,0x91397024f6fff570000000000000000000000000000000000008d8503a9aeb28bd00000000000000000000000000000000000083ceaa82f49b4e10099d8f151c1199c300952b01200dc179900991b1bd2d2f6d960093593cc1f4f8b500097275d9b8977567009140d341b6cece80093fe84c1e06afea008dba5c0d0aec48b00911aa73d04c5f490087c040a885ed64d007f3011c43ffee6a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105209,0x97061a3ea84f1b100914a3b1cc33d0c4009535efbda6d8684008f775777e34760300933b3a14458051a008d4f95467ca40db009100e7b5f503e62008997e1891c3101d008bdf3108eca9eaf00810cd9e11dee2070000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107659,0x89192bac5eb224e008928afbc7e5d19c00893178bb332a26e0083a0c2f1b097bf0008515ddb625423790085381331ffcdf1100774c34214cccab2007b963c32284389a007d161002881a30b009314ba69f98a041008d59475c7a6664600913d36b7021f65b008b79920d33d454f008f3019d293a30ae008937752699a15da008bb972ffc148aca00854dafc06e4f22c00872205444c3825a007d425e9915b194a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110966,0x83ee90a129d41c600850482a5180c0d300000000000000000007f4e4f2d07c78df007fce7bcf1234cc8000000000000000000071f475b044b899b0077a2e5a0d6e5523008f0be8f22bd5742008949f6199dfe2bc008d28d71a2f2b50200875b212aa8935bc008b0ff2d374f3a6300850d4703dff747700877a5a49985b89500810eb353997550300830c041c9cf3fca00794c6ad9809baa60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113608,0x7fafc2dd7c6ee670000000000000000000000000000000000007b3c92248cc5cf80000000000000000000000000000000000006f02077a9c0df0a0089e374dc1f6a61d008526ad3dcd61e1d0089054ddd95ab59700832dc459ee189a90085d10387ff4dd7c007fc31194225995e00833c51d0ace3756007bab13c453de68a007dda87b5ac0af350073f4c81f698aebd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115543,0x859f8e7cd3a1586007ff6d26a3ded0b10083b901f201d90ad007df8574d7ac020c00817e8777b12df6e007b6b635cf69063f007df4d9642ec4e0f00772aa9f1b86635c0079665ffedf96cfb006b3477cf01261860000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6678818707911222825651977496989462454418180615101295449607475272

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
