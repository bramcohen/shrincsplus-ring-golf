import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,27⟩
def factors := Factors.ofNum 4932 8418 5500

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨282,65538,0xd5ca2ef894102c800d5caed5c087c4610000000000000000000d72808219e2b23500d72a9c2da321dc70000000000000000000d746b14b9be9e7b00d75a812118b02ab00d90af3f58b8111200d503747ccc7485400d9645078640aebf00d55a719d9a28d5e00d9daf9edd9b5d6900d5cb6f11e5b269400db3b88dc88a7df500d72c3f0538bfb0800db9a8c8027634fc00d766a12244c9bad00dbaf4d5af6d881600d1726fd8075bd240000000000000000000d7d12bb2caa877c00d7d1ef56dd7accd0000000000000000000d92c5916117894d00d92eff57ab525c70000000000000000000d94a763cb99069500d95ed1fe0a17e4900d72b481f0aedb3700d707923c53823b000d78f6e33cbce20d00d75fda9355210f100d90a1c0fc53614800d7d274a0cf1b3e600d961148fcbf66e700d930adbd5380db400d9c84c7cf5932da00d96b47a13e78e9300d9bf708bec8e42f00d3438fa23ceeaaf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨366,65538,0xd726796cc9b7cf4000000000000000000000000000000000000d7048ba9741db81000000000000000000000000000000000000d3dc2b9b62bc8d400db2691180cf20d400d70eb5f309e873400db3f9442912432500d723b8cac36fd7600db4cb96494de12600d72769dfdd5ac5700db3ffed52bfb06000d708c5fab2242c800d9eb718f56ab01800d5180dd51848e3b00d5a5f1774f3d76500cdb7ab8088652eb000000000000000000000000000000000000d92aee8f5a7d78e000000000000000000000000000000000000d90831ff84f7a2c000000000000000000000000000000000000d5de4dab223eb5300d94e3d4f88dbd3700d913034faabf7ed00d96b21245621eb400d92849922edbabd00d97aaefb8ef6a5600d92be5a49adb1df00d96d220ac8e524800d90c8a2ca0c424d00d917fad2677802600d71a4744ac50d0b00d3c87f546f080b300cfaf3f7849609dd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨387,69295,0xd959b08ea19bf6a00d90d2627a9343e000d93f38b2b4c2ae300d7e7b2cf9fe8d8a00d9119228325a57200d78aa718dbd5d4400d79f2c609b57f3b00d707c5c0e8ad70400d5d47145e1bcf5300d381ad0460ae3ff00d1036a2e2a77a3c00cb40f9a1d770a57⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,76793,0xd56592659c0076d00d56c8df16ae6e7b00d57123f3c3b165800d3597722f1e9c3300d37ec3b29bf37a300d39404566c3150b00cbf6facc58e3e7600cf59b6e3aa763f900cfd11a64d6f60d400db8946855756d2f00d74b72aa91175dc00db44071091eb2ba00d70b14ba31ad95500d9e55dae83de7e800d57443cbfa45feb00d939bf42da17e2e00d3a180c5c7680cc00d7210c57822682e00d10d15c1ac92f0e00cf7af6dd8877eed00c7133a7fb30bfff00d565ba73fa08d1e00d56cb5ffc8ef42d00d5714c0221b9c0900d359aa30a81453400d37ef6c0521e0a300d3943764225be0b00cbf8696a936d25700cf5a128b39188f100cfd1760c65985cb00d9c5def98daaeee00d74b932d5289aac00d9777effddb7e9200d70b2f763d7287300d91a2f9874fd5b000d5746bda584e59b00d76ecb7ce35e7fd00d3a1b3d37d929cd00d553ee6c7cd22ea00d10d439573e418b00cda3f42a23402d000c714205b5de6724⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨497,82070,0xd321251bc8412ef00d3269c7b75f1c070000000000000000000d1048f27e0fa8e900d11ed9104fc70d90000000000000000000c998604f7b5b1e100cbc1a3d09593e4900d97b19b758b3ee200d537a126f995a3a00d923a4d073c752000d3d3779d6d7bf4000d7945569fd921aa00d32a64d5a67abd700d5e20c5f04724a200d1303697b31a40100d3963e0e382ef8800cd44c1bef4986c800cb8ba12da1b269600c351e12b7148dd40000000000000000000d321445f702fec300d326bc35aeb506c0000000000000000000d104793899d3fca00d11ec52cefac29d0000000000000000000c9940c33dcf2d0000cbbf95fdf30502a00d7b788e822e6f7300d537da790c96e6d00d753adf4018fc5100d3d3c3b3d38f6d600d5d8744d22e349700d32a84e0a66c14400d51b193af1db9e300d1302400c62272b00d1dfb87bdd90bd100cd43c3792ef2edc00c9d1add7afd328c00c32f4a3e08ea123⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,85575,0xcfaa36ab71e955f000000000000000000000000000000000000cd7267ad01b5fec000000000000000000000000000000000000c75d89da99fa74700d737e0f64b8c9d100d1f885b73c9e3cc00d5cb379561974e100d1691f5abea254800d52dc588a65d4dd00cfb0f0c1096703e00d3509b1748924dd00cd9288d033f551300cfff1d61874962100c94c7bd0e8bb5e200c7e02032385b60200bf54660066cfcac000000000000000000000000000000000000cfa9e2c8c779d40000000000000000000000000000000000000cd7126b4b5d3f2f000000000000000000000000000000000000c75341d576d6bd200d56aa721cb5cd2a00d1f8cc2c6ad526500d50c50745b1e7d500d1692c689f497e900d361dea4bac833e00cfb09d8b912116f00d18d0aa4b1b7b9500cd9148325faf7ea00cf2f88ab7e51c1b00c94733829e042c100c71868891f0bc5000bf2e8ae6a24cb20⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨542,88442,0xd30c522e200345200cf6f6068799286600d17f16033aba48200cdf8abe988494e800cfe11aeec1e135700cd1bba8ab503d0400cdf6de0e8eb3b1000c9d65bb1fcf2e2700cb522788a45997800c510a16f179816e00c32f7cf912dbc5200bb08c6b702a5b71⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨422,91359,0xc93cf537479c8a600c946ff774e51fb400c94d978864f9f6300c58ac7bd80e22ab00c5cd4ab3c6d1b5f00c5f3306ed30b2fd60bdac6f0d223210800bffae394c5de45300c151d6d79ef57b700d135039e0fd1bd100cbe6ef45dd9227f00cfa63ed2010d4ad00cb408de05e0571400cdf3be51f498a3900c9521599f2ef10e00cbde2136654a10100c7059e66d24f3ad00c912da795ae18f200c1857d504fd4d1200bfca09a77c0bf0200b76af96eaceacfd00c93fbdc5e3b832e00c949c805ea6da3c00c950601701159eb00c58fcfd8046a57600c5d252ce4a59e2a00c5f8388956935c960bdc86a96d81201400c1022fe0df4686200c15694ee1b4cdef00d10c50dbe18d5e900cbea7e23081d28c00cf70f33475c421400cb42f1291ba48e900cdb6f702f4c136400c954de288f0ab9600cba86d00743c11e00c7082274141351200c7f418b57ffcdfe00c18a3b66cc2c34a00bf9c1ad7e4a776800b7785a96d619e4a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨495,93625,0xc574517b001ec0500c57f7a62fff6e710000000000000000000c1e2bd3dddcaf9200c31760eaae49ee70000000000000000000bb56f6ed8788f9400bd55fed20c13ef200cd7bcf8defcb76b00c928408036a3a8100cbfa9977b667bb100c77c7016742f81200cb24efa5f189bb300c5873fd29e3867b00c91772cb8447a2b00c330b76baa6d5ae00c55ee05a80040a200bde4fe186819c0600bd2ae0fd6149e6700b3c890e7cee71ad0000000000000000000c5845a994e5333400c58f93fba134fe10000000000000000000c1ff53eab88dc9d00c325dfe36595bbe0000000000000000060bba1c9cf3988e4c00bd759677761ee5500d12218df610f5f900c933094fdf0550700cf82f007b789eab00c78aa543f55b37900cdbf7c556e4875c00c59764a529fe8a700cbaae1cc03c1ade00c33f57283bd8aa100c90bff4c1f9715d00bf02bd4dd09f18200bfc890510f6df3a00b501c1dc8015d05⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1082,94512,0xc1be77a0a8c0c27000000000000000000000000000000000000bf3b7485cb67067000000000000000000000000000000000000b91f108eb7023c700c9c0b937cc0595d00c55ca129c4f72d800c928fc410d9cb5000c3bcc5028ab10d000c7564941e97f8d300c1c8c42a6e0031d00c5489f18497372d00bf6305ddfb70db900c1a5e3eac60e88600b9ffc6ce9403fdd00b964d10b4c21a8b00afd642ddb8426df000000000000000000000000000000000000c1e428a0bba96de000000000000000000000000000000000000bf5fb831595a93f000000000000000000000000000000000000b97d51613d491a700cd56bb77e60ca4200c574c6ccf9ec9f200cbc5abd71fdb32300c3dd49ca001fa7900cb056fa41fe034500c1eebc6325e37c300c7f5ff8809b3eb700bf8828c537cc04c00c5423cbce99649800bb2f4214c366aec00bd1088caa8fe15500b1510e4bf15e9b5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1177,94788,0xc9908c1c7813fd600c1c3dc3a00f234300c908446abcb8e8500c1218d5284ca64800c72ef0804157b4c00bf2c267a3b1fc7c00c51e77d15a0f8e300bbd16c09425132b00c15df9ad0c2412c00b7441e4a1dc14b300b91c432ecd842fa00ad6823fd2c1d867⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨641,108938,0xbd09aff4a638e8600bd12f55a27ae18000bd190c2190574e900b9278d4edac411c00b9574321979a7aa00b9727266aae325560b164ad68fb6904400b370b883e91caba00b3e988331f763aa00c5ce7fdfc7d9a4300c12426a1031dc0d00c509ae6ff0e696d00bf42e6ac9179de200c30805cc451440100bd1d321de40fc3900bfb164ecd7d9e5b00b983b2810e8950b00bbccb43f210f72d00b519bc19986f97b00b391525f6de622400a9f940bdfd63bd5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,107211,0xb9352a1417a462a00b93ed85ddaa9de40000000000000000000b5714d7b4fe13b000b5a8d2d2af93e1e0000000000000000000af03706f3536eb700afe5dc2e973a30400c1fcec8912a011e00bd3eb9ebdbe84e000c12927c7e8b692700bb66ab3f7cdda6200bf2e4bff48f618600b945988e4ce7e0500bd025f3099da79000b5cdcdb80fc939800b92ce3bfb6b0cc500b159d680402d4b100afe3c9d2438d50000a71fb4a3b380b84⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,106033,0xb576d32cfa39165000000000000000000000000000000000000b1e64bf44abaa34000000000000000000000000000000000000ab9a8e5062566bd00bf2293696cfc84200b96b4a2d0124bae00bd578e89be8c9f400b79e9811ae606ee00bb63684b1bd470a00b57f8a9858b6a2800b935421e08d65ff00b3107904fff364f00b56bc9ad6941e1e00ad6576c688f003a00ad17833b3d3507000a32ea40a275aa05⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨392,105656,0xbb56e6c201c186800b5aa40cbf36a27900b9965ad37bca57900b3e736332d2264700b7a38e2b8d37c5700b1bfd5b8271db6300b56674ff5c0238700af2e3a5144e44d100b18bcb8d16d936800a94375410bb975e00a91f0cbe3f74d29009f16508464d5f63⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,106616,0xadd9e7ef8222adc00ade9c0cbaf314a500adf42939acf1b8600ab024be9927c23900ab2d088e5c3c2c200ab456262b7c1fe660a307e4eba6ae7e900a52d60c571bc22400a59181b959a2f1d00b7993ba36140a4600b1f617cfc998cb600b5defd3817661aa00b11a9ac39bc4b8600b3e3ed3acc8717900adfb407bbe54e5100b18e0b8e78c69d400ab54d62679c6e8000ad9744ff56cc52e00a5cec94df00f27200a53dec040725f53009b7f2c046b48bd7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,107527,0xab1469d599e0a6b00ab1cea6a3cb43750000000000000000000a73f53735a072b300a7708ade2f96a3800000000000000000009fa9757e2883c9a00a19558454091f5b00b3dc829b54ff9a300af215523e99f30a00b314f179748c60800ad43ccea570b23800b11776be4c089c800ab22d7469038e2100add4e694340ecb300a79156f724d66af00ab0707983a4201a00a31f90a937465cc00a19ad144d25ca7f0097dbd6e265af03f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨263,107605,0xa74d85001e9828d000000000000000000000000000000000000a3a406b923231230000000000000000000000000000000000009d5c67ca4a2eef700b11605a9d50425000ab4f86d52c6120b00af438bae110526f00a9788d3f59a1be600ad488837eb84ce400a7554079d52531c00ab172db144b828200a3d79b38116715500a73f271e253e5e3009f2eea44cbc4e45009df1b62f377f0cd0095066f60e070686⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107666,0xad4894374c05b6000a789f22a1e7867b00ab7df22ec966bad00a5b9789dbba8f6500a9825d44326338f00a38d40ff33e053700a7431fc1108149500a106598c6e29c9c00a35e4c52e8fc0ca009b16cccd2f3596f009b04bc661d7da09008fc9eaf5aa8e2a3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108358,0x9f989a427712bee009fa60f78e6b8dd4009faf0aa24cdc01f009bb43d239d2e36f009bfbcd3b3866573009d1220faa1284790093334ab4d9a43ec0095dae99fe77131f00973defb85e15a3200a97872a0e49d2d000a3c16b64d10bf8500a7b0a2f566fb75600a1f070d3f8fd80500a5acdb194060809009fb4fd35fc73ef800a35964739030621009d1ed7542095c1d009f57ca76927edce009770fb05127ef1a009540b7b003f72630087986f87a2c9618⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109045,0x9bb7d8769f4f48a009bc631bb73194e9000000000000000000097ddd33a44c9431009917ee0ff18eec200000000000000000008dff8bb825057c20091e6f28a6cae11600a5955b02dea457c009fe20b4fcbfe88f00a3cf229a5057f0d009f08d7353c5f8b100a1c9b494808e20e009bd00e2e955db01009f74fb1c906b6d6009932da3d7045083009b89331d44b43f700937c02090c84d0a008d2f6d8d8bb769b007fabce4aafeee21⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109258,0x97de7737157a35a000000000000000000000000000000000000950f02074ed815300000000000000000000000000000000000089fd7b0666ef96100a1b02fbf492475f009d00bf55b889c17009fecc8f39f5218d009b199168398fc8d009de5bd29dab751e0097eabf8f50eff05009b88f2d7c6e0a7200953860085897f9d0097907b89cd5d16f008f1be96f880493200839fb536003303e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109929,0x9dc787d29ba9c9700990dea2bfc09291009d014f5039585e200972478647e288bb0099f10171bdaaf720093ed87a55bfe3d700977e0759eb1c76d0091167457322039100934be1cab79d7d30087280df8f394c030000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112146,0x8f8f97b8ec0ce65008fa6694a772cd0d008fb354ce518eab6008b13c7d9dad41d1008b72a765fa5b717008ba15c9d00bfb15007d6dd1411816a560081bf56f85d4deb300833232b566a2c8c0099cd96dc864a94000950f2f30349d20f0097fb3d1e5a3440a00931bc25600cbb840095cfb0bb4587627008fbc227ac667c1e00933ec1c0326deb9008bbede9b0bfb19f008d81fbb9b796010008362fcfcd6f9d1b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115284,0x8b56c3b3d4cc71e008b69dae18916a36000000000000000000085a94b9471be98c00872b6b7c154a18f000000000000000000079138c96b0fd82a007dcd486264075c60095b0bbfaebc3993008ff66e3e6abf5530093ccef1d50599a6008dfb4cc96e56a0c009193f2390d39bb4008b76803e7b27be2008f0abb29a0903ea008760d586ef67b7700895af11e4178ece007f6e0d82b49e5f00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117884,0x8723d24c6f3d24e0000000000000000000000000000000000008185c575e813888000000000000000000000000000000000000751c234050e88bb00917c1c7574e4ec0008bb50928919e983008f8b6a17e03b5ec0089ade5de653cf9f008d50a7bf5aa74e000873180b712c36e00089b2130410a83ec00830cf97994cc61f00852b93042d3b3d7007b13b9f9ea77a110000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119904,0x8d3e6bf5c69287e00876b5c5200d7504008b45151a3de6be000855ddd91f7c1b9900890d83b5ec049830081de464989bb82200854dd759bfa7c01007d68cd47dc7b72a007fbc8a4e1495685007153ae1add8454c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 36962922794242130382320557547402507823849391713305764457616829261

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
