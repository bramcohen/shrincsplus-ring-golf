import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,54,31⟩
def factors := Factors.ofNum 4297 5341 4484

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨65,65538,0xd5cc400a27d554200d5ccfe6d9c416db0000000000000000000d7297cce15f33bd00d72c10da1ae9f4f0000000000000000000d748fd81bdd8c1700d75ccd573a9f04800d90c2a9a780262f00d5049b8357586ed00d965ed0fc55e52700d55bf9cdc20c19100d9dd25ebc942a1f00d5cd8023797790d00db3d0f22dae1b6900d72db3b1b087c9100db9cef25a05af9c00d768ed5866b894a00dbb3f99f2e9bec100d196fea61e6f5420000000000000000000d728189dbc9b13c00d72894bec43aae50000000000000000000d77e8116f0d753300d781ddc2dd104a80000000000000000000d7a5a44a8cd1a4300d7bf79bc1d94ea700d57d7fc8a4e1b7700d54f85ae7e9746400d5fd261ed65999a00d5bfe5984f9c3c800d753394e34d18f300d728e9503e7c42200d7c23580d04ea6900d783ffe999d827900d92334c73533b4200d7cf4937a4e5ffc00d91f36599c5f6bc00d1c2dbdb3a42339⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨85,65538,0xd72a1401760181b000000000000000000000000000000000000d708be2277efd4a000000000000000000000000000000000000d3ef1e482c0b56600db29824a487034400d7116b01aabd67a00db42f732cf148e500d726d7f41aa6e1e00db50a73a7a6441e00d72b057f453fd5600db44a200853d15e00d70cfd31189979400d9f6ac3d2a8326900d521be9c876e81e00d5d6b05ebcf127900cdff496953fff8c000000000000000000000000000000000000d77f7bd8a803d1c000000000000000000000000000000000000d754321653f0ec8000000000000000000000000000000000000d53af7743d5b6b800d7ac5b81ea5e27500d760068e9298f4300d7d1a78a31b5a6f00d77b859ff06abf400d7e62b2aa9282d300d780b6bd84d047300d7d5fc3b8bc7d8c00d759bb8f96d021800d76b4d8a614542500d571f97a7abceff00d34338b28be9c8c00cf3d8f31a347124⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨203,69187,0xd7bca056ae6e06e00d75a623feabe1e500d79b6b91d1f9a2900d73a96042fad43000d761d1214771aff00d5ff6ac5b8e4f3400d70e426f338bcf900d5591bdd37691f900d535ca6726dcd4b00d30441e2c365fb700cf79a8ca372b17800c9da1d93a62a757⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨324,76563,0xd3d55b6c0030aa400d3de67d79f9be1c00d3e45933710a59500d1cbd8a8fbecc4000d1fca598dc9a3ea00d30c39f37b0f77900cb565c82c1e86aa00cdd40e26cc18ad600cf3a97972bafce900d9fe100575f10f500d5ae39b746a79cf00d9a5bbc3e4034e200d55c11c6c281f0800d93d8d917dfa92e00d3e865b141f119f00d79e1359deaa37200d3150c76302140d00d5839fbbf38365700cf6be5f715de5bb00cf0c15f5fc24df600c56c2b51c5dab5700d3d2da3a89dfeee00d3dbe6a6294b26500d3e1d801fab99dd00d1c8a0960913c2000d1f96d85e9c13cb00d30a9dea01a2f6800cb4a9431b12b64900cdce29fe43ba2a700cf37a582e7808d200d775686e3b95c8300d5ac347285c562800d735fdab5ffb36200d55a6795d33bba300d5d45b9a293897d00d3e5e47fcba05e700d532f101bbe23b500d313706cb6b4bfc00d320d8b223bacc400cf68f3e2d1af1a100cb7699b13eabe6800c55c44cc367af46⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨450,81804,0xd17f357796087ec00d1865c9a9e3ab3d0000000000000000000cf5c90aeda9c1ec00cf7f466867dd3030000000000000000000c90e12aa78d8d5700cb2ce574d8f55cb00d7f09b7f68ef8e500d398a42a833737400d77f7b3429cabd000d333c6a94bf65bc00d70b2ca01f5d21300d18b4f8ace7e4e600d5409f955d67a1a00cf9631e4f59ec7a00d3106c8e8b99afd00cbb3e963d72ee7b00cb02fbdaf4825d700c1b61f41aad547a0000000000000000000d17a8ee999038cf00d181aea2b431fca0000000000000000000cf56bc92d475ef000cf795143e19ef860000000000000000000c7f3f306919a4b100cb21f09c56af24500d56d39f03e0f82400d3948cf05e761a800d51b4bf7734318500d330879390b00c900d38c0086dd59da000d1869c85d92758400d1dda611b3180c700cf9027ca3e4074100cf97eb1f0b3298800cba86664c1bd8e700c77f1f6ca8beba100c17594add69c7eb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨468,85397,0xcf1b8805233c7f6000000000000000000000000000000000000cbee74980312c14000000000000000000000000000000000000c5c8b30a74bfc2700d59be7946f7baf900d14d6c5f7bc678a00d53012e9a83630d00cfdeb2f44fdac7800d390e97bf3a58d900cf1ff882d8f573e00d1c09a9db91550f00cd0c8dd2fd1cb0800cf55197262f66b300c7b8f0ea82c409600c735d479fa7a4e700bdb07da9f9a6383000000000000000000000000000000000000cf1554f337be05f000000000000000000000000000000000000cbdf60640ed7be9000000000000000000000000000000000000c59996368a21f3c00d32fd4ed8c6c42d00d147c20eeef785200d1c2ccbbbd766e200cfd5da68748433100d12a372891890b600cf19ba970f4ad7800cf4fa786fd5ac5100cd04d1e90d36b9a00cd00fb8540dfb6200c79e777c083316800c3cd6b22c86847100bd65edd06bbf06c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨473,88428,0xcfc3850c99bb3e400cddaafa29322a1d00cf42b355a26171c00cd45c2f8677c91200cd95aad3a46921b00cb6d0dbbba4718300cba7fdbbc3f912e00c92b61ddbbdf6c700c91bdd966b4039e00c343b60a6b587f600bfebe652b4fc54b00b910e3db072fa7d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,91548,0xc7916ebc6ec0db500c79e59b1fe0b41000c7a6d59c8be9f6600c3e71d6d0add06300c51de45960e72aa00c536037c825d94d6abbdc127f97d8ad900bf2833955cf40cc00bf8c6897638728300cf8d05835efdde700cb38719f3d0a6b300cf0e673609d9bbd00c999c8c751e151100cd3e2a24062377d00c7ac9d52d030b1e00cb2cc9ea226edb200c5455201cc070de00c74e31f0638e82600bfc9bc7219b58fd00bdf04cba61e222b00b580931398036d900c7926ad44283b0d00c79f55c9d1ce16500c7a7d1b45faccbc00c3e8dd5e77923e200c51ec4521741c6a00c536e37538b830e6abbe5a78b111fed900bf29c1513338f7400bf8df65339cc12c00cf0401b1f754afa00cb391526bca036900cd6472890fa62e700c99aa2fba96b74f00cba5b1ac0cfcbe000c7ad996aa3f387400c99316c444508c900c54631fa8261aa000c5cc25919828add00bfcb4a2deffa7a500bd5134eb18f9deb00b584908fd1c008b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨391,94025,0xc3ce22d7043b58700c3dc58e18857afc0000000000000000000c122a8d26657b4b00c1526d06b62aef60000000000000000000b9933a434db6cbf00bb8c0ec1613c59c00cbe2096de1449bb00c7773523ce228c800cb3fb3708063c5f00c5deab1b2e0af4b00c96e64bf08be63d00c3e63ed63c7607600c7583d7da16739000c17249ca49865a600c3a3589bfcfccd900bd1a7a4ffb2ca3c00bb5920fa552a93b00b1ff5c9cf3dd3d10000000000000000000c3d8b15b14659da00c3e6ed39fb621b30000000000000000000c12bb8318d3254800c15b8e5a93388f70000000000000000000b9b064ca32380f000bb9e4a1fe99985f00cf15a5d65e2478600c77e93e84009bdf00cd7049cdd166efd00c5e8350f201bf0a00cba613beb12a93400c3f0d72770345b300c98c8e960136d1200c17b76830f2275900c5e313cb71e799200bd23bd7c3939b8000bd8d94a560ac14200b300967a8f6d62e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨816,95064,0xc10f7c964efbed8000000000000000000000000000000000000bd75b4222383c39000000000000000000000000000000000000b74c0a0fc42294800c917e03d10c537d00c3b1b34138f1fea00c76fda656d7116e00c31264a9401127100c5a3854ebf18ba100c115f3229c9b6db00c38ca86bcf806fb00bda6c8c6ec783e300bff1207df39f2ce00b926b743f9137e400b7919e478038bb600af02cad7800e663000000000000000000000000000000000000c11c47b61e3eadd000000000000000000000000000000000000bd8dab9bf8eaa44000000000000000000000000000000000000b780589fbd5861e00cb4269295899b1000c3c2a92810dc25b00c9a7c22e679b0ec00c31da4b5ca5aa8f00c7e347493ed394400c122d4b4cb482d900c5c8f0e472018cb00bdbf43237424cc600c31e56eb0bf6cae00b9444d636fcc2cd00b9cea7bd8e0d5aa00af4ef8988b0601f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨934,95388,0xc7717e0825368a700c107d65963ed03500c5e3f7d565212a900bf4e243d2e38ebc00c5128cdc29f46c800bd5352b08962ca900c3000b4f687cb0c00b9fb5ec8f75224300bf32c48c50a2e9c00b5411da49c538d600b5db58b725645dd00ab4c372689a9008⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨519,101265,0xb9a37f042ce042c00b9b15bfb1f7943f00b9ba76d6e3ea4a800b5ed75c3bb3b90600b71e35b248c17f500b734b46bd5d7a6f6aaf3623aee56be9200b13fdba8b6c522a00b1a823c1ab0a33500c32655d8d13986a00bd8e62f3bf2d95100c16ae90f468ddb500bbd89ea4519079f00bf83118c04fff3d00b9c0aad67206d0600bd524a1dbc444af00b742fab3954d97800b978f085a49e85800b1e7f5fd87c864a00b15c49f02d963e000a7da2db1f6762be⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,102166,0xb5f401dd5478d5e00b7017f9502b61cd0000000000000000000b337e32b067058e00b36600f8a07c2040000000000000000000abcf692052899c600adad1bb2fd64a9400bf5ea6bcb6f0c8b00b9d2f9203458f8c00bdad68b2528bc1a00b91399eefb9398e00bbca4971c731ec500b706b87695f22d400b99952899eea11600b384b6e931b2ca100b5f02645132421200af2f880b1c2de1400adb068392cd68f700a518a63abb5a95d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨357,102206,0xb333c59cc57206d000000000000000000000000000000000000af9f58b35e9d71b000000000000000000000000000000000000a9759cc075a049100bba24d0bcb4b9eb00b7147728f2bdc4400bb00807821a86aa00b547588b99c80e300b913702095f63fc00b33ab01c01931e400b5f12f30d94ad2800afd0528b94d31b000b32ff2a6d46dd3400ab4002090378c8300a9f5cf142b312c100a128ee29a8a9bf2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102392,0xb7faef81ea9911b00b34bee09be4d4f800b7360064e363e3200b187b5a3c4638b700b54ac3f0f1245b600af74a52e42e782900b324764c112a0b100ad0542874def6cf00af503d0200bcb0500a728cb30da36e7400a7099885779616f009d13ea81fcded91⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,103567,0xab8fc62b7931d5600ab9cf5e664f2b4500aba59efba56be2800a7c5938b69e2d6600a907bb60a198f6700a91cc8311e1cbd86a9ff262ed914e52700a315976483b841f00a371774a076230200b5342dcacd132f500af8d63cedf8a90300b373797a1cf59dd00adccf3289273b0700b18337b2da7517900abab8577805958500af4985ba34e6a8c00a92a23bd81012c000ab5fe7c560c8bae00a3a9b1a95ee9a3700a3277a5e196f0d900997d54fb867b999⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,104565,0xa7d83e32a5437b000a7e684a7fc4f6610000000000000000000a51ba331421a0e500a54676a53008c6200000000000000000009d91964c31d956c009f76dbf02833e5c00b16c8e4255c2b1a00abd0a9b61da01a000afb3f489af77ed200ab0ba7a8a09e4cd00adc57501358d21400a7f076f2e36e4a900ab891c8d8759acb00a562fe44614a6cd00a7ca67d5bd3154000a1096c7cd086422009f80eb27155faa10095dbbb0749f6688⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,104722,0xa52025c4e54f307000000000000000000000000000000000000a17814f894e18460000000000000000000000000000000000009b488543d9371b200adafd68219bb0b800a9113043cb511fd00ad024c28279569100a73b54a0f05ab4900ab0e0fee9f95cd200a526b3f5b19996700a7d97f37fe216be00a1a542230fad2d000a51840c48968b77009d19620f1da555c009bcc3b01ebff80d0093048dae290cf13⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104897,0xab033c2401f6d6d00a54539361255b4f00a935657a59ba0f900a3765fa7ef1637d00a741cdaa504da7200a15adc2857b164b00a51527733261c11009dd931fedb88c7e00a1368a11f19ea53009907666e4c713c60097ea133f6ae28e3008dec8b412b1d672⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,105983,0x9d7362d5735aa2e009d7fa8fad1df783009d87b8a6c0041ed00999cb612d0043bb0099df9fbd2622beb009b02dffe871f5726a91c514e1bd766080093f25b26a0df45200954ab7248e9a88500a738dd0e30c4aae00a182e98b64afda500a5708626ad65bed009fb67ca561e95ed00a377444e5a7932e009d8d369df44b34b00a1381cb07428161009b0ef8bf1857db3009d46bd50b2c7ea600957c9df093180f900951409de8390373008b57ab4e0688884⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,106846,0x99b77a801e8d4940099c4bfcadf12b810000000000000000000970372590f2c92900972a4ee760ad79100000000000000000008f707ffd850aff70091539ba856e112200a3708cd51df17fb009dc308eb2cf2b0d00a1af68409500434009bfca10a2c47138009fb75987f4b656a0099cdfef7a8ae575009d754cb01bf227800974431ca251d2490099abdcfcb81a1f30091de93b92e30aea009169f7e040e99370087b05a68e207e6f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨298,106860,0x970d235dff1e1c30000000000000000000000000000000000009359f071ff7543e0000000000000000000000000000000000008d2f381e93e94b7009fb41cb33eadb66009b092cf511013e7009dff6a85979a7cf00992c1647a96b4fa009d063bc9c3e6a4a0097133c67cba86e40099c384d9fcdf5bf00938309eac3b70be00970745a8b2e6329008f009e92f0e923c008db5c4a9b50d8c60083e05cc655fd4c6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106914,0x9d060daca7a76f800973c565b8729af4009b32f77ec0c72c20095657afa1cadbb90099399f01e86c7830093459895eda6ce8009709bec35b09e61008fb6248a325868b009326381c90e05d20089e864086332db90089d5b2c2b47aea5007fa8d89389a940f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107588,0x8f627abf5fec0f6008f6d828099a4823008f74deef303ff31008b8e9695df8cbc5008bca5882c3677b6008bec20be7f32cd40083b0dddd8b113a70085f1d30d9ef45ec00873f67341d549c5009938bc70760ec9a0093788ea7066ed0400976b0d1897556590091a4adc3f1e7b2300956d390ab04836d008f79bedd3cfe67800932cdd6009c40b9008d00adde80d5104008f3b7098aa856d400876c1c975c55bbb0085e736bab5b6f3d007d350b4295165d4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107862,0x8ba7925eb1d6de5008bb3c524a3c4436000000000000000000087fc8c922bf2f87008921d57e0bfe32300000000000000000008160fb3c5cd729e0083596c9414d18f600956bdd3181b3416008fb5a5f0173466e0093a6416a8011b65008de98f457fcb76c0091abbc67945a14e008bbc2475ff4f8c9008f6aa31a991d6dd0089392336146bf91008ba2d906719e6c30083d86c7852025af008348bd81e4f6ecc00798ffcfce32ed2d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107271,0x87fa674c047be64000000000000000000000000000000000000854588f41136a970000000000000000000000000000000000007de4697e67faf3b0091a08f0167783f7008bf561efb1aa29a008fe61d9b52dcd7b008b1a6e8d357b42c008df1182ece09594008902ca4ecda5bc1008bab231fceb24fd00856ba85945670720087f09a494cb7a5a007fd67faae10993a007f0f5f56e7221c000714b2d4c34218af⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107073,0x8dd3a6e5036215500891953372a77657008d10cb515c6dcde00873c7eea39fa71a008b150cc7ed9bc7000851dc327a5cb0dd0087cf90038564043008175ac436fae8d70083e7f7c7f3f7ff8007b2a5897bb050210075ec2a9ea710f3f00698ec15b395f1e3⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108293,0x8109c58f77ae379008116fbedf85e93800811e7709b787e04007be38440dc496f8007d316a814d5e240007d50c184899095000717ed6e8870d9c30075c6598e6514902007736578728ad03b008b01c6dd38a26d3008534a6afa94e82000892788ffb42716b00835383227b6797d00872139d4df51fe90081238ff436b752d0083c182582b57eb7007d648e1212b96ad007f89bd7fea7c392007767827b953253a006d82ae5a2dfba6800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110224,0x7d0b793c1437dac007d176cd9c5e574a000000000000000000077e85d2dae95c11007933258c3ec57e100000000000000000006d205ef559fb6270071d482e7c946d8100870d6abedb279650081402f254a7821e00852f0064ef79dbe007f58ccbc84e2517008321e1a0262a3ce007d1f5bf55f44580007fbdc5e433fe617007959fb836acce87007ba52406c46a74200737301b21ddc38c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111479,0x790f3fe1ecacd3c000000000000000000000000000000000000750d49defe18bb500000000000000000000000000000000000069295bedab1f4fe00830f2718a5521af007d40b16c3e9f14c00812d98773f33c63007b55716c7708d8f007f1d657db1505c4007918c158eaeba36007bb463346a4b0c2007547cc36c53cea90077a135d4f8b3c10006f180c1a9d7d2170000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112432,0x7f0a8a4d50855c600793a1685a3b9833007d256f6337d25b300774a611ec3c9e72007b10c510b3bbe0100750844925b1a3d0007790b080f792acb0071128e48e6b0925007352c10abc7173f0065637c68a5e1aa10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12101823791736310704039126677959296955400476660902519610862649

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
