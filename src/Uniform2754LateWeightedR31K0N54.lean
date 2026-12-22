import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,31⟩
def factors := Factors.ofNum 4297 5341 4484

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34f7c238a8bdf900d34f7c238a8bdf900d34f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d54f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨65,65538,0xd5cc400a294f69800d5ccfe6d9dbb8310000000000000000000d7297cce16f43b600d72c10da1beaf480000000000000000000d748fd81bf3602600d75ccd573bfc45700d90c2a9a78ccf1f00d5049b835824f3400d965ed0fc6719cb00d55bf9cdc32219c00d9dd25ebcab93db00d5cd80237af1a6400db3d0f22dbe08ca00d72db3b1b188c8900db9cef25a1b58d600d768ed586815d5900dbb3f99f307315d00d196fea62d42fe20000000000000000000d728189dbd9194500d72894bec5312ee0000000000000000000d77e8116f22670600d781ddc2de5f67a0000000000000000000d7a5a44a8e990d700d7bf79bc1f5c53c00d57d7fc8a601eff00d54f85ae7fa1f4800d5fd261ed7e138a00d5bfe5985106bd500d753394e35dbffc00d728e9503f72c2b00d7c23580d1b927400d783ffe99b2744c00d92334c7362a34a00d7cf4937a6ad69000d91f36599dae88e00d1c2dbdb4d97939⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨85,65538,0xd72a1401786f137000000000000000000000000000000000000d708be227a88df2000000000000000000000000000000000000d3ef1e4835dd23800db29824a4a7b24300d7116b01acab1cd00db42f732d166edd00d726d7f41cd6d7a00db50a73a7cff9b100d72b057f47ae25b00db44a200881991e00d70cfd311b35c8700d9f6ac3d3078ca300d521be9c8c7853a00d5d6b05ed0bb23700cdff4969700fd02000000000000000000000000000000000000d77f7bd8ab28a1f000000000000000000000000000000000000d7543216574d6e1000000000000000000000000000000000000d53af77443b2ae700d7ac5b81ed4dda200d760068e95189d400d7d1a78a350c48f00d77b859ff34012e00d7e62b2aace80a000d780b6bd87f610000d7d5fc3b8fe5b8700d759bb8f9a30e6300d76b4d8a658c4d700d571f97a813f1f800d34338b2999994d00cf3d8f31b4ff886⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨203,69187,0xd7bca057081460400d75a6240299049700d79b6b9227b443c00d73a96046ae923600d761d121953f9ec00d5ff6ac621da7b100d70e426f744846500d5591bdd8afe92700d535ca67828c09c00d30441e32e32b3b00cf79a8cb98b78b300c9da1d982ef9627⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨324,76563,0xd3d55b6dd8bc15500d3de67d97a02b4000d3e459354ca966d00d1cbd8ab7e160f000d1fca59b6a9545000d30c39f4c56afd700cb565c8c22db4e000cdd40e2bf66593f00cf3a9799e1e5c5500d9fe10070b1def600d5ae39b8a9c287200d9a5bbc5437a36a00d55c11c7f11fc4600d93d8d929c5ff7600d3e865b31e64e0000d79e135b876509900d3150c777c9fc6e00d5839fbe040bf2200cf6be5f9e0500fe00cf0c15fc689c58400c56c2b53523915200d3d2da3c4125a2e00d3dbe6a7e26c41a00d3e1d803b512f4600d1c8a0986043d0f00d1f96d884cc307000d30a9deb3681de600cb4a943a72b48d200cdce2a031e5233600cf37a58575dc15000d775686f63af65400d5ac3473ce247e200d735fdac61a3d4d00d55a6796ebca3f100d5d45b9bced686f00d3e5e48186ce6d800d532f102f67d52500d313706dedb6a7f00d320d8b3aef5e0600cf68f3e574465fb00cb7699baeca6dc500c55c44cd9beb33b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨450,81804,0xd17f357bcbe314c00d1865c9ed9e6b240000000000000000000cf5c90b4155595700cf7f466dc0459770000000000000000000c90e12ba3b7084400cb2ce57dac61ccc00d7f09b83a3b7c2900d398a42e1ed51d900d77f7b37a0f85b600d333c6ac3268c6200d70b2ca2c66826e00d18b4f8f0e2501200d5409f990760e6100cf9631ea6114a4800d3106c92955547d00cbb3e96d4c8a82300cb02fbe8e2015b300c1b61f475cdd5250000000000000000000d17a8eed6e704db00d181aea68f0da980000000000000000000cf56bc9792af40300cf795148bbce3d80000000000000000000c7f3f3227c6250100cb21f0a4373b38400d56d39f3584bb8a00d3948cf3a6d0cfa00d51b4bfa0035ae100d330879634ebd8200d38c008ac89b42f00d1869c89b7baa0600d1dda61725520b800cf9027cf2a6559200cf97eb251bd512800cba8666d3cb58ce00c77f1f6f4888d6700c17594d6d0475ec⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨468,85397,0xcf1b880c80618ed000000000000000000000000000000000000cbee74a92003c09000000000000000000000000000000000000c5c8b33ad98076b00d59be79cb6d766500d14d6c666d6176100d53012f02c25c4900cfdeb2ff03464c800d390e98572f787f00cf1ff88a3fbff7200d1c09aaa0e1442200cd0c8ddbb84a7ef00cf55197ec93e50000c7b8f105429b70a00c735d49cc21178f00bdb07db8a2a17c2000000000000000000000000000000000000cf1554f9d7adc95000000000000000000000000000000000000cbdf607387dc561000000000000000000000000000000000000c599966526ec0f300d32fd4f3a2f465200d147c2152e40cc000d1c2ccc55ba4c3200cfd5da7214fb90300d12a372f9b158a500cf19ba9db80a09000cf4fa7902fd0a0b00cd04d1f0f2a54e200cd00fb8e9aca2fc00c79e7795aabd26600c3cd6b2b53934e100bd65ee25de6f19a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨473,88428,0xcfc385208a5126000cddaafb69bf511100cf42b364e3c11f900cd45c3075855d8400cd95aae9156bf3500cb6d0dcf8436e7e00cba7fdd65ee8a4b00c92b61f3e26e6bb00c91bddaf736ae4f00c343b64a23c961600bfebe66a55c391900b910e46b7d99a06⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,91548,0xc7916ef10663d5a00c79e59e748f1b1f00c7a6d5d24c8c9ad00c3e71dd2810979f00c51de48f3dd78fc00c53603b4283065c6abbdc12d927306f800bf28340c81f734e00bf8c6922422c01500cf8d05a7954f1ef00cb3871bce83f2c300cf0e6750d3e177700c999c8f217c37b600cd3e2a48285761b00c7ac9d88e109a7800cb2cca14b2c483c00c545523a93c607500c74e323bd1d0f3f00bfc9bd090ac50d300bdf04d4262f125300b5809368952e4af00c7926b09b9ea79200c79f55fffc7855700c7a7d1eb00133e500c3e8ddc5875ad4e00c51ec488c1003d400c536e3adab591336abbe5a7e698458af00bf29c1c9ed50f7700bf8df6dfad85c3e00cf0401c9954c8ab00cb391544f5c285400cd6472ac285085e00c99aa3272e414b900cba5b1db9ab169800c7ad99a194904b000c99316fcb33efff00c546323416eeb4d00c5cc25f6c38674a00bfcb4ac6761ecfc00bd51354063746b000b58490e6ebabe6b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨391,94025,0xc3ce2359de847b800c3dc5965de5c6080000000000000000000c122a94fe7409e800c1526d8a5f2779e0000000000000000000b9933aa213219c900bb8c0fe6dd981a100cbe209cd0d018c200c7773570ffe2b8a00cb3fb3b5504768400c5deab87d6f8d4700c96e6519855bb8c00c3e63f5b9830dc500c7583de57ed83f800c1724a51f80510e00c3a3594e0dbf5fa00bd1a7af914e6c6300bb592151b28982700b1ff5d3ac2100af0000000000000000000c3d8b1efe82a24c00c3e6edd0500edf10000000000000000000c12bb8bf013252700c15b8eee3fb785f0000000000000000000b9b06535193df9600bb9e4b67a4e668f00cf15a60d2f61c8200c77e9441ad0538100cd704a1d1682c2800c5e8358bbc8f55000cba61426ee4831900c3f0d7bece1dc2d00c98c8f0da7a74cd00c17b771acb8ee2a00c5e3149892863d400bd23be36989ab0b00bd8d950a0513b8800b30096c7f830762⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨816,95064,0xc10f7d4d9863f54000000000000000000000000000000000000bd75b5886193370000000000000000000000000000000000000b74c0c88219187500c917e0c6605602000c3b1b41f03e0f7900c76fdb286796f7e00c31265425afd3e100c5a3864a54211ed00c115f3db39512a800c38ca986e128d9800bda6ca37f8936f300bff1225c85b560300b926b90f74cfe6a00b791a2d3208ec4300af02d04ef8cced9000000000000000000000000000000000000c11c4899959ef4c000000000000000000000000000000000000bd8dad587166020000000000000000000000000000000000000b7805bdbf70ae7500cb4269c7866a14200c3c2aa3ed49777300c9a7c30f039541500c31da574c24ca6100c7e3486b0ffa47700c122d599bb3cb8f00c5c8f22a88d0f6d00bdbf44eb962e17000c31e57feb2b3bc700b9444fa151cbe6600b9ceacfa06b976b00af4ef92b54c668c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨934,95388,0xc7717fb98bf92a400c107d7e908de6e800c5e3fa39c68185300bf4e26603fac4b000c5128e65954f8a800bd5355400eec3ae00c3000d098a3fea200b9fb63e4c05aad000bf32c77c6c4a5ba00b5412392128309900b5db69fd347d3d800ab4c3abc4117f4b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨519,101265,0xb9a3860892f4b0a00b9b1631a4da037200b9ba7e07a8f087400b5ed81d4b926b3200b71e3c208acb6a400b734bb14136e4a06aaf362791e41fec700b13fe8d8399b20400b1a832ddf8b19e700c326595780335cd00bd8e67de5ca45e700c16aedba325530200bbd8a5082f22fff00bf83173683e5a3e00b9c0b21332d3e1e00bd52501c7e1565500b74301809e136d200b978f9f5b4809b900b1e806476d3c40a00b15c4ece9df70a400a7da39d2bbd22c6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,102165,0xb5f4130d8ce6a9700b70188470001afb0000000000000000000b337f26c7dd876700b36610f9cc9a2660000000000000000000abcfdc61bae1b6100adad3e8e22db02000bf5eaf7757e718200b9d30535d0aa71200bdad7440c40ef7b00b913a1b8ec46fa700bbca575f1f3a90a00b706c13a6e465fa00b99961414a6ac0e00b384c767bedf18800b5f03dd37f5c7a400af2f9bccd7e240200adb0d6ef045424600a518fc55fe5a943⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨357,102204,0xb333d7362d98129000000000000000000000000000000000000af9f7a5c4063791000000000000000000000000000000000000a97605ee1d0234300bba25a2cd686b4e00b71482397147cca00bb0089f5ae83b6700b54767a77d9a91700b9137c7bbdaca0500b33ac1e25b1320200b5f14b5a89fdb8200afd07584c840f6400b3300b61c94b76300ab402f35ac1044c00a9f63f33fe6475e00a1294e5c7551014⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨445,102389,0xb7fb0db25cfe5b600b34c052fb02ae6b00b73615c7696d4f200b187d5168a47b8700b54adf633075fab00af74ca27b7f431900b3249527f04e1c400ad0566a118c83e400af50724495c785500a7293020da7039600a70a0d8b14be671009d149fdc8b0af7c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,103561,0xab9013e4352cbf500ab9d44ee12e762700aba5eedf4ee1a8600a7c61f092d55b4300a908063a5c1f21a00a91d15f37841e726a9ff3c077bffa22200a3162d2d0538ed300a3722c517d6df1a00b5344ed1f1e83ce00af8d9668998852300b373a83ae8f737100adcd37a4a5235d100b18373b5b4a42d300ababd5f1092f58400af49c967f860a5000a92a73585e1070900ab605c6b563132c00a3aa79d0425149e00a328650f262f3ab00997ef3789d64296⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,104555,0xa7d8ec4c4565b3700a7e7350d7fdd1a00000000000000000000a51c3f58bda6b9800a5471bcbdea848800000000000000000009d93996eefc5206009f7834dcceca8c500b16cdcd75801c4000abd11d50d7df51200afb461724a5017600ab0bf4a4809f6cd00adc5fdeb559ac2f00a7f128ee894011800ab89b3219089f0900a563a9507beb8e000a7cb61ab153886900a10a38b1cc7a9f2009f831f8e702b1640095df82ccb90d9e3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,104705,0xa520e9d6aa9f5e4000000000000000000000000000000000000a1797c454d498eb0000000000000000000000000000000000009b4b5a860cc88e200adb08f43d812ba700a911b4c38b1701d00ad02c9e1f905f6800a73c0276e677ef700ab0eab2f4b6a13400a52779db53755a000a7dace7e4db112700a1a6b7d70b98af200a5195249a503560009d1b163f17b898d009bd18a8cff5db81009308abb79682365⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,104865,0xab04115c96a725800a54668be1f9ab8500a936856bb95b23f00a377eaad386832300a7432e39d71c97700a15c99b84b0163f00a516a037c98830d009ddc7044507b22100a138e8093cbafdd00990b18c75f4c4ba0097f593080eac976008dfd5fa561f1f2f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨276,105916,0x9d77340bc80f46c009d8389f56c9bc32009d8ba3fc43762bc0099a323999d895920099e682abc40f1cf009b0672e8885d4e76a91d7bb7b728594c0095000c054cb92f7009552ba89695eea200a73ac2129d7c76f00a185a2126d2c83f00a5731542726c120009fba0314c7b686500a37a63efbccb4d4009d91290183a8d4100a13b6cf66921afa009b12a0e2ae16fc1009d4c043abd6cfd6009585549ee9c50d5009520e7d83d0e27b008b6dabd0baca3ce⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,106715,0x99beced3d8489830099cc30bb77cbfcf00000000000000000009709d0a88c895550097311655b5e14e100000000000000000008f8519694a3fce4009161a79d92ad3ff00a3741b4827cae44009dc8242c74e29bb00a1b442c209b45f3009d01a74b62a6157009fbd55c9bcc8ad30099d583aa3cef846009d7bc129d9e1c7200974b3e13e2a43170099b6633e60ec1240091ef35b0f1d793f0091817a340aaf6a90087d458f13ba32e2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,106651,0x9713b2b195b8ed20000000000000000000000000000000000009365a4b1d7cbd570000000000000000000000000000000000008d43f5f77c1c7d9009fba6efcfc9d2c5009b0da9bed420502009f04094b3ee16e1009931fb8a73b5050009d0b9495b6a7417009719e0321ae32980099cf0ab543c7b8a00938f5c93aad8bf300971083e1e895dde008f0e132aecdd06b008dd6d71621f137200850797f3aaaf72c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106622,0x9d0b91929b63ea1009743faab3613c44009b3a72631891de200956f71b6eb68aad009942bc112f0f806009350a41e82dee9d00971356947385a1b008fc9e2c5b4c022c009334d1ad03ccbf9008b0730742cf699e008b028668a853bd8007fe1d8a8727a30e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107213,0x8f6405d17b3199e008f6f6d5cb137018008f7709b8055a701008b8ac25757e3fb4008bc9359abdd504e008bec8388e66f865008333a6e0c7f6d330085c91aa41a81913008730869e495f0b9009939811e36cda2a00937a1f773f79b9100976ca0d286515010091a73f43981aa8200956f58abc5d49e5008f7c13fb50765b500932ed3f22bcf54b008d0159b79f2b765008f3afcab9f585f5008760b63efcb083e0085512b6eedac8cc0077e07c4b2f81b8e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107808,0x8b8875884c67915008b94d63c01dfd5c000000000000000000087bb0fb36150cbe008901dc8c2c2c6db00000000000000000007f05be28f7c4aa70081d855ddf68d6e7009558f8e79048a6e008f9e99bef15af6600938f380548e3793008dce0fca4f50bdc00919152c57a9bdf0008b9d5685d0159bc008f4eb6791855177008919b1690392512008b6e11b5d30049200836dda317d730de007d5f74af3d57d830071111c333c64926⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107998,0x87b3b8ea05387d700000000000000000000000000000000000083fd8c202278acb0000000000000000000000000000000000007b05a1f38f323b000917842959018c71008bc3d616f6c82b3008fb280fd91c00f40089f674283b4c948008db34e653a8ddd40087be82bfc915745008b676df8ce50a3c008523e3be6f7ab19008778b7932f8bfc1007f13ae061d95406007507749772a906c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108748,0x8d950f61c46fd8a0087e5013b39589f5008bcef08b57d856d00870a14ec42549f30089c5864ede4334a0083c8b442ec1e960008762ac4551c27bd008107fc3a386a05500833b0fd6a0820f2007730109257cd5bf0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111079,0x7f7733ff0213f1d007f8c51af2e87044007f98466709537be007b08a1794c55d85007b6292fab22569c007b8edade0998bc4006d77b70f6bfec770071cb716f2af2f0900733a7b90e27af1e0089a1b86a940a5ff0083efacac31f2fd10087cfb90c8373dfe008306308bb463a320085ad3842011629d007fa06be9ec75f6d00832b95bc0c5feec007baad455d60d68c007d7429f7fb1697700736c97c946e07380000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114323,0x7b4522f7ae8903e007b56f1bd741ad930000000000000000000759e8a1d05eca80007721cc8d54c32ed0000000000000000000691b0128a192d14006dd9c36c773203300858d04026c1e45c007fd14b55228d3240083aaa881a5c8a5c007dda5213f1c014d00817a02b5cccb75e007b62be3f8021305007dfa34ee8c8c2580077549b11088e2220079524010d627ab2006f77f4f264d4f4d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116975,0x771799427764bff0000000000000000000000000000000000007180fa093d86dc50000000000000000000000000000000000006523d34f1f5ce49008160a904566d5ff007b992f39daac87c007f71ec59e29e2530079962a937f967e4007d3e4f86a0509ae00772474ee3c53a0c0079a05dee55aeb6c0073073838c8b9a010075270a96010c752006b1b2fc63ab63e20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118984,0x7d2a89cfadae30b007757c98f145eeb8007b3358849f9874300754e167dfd753580079019ee8ea1c8150071cf28354e1cafa007543f81e0db6bf0006d67286cd2d032a006fb9046c87eb9bf00615cdedf76c47b90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 182890459641856433651637683613433134980630325122310150869910280

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
