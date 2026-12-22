import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,29⟩
def factors := Factors.ofNum 4253 5065 4402

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d33e2603b320536000000000000000000000000000000000000d53e2603b320536000000000000000000000000000000000000d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨41,65538,0xd5721b8175fe47d00d544134ba1d1c2e00d5edfc956d35e8600d5b0aa12348b98f00d749427d2297abd00d71ef76e51d420a00d7b5941712e866100d777a658568068100d91c5c986a6356400d7c3a8aaa0abff900d91fd78c87940be00d338bc884705d94⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨35,65538,0xd77c7b6ba0dbc2800d77f0550d3930e500d780b025fbfbcc000d744580300d519a00d7519fa4351946b00d75930b43d47ac800d337ea6a2140b6a00d51cc25cc1afdce00d562aa9457f523e00db7da8c4189196c00d75edcdd256ef5800db9ef8d7d0faf0f00d77b0b8680dba4f00dbb1bb0e7ece61f00d781d2f25468fe900dba451c73761b5900d75dfde500b16b300db4a10036fc44ee00d58d73369aafe9400d75156f3639889c00cf1b4727470bde900d7774ad7068e1ee00d779d4bc39456ac00d77b7f9161ae28600d73f530860cd53e00d74c9aa9951180f00d7542bb99d3fe6c00d32803c06f01d8900d514cf07e8906de00d55ab73f7ed5b4c00d9048a1f0170b7200d75a58afbb56b9b00d91ba879e555b1f00d7761a2c4dea89c00d928f019b0c194d00d77ca25dba1b5ae00d920739dba8efe000d758f8ea60a9a5800d7c479aa06f40e300d5857fe1c1907a100d3b5ef2e6b4de2e00cf083e1b34bd803⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨42,68926,0xd70e4ca0777207700d710bdb872257890000000000000000000d55f8cea3aa687300d570fb2d63b53910000000000000000000d140fae5c3795c900d1ea0fa55d7a66b00db9fb8b3b13f49700d76c6155036036600db81c8591783fe200d74d287825a173400db4e137480c5dc700d7126a504a154a200db0276ed685fc7800d57c49109547b6300d9324b849bf79c600d3374ec331f50e300d39bdcd8ee8396500cbb3bb30e6e0fd20000000000000000000d705099cd6adcf200d7077306866ac4c0000000000000000000d54e4050b51e1fe00d55f7b11a492fea0000000000000000000d10771dd13f618800d1ae13b202b48d200d91e8af0d46453d00d7626422ca9827b00d90aae1e16dc84c00d74366529f5e76100d7cf26492d7a09900d7091a62bf1693b00d767b7fb8b6f1d700d56aa84554b9bcc00d5aad15d33ff5e200d31890f2b48e41300d11798f122f15b500cb0bb2e597168bb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨40,76230,0xd51de091d5b5fd0000000000000000000000000000000000000d34872fc484ac4f000000000000000000000000000000000000cf4ef5b99bdf22c00db1f51784a2e15b00d5e6b9613828dc100d9e17b54498dd9f00d58fbd50b63732600d972be079b0356d00d5207dd182eb9b300d7f6f46e77425c800d357a60b1058d9700d5fe9f34454670c00cfcc99494706d7300d13d2833dae9d4000c9241dddcf2c3c0000000000000000000000000000000000000d50832c139a8467000000000000000000000000000000000000d323748ae6149bb000000000000000000000000000000000000cde0e0615ebab1b00d78eb247c48e8cf00d5cd4a66a146e7500d74f51a34658c1800d577c8ab860c9c300d702f6f4d31a93e00d50abbccea1959c00d560d909a9f6b8100d332247614c894300d366fa736e6350700cf6745ce61f019900cdb1e31c097e44e00c74a07ba2fda91c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨158,81584,0xd59fad2b146a38600d3c11e90d46f21600d5481d11e00473b00d352f7325111d7800d3d698e107989da00d1b2da79590da6b00d326b31a49e941300cfb555c36f736d100d10d83a9c188bfb00cb99b2b03402c3400cb1f33cb47b59c500c3758f91ff786f5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨382,85643,0xcf2addbf4ba0c3f00cf328f6106598f300cf379cfa0fd26d700cbd00dbb7db651000cd06f2a0c11062100cd1890ebc6a010900c55808a3cf6f3f200c795aff68a7540900c90a419229c7b1200d5cc2af4f2df01700d173f8ef946adcc00d551cc1a529a23700d10917934dd656100d3b8807e5acee3800cf3b0e4bdbbe7e000d1e2f230a9f20cc00cd23befdc1defad00cf65b91d10ae6a000c93110a9ac31c2400c7f1d6984b16b7e00bf967588096e52d00cf2b98f42a5d54b00cf334a95e5161fe00cf38582eee8efe100cbd198613e16e6f00cd07b7f3a140ad000cd19563ea6d05b900c55c369dc305d7100c797c6f384408c800c90b4d10a6ad57200d5232b77c184b5400d174c2cde955b1d00d3adb4f5650cc3200d109a926bd9d6b500d319530ad4a0a4000cf3bc980ba7b0ea00d136b7603f928b300cd248450a20f45d00cdd1db3c700800f00c9321c28291768400c731bb5b4aab7f100bf9b50ba8af067e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨441,88387,0xcba2569e3e3cc8f00cbac2f4af7a417c0000000000000000000c94bf44620eefce00c9732eb7adcba720000000000000000000c330038ab2ce06a00c5204c05c5e5ed200d357462dcaa58e600cf120a0accf00ef00d1e89df6486820c00cd7a667349baa3700d134faf22831e5100cbb3059907e075b00cf4d0c0ee3454fa00c98d3564bc3d7f000cbfa061c69f25e100c58e14e4898a24e00c53044a2f41d03b00bd0882b32cca0ef0000000000000000000cba412316905c3200cbadef3264bff460000000000000000000c94d3d39170084700c974877c71205b30000000000000000000c33029b9770511800c520b181b1c4d7f00d1b3600a3641d8b00cf13327f333abfb00d1377d2f41452ac00cd7bf94d759431e00cf8b524eb0a02ab00cbb4c87381a77ce00cdac9c0e7d5e27b00c98e98335b7a12600cb47f051da463ac00c58eaccd447c27200c37c63db6e3343900bbdba12aabe6512⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,89702,0xc922265f219ae87000000000000000000000000000000000000c5dea8027c05f51000000000000000000000000000000000000c10f2adf390b57200cfe34be1c87fc5800cb7f8c3da83336900cf53278c745bd0400cb0517b3ff29f4d00cda6d1e18c37f2a00c92766a9afa875800cbc0e6a22ba7eea00c705da98e7b1a5800c94b5aeb62a6aaa00c1c59852c88e34500c186666e8c4ed0e00b92b3f2e549dec7000000000000000000000000000000000000c9237b132c0df9f000000000000000000000000000000000000c5dfba4e067053e000000000000000000000000000000000000c10a3efe3cfa1eb00cf32ccee45f20f700cb81c4ac26654dc00cdb0da133944cf600cb067f9ec107e4400cd0eb6b3eefc24600c928bfb85fc863900cb210a743ad9e3400c70671ca7ec015f00c7ada8b3b6e990000c1c10d01553873800bfe96f6d55bd81800b9096def1aa6f0a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨499,90678,0xcf70858624bad6f00c90b3e4eac1740800cdfeff842e63d5d00c7668eb0582bdac00cd38a497ee3981200c58b8daf274966300cb41075d80f76a600c349cba33259cfc00c7b83257edd35f700bdd2e6468f9bb4c00bff34dcd398f18a00b52d1d29c33d9fd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,91983,0xc1cfa69ca56aef600c1dda5dd1cabdf200c1e6d73db3c5a8300bf3a46b1291081e00bf68e948de8e81100bf837bbb59f523c00b7da40a26c40ee600b9e93dc5ff54ea900bb3ce2fd3d3157e00c9bddc99e9bd71800c55e43fb4dafb5c00c92fbfb349f716000c3cccd0ac40ce7d00c769daf2656a1e400c1ed1a94cae698b00c564e4c3c74592d00bf94585226f2a3800c1ca0311ff5b40400bb691d34b6d40b600bb0fa4c1cf3c43400b1f7ee4311b242d00c1cfa69ca56aef600c1dda5dd1cabdf200c1e6d73db3c5a8300bf3a46b1291081e00bf68e948de8e81100bf837bbb59f523c00b7da40a26c40ee600b9e93dc5ff54ea900bb3ce2fd3d3157e00c9bddc99e9bd71800c55e43fb4dafb5c00c92fbfb349f716000c3cccd0ac40ce7d00c769daf2656a1e400c1ed1a94cae698b00c564e4c3c74592d00bf94585226f2a3800c1ca0311ff5b40400bb691d34b6d40b600bb0fa4c1cf3c43400b1f7ee4311b242d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨418,92829,0xbf26611d1b9516700bf2e690040741580000000000000000000bba7fd13898fb0d00bbe04b1b250d86a0000000000000000000b58b369dc23d1ff00b7609746d6ccb0200c71a20b81de90e500c1b9923c32037d300c57d46cb04fe1d100c1205347a74241e00c3c4ad0c7f2c0f400bf33ffab113bdb600c1c5e46a1c7fcdc00bd02dda1e80893d00bf3c460d80a6a2100b7e03d7c7830b5700b77959a8698c62400af3a008f9f6ea560000000000000000000bf26611d1b9516700bf2e690040741580000000000000000000bba7fd13898fb0d00bbe04b1b250d86a0000000000000000000b58b369dc23d1ff00b7609746d6ccb0200c71a20b81de90e500c1b9923c32037d300c57d46cb04fe1d100c1205347a74241e00c3c4ad0c7f2c0f400bf33ffab113bdb600c1c5e46a1c7fcdc00bd02dda1e80893d00bf3c460d80a6a2100b7e03d7c7830b5700b77959a8698c62400af3a008f9f6ea56⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨484,92798,0xbb803069f8683a3000000000000000000000000000000000000b92b31fc6448c63000000000000000000000000000000000000b357a05e83a5f1400c362b472148163c00bf159dc30cf576b00c1e05dd22e59f7900bd6bcf1976ec3d600c11efff2962e53d00bb880467dd2aaeb00bf232d3fcd93cce00b94a312c52f359c00bb9aac4ba04af6f00b515defff84fdcf00b3d95114b03ca7600ab6d4782e4369a2000000000000000000000000000000000000bb803069f8683a3000000000000000000000000000000000000b92b31fc6448c63000000000000000000000000000000000000b357a05e83a5f1400c362b472148163c00bf159dc30cf576b00c1e05dd22e59f7900bd6bcf1976ec3d600c11efff2962e53d00bb880467dd2aaeb00bf232d3fcd93cce00b94a312c52f359c00bb9aac4ba04af6f00b515defff84fdcf00b3d95114b03ca7600ab6d4782e4369a2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨571,92660,0xbfc0a6ce6b49f7500bb5f5cb6e8b015b00bf300b4cb2d034700b9cc9bffcce3aae00bd6a85cc2f9e40b00b7eda1ab15dc0b000bb6ae247d317c9c00b590aa6520a174300b7e85990ed7dd7b00b12027d059a74c800b1133ff649144ff00a77abbe3a3ff96a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨349,98119,0xb545850839b300200b54f4bfa31141f900b555b7d711d835b00b1a0813cf14687400b1dd96864a7aa9300b3003237f2bff418eab26f46ab16c39000ad2eb2059ed934900ad8b50a6dd501fe00bd96923574f6f9600b917e8eaee8fc0f00bd038001c718ec000b758f8ea1a382da00bb21a534556a3f800b55a17caf73e77a00b90c2c0eecaa00000b30b3d2c8e1b38f00b545e1166389ce900adc3ffc12ef096700ad6a27c293eb4af00a51cc3c3df0a0bd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99332,0xb1a2c0ba0181f7500b1ae02a470d80c30000000000000000000af1c12e07fe21e300af4124990ab832d0000000000000000000a7f2d94d1b20f0300a9b8b805c3bda2500bb0784501c40b0000b565fc7f214f0ff00b94cf1f2fdd982200b3b53b41f65a53e00b77210d5e34dc0a00b1b5d7fd6ff456a00b55bfaf446fc4ae00af59c8fa006e44e00b1c7eb415ab9b0e00ab2d23de4ca241800a9fce1b3cb5193200a17b2b4e90b0c20⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨383,99606,0xaf155513fc8d943000000000000000000000000000000000000ab94f5a7ba3b96c000000000000000000000000000000000000a5b94620429792700b75572f28224d4200b1cbb455823da3d00b5aefe66776b4f700b118df82766526700b3e0acce2d7d5c500af1addf49d31e9600b1c7a2251b5fa7800abbe067074290d500af2cbc90d71624000a7601016f0b0f7d00a74eabcc3a999d2009dc173a46d2e194⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99904,0xb3c068012704b2d00af2ab6ded431ba400b319f72834d534d00ad6b868a49f1a9e00b1386d30008331e00ab6aa1298a533ce00af22ff5a649f14200a912b4daca7b74300ab6dd683201f64a00a3775f2c08d081a00a391e2cda7b62a20099e4eda21b7bd18⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨327,100985,0xa7ab7643305500a00a7b84b4319b55e400a7c0b8c1845503100a50c42ccf606acc00a5331b2c0f4677500a5493d56dce43848e9d813a548c94863009f835f2c552f6fe009ff7921d37d719600b127d5e2bdb8b2e00ab8425930908ecb00af6f2e84e2744d300a9d135ad97bb5c300ad8ed5601e83f5600a7c676a45ade27900ab6841efc8d194600a55748e2c5fb88d00a7ae4d5da75aca900a11f57beaa49bee009fe99c5ef70ad0e009774c1b138942e8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨300,101791,0xa514d9f2e09dfb600a51c3dd3d006f9e0000000000000000000a1725af2a2ada8c00a1a1c64858afcea00000000000000000009b4afd83a36b8f5009d1eac42a30b4e300ad7d87f7d0f8d8900a7ef052bba0d3c500abd6b46950d6b7a00a727463336e9d2e00a9ff7dec96fe07000a52162425a6deca00a7d76c612765bd300a1c149ea909259e00a530844cc9dbedc009d84bc99bd3805b009d5d28793608dc10093f6bf10f92f99b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨357,101808,0xa1723ae2c58eb590000000000000000000000000000000000009f0b0ebae63a67300000000000000000000000000000000000099278dd10b4066400a9ef721375ba85200a53f0f961fcd21e00a9321f9001ae74900a37dda657ba5e8300a74ebb36d8bba9100a179870814d7c4b00a537dceb6a74894009f25801ca5939a900a196fcb22f35a060099cf792b11a279e0099d122b3520658000912f0c64e9a2267⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,101938,0xa7474db2322ecf000a1a1b8a70f4bca000a593ae06970b355009ff2c6a571e22ce00a3b763912a3ca9c009de980c08394efe00a193289fb4a7eef009b6edb83146d9e8009df6d823fc607e20095fa6c9130f17a600971af12ad7360d5008d35351a8dc428d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102575,0x9b26ccf01e85bf5009b2f178ffeb70c5009b34a0186a3014a009776e8c0a58b5eb0097a8f1b993453740097c53ae6d4f2fdb00910d1b9ad533cbb00931871cb16de86b00936189c9ec65aba00a3ac7a30b940a1b009f10be986cdab0800a305fc3b37f57e1009d423aeb244726c00a1193cad0853045009b384a2af602b8a009df7fbb7ba9a45f0097d701a1156d918009b2e54a651ca1ce00938fe5c92f17b4600934afb093ea5e490089d95d0e1096516⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102784,0x977076360bb4af200977a43d48b3a346000000000000000000093e7eeeb54c377d0095134f7cddbbe4000000000000000000008d5d273af2af26d008f642076aa4cee800a1085c409e0f458009b4fb774e6915df009f428c398fdc4e100998c32724d43bd3009d5b1cc005f880a009780fa6585ffc14009b3ce6ac0a5a0f5009527cf2ad250afe009793a5a805503a7008febdc9206cfacb008f3a547b16dbd7a008314813d412d609⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102631,0x93bf9ffe391884400000000000000000000000000000000000091328f4c52fc9d7000000000000000000000000000000000000898ad12510ed8be009d39ebf175a78a100978e70946733b95009b7f9ef6f99ef0a0095d7372f48373fb00999d5a2c9192bb10093c905dd08392dc00977822cf7f182ea0091551d1b5746eaf0093cce78fb266c87008bb804797946b43008787855a2ae394c007ba7e87e4591c75⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103113,0x9971fba524056da0093d4a4baa54ebdb0097c034d7183f5e8009311f0e92cb3b050095d923c933929390091016c03c0c747e00939953c6ce6892c008d59f3e3f4dbc18008fb174051b56a5d0085d2338a814acd1007f87b7a4052861400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105194,0x8bda97a0feff7c8008bf26579f0dd82b008bffdfd520124d70087a3e5ecf66c49400890ce26cf97b140008929e6443b64f1e007d200766fbdfcf00081603752132e11d0081e22ca87b1c2540095a296b19d95b8f009106e79144214a80093ed716a434b83d008f292522113c6c00091eebdda9d0b0f9008d04876ae8e478e008f849473976d15a00893c3ad18bfef36008b43d64cc084b7800831780a378ebb1c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107967,0x87cf4b3db0e95bf0087e4b74cbc49a0e00000000000000000008391fe366a963c0008502214c9b8386a000000000000000000077b1e94319ddcc7007d6b31b95d20abd0091b6079d726f7ed008d101ac01a24761008ff5ce492e1b664008b29e826185e017008de5a0e859814c70087f2ef5cf7a4ace008b73ea2c03894ad0085255a19fb3977800874f6da4cc68c0d007f2036d872b5ccf0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109882,0x83c55a65a2250160000000000000000000000000000000000007fadea55c6ee09900000000000000000000000000000000000073bf6f86f598ec6008db0ddb416ab6cf00890ae149092be5a008be73f765dd158600871edbf5229256a0089cefc18a2c41c70083d61ab9442dbb600875eeeb54682ac300810af62b8a9e12c008344f7d2710a1c80079b230bc0ee29530000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111168,0x899d3b02abae8af0083fafedc19f45d50087cb1fd9cc854ed00830c7b01c511bb70085abc6a4e3b325b007fab7534fff5e140083382577312d209007bafe80be246664007f04279b78076a700710b73141c8dfbe0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5846623514515132896689508283959800062000735576834424135188064849

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
