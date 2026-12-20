import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,36,28⟩
def factors := Factors.ofNum 5217 9570 5878

private def p28 : Recipe := ⟨0,65537,0xd177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨414,65538,0xd7b50da4179e45500d7b661fb7085dfe00d7b74182306eb2200d7ea8c0854773b900d7f52c1b75512e400d7fb39f7fe5c2cf00d72a6d4168b778900d7802390b2da7e300d7aea8c75310c5500db1f195d14e652e00d71502b1dd231a400db71214da80395e00d762d7625d4f14c00dbcfaad60aecb9900d7b7d9cbaa4f88500dd172d3cdf2389800d7ff11748a55cd600dd2e1e6589dfe1c00d7cb2150fa21e2100dba6754b829fc9e00d105706a6ae8e7100d7b6591203a56fb00d7b7ad695c8d0a400d7b88cf01c75dc800d7ec24dfd39077f00d7f6c4f2f46a6a900d7fcd2cf7d7569600d72c3ec497f31ad00d781f513e21620800d7b07a4a824c67a00d96e833644d1eb800d715c5adf5bc27400d9d79e427376eed00d763d8d1d944d2100db287e0dc9efcdc00d7b925399656b2b00db6554ca9caf11400d900552604b784e00db809299e203d3300d7ccf2d4295d84500d9f209b97546be300d1133dbe142e832⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,65538,0xd7ad05a15721a5700d7afaced162042b0000000000000000000d74a8ac4a2d9bf500d756255833006ba0000000000000000000d343389e9921adf00d3efb0f25375a7100dbf5f4ebdec905a00d7c666c15339afc00dd01ea064cc9e1c00d7ce3939b15d12d00dbf5efcc202f84500d7b17d269b6b85a00dbbad8ab4c27e3f00d75d9b499b0cd4100db2c866e40e551600d5364bdca57dc1e00d52ab4dd63a55b000cd0f7b7f6f1c2d90000000000000000000d7afce5ece34f0c00d7b2779510c3b4d0000000000000000000d74ce1c9c4f9eab00d758848f102df850000000000000000000d347251dc9857be00d3f42cd443ebbe700db44c41b383f89300d7c916b3f4cfecc00db4e6eec95cc2bd00d7d10f4dd8d49a800db4626baa2c3ab900d7b4491cc51f96b00db20aa94a5b755f00d75fffb39d4310300d9878e865b3673400d538b5ae08d0afd00d372b4fa77de45b00cbbc190ddccfcef⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨338,71889,0xd5e999d90f253b6000000000000000000000000000000000000d522ad94b10977f000000000000000000000000000000000000cfdf31faa7d5ca600dbafc4ffe8d412b00d774f50928cd92c00db7d8c1f434db6600d7437b4211dee5100db35c5461498a9f00d5ed81f229dbd1000d9b5c3de43b761300d52f405c147176c00d7b9fcfbf2c4f0100d16f5c0f9d370df00d13e79955bd632800c7906b3042e67b7000000000000000000000000000000000000d5edaee66442a02000000000000000000000000000000000000d524560a53a0da8000000000000000000000000000000000000cfd30900766d51500db19f7dca74cc5000d7784c6b06724e500d9f41fa26869fce00d74659620e7873300d99761cca05358400d5f19cfe3ffb70b00d921420b383dea300d530faff6f72d7c00d724c6aa0a5808a00d169f723dad10f700cf932715f08484400c76a2153e767537⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨443,79197,0xd93d952441b84f600d596220bb37eb2000d7fca2e1580d06100d53b3e1f76bedb200d76e3a64ed8da2a00d39f103ba7f159b00d5c0927efbf1e0f00d1a45ac11f80d1000d37217e9945b28400cd5606c5ee6c65300cb5df16fc7ad20d00c3347da6bf95299⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨480,84886,0xd10faf3dd264eaa00d117073c70f599800d11bd9f679062fe00cd89d953fda5a7e00cdc54a285214ef400cde7287fd24974d46c591dd00f6be47700c9205d42dcc38ad00c98a3db30dec21000d7a37a334604a6700d3545f76a38639a00d735bea8261640000d1e7385f71269ec00d5933264ecdeeb900d11f232c7e84c6d00d3b0aeb4f00236700cdfca663265eb3800d125c47491d87eb00c9cb09d75a2ba6100c7bc10233c4f0e400bf53f794a14711500d110425e338e0b900d1179a5cd21eba700d11c6d16da2f50d00cd8b0bb8c11749c00cdc67c8d158691100cde85ae495bb16b46c59aee1d1c5703200c921d2dc518a23500c98bb34c82b2b9800d7151bfc6c3f48400d354f8d70b3036000d59b7e92a64844b00d1e81a72280f27e00d50d12afb31a80900d11fb64cdfade7b00d323466aa5eaef100cdfdd8c7e9d055600cf9268fe570508e00c9cc7f70cef23ea00c72ab0f280a1cbc00bf58074f2d0a00e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨573,88948,0xcd5d026c3b903a100cd6617fcab47c580000000000000000000c9f6ddbb6238c6a00cb1f0bdb9a95cc30000000000000000000c32de4147468d2c00c56678b8c91c2a700d52dff2e245695200cfe117283dce10a00d3a946f0f63e99100cf479a106c5acff00d306f08a29febf600cd6c67dcfeb0d6500d10f4d01fe9bf4e00cb36bc02f35262a00cd76d5d21500b1c00c70a24ff8e22de600c502daf50efe5b300bb7c5f4844fae900000000000000000000cd5e74ac778863100cd678da3e3a9eb40000000000000000000c9f961ce221a6a000cb205a2d2294bd90000000000000000000c332a0ea6dd157b00c568c7a54d5496400d390511ce5a06fa00cfe2dcba29d287600d31b7e5ae05228b00cf48d7b4e9ae85d00d160014504aed1700cd6ddfd59cafbcf00cf6dc8115e6137500cb38121fa6918b700cbfeb965c1d3c3400c70b6fac730d86100c36120710602f6800bb7c24ba186dc0d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨615,91198,0xc9b652cb6f32ab8000000000000000000000000000000000000c7464b108421ffb000000000000000000000000000000000000bfe684dac2820ec00d18bd52ae94100000cd381ba52b0392900d10fe6be1f53e9800cb9e63fb18a74ad00cf476fdbdb789b900c9bf6e401c5f3bd00cd48f40997a24ab00c76ca726823111300c9b4e066b3deb7e00c1f9dc64c242d6900c121719f014ceaf00b76f98153564ddc000000000000000000000000000000000000c9b8f2341c5aa3b000000000000000000000000000000000000c7486e7ce84c780000000000000000000000000000000000000bfec5c60eb623f400d106d0c2f9c41db00cd39dd0b558c2df00cf6b29bc1477bf400cba0c2c920ab66a00cdb70c1e282861900c9c214d817cc4bd00cbbc10f0f01356100c76ee3c64ed0d3800c929d98b6111fd700c1fd28fd41dbad800bf8d8900c3cfbe100b76750059e72151⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨662,92740,0xcd46fc96f51d6d600c98414eda78ec9e00cbbb85351dd2db900c7f8804bd01e7fa00cb04f318f9048e500c706ae7fba54f9300c7f84bc96d4d4c300c3888ceccf9134000c5313fedf469ad200bd7d45b2c42023600bb87ea73063061800b31300fab99215e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨482,94638,0xc309ca72b0fcf0d00c3131609593cf2600c31930e1d6f062f00bf2d5b20c17284200bf64dd73ba5b0a900bf847e4d05f752c46b7039a6f3c106dd00b94e2324e3dfab600b9c429adde30dc200cb2531babd70cc400c5c759c133fa40d00c981893c472e03400c51f65c43cd281a00c7b22361f059bd400c31d59a372ef12600c5860a0d4e201e500bf989045524dba900c194e89e3bbcf0600bb06329cf0c496f00b900bb60124af8c00af6e63997a308c200c30ebe20a0c8ef900c31809b74908f1100c31e248fc6bc61c00bf35c48cd0dd7c500bf6d46dfc9c602c00bf8ce7b915624af46b72e6f7b66071f200b95bf246ed8917e00b9d1f8cfe7da48a00cd64f8fc0c8645e00c5ce2e3cb95921300cbd566c693e9d5d00c523d5886ae83ce00cb0849ba272921600c3224d5162bb11200c7dae25d130ebae00bfa0f9b161b8b2c00c3ecfcf8275b9a000bb0d1a2df5994d300bb3894228845a7e00af8d3e77f37b4c6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨829,96246,0xbf20f58b2d9960c00bf2aa6ce7de02350000000000000000000bb54b95a9a9ee9800bb91e9a159a844b0000000000000000000b382850abf6cd7300b5a944dd3e2979800c7469b7fc38fae600c1f7ae2a4ec423100c5a67cccf1e3f4100c13899a9e817da600c3d4df6fe7e2a6800bf316920534011600c1a7a448f1fb00700bbbac66813b26a100bde68bcbaedc1c100b736b60eaa9fc2900b5308a2bf4960f700abb184b0ff8089c0000000000000000000bf2c9f87596966500bf366e1b4d176dc0000000000000000000bb68fc644f734dd00bba6d94f1f6521d0000000000000000000b3f6e681499ed9900b5d585193d715fd00c98da7731e69ff800c303e6e5fe5d46600c901320963611d200c143321f547c0da00c71d6ee547d1e2100bf3d4465fe93bd200c501e5eac80f25000bbd023a3168b9d800c128312a46bacec00b74e236068ec52200b772c93a645a73d00ad0e4d0d5f22bb3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨935,96788,0xbb42aa8c305de82000000000000000000000000000000000000b7a29d2a580c0f4000000000000000000000000000000000000b13426bf6a429c700c362ea10075aa9700bf11044b48fa13e00c1c952b0480672c00bd51f7387b45b1c00bffbd3f3d04ac4900bb4b11a7fcc7eb800bdcfd2853f5909a00b7dfe0c04af9abd00bb131a62e45e13500b32f2d31e7dfbbb00b1590db75fa769000a7a8796396b179b000000000000000000000000000000000000bb5847cfc0e8d12000000000000000000000000000000000000b7c9ff7e30aabc1000000000000000000000000000000000000b1975c97c9808ed00c5b01e5a63f432100bf1f6a27f3c02d100c51666ee8058acf00bd652aefb60e8cb00c33525cf74d504100bb60e99bed38d9e00c11a5bd04dc85c000b9046374302d9ce00bd4ef230476b4a000b35e67134281d5300b3a41ce3334623a00a91e3b151b30301⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1113,96888,0xc1d3a3d45c6678400bb3ead9086c82a200c12ce640df7991700b98c9567149461500bf4cf9445b20a9900b787707e9d59c7100bd2bd6992aed11d00b5173f98278759200b9519b51525e65500af40420ee8690d500af99e9f10a4fc9700a506dbb3fafba9c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨639,115962,0xb56e574b0ada01600b57ca6bc599cff500b5860cc7b2491b500b160212f314eb5d00b1a03051e68143b00b1c4b052da7342546a9206eac4dadd9800ab63888a8d12d9400abe1cdc5b6647c400bf93285028dda8f00b9e05c16de4b38800bdb14d12bbf786600b7ee3f3b1281ce600bb8c99b8a0f5b5000b58c74007f8c1c000b925daa57675c7500b1dbd9b17f3063c00b50ae74f2c53fe000ad178a8a98700a300ab3625f1d7f62de00a14077e7aafe20f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,113369,0xb182152ec0534e900b190037a06e5cc50000000000000000000ad8f58c6fed4ac600add64f3740dbca60000000000000000000a590483e556fca900a7b6dd18729e85f00bb8aef8239a292700b5d40d3a712c4e800b9b2389d015167c00b3ed7e6957ea3f600b799a88633760d400b199be859ceaf9a00b53ee60d76288db00af02d7fee3a0d9a00b143f616c14cb6500a9442d2aac6af5100a75601013fcdc39009d68e0996b125e1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,111731,0xadabe0ce9b55d8d000000000000000000000000000000000000a9e88d6f2352460000000000000000000000000000000000000a33225d922ff36b00b795d9451c3498500b1e0a4f0fd3035700b5c57cc52bcd72300b10210a8156953200b3b5664aaa326fe00adb77ea9135a94700b15d6eea7304b7a00ab17e875d88983700ad6cd533ee718ef00a5329c544d16ec200a37cbe123bf1ac4009956bf26c670941⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,111000,0xb3b2227ecb7b54a00adffc51f2afc69a00b1e7d6c94202f5100ad143f43ec65ee500afd7b531b66b2ac00a9d5b4c387ee18e00ad738c9a29da77600a71b40798ae517400a96bc6e57dd48ce009fd06f61cf9cbc2009f71aeac999f20f009514bd8f616baf9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,111750,0xa5c2afd7079459200a5d34ed40083d5700a5de3961f62962e00a1adc771e67f87f00a1fde2dfc13938c00a315c3dd1aa65054699359dfa1dedf05009b95a1a4d4b5157009d12b34691322f200afd6fc08997ef3500ab12a17666ac1ec00af05dfb693620f400a92477be187cf3000abefcc3b6fa568000a5e5a94b401b10400a97620802b1ca0000a3243f421628ea100a548ee1c4339522009d3eb1bb0108362009b5be58ec7124d800917116caee1f59e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨244,112672,0xa1df776936b472800a1f03ab2f7cc5ee00000000000000000009de10b5f78c3fef009f1c78003685491000000000000000000095d6d21e98bbc980099000db65e7d05e00abf4d47c3d3847200a7210270ab771c400ab148e56ed734ca00a531f1401f6f14200a9056134ba5fd7c00a1fbed95b3e600100a59293755d5ed7b009f39d2d4bb8523d00a18a9e66a401b73009977644fd6e94c20097a7a80e59e7330008db5756336ce550⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,112791,0x9f08d9e424685d90000000000000000000000000000000000009b2595efc6ddb2f0000000000000000000000000000000000009371823e896c44900a90a86e5c9b8eed00a331ac13f1f11ff00a726a00ba1386a700a144742b53abee700a518521102bd049009f0ff5231afd9d500a1b6caecadae5a2009b515f8a34edb59009dbd8971bd1511b00956b09c131fc9d60093e1b7ee66a31970089a914a8c5c122d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112802,0xa51f65031595b2a009f47816242fb7b100a33d956454612a9009d5b7f386106c7400a12d86005c3e98e009b21c7aabba0667009dd190d11ce45100097562383caf56fa0099c06a60f1883ad00911b1e8d19ea3d2008fc6a076650745d008549b6a7393b3eb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113462,0x97110adfbc058ef00971adc02dc3dcbf0097216927110b3240093015a0ece2358f00933003f73ad18b600934a653bfe08d920089090a0b09147ca008bcac37849c8307008d371bd5d30680e00a12f107db32c8cb009b57f841b1b6fdc009f4b4e557678826009967e1727067890009d34395a68a0976009725bfcee56732a0099c8a82925b478000935af955d7ae5ec00958a4161ff44676008d6af194caa9bc10089d870f4f3b8c40007ba07c3f831f405⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114122,0x9311ff4eed0abc000931be7986fb14b500000000000000000008f065cad8484960008f39c9771886a3d000000000000000000083a15a356f386470087ce40073f82d21009d2f569ad4dcc2d009756fcee9dfa596009b49dd97a6c35dd00956539b9e44c52f0099325b75159eb3c009322ba3d10c31b80095ccfd4d89e031d008f5b9935677b4a30091ae65ad7e3088d00896fa567c67794f00814cb3f00195362007354293d5f19038⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114223,0x8f18a967a1906d90000000000000000000000000000000000008b1d8354e084cf50000000000000000000000000000000000007f9c8b82f243b5e00992d69caef84822009354aac4d8a6338009747ab3305300b0009162e44cb637e66009530a07e61b3137008f20b3e09d6950a0091cae9c28a8a436008b4f98520969879008da938441b4e66400850cfeba82c2eb8007757d63161846be00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114607,0x952a0242f848fd8008f5055c0281a886009342243378f5475008d5bafd2becb34700912732d9d9e3a94008b13efcdf798dd0008daaa677bcb491600871e5038680429100895784bd696be02007bdf73cd108916c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116477,0x85abc4a15642df70085c548c5735df440085d3bb4a6eea7dd00811303aa1a35aa500817490afcae21670081a4975faede61f0073283736193b9df00776a3a2e23e0ecc0077efe1250701bf400911e501565f3177008b40e271fff7f94008f2e5e85eecc87b008941dfa3b9c04ce008d07c917612399a0085dd93630b0cf6a00895764337c363ff0081c2ee9093d3d1f00837ff1d2dcb5abe00791f7267f5ab93c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119276,0x8164971773e96d400817970a48ce9eb700000000000000000007b96cd90c66402a007d23e86689692df00000000000000000006dbe3e910a16a040073758477011e9eb008d0187c3eb401a100871da69c6331296008b08c2aebfe257c008515cf30df38ae30087bd4c99968d4ae0081873ded2e3a9d5008517f82d759bc7c007d5a60beede974f007f4ed8516851bf70075286800c721e320000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121674,0x7d27812cb35d0db000000000000000000000000000000000000776736a94da55b500000000000000000000000000000000000069cc273dab248e30087b5dc78ec54f820081e16b5c6e801820085b8a1909b28f8c007fc9294649b14da008368a61f30993f6007d36217d32c3dfc007fba9395348f3ef0077fced335c8b71c007b18f3471a2e740006fbe88120ecbd9c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123686,0x83642b522b67f85007d84be59c32a93700815fdbf7f136a3d007b6957f3ac3c996007f18421f234ba610077d67f93401030b007b49a9c2d4c914a00734500d5e3d90ed00759816a207431cd0067130d24e0fc5430000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 502483448062741415936622427400921360206266335453965488252187893

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
