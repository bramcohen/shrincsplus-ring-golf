import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,31⟩
def factors := Factors.ofNum 5217 9570 5878

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨474,65538,0xd5c25cacb72f0b700d5c31b102b9b2510000000000000000000d722a0a9120f1b000d72534b51705d420000000000000000000d73eb10a4b6e8cc00d75280dfc834cfd00d90676afb49fc2c00d3fe3afc7e3f29b00d95e5189440dd9a00d554a473ac6a17400d9d2e5f7381cc5400d5c39cc608d148300db35f69eaf481c900d726d78caca3a8300db9256f5ac81f6f00d75ea0e0f44e5ff00dba121a269c688200d102d90dc60d4f80000000000000000000d904c10db084df300d9053042b81da370000000000000000000d950591caac726d00d9535c2ff553a070000000000000000000d96ff3f8da5bfb600d98718f4306f58200d74e841ca6b452100d72797b85ba806d00d7be737b94bcea300d78a96fa5ee807d00d9296117873085800d9057c067a7baab00d98a4c941ea1e0b00d955457bee8c51100d9fc47ff7d4a4dc00d99543178f03f5100d9ea9cb44fb258300d1fd670bac492e4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨609,65538,0xd7198922303e4f8000000000000000000000000000000000000d5ec27ba1233f45000000000000000000000000000000000000d39fb1edc48f38f00db1bb9978908d1500d704ab20755fc8b00db33377c682b6e500d718452ccf481f000db3ea53f915339800d71a75a3cbecab600db2ff4d043410b700d5f4792bb13885400d9c70c81fc610c300d3f21fdf456bf6800d5181a918f7e0a300cbf55b715210722000000000000000000000000000000000000d945fb04314e31b000000000000000000000000000000000000d91ca86e831115a000000000000000000000000000000000000d5dcfe4caa21d2700d96e0639675106c00d92e0806caf126c00d98ce8df894e47100d944a98ff77697c00d99c625341c443300d9470f4e5a3c92000d98a76609a415b400d9218440e8fb38700d926f466922ee9900d71ea4ee4d5dd8e00d357ea7ac3f830200cf18d9f54e01ac2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨487,69640,0xd97079ac121b1c600d91ecfec94e262700d951f49d704a76c00d901c6b06d30a2100d91e4dfd1fa376f00d79af619a42fd5800d7a9412a61052af00d709ee6947e464d00d5c76460c3b40e900d35be8949fd0b1400cf4f30ea08d3a8000c96eee2539a71b5⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,77563,0xd55d389cc53e9aa00d5647e06e6e175000d569448d021347600d33e078fd2b33e300d363a245b0ea3a500d3790f70c43a1d646cb729dafbaf892f00cf1ecc8bf74222800cf8a7f1e4b19acc00db91f201522b3f600d7518ac3fe8a8ba00db470e9442b006000d70c23ce6c0ef4500d9e07de0731bb6800d56c8572b85f32e00d92ccc19efdf85800d386a821af8b36500d7039aaefcaa5fe00cfcc6889a093e5f00cdcdb5b24a14a2800c55615e51c57ead00d55df0fbfef3eb100d56536662096c5800d569fcec3bc897c00d33eec0581406c500d36486bb5f7768700d379f3e672c74b846cb7c8fe9ab14f1400cf204a5445e382000cf8bfce699bb0c500db07dd18daebba900d752230d3c6e83c00d9af4e41d2ddea900d70ca06d91af14200d93e05bc2ab906900d56d3dd1f21483500d790a7b97f64a7600d3878c975e1864800d55cacf4b3034e300cfcde651ef3545700cd288658f2c44a100c55b480695d294c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,83164,0xd30911895275a6600d30e7e4837847980000000000000000000cfc2cfc5429dc5200cff564a26df5b9b0000000000000000000c9187a95e6cbcb500cb5eebe4d12d9c900d96ed5d248cfa7a00d52c0a0f6d3142c00d915cb616ff2a5900d3ba2d6f740019500d7787cbcd1822a300d31240031a90bc400d5b257599b7a79d00d10b6f2988db9af00d35a7208b1b2e2c00cd073fc7606fc8200c9f33379ff1067a00c17d6dc7962b0820000000000000000000d30a2d1e1406c3b00d30f9bfeb6584e30000000000000000000cfc511f1e262b4400cff7b91fe0f7e4b0000000000000000000c91d3ab24966de400cb616f7ca75db5d00d7e3f8ec09ddc7000d52d27725de223800d77049baa80c28500d3bbdf9c365b3bd00d5f4e4afdd10be200d3135f2d68605b400d52298ca4fef47d00d10c9f37f07b46800d1d2b83a521c3da00cd08a58f614e44700c9524d4f34ce40700c17cb5e062d4984⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨610,86769,0xcf710fdd25fd7e4000000000000000000000000000000000000cd303741604f3fb000000000000000000000000000000000000c5c82e8b734c1e900d71cdd3d9f4a60c00d1ca4f2cc32dbd900d59cb09a489412100d1422be259efcba00d509237fc941c7200cf77649ebd3c4a100d31e91957abe64600cd4dd726cea095400cf9c26f6ebd39e900c7ec3c23be4d80c00c718cbf4e66408d00bd68ed4f8af6829000000000000000000000000000000000000cf7357175988cef000000000000000000000000000000000000cd3247e5f966e01000000000000000000000000000000000000c5ce1cf953a665500d578f29effd6dfd00d1ccf04a442a3c600d5127ad546e992a00d1440ff3d8012b500d361fe18479a73900cf79b1297bc9fb900d181077619aa5fe00cd4ffd1384cb29600cf17311dbdccf6200c7efce130f5617b00c58014f56ec8b7500bd60fb8a927043f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨662,89629,0xd307a53087a31b600cf3e212a87b746500d172769b873fab400cdada15e6049f0300cfc6a611184138500cbd5d6c36b45bca00cdcb2cd653b7c8900c972ba673ec199800cb208590054002600c3674e4ee54214100c177e77d13c07cb00b906e0a83195f16⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨543,92616,0xc7ec7074c2871ec00c7fd10a5ba833ff00c903fdfefc52b7100c51c0e721f4320600c5507acd0ee771300c56e59894c60db746bbdb6c65d85df0000bf3b2f879b9db2500bfaa694df7677b300cffe15d1d50237000cb8fa930f109ada00cf56e21aef20ecb00cb0240fafce960400cd8bf9adba882e600c907b6388981d4f00cb6c3791946044e00c5814de15eba79500c77dc2dce1bd9ce00bfee7b7de23805800bdd8398d19226d500b554dabfcf6cfab00c7f0b0865982bf400c900a85ba8bf70300c9061e07c7d087400c51fc0964ee37bf00c5542cf13e87ccc00c5720bad7c0137146bbffdc3f761a58700bf413e84ca6ffef00bfb0784b2639c7e00cfe427d7957a87100cb9273ae7fcfe6100cf479f51fff324200cb041c2f5ff70d700cd7c7fc7e06feda00c909d64154ffa5300cb62191f91f91c200c58500058e5ad4f00c77e9b41dafb8d200bff48a7b110a52300bdd2d4fd6dfb90000b55dc4e6f909838⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨541,95084,0xc50eaddfbaa293000c5178b558eaeef00000000000000000000c141099a0c78f4a00c17ac7dc235eac30000000000000000000b96e6eecf212ebc00bb90bc126aa9caf00cd283fb9bf6a35d00c7cb3307bc759fa00cb83db3444d7ee600c72091ef35e524c00c9b3ee9870cd6cf00c51db9246ca24ac00c78dd29faabd18e00c1a157fce2e0fa400c3ca9ba09e6863600bd24d2585d0c42200bb28342325d172300b19783d8682e4530000000000000000000c5194c8cf8befec00c5223697791aaff0000000000000000000c15324ffca82c9800c18d2f1c25c7ca30000000000000000046b9d0923830767d100bbb4aebd4f3650c00cfee34cecde21e800c7d9fa11f72d7fb00cf43836ef10c3c200c72a32fd2a08e7d00cd6b9d1b96d6d8c00c5286cf89024c2700cb4bd396bde20a200c1b3ef5f0819b5600c77e871f512102000bd375dddda273f100bdee2179e246b6b00b1d713b7c125fc1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1206,96204,0xc12f5e8b8af2447000000000000000000000000000000000000bd8a5c4a08cf8b7000000000000000000000000000000000000b723398b34aea3900c948d7fca4090f700c3fb37be0bc165f00c7aa3358bd89ff100c33bca85b1b21b600c5dbfd7a16f8a2a00c13727c9f3ed60c00c3b476ff024822c00bdc4263e111905200c10338005b04e5e00b91d9774bd703a300b744962650cee6600ad8fd637d21cdd2000000000000000000000000000000000000c14657c4cbbc5fd000000000000000000000000000000000000bdb421144f6bdb1000000000000000000000000000000000000b78bd435944d0e000cd124a67f2b2aec00c50d19151b0836100cb637f241cd882700c35047e010ce52b00c98d06c53df913800c14e50d7aed9b9400c76c0ee1645f3b400bdef0d4f11ee68300c3b06e9c17d6dba00b94f1dd9ecd252d00bb0ebd5da59713900af1acabed70cf3a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1352,96625,0xc92bbfeb72f6fce00c12f8224cff801600c782b92c8ffd24e00bf7ae8c308e0c0900c5acf49bea1110b00bd77c1b36d7c20f00c382d082029473a00bb0e0608b39460e00bfb3bb80a6fa67000b53fafea31fa54600b70843f2e66d41f00ab0e326827a043e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨783,115646,0xbb6215f5e4739aa00bb6fd2a1256ce6c00bb78d846edbf6c300b759177a6c2141b00b79708e031c375300b7ba54345ce8fda46af2bc52ba12f18600b165ce6207d0cc000b1e3d9fe36a3ede00c580cd39face67200bfcba8033a0261100c39ee7126cad12400bddaa9bffcb3d9500c17d84feabc70f500bb7efdd3124f25300bf1cc9f895ce00b00b7d0b9b3400f9ec00bb071d39770ffc100b3187f04fc323d400b140085d6c4368e00a7490c4b08095f7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,113112,0xb778c388602dd1400b78631489ef538e0000000000000000000b38b0f5dde082ae00b3d00bfb471009e0000000000000000000ab95286b844860500adb83c96975189000c17de383086fbbd00bbc4152219271cd00bfa50916ab43baf00b9de3fe39be846200bd8f0aa2be2277700b78f924b99e280000bb38e8d266cbb9300b3fe17ecf2b33a900b7422c586fca72e00af44f33f7f5662600ad5891d5fe6e02a00a368b32f8ed8ed1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,111486,0xb3a4dde33d85b8e000000000000000000000000000000000000afe555c5eb77e4d000000000000000000000000000000000000a93289397255ff000bd8c0b151e82dfb00b7d47c296005db800bbbbb254afd402c00b5f8aa7e2fb491a00b9adbfd3adcc67500b3b02317b1720c500b7595cc20033e9400b1157b234218e3900b36ba553759e36200ab326f0f176296900a9799844c374272009f524ce14f0b335⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,110809,0xb9ab2e32d0b261400b3f6c6bdbc7855f00b7e0f717be2ea2d00b31006505637f2e00b5d26d8e90f676e00afd04e1d772fb8500b370bac330cff3300ad19656ed7ef2dc00af6a421d9cf23f000a5cd440e307c49300a569cd4686d7ec7009b0c184ede9ad31⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,111664,0xabbdf89b22e4e0400abce66aaed98d7000abd93116b511f9a00a7a8ae3049536c900a7f843451fa6d1700a912cdc973d9c9b469f286345c01e91900a18d01bb2189b5400a30de5be45de75200b5d218caf38183400b10f1f329f18d1900b50359c106ff3eb00af2100aa6296c7800b1eb9189520efa200abe08b1b8df7b7f00af7343055b8416200a92130e4c32894600ab45d2ff1cb1a5000a339975834d15d400a14b8f7f146c090009757525f6457754⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,112738,0xa7d9701efe9888900a7ea04d3bb00fb40000000000000000000a3d8530c026e2be00a517bab4cfac8db00000000000000000009bbbb0bea56c4ae009dee6e0bc5432f900b1f173e458b656b00ad1e00d63e4fd7f00b1127926a62fadf00ab2e84b3837daad00af03268ed95025f00a7f5972844316d200ab8e5b77e318b5400a534d5703d7df6300a7846c831217f6f009f6d2fd516ae601009d8bc8394cb0ec4009390e4dd2e0b3cd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,113015,0xa5046e5adb2450e000000000000000000000000000000000000a11e3add04a70cc0000000000000000000000000000000000009958f98775270ce00af0907bd83e139300a92e7316c30f92800ad244b309db123300a7403dd76c6e91400ab1547fd997d19500a50b743104b010800a7b01c688e50bfd00a14985f2c0e50fd00a3b2eb55cf094b7009b5b2c37992d9c30099bd9c544efb7c1008f7f9f876682dfc⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,113178,0xab1d76c1c29963a00a5434aad486d9ef00a93a43fdc99783800a355a33fbacdd1a00a728ef27bcc0afa00a11b36428600bc800a3c7412c23fc498009d4aaef09a82a1b009fb088e4dcbbb14009706e5b1ae41fc10095afdd78ba9c0a0008b3356a66fbdfd3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,114244,0x9d0d4671bfce75b009d174c03749acee009d1de101858ed9f0097f398dd5b08ee40099288f2abb0250600994333ed9c4cefb468f5dffc63155c4c0091cabb81ace0ce0009336bf782044de000a73419f65870ede00a158e6cf70d148400a54eed97c29adba009f66d8c3a6a15ed00a3356c8f5f107b2009d225cfae21b1a5009fc6f25a9f2d4f20099541c23802418c009b854dda15fc2c20093688de0766aa60009190d6ede8de392008794f0547ad44d0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,115214,0x991ce6f1ef191c9009926f3c8ee4c746000000000000000000095168366261f9dd009549bb8e1a617e100000000000000000008d0991abc8cbca7008f20dff15374c6f00a345308dcdec02e009d6848c916ac77500a15f1aec1b3196f009b74bc66e9b6093009f441e62d8a410600992df79c25fbb86009be743cd38a1a5b00956bf2c502d79fb0097d1b106f42c8b0008fa7eef60c83660008de4e012ae6877a0083de12e14672141⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨260,115278,0x95397149b5990220000000000000000000000000000000000009152f45bbf778fc000000000000000000000000000000000000899f269df155abb009f57cd3c4bae0d700997aa7f0ab04155009d73c7176782c890097891713f0eb27e009b59d0ed967b5d0009541ec6970f98df0099087a28cbc26ab009185e5727d9b9ab00950621e03d582ac008b98b830da8c1c9008b12a1e327fae04007fcef174307d003⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115232,0x9b70b4d7178db06009593a20a0020caa00998ec858f49d4750093a319e567d162b00977261a2eebefc5009155b37b967290700951793aad110ee0008d89f7318d9d590009106f7a4e2787a600873d4ec2240fc18008701b34b7dc02b0007b655a97e8d7450⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115870,0x8d4a95376bf1959008d5628a4c3f2b95008d5de24930839260089384bdc5e0006700896e0752ff726a200898c679269eb061007fd4ab24e59e2c300832bfcae0284016008387953ed98da1c00978a2560bd53a900091ae7f77dcb05f00095a6a5667220d5f008fb9eaaef68e7c30093822de786a1849008d62fff14b574f7009119b8c536e420d00899f7e90c769d63008be6349d1ee34340083c1ad63fd5b5110081d786f0343f0570077f8024857264ac⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116184,0x8957a28bdb64517008963829b7fbe12500000000000000000008550debd425f5d300858d4d5609f7b2c00000000000000000007bf6df694a9f387007f5288f14c30bec009393c501733d9f7008db7ca40fd4e1bc0091afebb6c9993f8008bc2ed54825baae008f8bf34ce800a1400896baee0500614d008d2803933b2ac640085b50014cc314ed00891a00eef3aa598007ff34fcb70eee32007d69754aa159fe4006f0acabeb645e30⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115894,0x856862b5fe9b7a2000000000000000000000000000000000000817aee0e507f3080000000000000000000000000000000000007906d9d5edea3ff008f968a0c7dbd82e0089bab85d3b6dab5008db45cd2017793d0087c818a60787b3d008b92b6d3204b8b00085723fbad68d4030089304ecad1cfb940081b72700c0668bc0085238ce20a902b9007b918622be2c12a0073c10041742053d0065e77733b1464ef⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115885,0x8b9a9441f043a2b0085bf1daae942a160089b7defbb92e39c0083cb13003aa32de008792575001eea1400816e47879239dca0085263e1c2dac384007d8b4637607cfa3007ff4b381c6c136c0075329ba0cd99b17006b00466059a029400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117380,0x7d2b0ea3d19c05a007d3bfe089cca8e9007d4594bf64e99bd0077a68911286c0b50079169afa2431179007937c1c93e9e93d006b7adb8866aaf19006fcf492ef0d02d000713d1cedda326eb008796865d15f6af70081b845a888f76990085ab3b6c3985128007fb8d0369049ca3008376b41da1dc0d4007d4c1d5706f03fc007ff573e9fd522f400794cb357dacea13007b43922a4344a5800716fa471bcde4930000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119716,0x790982379bcaf07007917bdf73088c22000000000000000000073653f00deed9ea0073e304cf211cec70000000000000000000671d5f1f1ee2357006bddb9d5c58bce700837c786f1631303007d988d9fb658f1e00818730cff02aed4007b8f0bdf473acad007f4da050e223d9c0079212bf8db19b62007bb632af9d61bad0075183dc16a17cbf007735db2506a7c36006d7b19efe21d8ce0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121468,0x73db541bfb45d2c0000000000000000000000000000000000006f602013474a16c00000000000000000000000000000000000063264428b64f350007f54bd1233bb23000796b9280b7d263d007d59312d6500d0600775d8a53f511493007b21b0762e37a7a0073f01559546dc2f0077798e24d3cf56d006fce1a85f83f4e900731ab3a88c819fa00691d8e2087f887e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122732,0x7b285cdcdb6c2f800753ac8cd4d6813f007928c9459293a1f00732aaba77ecef6d0075e9a72264b7036006f9cd0c3af7c6ef0073354bffdafc498006b5398e86b539f3006db3d53b1ed2670005f5fc9dddf3d8700000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4472443114103076543479811224397914003505501426185097592934715

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
