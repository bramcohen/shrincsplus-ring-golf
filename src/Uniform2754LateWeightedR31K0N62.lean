import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,62,31⟩
def factors := Factors.ofNum 4275 5201 4442

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨53,65538,0xd5d113f899d1e2c00d5d1d25c0e3dfc50000000000000000000d72cdf38f740c1100d72f7344fc377a30000000000000000000d74e2dee1a59c4f00d761fdc3972008000d90ee8859aa68bd00d5074375f245d9a00d96998feb46ae6f00d55f8934640966200d9e21fb1cdf5ae200d5d25411eb741f800db408a8dd5bdcc600d731161c91d54e500dba240191a19da400d76e1dc4c33998300dbbdceb14526afe00d1e462eb5a9bfd70000000000000000000d722cae1aeeaa2c00d72343c1c36ce460000000000000000000d777f72b843f1a300d77b3d48074ca290000000000000000000d7a01946cb1863600d7b9415dcfd7e2e00d5774c458cc4f1d00d5496aa6571349e00d5f4e3927f7ba8200d5b7c411d428bd700d74dc7370b53ff800d723961bc206ab600d7bb3b3df66fd4d00d77d511de5b75ac00d91f41486e607b400d7c8a6c14ce718800d91e7e6392a208a00d306e564626b190⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨67,65538,0xd7328a3da28ab2d000000000000000000000000000000000000d71276665452400000000000000000000000000000000000000d50ce66de2eaa1c00db306463212ec6000d717cfb70108a6000db4ae421a65369e00d72e3601915c08d00db59d0f4d35793000d7337e2a8bc7b7e00db4f5429218cbc400d716c079eb312cb00db07fb3f73deaaa00d537931c0d0601a00d7208a49fe3bab300cf515ca7cdbb2c2000000000000000000000000000000000000d77f48fbf856981000000000000000000000000000000000000d756bee6efed2df000000000000000000000000000000000000d54c56e5d8e00b700d7aac18c7c3c0f200d75e22e9feaf2cc00d7d0883305bf9d800d77a1482a6d1edc00d7e63c56ba030e500d7807eb6fb3fa3600d7d89c681d2201c00d75c31366faf9e600d773635e69893b300d58286c9bf376df00d3823bbd121a48800cf975d8620ad176⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨180,68956,0xd7c2b3a65c7a67b00d75f4075e7e8bad00d7a2f7e5e144fc200d740bb7c0d72b7700d76b1a53795bc1d00d7074f7541a675500d7195183b69879300d56ad5fd834df1100d54d62394f6cabb00d3244a642e90ff800cfec6b170785bb400cb52a17a54974d3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨340,76054,0xd3f7ba06f08672800d50085a7d95803500d50394f2ea0243100d1ffb96e4f272d200d319840b27ff2a400d32822047e45d8300cbbd09172212a2b00cf15f75d0f6198e00cf7072671e8924b00db09ba70f0b305f00d5c15eb174f091100d9bb17d80752eb100d56f0184f9e009a00d951e53427481fb00d505aa99ef734bb00d7c1b6da9bdc3ed00d331688a40f547100d5b62e7000e684b00cfa7d260298f7d500cf751520e52c31400c5f506946ff0f4c00d3f48430e690cb600d3fdd579a8ba5f800d501fa07e5076f800d1fb834237d06c200d31768f51c53c9c00d32606ee729a77b00cbace81045f08f700cf11ef1b585914100cf6c6a2567809fd00d77ab213f91606a00d5bed3656d84fd700d73cf1f47797cc000d56ce560109531d00d5e4dc334eef27500d5040faeea7878200d5442c2dbd0d1c500d32f4d743549e6900d33d1a82a09e6da00cfa3ca1e7286f8700cbf8fe3dc7ecfc200c5db3500e2c544e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨487,81104,0xd1ac179be5a80bf00d1b3b19d6051c920000000000000000000cf93299ab6988c400cfb8c9bac1ecd750000000000000000000c965ec1402e6f2b00cb71e59d5942b5e00d90c0df29c3f22400d3ba9b2b1a9081e00d7a23b59df76ca500d3512d7b8c3830700d7279e4c5ccaf6800d1b8f36399de4e800d56a17baed986dc00cfd19a9d2ffe2b900d33e15d10c298ef00cd06310dfdeb14400cb622ecb04396af00c33548fa37a47c30000000000000000000d1a5df917d60fd800d1ad7012578484d0000000000000000000cf8b25ea323a15700cfb09ad23ac80ad0000000000000000000c948ac1da2b06d600cb6207ae4b0ded900d57fb58f0eec8b600d3b5480c9e9912400d52ca10453d128100d34ce8ab4f0844a00d3aa427417b031700d1b2ab5f3bf151100d3064df292a89e400cfc95047d5c446100cfceda3c013444700cbfbc195fad830f00c7f26a2f3abd95d00c3012aa69cb279d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨479,84660,0xcf481934f6ae007000000000000000000000000000000000000cd270faafd1dbe3000000000000000000000000000000000000c734a649a54257a00d5cd3e8a3bac75c00d176aa9e4136e7c00d557fb49c57189900d110008230b421300d3cbe27601c5c0b00cf4cfb06b4986c600d3063f5936fa87600cd3ed2a8ead45cd00cf9bb8312fd183a00c916e82a233bee500c7b440656f62cb600bf3e589a99fa7b8000000000000000000000000000000000000cf3f736bdfee7c2000000000000000000000000000000000000cd1c3f145649445000000000000000000000000000000000000c71115755cfa3d300d34b197e433f8ee00d16f0059929915500d1f033a5787eab700d109f213a2020be00d14ccefce2c41c800cf4446cfe6654df00cf7db4178b42f5c00cd33be5e698075200cd2d7b87e0473d500c9030b7e64870ba00c534eb283c1c6ae00bf0045ad4a043f3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨438,87718,0xcffd7087e00c65900cf1285f9df33d9200cf6fa526429569d00cd7cb36b7e6b1c000cdd4960e19f293a00cbb1b57302c2d8a00cbf3b521e1fc7ba00c96df9336fb8a0900c95bb4698f671c500c3b6cc38fc5db1000c161455426e01e900b9a8a7732b352a7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨299,90804,0xc7ef4ffd98d345e00c7fea8e2981486c00c9045ea2a59360700c53a3bd0ffa346000c56dfc0d383d07a00c58b78b7203dcbf7abd602f117976ea800bf9e237c6fb661e00c112fc5c4a8f2f400cfd8a6a0120590600cb75379d79fc61200cf450be2102c3c000c9eeee5ac46a4bb00cd840c8a50b086400c907cda29193f8100cb777333ee2507000c59e2ed39e50cc700c7b8059f7108c1a00c13c8d1d77b6f4f00bf7c3192d4b36ce00b73878f8f4f050400c7f08987a2288e300c7ffe26ca169cf100c904fb67aa3e04900c53b596db4e086f00c56f19a9ed7a48900c58c9653d57b0cd7abd66b71c1b0962d00bfa0497e756f4ae00c1140f5d4d6ba3b00cf30c3ac9b06b8100cb75febeae9183300cda5c9e8509297d00c9effa34d3dadeb00cbfa2ae717a918600c9086a67963e9c500c9eed6140fcdcdc00c59f4c70538e0d400c728f66ba817b0700c13da01e7a9369600bdfb9eecc513f6d00b73b93a62f8e7d4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨372,93166,0xc52881e5a2aedab00c531296e8d796cd0000000000000000000c1884374459b23f00c1c3fa3df72723b0000000000000000000bb348a9ec8f2bea00bd1e814d78d6b4800cd28c64cba003cd00c7cfc963f5d2b2a00cb8e083f3c7561000c72b9fcc983dfd600c9cfe21342b611200c5372fc29cbc75600c7bf37b6b87325b00c1ebc437ee4f40f00c51dde5de46890f00bd922b07785e6f900bd12c726f70ae6d00b3b10beeb3778ed0000000000000000000c52fdffffe62a6f00c5388b28fbe29080000000000000000000c195340c55ccb3700c1d101bbd489e790000000000000000000bb46c302cbc798f00bd2c31e8f2f771900cf50ce4c437715000c7d9da8f357108500cdc3b8cc041516100c732310a223263b00cd073a44f5e6d8100c53e93f555614ae00c9fb8ab296046e000c1f8da3d7c1816a00c7446dc47e9fcba00bda00f7a2b4496900bf37d793f08d97400b3aca6ff86d7464⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨813,94078,0xc16a680df79a46f000000000000000000000000000000000000bf054c2d51fb085000000000000000000000000000000000000b904cb167240cbd00c9659b2e83314ce00c5164b7afb0743400c7dbdf44d9c441900c3652b380694c8900c7145b0008ab16e00c172840c5cd818800c50c434bbab59ff00bf24b6133652d4500c15f46a6227925200b9b7125806b57fd00b94e607271150fa00afbf5e309bb3f7f000000000000000000000000000000000000c17d1ec7ebf7d5b000000000000000000000000000000000000bf175fb4e1f0f99000000000000000000000000000000000000b92cd07d17fb15200cb95d7c521538b600c52253714050a1c00cb0e07dd4da201300c3754fdfd696fb300c939a1e661d66ad00c18559ee19cdfb300c73072bf89bcefb00bf372615e809bdd00c38ea8a5bb4f8c800b9e5fa308c9655500bb7b7ae4e0e5eee00b12399a5a47bc25⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨906,94332,0xc7e3cdd27cd01be00c1628826fcf40cc00c7410234ede45e800bfc7dc6f94474ce00c57326bd2fb468a00bddac4f2b29b33900c36398bb240650c00bb726c4d0e64ff900bfbe03f663c812600b702670adeeec9500b79379069a3161a00ad35c2702ba09a7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨529,99719,0xbb3057a66d6205c00bb39e4819d9b1f900bb402a37cac1ca400b77a69933c737ce00b7b378801be7b6400b7d3fb53c1ad7277ab108ec4c621631600b30aaf47832fa3a00b35e2bb1dabece400c3913737c0d246d00bf11f2046f127de00c1f77c52185ad4a00bd4b74dd51a92ed00c113299495419a100bb44702db3201fd00bdf1dc9ba83033600b7e89cb1d05711400bb26d13e5c29e9000b39143ca749f3d100b3339ef4d99f5e600a9c6b8f06feaed2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨318,100627,0xb77c4f8d4b1ed2000b786fdf036d127e0000000000000000000b3f554aad01141800b51cdd7e17fcc3c0000000000000000000ad987e36b8809d800af72b8b74697fcb00bff5dbfa7088ee200bb5109ac804928c00bf38aa23babca0500b9959ecf0e56ca900bd55ca2979d75fb00b78e6dcd68ea10100bb3b6229c1e0fce00b5339cdd2f3ab6600b792a29b42287a400b101983b1839ee100af90fb56dc7eea400a7160c15c99eac4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,100713,0xb3e94247d8cf9af000000000000000000000000000000000000b15a66b232c50af000000000000000000000000000000000000ab572b427280d1000bd3a474f5cac95600b7a2bf0c778a8c600bb87ebb07c4025d00b5f91a8731afd9e00b9ae82dba867bbb00b3f37e6257d8e4000b7905604a16692200b17fb501a0ed20100b5001eb2406221000ad1cc0269e57e3a00abe78a4373db7e800a3344714f50e5e1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨454,100988,0xb98f59670471e3000b5075ecb910e0e100b7f01f792ede21b00b33c40becd7c4c800b70e6191f1be6c700b1350da1d465eb900b3ec22ebf36cabd00adc430d01eb71b900b12872d11b0123200a918e8f2e03422300a91290f600441a6009f30bb7df11f7e8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,102211,0xad5baae475bed4600ad669a8db45f9f100ad6dc94a76c5e5900a99e28f032489ef00a9de1a3c92a038500ab01449ea7807157aa3053089a7b649000a511cf425da773c00a568c46bf7a2a4e00b5fc1e82cc2caae00b149d34fb7aa76200b536ea1ec5892f900af85237de9f520000b34b0b843397bc700ad72ae02a3b708000b12243764ee12de00ab0cd3e9187a5fe00ad470ae47fa289f00a59dfc703fadf4d00a54085977c5c754009bbcb4f336db318⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,103219,0xa9ace63d2d6042c00a9b91c76b114cb40000000000000000000a70ef38723b4cf100a734e156cbc4a9700000000000000000009fb05628942340f00a180f7ebf0ce8d200b33a14a023db27f00ad930d24334aa7400b17d3de26af596c00abd82c4233bf26000af94ec0b920493700a9c19d39fcba79400ad694fb2993c7c600a74e1ecaf4dbe6400a9b9fa5d824322000a30b5920d7b317600a1b2a4dc8b7585100991f7dae36b4d52⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨345,103385,0xa71107db7121887000000000000000000000000000000000000a37550fd5e2f7640000000000000000000000000000000000009d6ed02a4aaf74700af84fbbfda0fe3200a9ef7015d8244e300add8429665a084100a922b3dba3c9e4c00abf8055603225e900a716d5b8b0aff9100a9c657a142b196e00a39e54e2d61cc2000a7193ba2cfa29b8009f2b020f4857b31009f0b4b1a0ead184009547535f7425835⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨410,103587,0xabe913ad7b32a4900a734a5c08cab41300ab2821b8279d83000a56922bb8b84d8d00a93a5ef54df053600a3577dd75b6dae100a716a5467aa75f8009fe97dea9ca88c900a3481c1b64b7c21009b2f8b48a39583b009b34d59256ecdbd00915182b4b911189⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨268,104620,0x9f84512bdff183e009f9078cdaa839ad009f98746f2ce4e25009bc8fa774ce568f009d07190891676f2009d1ad13a16078867a95293ee59ece04900972f23736f3d98e00978d1a4a758291200a93554b6008d52d00a3810c4a626c58300a771fb15685cd3b00a1bc03f35a6e04900a5813d55578a70c009f9de4bf0ee293e00a34b2a345904aac009d2754a122455dc009f717fad65d47400097c69c0d97c8ad60097797c5e052b48a008f00687e76feb61⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,105352,0x9be46dc81e32853009bf20baa097b04a0000000000000000000993025f74df88620099598d8c9f63214000000000000000000091f4efb900ccd620093b40a7e0ab44bb00a57e66f1543712c009fd7928293d850700a3c71e6c5dbe756009f0ef14e864912500a1daba8b9f4b00d009bfb86af2a73d66009fa16121285ecbf009975185d26d1f6c009bfb2db0166d55900952b99f9fff0f7a009504a9481f139fa008b5262d6752a1b1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨311,105258,0x9938a8c1d9b0e6d00000000000000000000000000000000000095a9bc1e11e6cc60000000000000000000000000000000000008fafc04858b047d00a1dc771e64e2d35009d241b67930920700a11c55c453c691c009b512dc565552c5009f2aecc9a48974000993f2e0a0f742cc009d0a541981689950095d6ef2b0463bfc00994873049039b8f0091582c09877b2a800914879122a39a3d00878995191c216f1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105264,0x9f2e6119da139a500996ffafafc634d1009d68a92f151e3030097a85c54452a130009b79fc56af7d73600958f55d1a9102e900994c06737deaa3e00931bb500e607ce00095872bf88a0c601008d689b1815d2806008d80e56d8ad20b2008381ba4dfd18710⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105853,0x91ba43a1672ebc20091c7cae4c6d836f0091d0d219f505fe9008f01e242622346a008f28940085270ed008f3e73ec4ffa5fe0085cee512c8e40020089437d829a9a7600089ab95bf738b370009b71cfbbb1d42b30095c0482950705250099b489cc83156880093fe4b8cc205c900097c146493b6e82d0091d6cca7d1d5f7200957e0bc5210dbae008f4c33338312ffb0091a4caf58d8632d0089ed9b45277e6d20089111651ad0fb01007bc6d699cb7039d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106449,0x8df9661cf77c46e008f0443896957e8f00000000000000000008b2b994c1b65a84008b59a23c053266200000000000000000008198962b072493f00855306b350f45f00097a67cbfae0fda10091fe4fb0c64135f0095f0240bfc741050091211f7933574a50093fd30af1ce6b1a008f09741f94806e70091b51509d30dfc8008b77cd8417fa4f6008df4a29edbb6d970087034ae153b355b0081498d9852860ca007523996e7d8fedb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106711,0x8b2104f94f996bb000000000000000000000000000000000000875f670d08396040000000000000000000000000000000000007d9b324768cb3f00093ddad093460b78008f202ac81f19d300093178ea5074a912008d455671f3ea7de00911d42475af0d14008b27cd8c4c8ca70008de27121720b5b600878f5683088955a008b058db4d53fa2700818c9822f80e6a0007919670629a13a700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107637,0x91096064b4a3334008b3f079c9ae0ee1008f32c0d096e221d0089627e45a285398008d310f756947f17008735fdea6998a6d0089e656497e8b18e008370c483961fd950085bbd37ace8ced70079dde293f4680eb0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110163,0x830420da743ed720083127602b4e16a200831a937fd246316007d793cbb7939ccd007df6e1a35f5bec3007f1a5e831f8c9860071273f53cb8bf1b0075690b0e2ae79450075ee422cbbd3065008d18bc70096c06d00874e33958e781da008b3a83a74f0485400856533f1f93c964008926befc9e10e360083201b0ed7a2a850085a25f8de6944a6007f2de8877e6bee400810d010ba8b5faf00771e81dc30c3d000000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113563,0x7dca04d4289ce33007de27a59febbab70000000000000000000792f0974529d9fe0079a2f4fbfa5fba400000000000000000006bbcc922120355c0071744be45644cee00891030d917c9d4800833fd3b95560a03008726b34638f4e10008148cf91facdfb6008507e0af75b5b72007df2b06c462fed3008166e9891f871770079ea547496f27f3007bf1adbfaa933fa0073276ff5a4cb1e60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116276,0x79903d29a221dbd000000000000000000000000000000000000751f48de4a2b51100000000000000000000000000000000000067caa62aff8e9ac0083ebbf6d4ad5bdf007f1df2264405fa7008303b30b58bab71007d1e2403faa7834007fc3abc467e29420079a21a6498c9dbe007d2c5ed66daeb240075834325be21c7b0077b8f510b385c9a006dbd126593f565f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118259,0x7fa71ed93aec1ea0079e86cbe89d279a007db6bef4306211b0077deb63874c8207007b73eedefa1bbc70075512fbc5af95470077dc174fca7a2e500710f3573193aca500734d384a4db555400651226f89c3a22c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 804484236151052297606567898304938409003698462115378002308084086

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
