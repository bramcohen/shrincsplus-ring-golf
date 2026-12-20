import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,28⟩
def factors := Factors.ofNum 4251 5054 4398

private def p28 : Recipe := ⟨0,65537,0xcf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨32,65538,0xd713002239f143e00d713b3deef2068a00d71429eac3b407000d75310f7b47966f00d758ad76701d8ff00d75bdff53aec5ed00d73308f255031da00d7604cdee4dd6f900d778de3ac4181d300d94ce2bff5176aa00d542babae74c78700d9b71f13d8f6f8600d5a96277f8cecf600db1f79115f14f3200d7147a57551f1a400db7367e8a85e02c00d75de7587ee826100dbcd2f7a5be778b00d787e75e9983ce600dbc11504286c58900d1e1cfe1ed31e7300d70f3f4c7ac7f3100d70ff3092ff717d00d7106915048ab6300d74e2436d10364d00d753c0b58ca78dd00d756f33457765ca00d72caead80301f200d759f29a100a71100d77283f5ef451eb00d5c05a9bf0a4cb400d53e7df60ede44600d727c5acf4b077800d5a3b9a0533d76b00d7833e80ca5a16800d710b98195f5c9700d7f3e944cd21a4700d758fa979b7223d00d9346421d5b1fe000d7818d19c4b0cfe00d918a5ce2fcd39500d1a21419c8daf29⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨51,65538,0xd757c053876da6c00d7596877ba1a2e20000000000000000000d727274ba2e6a6400d72ee293a8807940000000000000000000d3c201380b0bb8f00d5258ecd330ba5400db63f96de7f288900d745de0cb48c9d200db7d7c11cec211e00d75abba0b9dd8c100db883d24250093f00d75a8a2f562592c00db7595957a4277500d733d7b818bc4ab00db21383ef0d3f5d00d5549f934867cd500d74372d1f3f1c6900cfbdf1867527d050000000000000000000d74c3a7d9bfbd2800d74ddd13c6ad20c0000000000000000000d71a089d7cdc59e00d721aaa0b237bef0000000000000000000d386460d97a52ec00d506b6c26979f3500d7e56251cef81c600d73cc2f847da97b00d9047839560a36900d750773209e348a00d90c41877176e6400d74efb0290b83a500d900212b13eaf3a00d7268fbc41ecd6800d78bfe93c5faf4a00d5352e40038e81c00d3a8f87b406f78100cdbc91f80afb8a2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨40,69727,0xd5e1e0964ab1f7b000000000000000000000000000000000000d54688eb2815fb4000000000000000000000000000000000000d1cd2b2a602f36500db74d853f98333e00d745fe8174421fe00db57a077b7e7f9900d72806eb3e5a99100db27d705764add600d5e4ea0c0f3244c00d9c96231c0fef1800d550d167c5e006600d9150d50584740600d322776f3b5ac4700d509b75f8f9490300cbdcae9c46a481b000000000000000000000000000000000000d5bba0ffbd89724000000000000000000000000000000000000d51fd7c4bfc12a5000000000000000000000000000000000000d1478622168114000d9008e27518985000d73432a0647184c00d7da453319f5bff00d715709f7ef6a2200d79960b488ee65300d5be921e5be1c5000d73d8a57a09db8800d529c1c03a6391000d58065d8320b03600d1b88dfd07e191f00d15eb5c2754eee100c9f25d962cca7bc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨163,76924,0xd7577b0cfc6f5d800d579ef8d0e6ecbd00d721213e92c27ec00d530a2e40e0486500d5c04f37d88e43500d3a9f39a625006b00d5349fbb26fa08300d1df2da7660ea9c00d341a20be74e63500cf1012e79a1a2ac00cda4692390c81d400c71cc6533473e77⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨403,82169,0xd14801620ba4ed800d14f8ab1d2580d400d1547dcfb1ecd0700cf18d6ef584e40000cf3ab80f85c693700cf4e05e3ab1f43b00c7cdd35c47135ea00cb0ea21a1d840dc00cb62db08638897800d7b95e4aebed4f800d36a8e76d85e6d000d752c0769460d2800d30f11ae6add17200d5d2f70e7dde4ad00d157dd16e48f0fb00d51269dd3c72f6200cf5a45cbeede37d00d1c2a46e897e36000cb96668078377d600cb63eaab284965500c31d703eccb437e00d145667e9c7159200d14cefce632478c00d151e2ec42b93c100cf15df0124e255500cf37c021525aa8c00cf4b0df577b358f00c7bb7572a1640c000cb0a0a9fb41839000cb5e438dfa1cc2d00d533409c30e0d1700d368080ae5d7e3400d3d9daa3b9d883600d30d289c840087e00d347ced66841fb900d1554233755b7b400d183b883849545c00cf574dddbb724d100cf411c96cfe1b9000cb91cf060ecba8b00c7dd4232780137d00c3119ddf1b2295b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨460,85709,0xcdeea81689e5ce300cdf91de274ad0070000000000000000000cba5635418323e000cbd280ce7952f960000000000000000000c594d013b021dbe00c77fcc90c4bca0900d56eaa6e5c2a05c00d1285641d5e83fe00d50dd5f3b7135b600cfa8451448b31e700d363d57a930669700cf002f47b908bad00d193462419ecbf400cbf05f8c84b8dc400cf466c8c0d2518800c908ebc768532fe00c79ec09624b247100bf6bd741d59ca880000000000000000000cde5aff8999f79400cdf016588ce68d40000000000000000000cb9ab40e852b7bf00cbc7949c5bab9f40000000000000000000c570e188e6f352700c76c6b3a288088500d1ffff603af0aa900d123f5d626da29500d17a9f7c0581c6200cfa1a8f829ed52600cff4e93279624a700cdf74c83d11e4ae00cf1d5a2ae44431a00cbe54cb16589c9300cbd094e00b8d1ce00c7fd98a1a1deed800c51ca69cdbd051200bf2b67402a7627b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,87770,0xcb67f0ea7dba53d000000000000000000000000000000000000c9363b10925c57d000000000000000000000000000000000000c36960784af8b8900d3173744129612900cdbf4373456485500d191889b612dd9400cd388674487ad0700d101c6c7c31fe0300cb6dea51efbcb5d00cf1adaefd0f67fb00c9512504700d48400cbb12fc9c64570f00c52e18c0f541ede00c5084efe2e0d03600bb97ef2fcfdea50000000000000000000000000000000000000cb5c3b68decddf1000000000000000000000000000000000000c928253bc9408f1000000000000000000000000000000000000c33bb2cf1090dcf00cf86830857c898600cdb40d5d5c1c50d00cf1a3180996cefb00cd2ffbcf3a8ded900cd6b805a4f58e2c00cb621fa9c39331a00cb910e4d9cf023700c942b3bd65a1bfa00c9350628a0c413500c514c42a5039ec900c16ca13586407cf00bb3eb848e63d0d4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨405,89472,0xcd1996a286b581b00cb333890d909bca00cb8f05f5a4f19c100c9a1d744dc5360c00c9f3a4f585abb0700c7d3046c8e71eee00c9079b07b8156a300c5877bffbb13e6400c574ac5a4b8e92600c10404cf22c0fc600bdc0ea2aa9fac8d00b726d5696611c9a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91491,0xc50fba2b7cf6bed00c517fd7c329c38500c51d6ac382cd99b00c165af2e79d3fd300c19d0ae986acb7a00c1bc95c560687a090b9c7245343d9c9600bd00396db5a0b9700bd50b7095cbf3f300cd04bab03fa2be500c79a82e1449830900cb647fdb1629bb900c70ecda0460a51f00c9a8bfc534d06a900c5211d451808aa500c79ede89830e79e00c1d099c96e5364600c3fee5c1efd3e6300bd81f9d7157573200bd02b2f0b9316ec00b3c16632a242ba100c515f2f4780734500c51e36452dacadd00c523a38c7dde0f300c17127208b976ec00c1a882db987029300c1c80db7722beb990bb0644c3a58eff000bd0c2e18bca824600bd5cabb463c6aa200cf0e57521efb4e300c7a2814b7e061b000cd71a451b9cae5900c714229f228504d00cbb8685709f2d9a00c527560e13191fd00c9ae29ddb4d352800c1dc11bb8016d5f00c708ddad230da2f00bd8dee821c7cde100bf0c3c69790531500b3e7c1bd797e158⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨625,93018,0xc151e833b4c303d00c15b57ca85617510000000000000000000bdd5eec5a2549d100bf0bc4aee1057690000000000000000000b79354b442b61fd00b972929eb02c83500c94a25ddd9ae7a100c50227a2e0d955200c7bc8bbcc10ec7700c34f6f385d4fa8b00c705b045aa1b1bf00c161e8f116209e400c501d58bcc26e0300bf2198fe607c6b300c15a071bab92ba800b9fdb065583fe3c00b9763931a4b880c00b12b71f7ece05240000000000000000000c162dff94d49bff00c16c74655fd5f840000000000000000000bdf71c12ad391f200bf1cd1058ca49650000000000000000000b7ed0d6656f4f8500b99fb57d61e2af400cb5651a33764d8900c50cbbb29f3fa0800c9ccef23866cc2f00c35dda857f7d4e700c90f55f53b907bb00c1731ea4079fc5e00c70b56db237d8f000bf32f0034a566b500c366c8bec0b5f3400bb168a1d54be58100bb8404ed693b0e000b17ebd03d2a140a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨702,93368,0xbdaf4dd08a884b3000000000000000000000000000000000000bb464df6f3fd8a2000000000000000000000000000000000000b5654fb30d263b100c59954a3a97acef00c13f914559aa3bb00c51315a97c9df3300bf9f0f1edb916a000c344d4f9845ac3900bdb86040e077ae300c143af24dd7062300bb69cee4340973b00bdbb90c768177e200b724f35b7ba12be00b5e2249159ca4fa00ad5d8b2e7465dd9000000000000000000000000000000000000bdd3c95a5611a75000000000000000000000000000000000000bb6bb4c219a1635000000000000000000000000000000000000b5c8ae5fe8bacc300c7a86bb2720a45c00c1551e4045e733800c71d39c5ec2605b00bfbd1dd014ee85f00c550ce93772bdc200bddd2edbdfc2f4e00c34f9de9c95a36d00bb906238594881000bfcbeaedc1fddbf00b75b04ee317089000b7f3eaca7589b4f00ade4c41bae75099⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨770,93336,0xc5072f2e0582c2f00bdb49b0cc7167f100c361c6c48805bb000bd1de60029c5f6700c1a105fef91d68c00bb333cfecb2b25600bf9b1bc03de519b00b7fa16cc5219e0400bd0ea095e6b4bfd00b38d9a5237661ac00b521daa10cbd26700ab15f19eb54b7de⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨482,97950,0xb79edbb1b5b0bdd00b7ab02fcbc00fc300b7b2fe65420235800b513ce801fadd9700b53a591ae79e17000b5504ef6385d00700adb112c48f68a9100afaac4f42aace7c00b11540fcd2f8ea100bffcd048370cfc200bb5dfadb90a185800bf45f7e60ca2db100b9b184d6687f8c600bd6efe36ceeb44e00b7b86e8e51098bd00bb5a3ba1036859a00b55e3e63f5c8fe100b7b8ef1a4fff08900b13c57a2dfa56a800b106ca2d5f6e86f00a7a78af93cdc1c9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨331,98831,0xb513566694f009a00b51a73d6b6d8e7b0000000000000000000b183058bfdacc1500b1b2d7dee024e030000000000000000000ab65652862bc13700ad36d4bcdbca27600bd5260083cdf8ae00b7ca64e45f4f57400bbae70f009f039100b71a4c7bc109afe00b9e43be867485fa00b51f66d34241ab200b7d06fb9f40427800b1d29a01e047cac00b53ac6f814b675100ada71e37d0583fe00ad70bede890409a00a51160068bebd37⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨387,98994,0xb1765bb679846ab000000000000000000000000000000000000af181b58d0bc5d1000000000000000000000000000000000000a93a1ec9a5fc5a000b9c2f27b9fdad9e00b52ece10b4cd42700b91ebc43dbb5db300b3754724a5d2dd700b74372ccbdac10900b17d85c54ad545d00b5376dfd64730bb00af331e3a26d0bcc00b1a417061b3c2d200a9f0e3b18e701c900a9e013d35b1dcea00a143649a2b43214⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,99397,0xb73018b97f7eb8600b193ed50de4b83700b580afc5d7ff27100afeee1cfe4337c800b3add2f78eb1ef800adf2f7fd7174b0d00b1949b40b87da7d00ab7f8d14d39177900af01c5aee8ca77100a70ae96e5ffb26400a7209c7c7163635009d5d27beae96ca1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨332,100663,0xab2a61961a4c14700ab33359f76e3a1e00ab3901f345cff5b00a779f531eec684200a7b031bdc8d0a7f00a7cf18f7660f98e90a110c52736060f700a31347b13abb17000a365e78d33656fd00b399b16d997c3c000af0bbb40a7d5bb400b1fe5b9f8e5f98600ad424143c75606c00b116aa00a65b41e00ab3cf5366bea2b400adfadc4659548cc00a7e2b525694560000ab3191751e2b70c00a39878aa5c6f9d800a35daeffa9d0bd7009b0a2ebd10b6c27⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨303,101653,0xa785f9345b21da800a7903dcb5025d680000000000000000000a506536a3c2f11700a52790f7df8ceec00000000000000000009dd580130ef525a009f9749bfc00a3e800b10c4b00c04170700ab5a7563421f7b300af4b8a072bc68a500a99e268e778eabd00ad693f7073bebc800a797627c00fc4a100ab4e1f05203eeaa00a53da74004f903900a7b1c7d0b712d1f00a11433b8d5471c0009ff36f3d9135d370097664cb0d85e012⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨361,101816,0xa506507e061102f000000000000000000000000000000000000a17b58735d61f730000000000000000000000000000000000009ba3a62b1b1dc4d00ad603e605ee654f00a7c33e7a59627db00abb352201024ac000a70e1ce4136d79d00a9dc5d5c43c817300a50b6d043a1c42100a7bc5343cb6011d00a1a08e4a28d105100a52264727367343009d49493b8c95160009d4c9db276c0d5f0093afc5f3736540e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102059,0xa9d50000336a24200a52981fcdbcf5fb00a920e61a76902bf00a362e461daee8c700a73a3aad58572db00a15c2f719928cf600a52028711d0a2bb009f04f05cc93056d00a16739b906b44df009967c636517c6a3009994cb20de715fc008fb71778b0c7cc5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102779,0x9da4805fe3fdbb4009db04c095d2d24a009db82b350a8d4ec009b0af3ed0a15986009b2e8ab5e34ab96009b42a939ac868e000937eaddaeeddbe200958ea083f44e6580095f67b4d24ea09100a734833c1d205e300a1864f452bbbb5400a578887813622b7009fcc43f415e85c800a39380c40430436009dbd61b75eb5abb00a168ee1417bec17009b4f4e12cb9143c009db042186587c9900971c2cec8ecce670095d8d5e76b8f90b008d4fde2b830cf6e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103047,0x9b146b2e99501cf009b1b677a5dd94db0000000000000000000977702e41e9ee230097a39f2d49d775f0000000000000000000915335569baf94100932a9aa1ccd835b00a38b64f56e0b5f1009df3af65f8854ae00a1e25ad9b9ecb84009d26f3fe83cd95900a10420a058fae78009b203004225c704009ddda77e7cc1be30097c0cbd9e28e9ec009b3638783ad0ec800938b0c1dd068ad5009354ba2a58953090089cfae92e8efddb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102510,0x97661fe26f47c590000000000000000000000000000000000009500aa5650f13510000000000000000000000000000000000008ded6756df72eb5009fee3724902b6c9009b3873af0a9a928009f2ee5314ed1923009973146448bd27b009d4914778354ffd00976d06cd0bd8052009b30b70a1b6555f009519ebba8b5f6980097895d3827eba40008fab56592303a8e008f378c05fbb88450083141b5a887eecb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102485,0x9d2ab5139a1404e0097794d56be86093009b6d4f3fab8ff110095be69d5a1a3ab1009988e81a0d44d950093aef5ab52c70bb009760e5acce58a3e009135e2c1c478d2e00939bac66dff3ff2008b3860e23286898008785fc267283ea8007ba24df0d3a3c83⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103852,0x8fad01132277732008fc0ee0b11b1898008fcc363a67de3f7008bb2e23968c2ec1008d0e3ba5d03e6c7008d28391b6216f5200819f31b81a896420085df4e8791fb692008746bb66f38bc4b0099604e5c249baef0093ba8832b30412e0097a672e499095560091fecbe0f01b7170095b4e35f4e6a6ad008fd3e62dc2c377500936c686a7fd6b73008d38a47126673a4008f683a05abacfee00877a365eedaba39007f865a8b97c5b3e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105883,0x8bc8c8d30b01ba5008bdb8b6bcd8fb6d000000000000000000087d24e05f37df5700891ec94e25564dc00000000000000000007d38bdec353866e0081ee3f03df4832600958765ddd0c6281008fe7ab9f2745ddf0093cb8ed40b06385008f13054519c1fa20091cfa055b4c4653008be802e64786386008f7d41a83cb841000893fe3675511561008b8ebf43dae963500838699c45c651a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107227,0x87e604fd7dc28c5000000000000000000000000000000000000850955a1c72cc8900000000000000000000000000000000000079427d5a7b97ec10091a0c3a9e46ff29008d02427e7ff3f92008fe332d4f957213008b1f7ab0d9f2277008de0e5259fbe49d0087f598e822a1b37008b86c43aace166100853c808835366cc00879408e5b83d722007f276e1227f2fc00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108366,0x8daf1b91b5d3e6c008909f3b2ac14d5e008bed65b26d1008d00872388e3a3d89500089e02351701a4bf0083ebdcce955f8ca008773b385c86d500008112767e9667efd00834ca04ec5bebb2007581876bb5a6c2b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5572132585987568590963116381947431465241751746895019292785015855

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
