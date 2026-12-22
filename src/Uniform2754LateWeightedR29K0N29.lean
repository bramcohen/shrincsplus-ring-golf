import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,29⟩
def factors := Factors.ofNum 5476 10506 6188

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d549f515adbeea8000000000000000000000000000000000000d749f515adbeea8000000000000000000000000000000000000d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨674,65538,0xd76bd5344286ef900d742195869e068500d7e59561b3ccf6900d7adf96c9b9d09b00d9436c4afe4132200d91ce69c7624f4400d9acb57370b8b5b00d973ad4740790fb00db14026ce94c80f00d9b885a83780e1b00db08668782ba15d00d1b625a71a4d90b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨460,65538,0xd95a900ad8d364700d95d15426c4365e00d95ebd05044a3a400d91bc0fd9a11c6e00d928e4aa5ab2fd700d930613dd0b3d7500d3030670d251aee00d57cc3766dac97f00d70290ac61ad97c00dd638493b5c58dd00d9468a57e18814500dd80576ca94513200d95e73edb6a814c00dd8d6d4b4de247800d95fddb97b3c8d800dd78a211564244200d935216e8fd72ba00dd14a8237ec355100d72c4b3e40d2f9c00d5be6879ae57bce00cd13882ae7b36e600d95bf5bb02928f300d95e7af2960290a00d96022b52e0965000d91d1af10c74bf400d92a3e9dcd15f5e00d931bb314316cfb00d30b389dfae890a00d580dc8d01f808e00d7049d37abd350200dbf788ab9a04e3400d947b793ac1cd1300dd1096daff03dbb00d95fc41ff1d977400dd1a60b0e3b5e7700d9614369a4fbb8500dd0c66a9f04fcdf00d9367b62023a24100db8a4518ac97ad100d72e57c98af8b2400d52cf05997cb6e000cd1baa9539e39c6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨360,69821,0xd7aa7bf160ec8cc00d7aef8d62e3d30f0000000000000000000d5f552a7cafa87100d70a6b1239560360000000000000000000cf85a1027a3c4b800d1d6d2f6558bbef00dd5f014eba9695100d93250e9459d7f700dd3fb9dfed403ec00d91236411ff0bbc00dd0c61832e6c5e600d7b20cf91da59a000db884d15734852700d714a86089a8f8000d997444774d439900d35c3afbf4b5e9c00d16f5a9ffe34b9d00c90b93412660bf50000000000000000000d7ae36596af0cde00d7b2b760f926df40000000000000000000d5fa5f33be85e0c00d70cff3649610db0000000000000000000cf909d25e29243200d1dd942b1be4d9000dbf64b826185d2f00d934b313603007100dbcb13a52442cd900d9146fdce111fd700db82a48fe16f0a900d7b5ce553ae830a00db1bfccb42bed8d00d71745515bba36f00d927cbdf9ea7d7f00d35ffe77f28002800d10419249fb66aa00c90252646122511⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨343,77899,0xd5742f8bad4b73c000000000000000000000000000000000000d36f7e6ddd7e90c000000000000000000000000000000000000cd3e367e75ba96d00dba5ce5c0749f1f00d761ef15ddf264c00db559e2f0cddf9100d717ada93feffaa00d9f26954b24851e00d5786fcc56d268200d93450db1ea8ec000d3878ef48d4c2c500d5ffd80d3f7c83b00cf4d2d1931b329f00cd85e48db40cffd00c3e43e90b312e94000000000000000000000000000000000000d579002ef525028000000000000000000000000000000000000d3746f1281fe8d3000000000000000000000000000000000000cd43b36c85a29c800db301394f44b9c700d7663bb6f97269200d9eec6bffc767e400d71b2982fa6239f00d96a5631bff073300d57d48c6968af4300d7c30f3e8d7b30500d38caa6ec2389e100d578b8017158d2a00cf512662bb07db500cd19902952a79ad00c3d8586d7c53c23⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨555,84023,0xd90e9d34fd3fdd000d534c9c8961ad1d00d7963c5e5637e4300d3bf3af46f3344e00d70d08d70fe98cf00d30abe636c17a2900d526bfad1fa2db200cfd1613f7c3cc3600d192a3bf025f4a800c9ec01f4e73e38100c902bcbb6c5045c00bf5538d744e4f9b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨616,89063,0xcf2a3ac2b7f670800cf33ab258eea31500cf39de28f4a62f500cb6900034becf2f00cbaacec2970761300cbd04dce8e3d0ec38c315b17123a1fe900c59aaaed35d9db600c7197c6ed1f27b300d7135053178df8600d1b6640f517f81100d5814f98899f1b400d127a00d24b2a9200d3d2190a4981e0c00cf3e1761a9b390a00d1c1eb430b8ea4100cbe8190488dafa600cdee152b2a0999700c74817843b394c300c514a08325fa32000bb8652c234eb1b100cf2cb8b571bb2e400cf36291848aeeef00cf3c5c1bae6aecf00cb6d9be1dbaa4ed00cbaf6aa126c4bd000cbd4e9ad1dfa6a938c32ed7a9746699100c5a2d0db8b5c09200c71d8f65fcb392100d7167293b39533600d1b953a766f0ff900d5882e2eb557ea800d129aea970b1e0500d3dd14f535fcbe000cf40955463784e400d1d1cda688cf46200cbecb4e3189856400cf077160e69a27a00c74c2a7b65fa63000c520fe14029963300bb91c7d59a7f3da⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨672,92902,0xcb4fa53636da88a00cb5a248c986cbc70000000000000000000c798191687b44e100c7e0f02ba8deef70000000000000000000bf93462f5091ad900c1f3da56c1e91c800d357d071dfc14ab00cf0d107377cb95b00d1ccd4aaed1a01b00cd5aabdf8f46f8200d109ec73d37c40800cb6173e1ddc84d800cdf21bb674cdb5b00c908c92cc7496ad00cb25b85fb03251a00c3768df324e18c100c13c474b3514fc900b7bb80a9e763c400000000000000000000cb558c38f858c7700cb601a4ffe00c040000000000000000000c7a239d1533beb600c7eb6f7dac1e1bd0000000000000000000bfc21fb41f0275800c30410e8f06196e00d35cc4a984bc1f700cf10eadbd3d00c000d1d695752b68e3300cd5fe7f48d17f5700d110ecc6bb517e200cb6773b24368c8d00cf01f77469f8aa200c90e26d8d6d61cb00cb357edd1b84bf300c381764c70e4e2800c14bbed8a3b392500b7cf8b53a0a9f12⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨712,94940,0xc77a5aef634223c000000000000000000000000000000000000c3eee213e9206bf000000000000000000000000000000000000bd3bea3571b763c00cf8c387ea44517f00cb334a73d9a0f8400cf042308ad060f200c983e060727df4b00cd26939afcb627c00c783d033ca16dfc00cb112d3e625809d00c51bf84e96e406a00c744e2443652b7300bf59329641d891500bd5a6a2f5ce3bcf00b3988503b98d843000000000000000000000000000000000000c784f9087d21ef0000000000000000000000000000000000000c500aa21c47e549000000000000000000000000000000000000bd61bd4b107be8800cf928cec2ff1df400cb3a66bf6fc2c1700cf0a08a140b51dd00c98d6886784bb5e00cd2e9e49d87ca7f00c78e8bf7695384e00cb1adcc9073183500c525954e560573100c75506013b0764e00bf6c8b0feb2a66600bd6c2e7186890d700b3b76b6e6581616⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨942,96016,0xcf87f455259a37100c7640ad192072eb00cdfc868ff6f489700c5bcd501247c0a400cd1b2fc0af6e36f00c3b5fc952b6007d00c9fdd0f06c25d8700c12fe73c0a6976a00c71866cda2f43f800bb1a620f979a00500bd1b8cc3f34f3fe00af6e55e1a3fedac⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1378,97036,0xbfa27c871fcf4d800bfb1fc2cbff542d00bfbc2a0308cc91600bbc8f5c01d49d6700bd0f742ba3b9db600bd27f08ef3de29b00b39ece0a26fb37d00b5ef07a042fe98c00b74eedb6983f5b300c7f5047e870f92400c3810bec090bb4700c740cd1de7a830900c1d83bb78af0c0100c55d93e003e33ea00bfc31959e71008000c32f228bd2c04cd00bd377a40abd6cc100bf30ef3288d1a2c00b7846d2ca91f60300b57a2faab9399ee00abeb8f6f2edd64d00bfa27c871fcf4d800bfb1fc2cbff542d00bfbc2a0308cc91600bbc8f5c01d49d6700bd0f742ba3b9db600bd27f08ef3de29b00b39ece0a26fb37d00b5ef07a042fe98c00b74eedb6983f5b300c7f5047e870f92400c3810bec090bb4700c740cd1de7a830900c1d83bb78af0c0100c55d93e003e33ea00bfc31959e71008000c32f228bd2c04cd00bd377a40abd6cc100bf30ef3288d1a2c00b7846d2ca91f60300b57a2faab9399ee00abeb8f6f2edd64d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨577,97870,0xbbb87b114116db300bbc8121cb0944310000000000000000000b7f8041fd4041ac00b92afdfe8f243770000000000000000000b1110c1efa04d2300b32f0d4365be85c00c5069fedc2939d600bf922c7950d660800c34dcb8833c43f300bde9d8c85c92fc200c16ab07c738b00000bbd2f3a1b760e4100bf40993b585e6e000b94a61abb2ba49a00bb672bf5362d85800b3c0565f6a9045300b1967e31e43886c00a90df08373d21e40000000000000000000bbb87b114116db300bbc8121cb0944310000000000000000000b7f8041fd4041ac00b92afdfe8f243770000000000000000000b1110c1efa04d2300b32f0d4365be85c00c5069fedc2939d600bf922c7950d660800c34dcb8833c43f300bde9d8c85c92fc200c16ab07c738b00000bbd2f3a1b760e4100bf40993b585e6e000b94a61abb2ba49a00bb672bf5362d85800b3c0565f6a9045300b1967e31e43886c00a90df08373d21e4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨618,97871,0xb7df6455d2b19f9000000000000000000000000000000000000b52e691ca1aacae000000000000000000000000000000000000ad9b246758e121e00c11186320a38a3e00bba2dc5f6d6610600bf5c4a9e72a3a3900b9ffe66b28e166300bd7d11985e1f57400b7ec8651867c77300bb562b0b873e02200b55cf6975d5e05300b78bd06333a1bd100afa332648f2f99100adb680be0f9429800a50052e8b001563000000000000000000000000000000000000b7df6455d2b19f9000000000000000000000000000000000000b52e691ca1aacae000000000000000000000000000000000000ad9b246758e121e00c11186320a38a3e00bba2dc5f6d6610600bf5c4a9e72a3a3900b9ffe66b28e166300bd7d11985e1f57400b7ec8651867c77300bb562b0b873e02200b55cf6975d5e05300b78bd06333a1bd100afa332648f2f99100adb680be0f9429800a50052e8b001563⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨772,97701,0xbd1e88b96a6b45100b7b71bc5c5bdbf300bb6d50efba666c700b70c933e580e0fa00b98f1dad97e03bd00b501006dc12e46d00b7612631852f91900b158d83e59a2e3d00b38119a6d034e1d00ab33a696d31198600a98ead503054fb8009f8590b5b72014e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨401,121805,0xb1fffa0db48a06500b30ada9674eafd700b311fd6ff937b7300adad0aafe50929600af02195b3d0a8e900af1aede67bcc54b38a3ddc73ec3be55f00a75746c66ddb28500a7d6991ce87497a00bd55a44402f517a00b782e30b83dd56200bb5c59a193f6d5300b5780ede4df413100b92a76d6adf313d00b316da0eceeb19e00b59542508abc81a00af2aaf8900af90600b1399d56f656ac300a912428f391b3a600a5effcb9eb0ba8e009be29c0a8254ed9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨289,118596,0xadef6677217587300af01c3d03cc41490000000000000000000a9bb68b577e56e700ab0bf900cf61c380000000000000000000a1530d2bf21ce6100a39ca331a6fc49700b9306e0e54d08be00b359907d57fa9bc00b73e9ba0f97215e00b159216717ae0cf00b519c9f1b9d479700af08cdcdf08b0a100b192900b81dc5a700ab2aee0b679a07400ad6381ad10138ad00a5368047e333e3d00a31865b5c2cf455009911c1bc7364ed2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,116782,0xa9fabf0545b921f000000000000000000000000000000000000a5fd9a71ad9e7190000000000000000000000000000000000009f003815fdd68ab00b51ea679c0b640500af455828a6ae19f00b33123b507c3ab100ad4b42cf7f7016500b1146381b7055a300ab054613590d80300ad9797cb746f22f00a72b4c73fd5912a00a97bb13d8aee76b00a1193c9c48bb551009f2fc6056d0ce850093f46fd144e2598⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨337,115837,0xb1197be1e9cdcf100ab3e3ee61a60cef00af2dfe3a12ad73700a946ae5bc30ce2300ad1365d1ae3f20c00a702b4fc316870600a99383bc5567c0600a319c9c3106b42400a56642748ac621d009b7daeac813195e009b186489eb5f190008f5a5287700a075⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,116321,0xa1cc6e2711253b900a1debd516918e1900a1eac3b6d4bae64009d8d9fbb26ea409009ddd512fce591a7009f055cd434a2dd03893bfd30bd41c0d800974141e41517b360097b768ec04297f800ad1a0847cffd2d600a73bc721d350d5900ab2c4c7b1feed4a00a540c51ffd0b55b00a90d165cc4599c700a1f2f5013fc268900a57ad83ee57a1a3009f13c510b0a1d4c00a12a977118562f00097ffb85b4cb73e70095db71da896734f008bd81b85a49fcfc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨228,116969,0x9dcc1b02f381690009dddbcd9e837d9a000000000000000000099a0cd97d046a810099f5d796cc4684a000000000000000000091493f13c230a1d00938781471f5349400a916f3eb728220d00a3357cabb1cbb5b00a727ddb214dc75900a13993dbcad21f700a509cbf19ae3c57009dea0e98fcaad5600a1801bfd6bd3fde009b175cddbb4dd5c009d55789cab597d6009524afd0bd8ba5200931b96e9718616a008910a639d849841⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨256,116859,0x99dfb66bf1cbb5100000000000000000000000000000000000095e48f3b14cca0b0000000000000000000000000000000000008df78a5c309504600a515937756259a4009f3268f80a0ca4000a3274fd3bf9d480009d380aadf84341f00a10bd4a8fb3b4810099edf73bbf8c5ef009d8b05339ee2c9100971b689d5bd9b3b009970785df7f091500910d64f163baea6008f362461064d0630083f806a34abccd2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116690,0xa118edd49bd0eed009b3469afb1dfea4009f2b4ae6a9c709f00993a93416ec44fa009d0f82f697cbb8c0095f0b93abdd76de00998c22eab99f55f00930ea6c0c0d863c00955ff0f5417a9e4008b78d4ca88ff61d008b168d1f102aab5007f5cd08a366d9e6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117244,0x91ba648557421590091cb386424fcb550091d6733f4d67f0b008d7f97bea76f36c008dc96b8af308a99008df327fd39be44f0083405f688699530008729354977a544e008795fc8e61b930a009d182dbf78fc5530097327cec8cdc7e5009b27a317841c72000953497c7c6a065e009907141f292fd370091dde31127f9e4600956fff88a68b006008f06b15276b38d5009120d36cc730a880087dafa8f05ba5540083fc110f6b7b34700755ca0ed48f4743⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117806,0x8da8c9527b4257c008db9321764a8549000000000000000000089754a5766e2d3d0089c4da6d4bc337a00000000000000000007de9f65242c7b110083291f7d106ce9100990b35e391163a00093235155cde5502009718cc68e738acf00912461287961d840093f3d00f2bd054b008dc482e0e5b9110009164387ca2b55cf0089f937a4d9d358c008d31efd5a37388a0083dd5d9b3cd2c7d007b2516c4903a6e6006bdac3c9d094faf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117788,0x89a2b52646db620000000000000000000000000000000000000858af7056d8c31600000000000000000000000000000000000079e2e185c207e0c0093fb76a642fe755008f14a1b12bc7c4c00930ae93d8c2aba3008d1628901112597008fdcb39d15e85820089af987d6392483008d55cddfdfefca70085d6e2e03939e990089282d8aa29a1ed007f599585d46a5cb006fee0726a12563300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117989,0x8fe15fb273b6b6f008b0637439bbcf85008df894ad8aad1ed0089064baa5df7448008bbdb2345cc047a00858ed0f281ee86100893467c34aef625008185d697772ed190083d70af4b64b50900771899081f8ff8c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119644,0x812c3caceeba2bf00813ead2f3abdab10081491df3b52e7d1007b70621e249c085007bf534dc04c0cf2007d1b4c85fae71f8006d5ab7e4a1ef2bf0071a7fc04138aac50073223631b12b686008bbe734885f5f350085e37262b8db9e80089ca68f4f6b6ab20083d6a5019fb6ffc008782eaaf9051b2d0081503b1f1cbd7030083e4ce3c9495e9e007d2ff45864cd9c2007f01b3a425193f0007350745d534c5f40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122198,0x7bebb437bae48f3007d04afea0c41f510000000000000000000770a1f048aa25570077821f34fabe69b0000000000000000000690529b6ea387d4006db53312d13a92100878696b343fef3c0081a30d12f32900800858799bc4067f29007f8ce7acb92af4c00833ff482c285be1007d0e80c8831fa61007f85354342d63150077cbf770b1473170079b9b26c73c7660006f5af100e23e4fd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124414,0x779115c6dea984a00000000000000000000000000000000000071cb97382dbec6d000000000000000000000000000000000000650d4d96245bfb20083450717298fcde007d59f0e827bc0fe00813f9936dc3792e007b40955449ee50d007dfd49826da9e6a0077a59e7558b20d6007b2e7f9ac001ff900734ac760d28b34900756c33b997c3508006b0554bb820a3dc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126377,0x7f039b71c56e40000791261079a94cc3007bf57ca2d6ba60c0075f1fdf69cbabac007984dbe16b8d7fe007339f9a9031c9540075ba3aa85ce08cf006d99dec7530af65007104f4cf2694ce2006141f2157c4d0e80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 47353947205347206707196698788056018574160831211608865662615610

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
