import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,28⟩
def factors := Factors.ofNum 4272 5185 4438

private def p28 : Recipe := ⟨0,65537,0xcf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨41,65538,0xd714c01c8d2884b00d7157881e954ae000d715f19d0aafa5300d75385deecf20b300d759479992ce94b00d75c8f4f8550cb000d72d6157746117300d75bd1a01b3578500d77506013f2f91300d9506a9f7b21e0600d546148c3ac5b7e00d9bb3341f6f032500d5ad2e19f05096200db2188680ae201900d716441f444b08600db74c0c5acc51c500d75ea42933dcb8b00dbcbbc5e416971600d78472ea302c21e00dbb7e7ee44c1d6a00d19a6ed4d852e2c00d7119bab1baf01500d712541077db2ab00d712cd2b993621d00d74f6795dc784b900d75529508254d5100d758710674d70b500d72816222a7380f00d756866ad147e2100d76fbacbf541faf00d5d0e1605afc4d100d5428976a7f6fc500d73248b5d42fbfc00d5a8714d0ae746d00d7902e114d0748d00d7131fadd2d185000d901691478084a900d75a85e02362f9000d93b6c46bac750f00d77f27b4e63e8ba00d91995278641ced00d165b9e85bcec68⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨65,65538,0xd750bd32c91bfb200d752685fbc067db0000000000000000000d71dbbe9d0a7d2300d7257fbf4861ebf0000000000000000000d39366ca7b8d8ed00d50defc73de8e8a00db5ffdb361c1a7f00d742023d83930be00db78215c7ef913c00d7558d011942c0a00db81042878f32aa00d7538c2d885e18000db6bd45da0d74de00d72a7aa865d25e100db1418f866cd0b700d53cf0629c8c69300d707436e0f9e69000cf4e066e5f385ba0000000000000000000d74759114dc463000d748ff97ae3dd600000000000000000000d71330c6745425200d71adf7a7a531d20000000000000000000d364e03f1e1304f00d3ebb795c4dffb400d7ec76a85fb708800d73a8508af2b5a100d907859414b63a300d74d2101e07807700d90e35f2f97d4fa00d74a203a599f52300d90000a08c0551b00d71fccfaf416d3500d78408c7bc44ecc00d5245caa3c909eb00d36253f842a3f6700cd59e4a4b446f4e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨49,69969,0xd5c58dcdfb14674000000000000000000000000000000000000d52b2d14ce3cfe8000000000000000000000000000000000000d17a6c6c495b70700db665929d89809700d738d80a1655e0200db4848a4d4ea2ae00d71a2a118b6b5e400db17decad16b6b600d5c889b9ef2272400d9a91b2fdf8ce3b00d5353b4cfa3ab8700d7ee67eb5e4793600d1ed6f539e9f49f00d385dddf0de82e300cb3a9526b83d2c5000000000000000000000000000000000000d5a7e4e090f0b4c000000000000000000000000000000000000d50dd9c8da8f9ef000000000000000000000000000000000000d1195c7a40b05de00d7fa189b3fac3a700d72ab47113d3fb200d7d10b410d9505400d70b89005af026a00d78d91633cc2b0f00d5aaccefd2d2ec400d72f15d7655716500d5179bc2f86af0400d5607d9400214d900d1871145b8279a400d10843c345ab56200c95f9cdb71eb7af⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,77361,0xd74703e0d0f67d200d5645fb842105c500d7105beb49b271400d51ce3791d78eba00d59f556e114fa4e00d38896f40aa3dbc00d5162683fad0f5f00d1ad84e79ed7e9000d312133d6f95c4b00cdbd14679823b6700cd1b64607e8edbc00c56cd64830c15e2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨374,82860,0xd12040caa6b82d200d12732fe46d64b700d12bc2dd819fb0400cdd6a1266b3bd8700cf09aedeaf816b600cf1afc8e9748dde00c7482bb14444f6800c9a1ef8a6eb19b700cb15db4cc7a8ce300d792cfb217e101700d349d051c665ac300d731fc1e66b519e00d1e7664e92fa57700d59f299881bfaf600d12ede8753f281200d3db70c1baddb2f00cf25f77a447ad5800d171bcf74b2b6c200cb40046409f6bbc00c9d77d82745bf3000c1766bdf86f009a00d11e55f63eb9a8f00d1254829ded7c7200d129d80919a12c100cdd2610f63cf76100cf078ed32bcb3a300cf18dc831392acd00c73be0fd2f7d1ec00c99bca30644daf900cb12c89fc276d8400d51fd9b7b1e2c8800d347e8ea65feee500d3b77a8cb3f404500d1e48b7d966495000d32b55dbe95bf0b00d12cf3b2ebf3fcc00d15935f158b64d300cf23d76ec0c4a4400cf0f6705f5f4bfe00cb3cf1b704c4c5e00c746725520a521400c168ba491f50fbc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨431,86626,0xcd9e042cb1ca42900cda754fdd01e37a0000000000000000000cb50212d6be183800cb7740bb6be039d0000000000000000000c51782cd8349ae800c71c4e631035a0200d540fc6b26fc7b900d10251cb997310900d3d26b3125aff7100cf6c824d2bf09f300d32dd1aa7e19bfa00cdadcb880a7299900d14ccae6358111c00cb9131292d0235700cf013dda5314a4a00c7916c93620973500c712eca9c0edd0900bdd0cdd85723b7d0000000000000000000cd97c087c49f21500cda105ff2f152ff0000000000000000000cb48f04bcdda94100cb6fe43c04f29420000000000000000000c500ee99ebdd7e100c71011fa06c77f300d1cc2e03d4961f100cffe4c8a263203d00d1500e9cd66a1a700cf67c95ab4bc61100cfb47301e518c9800cda774cdc6aac7800cde409904d5f19900cb89b8fc5dfbc7100cb78c38c099627b00c7849bdeb5d703d00c38a1535493b96900bd88509f65e31fb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,88780,0xcb1fee2bebde36d000000000000000000000000000000000000c7dbb9a617074bd000000000000000000000000000000000000c1e6933970760ee00d1d33402177b5f300cd7470a580a9e5500d14b680b2fe0cc000cd0052b1038c27300cfa185270c5c4f100cb250ac3359182700cdbe55f38651ad500c90474f428bbd8d00cb479ea727c36aa00c3b0b9d5b27f11c00c352c649d6cc9b200b9f0bba817f2851000000000000000000000000000000000000cb182b5012c9d87000000000000000000000000000000000000c7c9b5c53bd2569000000000000000000000000000000000000c1af9fdc200277200cf4f769e8dce25c00cd6cb396a1dc2b900cdde67f23a0344600cbf50ac5e61266300cd2e6505cbaae4100cb1d3904480fe2200cb452868457cd5b00c7f669102951d6e00c7e0d1fa1a7517000c3920df34d89d1a00bfe0b8943c932a100b98f9a57893e6f2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨437,90463,0xcbce74d4ea0dc4800c9ec9893ba5d23900cb43611ea9562fa00c94a4be0b1de7e300c98d75f1b86356300c7690ad6185cb2e00c798787427cbaed00c523b8ce1e69b9b00c5139114d2aa3dc00bf5c330f2d3814900bd182e3b487351000b553bbe1e933da0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92490,0xc390f446b08f14100c39dbae5c3611ec00c3a61ef2b5e3f8100bff5b9e6d236f2300c1241d47e0ae17400c13b9e69a70bbcb7cb91b2627307a14400bb4a7009c254ac400bbb639aa45dd46900cb92b813e0d36e400c73b9cabb1002ab00cb0fd7fa0a06a7f00c59a70e4e04065d00c93dee127eaf11400c3abd6668b0038200c72dec0e8a3559400c14a88ab3ac018c00c35ec1b7005253600bbf83131cb3f89c00bb31b93edaa5cca00b1f825e690af84800c39910fbd66f67900c3a5d79ae94172300c3ae3ba7dbc44b800c1021d6009be76400c12b5db4815114600c142ded647aeb9d7cb9454bbb61eeb1e00bb585a740314c9300bbc42414869d63900cda38823354642100c740fa7a678b25f00cd1b314e4a51cf300c5a1844e939fdf800cb4b33f2e45900500c3b3f31bb0e08b900c93a86d9659a73700c151c917db6315e00c56d666d5425c3400bd030dce05ffd3500bd3e7caaaa6698b00b310426c3ee1893⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94090,0xbfdc374b42cf2df00bfea5ca405b17dd0000000000000000000bd39a1f6830df9c00bd69431efde88960000000000000000000b5dccb2de98f2fe00b7cb7ddd96cfe9000c7e8b723386d42800c37c50c098766f200c7449677566610100c1e690d94826c6300c5769252ced4be100bff4369d40d07ce00c3665da672c0fbf00bd88ff7baaea04700bfc8c6e34bde3cb00b941b2bbf9d99be00b7a5cf4b0b3910800af448b40ffdeebd0000000000000000000bff141bf60c8bd200bfff971e3585bc60000000000000000000bd4d612432a04ef00bd7d9721446d09f0000000000000000000b720a90cbc9345100b7fd850198d22bd00c9fd1e4880d852200c389f449e40f89f00c952237f71d172d00c1f8e37820a98c100c786358ea3d73fa00c104c8e7a75893000c57553af55ab6a700bd9db1ef360737700c1dbd8b0e91913d00b95c061404abfe400b9b76b627d4102700af98f26ec0b151e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94520,0xbd2289796c18566000000000000000000000000000000000000b9a295323481e4f000000000000000000000000000000000000b398fbd4c454f7e00c521be58a8ade5200bfc2174132cf3d300c37fdf34004788400bf1f8fd85ff15a900c1bc01969aa9fe200bd291919af54b0800bfadd5c548b149200b9d4bbdf1dbb19f00bd192936a9d754200b55fb09cf9b981c00b505353ee1837b300ab673baacb5097c000000000000000000000000000000000000bd380cb60325463000000000000000000000000000000000000b9cd02b22dc6391000000000000000000000000000000000000b501d886bd8a8c100c72dd6fafc38a7a00bfdc9f3eeaf439400c58fe5d57c0a84f00bf31c209e68227f00c3ce8ae7943ef7000bd3ed04e95ba6d700c1bfc7a1f52a2fd00bb004ab2e783d2600bf24e61f220e81800b599a602e11a2ae00b7101ce7f18da8700abe988859c674d3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨802,94514,0xc3658d2d468393b00bd222eecb9285ac00c1d9aa1c6ba40b800bb757621814744700c1117013935e03100b986161ff2337fc00bf05d2e27d2948700b732b179c66052100bb4853400d429c200b1b334bd514df7400b32b4787ef7603d00a9048dbf9f8f6a6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨474,99588,0xb5f7a242226f8e300b703a5add98b45f00b708ca35cd1beb300b33b85df12b24f600b36ab2c433836d300b38594043546d7b7cabbc44aef57f9ca00adbf9cfc4876d9d00af260fc2917c1dc00bf49e6d1275205b00b9c22f16168fbfa00bd9eb8755d529ca00b910f2a9f1fda5200bbc6b2544d033cb00b70c4b276996b4800b99d5488cdb878c00b396a29c6782a0900b5ed855137536fd00af510ee4af441c300af03fdda89325e600a5802b2ade03272⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100437,0xb33cc0a087a1b5a00b34590177ddb6bd0000000000000000000afa45c9e9d5b1fe00afdd207f0535e790000000000000000000a959a1b6c5a790a00ab38b227d477fe200bb9ebdc5f14ec2700b716c55bbb3d73d00bb02f6ee7d1c96300b55058a8b4f331000b91bfb5ba2494cd00b34bb24bb1eca2600b7072223a03d77b00b1017040a46426800b351e81f2f1e76d00abb22709dab88b000ab54b7a1412831000a1dd4806dee8ef4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100528,0xaf99e13c1ab4321000000000000000000000000000000000000ad23cefc1816e6e000000000000000000000000000000000000a72496b179de8a800b905811cd2437a200b35cb96fbbd2c7700b746c9f1e5de7fd00b1a59cda10bd85400b567f795fbc6ee900afa25ebe5ab255e00b34fe86509e969b00ad42e0dbf022c6800afaff129fc9696400a7e2fd499255fcb00a7a3b76f6d48ed7009f0b9e48f1fb918⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨447,100821,0xb54e7cb2cc5d42300afb9914468d7bf500b3a055134e2b90000af09abea73500bd00b1c6f5c0fbf0b1700ad047835201eb5300af9f79079b50bb300a97f11db97a9cac00abf76e7aa12e35800a3e25bcb9bbbf5f00a3dec913afec87d009b0d61eb668ff3f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102040,0xa92773d58e53aee00a930ab62466a6ce00a936b91191c730300a562d7a81efa32e00a59902c747d53ed00a5b7e01340d9c267c9dcb9cb54224c22009fdc5aa32716c5800a138d5f5d53ad9000b1ac86fd5c68e7700ad1675e6a56b8a900b106bdfb94a2dab00ab49483df6568e300af18923906ef24100a93ad8dbc487dd600abee28da3fe50c400a5cb75f46e6957500a918da82dc0723800a166870e57d3dca00a11bff56d6b2b60009790ad0395db2eb⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,103016,0xa56f92b4adcd71f00a579ebebae5bb510000000000000000000a1d4ef6ff5f5d3200a30ac24116bf67800000000000000000009b7e7d01497b933009d52cde6360378700af0abf641de314800a956c675b1f442c00ad448f2499c70ed00a792a4364f5690e00ab59ea6dfce926700a581205446bc60200a9363b6d6bc7eca00a3203e01a7d096500a57efc894c00f56009dd3f04394d3bdf009d8474cef584aad009504fab2a86380e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103145,0xa1d7f62bffcc7d70000000000000000000000000000000000009f45c735a25aa830000000000000000000000000000000000009947a8291e11c5400ab4ce00d8adfbad00a5a89fcdc56c7ff00a9954189312286000a3f3da981b3101000a7b2372578956cd00a1e1dd113d9f1e900a5899e381391e4c009f68e3c2e8a970c00a1ebfbc62bb99cb009b0919301c56a3d0099e4e4ff085aecc00912b4a687a21b71⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103315,0xa7a5a73c8b99de700a30a8a07501912100a7001529ae05deb00a138ee0a1d8e7cb00a51104679b91dbe009f2b41707eed90900a1e6f5d4c6f2e7f009bae5fbf3917a69009f21bb9fdbb20df00970ff9eead23285009718759be0dce99008d1d475b15432cf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104004,0x9b57a67abdd1e7b009b61c9cb8d4a8b0009b688dc74050bbe0097a04a8640489d60097dafd33a88da610097fc2c17d141bfc00910887c1441bf82009320f7899727a3000936f7a2ef585a5500a5086b4df8e807b009f4d669214b62fb00a33e41f314804ad009d82fe0d22d53cc00a14e420142bcf81009b6d08c07908526009f227253eee9a6d009908835c0db26fc009b4a3e506ce9bb70093a145a842b8bbc009335e55a55025d10089a9c32076176a9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104260,0x979cd2322371b0a0097a86e8349a200b000000000000000000095047276b6b4a4700952852106cc6e9a00000000000000000008d48d3a981b1fa9008f63eab667749f800a1398ffaf803987009b8a51d5a535270009f78752709c78920099c91a58b5cf7c3009d8c6044c108edc0097b06419bc7d69c009b5f5cf671c99fc00953fcdf74b7217f0097ab4ff02957138008ff37d756529434008f1872ad12244d30081a4335a533f179⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104083,0x93e65215b17d6c1000000000000000000000000000000000000913f96f6046e9ac000000000000000000000000000000000000896bed4a36cca11009d67b2e3111db6d0097c420c1eb00708009bb0b3801048cd6009706c4060ca56b60099c8b515dca17b60093f11a27a9bab3f009794a1aeacc670b0091663cba4812bf70093dcdf02b68f0d9008bb24ca8fbaf3b400872d16bf9220b2d007b21920d3d78839⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104466,0x999a8a76952a11f0095019a8ce123b2a0097ea4af98249b4c0093287e53c83a6700095fc2b2daf1bde10091107973ad3fb010093ad6a987a74eec008d6215846bac50d008fb6c701bec66d10085abfbdbb8322de007f0ce3f82c5dddc00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106428,0x8be94af7869e5c8008d013e92ae7e3d4008d0860a10e743be0087a05f2254e413800890c81a634ef5f800892a34136a24d26007d086ad6bdf04fb00814357ba3e5c60a0081baa5c3a53bf520095c3c6e89a8bd3f0091194611e0728de009506e676f3698f9008f3975b11eec9b400930332e7beec569008d0d3cdde2f59c5008f8dead722f9d0800893cf6ec36d4824008b3c9d35972aa3200830097029fa5a080000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109127,0x87d33eb5e61017c0087e9943e22c7f26000000000000000000083838d1d3a6e3110083f7624bc5229dd0000000000000000000778e57381e62c34007d4d6bbe84202cb0091cd9fd7d858d0f008d1c5cb692b209a0091054fd2f181038008b33434a3d21b54008df1c5480cb66db0087f865bce6d95a7008b74c38e7450aab00851f634d9034bf200874261c5fad8815007f089664908ad080000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111027,0x83bfe493eca81120000000000000000000000000000000000007f97768cd5dead7000000000000000000000000000000000000739ac1a904d56dd008dbe47d412f51ee008910e09e80f4e28008bf0950e6f15f200087218a374f6e0a80089d07a14f1826bd0083d113a96a9f98a008758866dda65057007fffd7937d735840083347b0f769b72300798e98d5282f53a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112299,0x89a121c4cbfb26c0083fb980ccbd1e4f0087ca4cc1d742d0f00830975f1a86af970085a4a978c88b714007f9eacb8648d21800832d0a825814512007b960929afb266e007dea3701f1fb4d4006feb0cc968111590000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4176420316314301426330028248158009523842450839151238124576305618

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
