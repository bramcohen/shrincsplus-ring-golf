import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,28⟩
def factors := Factors.ofNum 5390 10206 6088

private def p28 : Recipe := ⟨0,65537,0xd190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨542,65538,0xd7ca8367cb5d41500d7cbee5d6c4dd4900d7ccdcbf105c46200d7fe699179941bc00d904df34d7db3db00d90819a322db91000d727ef2f5eb529600d78357bad20b76c00d7b4f466df4aa5500db2f1c3a466963300d7245ceceeaa82900db84f9056d5028e00d775b4a6842fd3f00dbe7052bde1ffc400d7cd7f276c9edf200dd23880321248e900d90a260f84edff000dd376ec88e2dc5200d7d35151a0b57df00dba1e74534450d500cfc60c91061fe0c00d7cc358d673815f00d7cda0830828a9400d7ce8ee4ac371ad00d900403b7c594d100d905eaa7976a7cd00d9092515e26ad0300d72a4b3c631988e00d785b3c7d66fd6500d7b75073e3af04c00d99cb3d234e8bdc00d7255adaeb9a76600db0908b8973566000d77705332bb470100db4c31c3739559e00d7cf314d0879b3c00db8e16aa6be239d00d90b3182447d3e200dba6f9dde41348e00d7d5ad5ea519dd600db067468882edea00cfe8ca4841b3be0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨704,65538,0xd7b6dd2a823a2c800d7b9a6613b681760000000000000000000d74de8436db57ac00d75a06e9fe891940000000000000000000d32f42aaeb5177200d3e050dc3df01ab00dd03d778747275900d7d5fb374ba6b9d00dd09fc1032c21c200d7dc0b9a07d598e00dd016943402838600d7bb8dcea66616c00dbc27dff5594cb000d761d252a5debec00db2ce4417368a7900d530a79d79c4bf400d3fbabdb946ccea00cbadbb22b43a39e0000000000000000000d7ba8d5265b0bf400d7bd590ba7ecca20000000000000000000d7512beef3ce16a00d75d554e062c0f30000000000000000000d336a53686183b400d3e86d76ad1238c00db66a821168bc6100d7d975a4b88797e00db6fec222bcc71000d7dfbdab84548eb00db64e1d39ca006500d7bf422ed43571e00db394ee4308c44e00d76527843e2c6db00d9a256ba285340c00d534eed9ecbcb5c00d34fc1043e7bbbf00cb70bf947903907⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨385,72166,0xd5e84f8b5bd6822000000000000000000000000000000000000d51cf64640e02da000000000000000000000000000000000000cfabc455db8199200dbb5464c795fd3600d779360af0bdbe500db809abcaf5192000d74579be289f44d00db361fa3f0619be00d5ec523a0ae6e0100d9b17e66d1eec4f00d529ce60caa05e400d7ab752b33a61dd00d15659d369f9ce600cff9d7b8990156300c7315375d5321bb000000000000000000000000000000000000d5eea72823d1fef000000000000000000000000000000000000d520b0c3c5a7f9d000000000000000000000000000000000000cfabadd3fbe584600db309f3e7e7f0e900d77dbc093381bc300db0ce987a50b19000d7498566b026d3100d9b325587e6194c00d5f2b1c673508ca00d931aaeed113b3600d52da1f9383a91f00d72e4cc7c4d47cd00d15769ba19e482600cf564199b3c82f400c72083dd0dabc76⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨490,79533,0xd94fd79c19e272f00d594314caaaf2d800d90b53cd64d46c200d537f0e05500bf000d77d6ecf02ec81200d396b436f0536dc00d5cc26e3fed096e00d1944951ee9cdfa00d36f44d052e08e800cd3227902848ebd00cb1ee59dc758f6700c1d3dae0c3cc1d2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨551,85340,0xd102c214d9fc4bd00d109f436703edf900d10eae125d0e3d500cd6af51dca42ae200cda42047d58fcd400cdc4b33290a010c3cc547394182f9aab00c7f6870c7b3c40a00c95a093c243b55200d7994adf618b4d900d34b6f4d1cf535600d72c45b85943d6300d1d6ea6e94c2f2c00d582f8a4b074c0100d111e6573302fb200d3985d61fc41b1500cdd95ec671d768300d10abf361524f8000c994099a8c69fb900c7589cd438f157400bf01c51ccb3f3ba00d103772b8dc903b00d10aa94d240b97700d10f632910daf5300cd6c68bfa269c9900cda593e9adb6e8a00cdc626d468c72c23cc551ba2266cd3c300c7f9e5157bb24c000c95bb840a4765ae00d72075b01f802a900d34c2d6226f92de00d5a9a58c2e0be8e00d1d8023a9d55ddd00d5139b528c4c91800d1129b6de6cfb3000d32588a9e24b17500cddad26849fe83a00cf86fc5a1c3a92a00c995b89f0ca501300c5f0488a27a085f00bf045ddca2f18f3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨637,89539,0xcd42c703ef1b03b00cd4b819c6c1a15a0000000000000000000c9c11b96decf38700cb022bc6d97ddf00000000000000000000c1e090a75e72c1500c530970328c790100d51f8ab31a0cbe600cfc8ddb245a87fc00d391b674cd610b900cf3447dcf39b7dd00d1ead13140aaeb100cd5192e07e0478400cff142d1fd4595f00cb188d00ddda1ed00cd4c7553f6f632000c5cae27ec49005600c38ca353772a24c00bb21981124059cc0000000000000000000cd4492c1b04693900cd4d518a37e99cd0000000000000000000c9c45419235c9ba00cb03d6ed9b54ef30000000000000000000c1eddf17c80b28c00c533d700d87846800d396adf39a5aa5f00cfcb0940787706200d31dc4aa1dde72e00cf35ce6e361a62300d15eaa72ff1500b00cd5365a8a9c2d1e00cf65f18614693aa00cb1a419b9cc5a8600cbe44abc0caca1800c5ce73bca0b453500c320ddfdfb2d60500bb236930f5bde08⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨677,91878,0xc98a4e28b60584b000000000000000000000000000000000000c71c94fe8c1bdbf000000000000000000000000000000000000bf7dbc8cced1b1200d16edf76f01a66400cd2068f7a550f8000cff3a853881834d00cb7b2c199acafc300cf291d46ca80eef00c992dbad86574e400cd254563978728f00c74024238082afe00c97a7158618921600c1a5a00349c762200bfb6d7ba98481cf00b7091a20ef186f5000000000000000000000000000000000000c98da49c1814234000000000000000000000000000000000000c71f7940de42cec000000000000000000000000000000000000bf87b81419310ef00d103ea14ba9d6e400cd22906ca3a44eb00cf641beb9490d9e00cb7e1d91b866ee000cda93a87c7847b700c9963b09048fdd700cba6b0d9a369fcb00c7432810d4d4b7400c913b841fcb71e900c1ab282d7e634b000bf41465311f78cc00b70c0c4290cef0d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,93441,0xcd3aa46bfe7587300c95de7207acfdd500cba72600f3804ec00c7c293a7181586d00c9ebd823117fd1a00c5ce06f6335698f00c7d3020b6d7160c00c350392973c017c00c5121456c7a79de00bd2bae1b8d7c3fe00bb2f601e3e6a7d400b17c9d9b3a61dba⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨548,95330,0xc1c5db5c55f825d00c1d634c9709833e00c1e0f1a7b3652bc00bdf053a3c03226200bf27b5198dce41200bf42cc210d67c453cb57aadc0301fa4300b900b0b17c32ec600b95d7553a71f49700cb024a65f3eafe000c58ff0a783cce8500c950c259464cc3e00c3f3f43b3c010a700c77672a50fa4b9000c1e84270c9d92a500c549ec040405f5e00bf53fcd99ae445600c147f274050366100b9963bb02767f5c00b769a7e7eeae85d00adf056973d9030600c1cd9c6f15cc60500c1ddf5dc306c6e900c1e8b2ba733966500bdfd4308d384d8200bf2e2ccc17779a300bf4943d397111d53cb5b8ac84a6113a200b90a9e88f1d7be000b967632b1cc41af00cd4118fd3e7ae2400c5955a02c65b8f700cba2a59b7ba4ee700c3faf57db096b5600c9d18005b2b287300c1f0038389ad64d00c79a25a7fe0068d00bf5a748c248d9e700c397b128bb3b79a00b9a029879d0cc7400b9c198fc147875c00af0a6a9b0a12fe9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨844,96987,0xbddf30ba183d26600bdefec3e88b11310000000000000000000bb0ef031e35bb6000bb428c91c70269b0000000000000000000b3132df4029eb4b00b53f02e36a8ea7e00c7182ec6a193c2d00c1aeb51fe51977800c5672935b245e2500c1088716949c7b300c3892b532ff457000bdfb98abba13a2b00c15be92c628dcdc00bb650aba8bd835000bd7fdca52cb2c6b00b5d811595dd059c00b3a1c136af99e8f00ab23932270751530000000000000000000bdf0e55fe2b7b2a00bf00e765f5dfd790000000000000000000bb1de4415675e7700bb52055e2b4f6be0000000000000000000b36e683b31d9de800b55dbe78fa893fc00c95c50266e5df0d00c1bb3404effc19c00c7be7efb00df60a00c110af213213ea900c5e8c61c2a5d81400bf06cd3fb2dff0200c3b0829f6d84c9200bb74d7c206857c200bfdd340c56d13f800b5f8ac17df6b12000b703ab391de68af00ab6605e42b90430⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨965,97599,0xbb03c70cb7a1c39000000000000000000000000000000000000b74410041ff2ae9000000000000000000000000000000000000afaf6a0553527da00c32806012cd5d3600bdc5d7b4993cc8c00c179b5290e294ab00bd15be1f252156500bf9d541c7a7b3b400bb0ae032042168400bd719593d78586500b776e66726754e900b9a7091374bbb9a00b1be567066e29ee00afd0ced5cfe912e00a714a734728e650000000000000000000000000000000000000bb13a717221eb52000000000000000000000000000000000000b76029699802139000000000000000000000000000000000000b12023294b2f22e00c5700176f5fcd1f00bddb9014f52529a00c3d58d7649dad5300bd24174b8336ce500c300eae833a1d9300bb1aed0f30f74bd00bfcb74330aadbea00b79421d8300d56d00bd06f38437ef2fd00b1fe939a846cfbb00b320ea90a6dbbfd00a76e8150d14030f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1179,97745,0xc182a231cca2c9b00b9feaf9547c181c00bfec7935f09c31900b939e555725ff1c00bf0c6ccca4c8bc200b72f72a57cdd91100bbd92579ad70fa300b3a19a2afbac61600b900ecfa52a597600adbbbafe20d99e200af10b055cf8e31d00a340da6f9633423⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨684,119829,0xb52a9235210d18b00b536ce24539bdc200b53ed71b57f7f5500b10cbc9c1b63a1100b13fdd61b293cdf00b15cff2f6d076da3ca7766db51edd07400a9eec5fd780c25100ab51c38d9dfc9d100bf72f32d35b56c300b9ab613e42815fa00bd813401816f97800b7a7ed2e12b030f00bb525c73803e9de00b5445080d38c6e900b7dd7594bd4f2e900b16f7ba3d7f165500b3948f3ba526eb300ab891351bf6c3c200a9893400aa49a92009f80c18c2dffb89⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,116685,0xb12e730ac20ad3600b13a056014008a10000000000000000000ad252c5e85cd5ed00ad5cd30558b27200000000000000000000a3fc89f35a5281800a729f1e5ebb8e1f00bb59f26bbad385f00b58cc7dfe6ba01900b970e792e38f4eb00b394e6a95deb05800b74f6de75e6c7c000b1421c0b7686d3400b3f3d1128d207f900ad82031ebc8145300afdd924745ea3ea00a7be8ccc0dd840800a5a759f3f640ec9009ba9f7b9e8b00e2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨310,114739,0xad4372581704c96000000000000000000000000000000000000a95c4c9ba9bc5d2000000000000000000000000000000000000a17e9497bec9c1900b754061a866e08100b1862a9fc0da22f00b5715bd54d21d9c00af968ce25ea56a800b3586172033193100ad4ccef6d608c7400b10850986dad48a00a9932b21dd3a0ed00ad057ee1b5e03b100a397fa37c7278db00a1cc206389bfe17009786e3c5d3917b6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,113805,0xb35d4fb663d984400ad8f48b16fffd5700b17e41f956270e600aba313b65a21ba600af6612ffff3860200a9574d02e764b7400ad0f803e5eb11c200a5891fc0c40edec00a7f7f3c56791151009f1dcd7de1b8c9b009daebccb8a0de1200931a54daa5ca7c0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,114462,0xa53cd86edae798d00a548fe564dfbea400a550f8d54be7b3200a11c8a4a4a98ad700a15421606f22a1e00a173ce0e3db70863c975b2073ad5dfb20099e5c0e25b4d194009b4b595691bbb9d00af6d06ce228fae700a99cf4b378e5d0d00ad8ba164ed6678c00a7abdb43d0627db00ab6aed38d736c5f00a556685f407019200a90719637ebd34f00a187e78852fa35600a3b01804dec4690009b817ea6aafe3ac009978efe689e7ac4008f7dbb92e210a61⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨231,115374,0xa144eaf1b6aab7200a150e10e8a1564200000000000000000009d314f8fb4bd16b009d6d34911e4b85c0000000000000000000950218a7f390bc200972af6f8cd50d8c00ab763c397572c6f00a5a31aef550da7e00a992e4d39deb45400a3afad1add98fbe00a770f839d45dfa000a1593b5617ba2ef00a510f4030dfe7d6009d953fe436ef73a009ff65747d56f7d30097bc92026fba5f30095c4d07f9a63a76008bbbe1bd52e401b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨257,115509,0x9d5a3738453ceb90000000000000000000000000000000000009968f5e5758609a000000000000000000000000000000000000918e049dc880d0d00a77fb7bf060a23100a1ab240ba42c39f00a59d6ca5913de39009fb90f4f51d14e000a37d17bf0549f67009d641618d5833bf00a11eb66b08adb760099a37e7095d17b0009d1318f225b49a400939f0c74f991fe40091f51596d4edab80087a02a9347be648⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115518,0xa38e622ae61a835009db8bc0c258ff2600a1ad1e5a85c2bf1009bc6fec8b29613f009f8ad8df06e65d300996d90feec585c2009d2531917f0397a009598c372537b74800990b1589ab627be008f2c0cb11c0dd29008dc8de1d9fcaf6100832a27b7ad8041f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116187,0x954be52d5767db00095584793df0f6cf0095608b57f1e532d009127088aa441fde00915ec8ad9ca53dc00917e4d030db3645008706b7c561e981d0089dd1ca60e7a881008b452b8b4a1fefd009f95c89b7b746120099bf1e62cd074c2009db06fbbdb963400097c724cb1d141a1009b85d5e088169ce0095660478512b3b800991553f58cd31ea0091921b9142284f00093bfd122d00384e008b7c1ace8c840820087b21c04ab6e4f8007941333c46c74c4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116839,0x91434db3617ffc200914f856cbf9ab6300000000000000000008d235bb0f43d47d008d5fd954aff77290000000000000000000819542be6d695950085de09306ae73a3009b89c22fd300efe0095b042feb6e9ada0099a187888c54e4c0093b62b9e37689d9009777fa2c3ab4a07009157f1447a8d37d009510146b14b154c008d87a610ac8b623008fdee5e44b084d400877ee153e509021007f0ad5b99c1d498006fcf897c727638e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116897,0x8d429f8f0f30c9200000000000000000000000000000000000089371196fb270b20000000000000000000000000000000000007d8fb99d46741b000977bb18d21d5a1f0091a0b794ee4bcd8009592bb95345332e008fa6d76fa7792c900936b7c173385785008d4c52beed3227e009108282a389c63c0089712717d483f25008bd2a4d33d8c76b0083160c63b27a7410073e0499a020f05a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117175,0x936d1b4a7fce733008d904bdbe2c657f00918193296ee0c47008b93b163f33d710008f57ca8fe5d6fea0089366e2c0c3aa35008be149ecf95c01f00853495cecf06a6a008774eb2309567130079d08da39e28dcd0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118911,0x83d7ca40a5ad8c40083f47ef28d9aff70085025fe6b4b7a36007f25079975b734c007f8e2b3af6d707c007fc1ee4cd0e4b8600711f02be1302bf900755ef892a4701b80075e0784d0876550008f568469be389ff0089752420f3110d7008d6201fbb25358600876ddd0b2614636008b2d3de1d131d36008507e97656b71c500877d29530d3b853007fe2a1b0031ac6a00819aa17368bd5b500771683b1ea682080000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121556,0x7f848157f9a764d007f9bb6f778e154d000000000000000000079aa6688ecc7cd3007b344f14eab094900000000000000000006bb06095037868f007169e90a94021a8008b2e5a882db373300854639fa84c4e0c008930d314f1994d4008336d765f6da39b0085f579d599acf80007fab12e6750029600833377ed38b9742007b6ed67523e2318007d61ca4c867989500731f32049a784db0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123841,0x7b3e734ef8c78060000000000000000000000000000000000007572bd23c7f87ee00000000000000000000000000000000000067bdda9b99375f20085faa6e3c5fa1ae00810f145785411b10083f4a0501d26e68007df913b7a6b18000081914bbf6ef348c007b4e94f2e103a65007de0686ba490a3700770986af8b015080079254ab6bc9d382006db0a7cd4a25ae90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125831,0x819700162b16d3f007bb06da9d971dc4007f8aefd34e2b6e200798a6d20adee403007d34125d903e0030075f52604f20c431007961326cd4eb5d200714c1ebce8fea0e0073a61278e21906100650a810aeb206550000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 180953938114580950709994592211589329363658955646545681797204918

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
