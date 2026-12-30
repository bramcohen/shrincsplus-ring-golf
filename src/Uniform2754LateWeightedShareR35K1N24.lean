import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K1N24

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,24,35⟩
def factors := Factors.ofNum 5437 10426 6150

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d54771e0d504a9b00d54771e0d504a9b00d54771e0d504a9b00d74771e0d504a9b00d74771e0d504a9b00d74771e0d504a9b00d94771e0d504a9b00d94771e0d504a9b00d94771e0d504a9b00d1994e590a45d4200d14771e0d504a9b00d3994e590a45d4200d34771e0d504a9b00d5994e590a45d4200d54771e0d504a9b00d7994e590a45d4200d74771e0d504a9b00d9994e590a45d4200d94771e0d504a9b00db994e590a45d4200d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨784,65538,0xd5bb41bfc4285e900d5bbe1ac43d99340000000000000000000d71e22684b7453700d72075009e7864d0000000000000000000d7372f63f48fe9c00d74b6f48bc888a600d90230fdc66c62f00d3f5f7f6c888f9800d9589ea4cd9f0d900d54f209deae69a700d9cb486ff3d966f00d5bc521c0a6badf00db30cd3b492b18a00d721f7cf3d4c6a800db8af7b09596df500d757a0e06615eb400db95237e5cba1dc00cf488c7f19731860000000000000000000d91876b933e0efa00d918dc7dcb02cb80000000000000000000d969eca66a3058d00d96ce164e757f630000000000000000000d988ec8e4b2f7ce00d9a2b21fa6f09ad00d7668133950ca2500d73dcbe830dd47a00d7de78db413495e00d7a83a26380913500d93eb272b6b4e5100d919240a6bf734d00d9a66ac85cfc1b800d96ecdaf7edc2dc00db0fc41371c76ff00d9b236fd7c6ad9a00db02ec1fffadf9d00d15ca0f4131b1ee⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨939,65538,0xd70e5ffe6e4a4a8000000000000000000000000000000000000d5d48a4d2176492000000000000000000000000000000000000d36db82682c087400db11d79ed96256700d5f711006caf6b300db280e254c1b8f700d70df53d7db306e00db322bdd0b3f3d500d70f29b75c0fe0900db221aa2f457d6900d5dc1a2d86ac7e700d9a89caeb9b6ed100d3bfa4184c1a34000d3510170205c6ef00c9f4b6ae4f1d58f000000000000000000000000000000000000d95620c76dd27bd000000000000000000000000000000000000d92839e1c761a91000000000000000000000000000000000000d5cb8f3275aebbf00d980e60ab5464d300d93e7e4d2e7182300d9a0bfef661347500d955bbd79ec210f00d9afc8d91ce667b00d957218319ef83e00d99a59e1c520f0d00d92d09c82ac9aff00d92c154b4814d4000d719e9260f6096800d1c1c74355914bf00cd3388a3cd686c9⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨520,69919,0xd97a144d8bb9ed600d9265a703ae083000d958d5a2146ecef00d906cd4aeb8949c00d92178b2490dad400d79e41440c0d5a800d7a656cc696226600d7050e4f63e26b000d5af75eb653155300d332224520e444600cd70dab38042f2d00c7755ffbd8a2f1f⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨514,78190,0xd54c4b2cdf1f3e000d5539f820ce98d800d5586fd465d752300d31ddad858a7daf00d342c510f6ef7e300d357cdac615cc612ec9d7f6b8a6a80c800cdd1001498eb30300cf47441cbd9fe0a00db8db6878989dc900d74d02e98f1caa600db404b88b8ac3ab00d7056bddb52817c00d9ced28edb7b6d300d55bb766f532f4900d919832de6b046900d365268d4bd403800d5c832e726c839b00cf81437a6f7760b00cbf3184d818932900c380c8f94a0d5fd00d54d0b795336e4e00d5545fce810134800d5593020d9eef9200d31ec547818285c00d343af801fca28f00d358b81b8a3770d2ec9eb33f83ce507c00cdd3e0042ce3bb500cf48b414879c26500db1c99bf5dfa7ac00d74da08c18809c700d9cc8ddf4ae61e700d705ede2c2b549c00d94e2012122741900d55c77b3694a9b700d799508e7a0c86300d36610fc74aeae400d54f46d0e30d65400cf82b3723973a6500cb5ebd9202cd3ae00c3846010adebb2f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨742,84138,0xd1dac9bac8c5d7100d1e544b3a1c91b70000000000000000000cf7ca64525feaae00cfac310f99030170000000000000000000c74fa6a60e5c3b800cb092371892d7ab00d9597d966f4cb2f00d51951a4819e41500d901f4f3e37789b00d397fc43b5d7a6800d75655ecc498e1700d1ec8804267ebf100d57eb9b16bc37d200cfcbb68ba8a1cac00d320f1ad0bc7d2700cb9fe393ec6265900c916fbd02d9301700bf9c92f455a14550000000000000000000d1dd12c30e2992700d1e7922e4eb02790000000000000000000cf7f0ab8361f08e00cfaea84e1ad50970000000000000000000c75bfbcb451748300cb0c0d97d37e80f00d7f0feee63c4b3300d51a72bf6b3bceb00d775008937e3e7d00d399b76b210a65200d5f0e892873f06900d1eed88669bc4d300d51786d7436a7a400cfce39b755f2ca600d1a9919e65fced800cba31317b7ea3d300c7972c06bdb4fb700bf9fcc1ffee5bb7⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨788,87919,0xcf384aa2ffce74f000000000000000000000000000000000000cbe6f1bd2dfb3cf000000000000000000000000000000000000c50659ce2e25a7f00d5fc02e41e64ad400d196895bdb8a48400d56a565f549714800d118dafdbc8429f00d3c76ab156769c900cf3e1d00580568000d1dcf5ea662f7ef00cd0e3893b64fdff00cf446f759ec147a00c75f7768cf4690100c529785ba3837cb00bb5a6ff3c8b2b3a000000000000000000000000000000000000cf3aaca1dbeb875000000000000000000000000000000000000cbeb8bb750a20b4000000000000000000000000000000000000c50f8c59a5f5f3a00d56e8653853e54800d1992c6a3539b3b00d506df0a892186b00d11ac7da9c0878900d34bb30a72289cd00cf40847d1abe8f900d15dc1d71d3494000cd109be41a536ca00cde082068cfe49000c76474cc9533f8a00c3b7262dfb0249900bb5f864388af57d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨860,90866,0xd1e510c7ef1852800cf0b4b086056fa600d14f717033cacdc00cd629733261e35600cf9226cbbba3b7e00cb782e12697f22300cd87f22d025e40e00c918361be00afa800c9c9513700fc28900c1978e28059b71900bf829304b70590e00b58d5524213940b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨732,94016,0xc76e22e40e7027f00c77b72a43bd5acc00c78430c13589bb900c37cccfcc5210ea00c3cc0c48f2c2cdc00c3f933b5d88a28200b9af16faeef39b100bd4f34519d59ed500bdcd5db219bcb1700cf97323cd11764900cb3d1292879a45b00cf0cc93a1e484aa00c99135caf32385500cd2da308f8e07e100c78a2590f588d6d00cb08242292584f000c50aed741e7800800c5e4bb7a97f382f00bf0d49fac5ea89100bb7f17884d3bcaa00b1feb763be3fa2500c7709fd02082ec600c77def904de871200c786adad479c7ff00c380f0ddf0b6e3100c3d0302a1e58a2300c3fd5797041ffc82eb9d0a5315efb76900bd549b2995badd100bdd2c48a121da1400cf9b271d058e89100cb3ebb2280b341e00cf1152d836cb4f400c99369e56f87a6600cd34a5386c910a500c78ca27d079b9b300cb11ec7aca6e95700c50cff64b442eac00c705c855d5592b800bf0ffd66c21b01000bb95cd8a6c3ac9100b304c55c33a3cc5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨658,96855,0xc372997255bf34e00c38024fc3a5abea0000000000000000000bf81c84e1f827e800bfd52ce01e00b860000000000000000000b735348fa836e1900b98fabd20fd4c4600cbbbb5bd740f19f00c75538e133eb70800cb1bf53ac1dfed600c5a19e078d4b04600c933d3aac45328a00c38998778af6daa00c708a64e0f7157400c1067fb4e68038400c30caf5d371244100bb2e9a4b57c5eba00b7c66a8a681c6ab00af21c16625f9f120000000000000000000c37da1b05e8505300c38b3bf4d44c9ae0000000000000000000bf9378cec84356900bfe732595db5b80000000000000000002eb78d1aa271f3ae900b9ad3d5ac2f02dc00cf89488df42682b00c75d292e880520400cdf75fa838cec4e00c5abe1ab7c34b5c00cd10d7d4941355300c394b979019b1ed00c9d5254f40c01b900c10f9d673b4497600c5dc4c9e6e3011300bb3de56687decdd00bb92c5debd5770000af3c47c26ed86de⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1265,98415,0xbf7ca023a8d4542000000000000000000000000000000000000bbb47e53083a652000000000000000000000000000000000000b3d5069bde4d22b00c7c9089f892281200c35d166632b0fc200c72029bb9b5067000c1a4fef0c5614ca00c5347dc676802fd00bf87d8508c0ec7100c309390a94586ae00bd01fee173de19700bf1948776ccf13f00b70e14bbd489a8b00b3d1b1ca56793c200ab0392a0f73dc8e000000000000000000000000000000000000bf9243f0e50a86d000000000000000000000000000000000000bbd8cee0d81fe1e000000000000000000000000000000000000b53be2ee9cb1d6400cb9517cca7a4bd200c36c9c3fca1f4fa00c9fed3fae24377b00c1b920bd4e34a7200c9116e9b30788e400bf9dae7679180a200c5d6296e1118fce00bd14b8d99b9ab7000c1f2a1c63492d6c00b732cc21a21589900b79cc4fdbfb564f00ab5a483a06d82d6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1582,99148,0xc796f98d959784c00bf7663f9e3b9cd500c5fd523261c78a400bdc2a652da3316800c50dec76ab1c84600bba34a8fdf7041700c1c77c8d09a32f200b90c99de85591c000bdcae21be930c7300b1e360e41f0e98700b36db4a798bb75000a713321a643e874⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨947,123435,0xb98fe850fcb927c00b9a142163c9d18300b9aca7508f3c48b00b548f5cb31afc9400b58be2109e0f72d00b5b203cc9f028522eab6a0c100cc922500af060d8a194e8b900af695d29242ac7b00c51c1086c201c3f00bf3a9ef216f550900c31d65e3c4ab28600bd2ce5e45548fd400bfdfed102ba4a1500b9b46acd6e4017b00bd3ef8eacfc00ea00b5ca363ef39d27700b7e8d4b0d606cd800afa624a0e60038400ad686d45a2d236000a33ed0144d71d6e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨273,120804,0xb580aa5404bebf000b5908842369b6c80000000000000000000b152153edf9092d00b1991937dd810340000000000000000000a7d098935aff0a500ab2f5aaaabaf7c400bfff4f5625b071c00bb178d65b012cec00bf0681b1307076600b911d176c16e3ef00bbc72e1ff01771200b59ba2033a2e6a600b93f1234ef95ca100b1c89d734a8d1ac00b5159ea3ba17d7c00abd0cdc557aedcf00a96d10a18992bf5009f534bd0db3f26d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨311,119024,0xb186cd39a0f9760000000000000000000000000000000000000ad7f9727ad33e96000000000000000000000000000000000000a5514fa3a1c012100bbddb12cb19fa9d00b7052bbfbc2f50e00b9f2cd639a994b300b504d2b718b17af00b7baffaa5d4f0e600b1932a400d6005800b540325d1f7e73f00adc3c67c3168e4500b1230168f38c1f000a791c517cbc5fb400a57a6259c490058009b2432bbce725ed⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨349,118110,0xb7d109e5a2394d100b1fa70f49d1f24200b5e90b02213afae00affd635d7ed004800b3b470fb6fe866200ad8a0237edbf1e800b137bea9bdcc2c100a99ecf9f817d5f500ad098047bcdcc1400a1e8dc813d6b80a00a14a21a4bdea07900955d2728390ee16⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨295,118821,0xa9559ffd727754900a963913f74b5c9b00a96cb96f30d843200a5159cc39f95f8900a55044eb6994dd300a571b0eb8a54e822e99eefa9102d601b009d8a5f684e8fe58009f10da01b45b8e200b3cc234e39992c900adefacd786abecf00b1df01c308e604600abebc5c3671b65800afa1fd45e6af48100a972f6834beb9c700ad1bf85384c506a00a586e6404e2216f00a79fc2fbc5f3806009f3f28cb136c45c009bf58b6bc0b6e370091c9ce5be7dc551⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨239,119855,0xa549d7fd81f708500a557100914063470000000000000000000a1145db2d9d638000a151c0383e05f3e0000000000000000000975bbb30538fac50099cdd6e487088fc00afbe32eb90780e700a9db82201df6e1b00adccf4a835af4d700a7d478e154a010c00ab90f1fbd0e2ab700a5604d56a4e2fd800a915686d242b38400a17ada697b2b85300a3c8f0893d2a51e009b61766241eb32a00991f6f8797d8bdd008dfe954599d737f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨276,120146,0xa14a94110d242140000000000000000000000000000000000009d3426ab6cf728c00000000000000000000000000000000000095023379f0053d900abaf8274e32f0a200a5c8c2cb29c617100a9bd7b13fa19fc300a3c265e40636f8e00a78545e61b6bb6a00a15506b274909be00a51182ccacfad53009d6e4828473f147009fd97e2273f0a37009733f1fa28c5fcf00952e3114eb144340089bde72fafbfb29⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨316,120306,0xa7a56381438ccae00a1bade6155fc9c100a5b25ca425a9398009fb401b6f91121900a37a5411933629f009d47e0847014b2e00a105ebcb266c9fb00994af97ab59ff0a009baddd4614e27d100917960c6b41034a0091088e4fea9ef8600850ca5712f12a78⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨261,121416,0x9918107c6b7dcdd009923aaab21549c200992b49663cbaf810093b9ef4e1f7710400950bc4ed7148e240095266fb1cb127f62e8985f669593c3b7008d324b34f6a80d1008da71d233d7686100a39c7733f53b183009dac8a838cf62eb00a1a3c990c99cb1c009b9f35db276f322009f650ae2087171e0099307a6b5420a1b009bd7680a3d936fa0095375bb74e98ddc00974f9745775cebd008dee9bd0f1480e4008b92dc0df17a88b008162e267c89aa5f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨207,122439,0x950c72139ccde280095175924d63b5d000000000000000000008fb71c3d97f3a0500910c7d964082c09000000000000000002e8713c94c5d7fe7b0089685f7419132c7009f8a8f03b86361a009995eb241e3f7cb009d8ed7b6b432b6c009787124187ef26a009b52f2329588fd200951ef86c0cc10df0097c9f9c7e2344c200912d422a2c322ce00937073ddd763076008b12f56a97e43e30087cef41369f35d4007d8e3eb462ce5eb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨243,122546,0x910c073b76f5ff60000000000000000000000000000000000008be98d3cd21d1a9000000000000000000000000000000000000839a9220d035ed7009b795245a6e05d800958221b073f115700997dde1e531d0b900937523eefc17825009746e245dae2a0f00911496ac2d546cb0093c209202aca854008d231415ee602c0008f7e0074e7b0fb00085e24c545e06cd70083e8edb84377d4700795f6265710b343⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨277,122507,0x976d8d2a7e2f2e9009173fc3344cb4ee0095720d26601d62d008f679c414b946c500933c771f309e478008d0974ea302f882008fae7c0a977cfab008907767fe0f869d008b5bf19131f5f9700812d08ab6eff849007fb069d662690a60073b25d3f06a643f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨211,123444,0x87c61ce4d831a6c0087d8e6593bafede0087e53d0f918e51d0083628c49db6242a0083ad0eff320c9900083d7838164dfa5c2e793e381569113c2007bec4ee0f7bba24007d53575a84d655a009363ff9e162acfe008d66b75ccd021f30091646f5d7cd95df008b55ec3631c12cb008f2a521578b92f50087eda5120015deb008b8423faaf747d90083f2744571d478400871213d6406044f007d8c5f5f22aa0f7007b5096e35d6c4cf0071246462d554e14⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨164,124283,0x83b4cd120cbfe6a0083c67829c53fb7b00000000000000000007f62eee8c65f6dd007fb10fca2eea1d2000000000000000002e75c72dd575e678b007923a27bb4a2792008f538461f1406ef008953654bbdb9fcf008d5238b27612e210087424b11f27c6ef008b1b758a0893fd10083d2d242f7bd01000877a66bbcb4cd32007fe55eb13bc946200832e704e898f01d0079bb2d879f0ebfc00778693489973081006d49ea50eab099b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨203,124208,0x7fb62285a7606fb0000000000000000000000000000000000007b8e0c37e13083f0000000000000000000000000000000000007354246aa9146ab008b447bdd0bc186e0085432f57da0165c0089441fa93e6eb0c00833456554e5df990087121bf3dea0984007fc40904577c1c80083758482f03c570007bd83251192cde8007f3b31242ee158d0075882cd43a2c26200739de1161e4345f006924d243c9f027d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,124016,0x873ab622d78534400813825638f83c1f00853ad53e0702513007f2a4e737a3e5e500830a5ba31389b7d007bb42b6ce45e0d0007f671ee60b539010077aeb0e86ef5b91007b20f53b7420124006ff3a15bc700960006f64d9f835583db00636f651677c753f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124614,0x777c965c3929b5600778b5d12875854e0077953976db5851e0073308172862671200736b3f31b2de68300738c7457d84f87000693a63de61626f3006bbd0fdaa855ff7006d26a4e5b0ae0420083316dc8fc0f1c8007d2e53fe512d27300812f12942809e4a007b1db13c71dacf0007df84e088fbb6a300779bc132176d462007b4720fa1b4a8a00073a152e6e7d9c4b0075d40b0ebace7d8006d5461aec5d068b006b17d7b142d4f27005ff71efd8e40dca⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124911,0x736af7d3cf2b6b9007379336a2bc0a1000000000000000000006f2a9524e4d0cfe006f69d56e09ea6c0000000000000000000065345d7264eca0e0067e17d1a212ee82007f1e559e0c8d6f800791aae0e974c382007d1ba0b34d1ed0600770b0731f6fb8f50079da1d9769d4eb30073830535f44541d00773c266d7d4853d006f9376c2647c52d0071fb35b6256e6ec00696cda0ef7f641600657f790eed6bd490055580f1fdb5f8d9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124536,0x6f61df6402983ef0000000000000000000000000000000000006b3cdebf7a35d75000000000000000000000000000000000000613a94973c7464a007b0a0e5398d8029007506a77858e331d0079089dd04cac29c0071f30ed2b4dbe410075be229fc0ac344006f6cf85adffe3e800732e440c8458564006b79504b1dc39d9006df3fa0bcbecd3c00651accec12a3115005b440f1d128756c004bcbb17690abf78⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124330,0x75f17054fdf288a006feb6b749171e4c0073eef9c1b6b8af5006dd2a887a43d0c000719f68baef65775006b5160be4026732006f12afe16d894c200673e7e77aa2dd0600699c3f305f10117005d6e278cf4affaa0051074213251acbc00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125550,0x67029e9be890faf00671237ea6e9e58300671b0cf060c78d8006143d76c45f108e0061b05b540eb35c20061e5c7e58a1fb3b0053c46f8f538cb32005914a1684fd65ea00597ab32494caa3b0071cb7df18a72705006bc4014631cf32f006fc22706824602f0069a44893a613087006d6c1876ffac805006721118de8e5e060069bb78e4022d197006303c40bfb82d830063f51d85be1bfda0059b70adffab25510000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127557,0x61b74c51ed553700061d0a3bf7aff9dd00000000000000000005d02372afead3ce005d662af44a68fbf00000000000000000004f54cb37387f17200551d40b2bae0073006d95afb0521f96900678c4f8c1b2755b006b869105f0c1fdb0065694dba7d9a0d80069350e5508a7fdc0061e1697686241c6006574128a6d90a16005da3b4e45364cb6005fcd2bb203b72920055c4ba156b7d6ca0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129076,0x5d7971ab41ac13400000000000000000000000000000000000057e6acf43ebe00b0000000000000000000000000000000000004b5f6a7a7c30232006959ee4b4fb57920063502be38ca88de006749033ff16693100612e7c06cf8a7a4006500d2bd18a1351005d8b536e00594390061332d4606f8081005949618fb221779005b96c4553d927a80051550359a6492b60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130288,0x651fb212f0f14e4005f166baa27fec6400630eb8755ddc77a005beedb297d331e8005f9fb527c013f5f00593ad27a1a524c1005be25debff523090053c9e3a4dc3a70c0057326a3f265ea970047a41c13e33b40f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling21 : ℕ := 445975406876226412464490096924240099220675739302813463435
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 499219637374480500906593634912447922658921059700958591249
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 556351941237264681330556183010649647044322672932221551234
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 617507284161781018649292487789132592904470919011610802769
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

#print axioms bound21
end Fast.ShareR35K1N24
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
