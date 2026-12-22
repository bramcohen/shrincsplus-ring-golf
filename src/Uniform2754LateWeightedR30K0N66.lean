import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,66,30⟩
def factors := Factors.ofNum 4265 5142 4425

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨48,65538,0xd5d43d6f7cbe307000000000000000000000000000000000000d731277c3d03d46000000000000000000000000000000000000d764a309afbee5300d910473d77a3eeb00d5089733823c01100d96b6eed0c82e5400d56150e2264f78900d9e49db56c0603200d5d4bf2559f453a00db424b5a34d87d900d732ca53d2a1a8700dba4f60744b270c00d770c30adbd875500dbc2f07d40b930b00d30660f490c0949000000000000000000000000000000000000d7212d9fa29d13b000000000000000000000000000000000000d778ad11b79b524000000000000000000000000000000000000d7b70982750682500d574eac87a9ec3700d54702071fc322f00d5f1b889f659dea00d5b48fb4ea4664400d74bb2c87225eba00d7217f0a79e6fee00d7b89ab33f4cc1e00d77abadf1b0e54600d91dda3ecf6ec2200d7c6422fedc319b00d91ec203b5b084400d31a6837f3a070d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨139,65538,0xd79f28ea73b9d4400d75689551f4bee400d7c409042371c7600d7721002ab2890900d7d9827b6e1d37600d778b43e1a0484a00d7cd2804f275da500d755f7bb45a0f0600d76c64d069152b000d57ecdf0649c9f000d38a95dabcbbde600cfa97149647c58c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68892,0xd5f560a6f6830fe00d5fc0ae6c42a1fe00d70035c2311923a00d5339f1ff0a0fc800d54bccbd151bfd200d559937f020734d00cf8cebca17f988700d1a0cad586f560300d30ba565208aae800db894b2dbfd9fc400d75866f760596bf00db6c5a18124420c00d73a532efbed73e00db3a5a8e1df111f00d701b37e17695e000d9e2d1eb161545000d56251733224cc800d91b9ca7f58cfa600d32fe852e3e8a0e00d39917d0bb9022600c9ad865d931232000d5f1fe2733ffeff00d5f8a86701a700000d5fd09049faf27700d5310adc0ee048900d5493879335b49200d556ff3b204680e00cf80c2e675b1fc300d19ab663b5d19a100d3089b2c37f8cb900d91334d5d62758000d756487a0b0a1a900d7ff64f071d5c2c00d7385cd31f46ab600d7ba66c926af84e00d700023e3627ce200d754ff6d5aae14700d55fbd2f506418800d590e11e4a0b88f00d32cde19fb56bdd00d10b2c4b4809f1a00c9929049a1728d3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨630,75997,0xd3f907d07cf8e4500d5000cac1eca2dd0000000000000000000d30dbf108e0c48f00d322244a8aa19e10000000000000000000cd22efffe8e1f2b00cf169fba967568700db04667e51cbeab00d5b886eae06b10900d9b31216cd54f7800d568b03ac77b74000d94d39bd7d9843d00d5027c3a008749a00d7bf4a9e150182200d32f86ea2199d7900d5b74e24f2aad7400cf80c23f72e9abe00cf1fb892fd66a9e00c7028050173263d0000000000000000000d3f136cd12ff6a600d3f83e4fff600370000000000000000000d3082ebefb6c7dc00d31c79817213d9a0000000000000000000cd0bb2bff9a1d4900cf0a1165f66b4fb00d76eddd9564bbde00d5b2c7db27d2f7b00d733a02531b2b5100d563c0d457a10f800d5d88fc4199af8e00d3fd16985c3d0fd00d53e81149faa10400d329cb55880357600d3399f50a9221f300cf73a137247404400cb8c43088053a2900c59e130da576c35⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨493,81159,0xd1aab17926746bc000000000000000000000000000000000000cf9ea34db0c3ab5000000000000000000000000000000000000c9ebddd18c4952800d908c3eb214e4bb00d3b536b52f3dd9600d79cc9dec370e4800d34c98ba66ac2de00d72298de24a9bab00d1b013574af0aad00d55f1b26ab5078c00cfbb00ef51d70f200d32744eb6037cce00cba7975f4e0680b00cb606652edc842b00c3073835fd850de000000000000000000000000000000000000d19e7fec13f5fa2000000000000000000000000000000000000cf8e4a998348f3b000000000000000000000000000000000000c9b0b06c840e9cc00d576b1da9971d6c00d3ab7922160d9c100d525614aae6269500d3448910e3b3ed200d39e703486c8e2500d1a3d00980a32e000d1f76db770883f200cfaa4cc4f48be8200cfa97c6fde837ac00cb86c17a2706c3b00c7ea3c7c368d2fb00c1a09322c66fe4e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨418,85369,0xd34046c19d3948800d160771bb0fa37a00d1dba76bc6e257600cff7c2b25a2dd8400d139b24f38f8cd800cf2a7cbcdb0977000cf5bfff2ba5dfdb00cd08cb12e13a44b00cbfda1628f3596100c75a9f813dd7db600c51bd2e2677c26700bd6887b014d2499⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨286,89154,0xcb65464f19d694b00cb6fd6412a1f47d00cb76c620ef7a59d00c7d9a0baf225d9c00c91241e0ed0cc0700c9279792cc4bc8282c11e66ad595a0df00c34a85a36e1327d00c3b5d2579f306fe00d340e61c3cdc05b00cdfe90b4c712e5500d1c21b09c45d88800cd59c960cf9168b00d113565a44b280c00cb7b800510d5f5200cf1295ee3a9fb0000c935215e7e0432d00cb5191817eaa52800c3f77d6aeb6f87e00c33c1d79f92698700bb0cc513ea39ac000cb66282ec17c12100cb70b820d1c4c5400cb77a800971fd7500c7db4a199a50bad00c9131690412231100c9286c42206138b82c12393d3f23b6d800c34c3bd0d603dc600c3b78885072124600d19aab5b71d23ea00cdffa315e31332400d121bdfb8e3594f00cd5a85a67d99f6c00cf6447098f2427f00cb7c61e4b87b72900cd66d6d43647ae600c935f60dd219a3700c9c2df27fe83dc600c3f9339853603c800c1a225dab2f88a600bb0f67f400504f9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨396,91914,0xc7bab98b2b3609b00c7c70420b193b930000000000000000000c530a895f21f82e00c55c9f20c5627fe0000000000000000000bdee726d4b2615300bfd0017b6b4243b00cfa689798e0820400cb4c02fe3dc652400cf1f92c9a6d6a8f00c9b3ff86f232e4100cd55aaafb87e77e00c7cf912888811a500cb51950fc8ca45800c579e42705e81ba00c7bfdd94c658bac00c143b01ac2ff16c00bfc2a6a39c8b00000b76f1fae7e65f470000000000000000000c7bc93de719413f00c7c8e3ad22e308e0000000000000000000c531e36b172ed2d00c55deb02fbf62970000000000000000000bde953f2377c1e300bfd0c8c6e12440100cf0ef3e2b7c5afa00cb4d67a6edeac5c00cd730f7ebc7af0b00c9b5cde4e87879e00cbbac76ca8b4b3800c7d17443fab118800c9b8d451327931800c57b3adb26f41a900c727f3841aec24200c1443d0d5699ff500bf2c4a6ece0915a00b7548a8abda6f85⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,93062,0xc51674b2896687a000000000000000000000000000000000000c19e610b752e8d6000000000000000000000000000000000000bbac1f3a55beb6f00cd085503092aa6100c79d4b21f6d838d00cb640af722b2e7d00c70cc9dd9dac9c500c9a4365159eb09300c51c627c71545fb00c7a03f753d5b4ed00c1cd70f79abdff400c5185e1cf8bdfab00bd67a87a79481ff00bd1c4fd67baeda500b3a81f34d385f01000000000000000000000000000000000000c51daf776b1a7b7000000000000000000000000000000000000c1aae1656bd7594000000000000000000000000000000000000bbc0a1985dc683300cf2a155ddc6648200c7a75bd18da268400cd91811d90f11f900c7134e9425ac74300cbd9de00dd163c100c523a207732222900c9d5658f85a0e7600c1da0d93b4aedb600c73c2aa14bc0bcb00bd738dfa8fffd2e00bf409d482e99bde00b39b6db6f60bb32⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨958,93472,0xcb6ed4518f10f7a00c50989cb2ffe5bf00c9ebc413e2fc8df00c3582b5d29ce58200c92027b5fa1ab0200c16a44dbad6be9d00c718e5f1f29120200bf1dcae788fb29b00c36957ecc7d3b2f00b98d2a279f71bc400bb6c578655c464400afff4162d03ab80⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨596,99000,0xbdd2f333047babd00bde16c224c2626200bdeaed6dd9f64d000bb25073802b613400bb50d83de3b3d6c00bb69cf8c6490d5400b3a1ab2652c3f7600b5a5a007986c1f400b712d24bce7786300c72c353f477657800c19cf6c759b135200c57b926c62575c900bff78e0acfd7b9000c3a25aa10a6ee6e00bdf167377f2910a00c17d9de827ff35e00bb79a73e0fe4d6f00bdc7969e15b634600b739fed62e26b3f00b5e9f89452c8af200ad812a8cf5e3eb9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100115,0xbb26d3bbef39e0800bb2efc98e47cec20000000000000000000b78911846c3f87200b7bdca1ee1c17a80000000000000000000b14d18a022abb6200b32ab28420bec9600c37e0a59e98155800bf01cebb76c9b5c00c1de9790dea282700bd3802d6ac5358400c1073856924a49f00bb34aabfe80dcf100bde93d9e59423db00b7e0d9ab4b4b34f00bb3bccb7f779b5d00b39aa83ac24c95800b34d8146337adb600a9d9bdaef10528d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨380,100276,0xb77fc41d9bcd21b000000000000000000000000000000000000b51363a6deb654d000000000000000000000000000000000000af1ce15228b18b500bfe491e53e852d300bb443c84e6ee2fc00bf2f977c879fe1500b9891ea0962124d00bd4f880edb5d84300b787a703405650e00bb3a914406d6ddf00b53050294ad2dfa00b798544b4f6d38500afd1607a2375eab00af9f5195a97587e00a70ddcf04ad4f42⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100533,0xbd37d98f4a0a80a00b79d16c2b36cd9900bb856c601ac838400b5f2dbd73e318a400b9ab78ff08bc82000b3ebde42dce2dc700b7890eb648a0e0c00b16d81bc84945fa00b3e2bf8e05a253500abd8ed39ca9516200abdf853a34d44a500a312fdae89b6f5a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,101681,0xb119f0b3636b03d00b122a4938045dd600b1285bc7f269a6e00ad5731a52637fc600ad8ae0fcc17271300ada854068e312a182a5c702b27aa885d00a7d602339d7ec1d00a9343404d54ede500b992a18a2b38d1b00b506850687a316b00b7efb7e5dd0bc1600b337d3d975be6cf00b70a2b77fdc2d6b00b12c40a7189039100b3d8b3203417ef200adbb04076a0fd4500b110d5c2f65195600a961006487a017400a91b1a559922dad009f96fb986f9e2bf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,102618,0xad6289e20f86d2700ad6c60df9a341340000000000000000000a9ca51d955e7ce100ab0427de7a9c34d0000000000000000000a37cbd64661ec9e00a5504d3e4153cdb00b5fa6d6d0352abd00b14665cd980b0a700b5357174b4462b300af814530db92b6400b34bc63f29561f700ad733a5b1426c2e00b12bf9564f6257500ab18c58e284cb1200ad770baca719c5600a5cf30d580d398c00a5869717da83b86009d0ae110ca6c164⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,102744,0xa9cc0c8968b8f23000000000000000000000000000000000000a7412b32002b4ea000000000000000000000000000000000000a14985e176d680b00b33fa806d0bea2900ad98ec6b5985e6800b186db0f570c67a00abe3ac82fd99d8d00afa53135acffef100a9d58b21566069e00ad80a2af49d1b5400a763148e38f2abc00a9e5ece46b5454a00a30907cad7e966400a1ef211b0a99974009936e2f3d12bcd4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,102939,0xaf99ff09e05a49100ab03d6542b4e4e000adf40d01594bdb400a9326f2741d10c500ad0c020ad5691b600a7270580b8210e100a9e16fda25c526100a3aca4b7f9f05ae00a721adc0c51039f009f14bbd458aedb1009f24a4941ddf520009549e3d2395cd56⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨280,103961,0xa355064f4dce89600a35f76dc0e7e49300a366521d26cf8b0009f9a8c9305e13f7009fd7297670a928f009ff9b2c62130b8c829918ba206ec9dc4009b1a18e65c998a8009b6fc31be231a7200ad08ab9ab4f68ac00a74acdad901240f00ab3eddd9ee5ce6900a5808f938fa883c00a94f5ec69a6616300a36afdf4f491d7100a72462d32b1e76300a107ce939732a8e00a34e6c238a4624d009ba4309452b8ac6009b69d02a95ccf9f0091fca2a60261402⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,104688,0x9fb25c1662b0e59009fbe3a7ea652db900000000000000000009d171c11ad7fafd009d3bc8841eea468000000000000000000095ded25c26b812f00979d6f1a2b9921800a94e2f10c5e2f9100a39dae1716159db00a790a1037a79c4300a1df394823c009800a5a6199aa806d85009fc67d4ca70789100a37836d41c78008009d542a6c8482b79009fd3556e1569c7f009919a1fd3c591b00097fcf76ed32ee1d008f54fee3116d1bd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,104601,0x9d1e0a3cc8044c9000000000000000000000000000000000000998dc011804b04300000000000000000000000000000000000093a549b5e2694a200a5a96eb2f8f046c00a105bdcda8ccb7f00a3ff68173773205009f3089fa25aac3b00a30f76da20b97b0009d23d1abb1b2f24009fea148a932a6d10099b6477e2be9aaf009d346df9d9a1a5300954b61f439a8abf00954abb663f54aa0008b965106c003f26⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104625,0xa313d69dd39f5e1009d50c8cad5bf14000a14b4def29308f2009b8767cdf4d6847009f5e906ce8233aa009974ce129922565009d3807f1673d11000970e09527e440dd009977bf890b183ce00916554e458d804d00918cf6d7a891b7d00879a8873abf7c32⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105210,0x95a565639bfbdd10095b20691147a7630095ba743a176d0600091f631d4c64aab600931fed57c7bb50d009334bf6d7d402430089dfc9ec52989f3008d45d3c8c785f45008dacfa0fbb570ee009f57d775de486d00099a22bcff7daa7f009d98ba30efd996f0097dfc3380beb033009ba8c5c56fd08620095c00918da7dcd700996e3658625ab6c009341d52078da74200959d33844258c8b008dee661f128f3b3008d24127ded76db80081054eb4087157c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105812,0x91e907d12ea69790091f75836c8135da00000000000000000008f280161ef53d52008f54409051c2e23000000000000000000085af6010b62add8008958141535b0424009b8f4bed94fccd60095e3df89bba05d10099d8213273766580095143fec14e43f20097e91b337a78c670093009490fc48ba90095a9328ce1c3f83008f713ce45a1fcfc0091f0bd8bffd761d008b057b245744456008578e80d96915d000796169332e86789⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106109,0x8f1b391d4f282a00000000000000000000000000000000000008b5e29ebc22fcc600000000000000000000000000000000000081b3bd42344f8380097ca80103a7b46600931575a701fb65000970e065a20ea43000913b6f403ee129d009515d2ad92712b4008f21b8bc17446660091dada760f514e8008b8c9f6c08ecb26008f054e77642cb0800859303226381a9b007d54bb0d48b512a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107112,0x95022d8d3d68147008f373eb5124259000932c077eb141ef3008d5be0f5df340a200912c6f3d80d3d39008b32ca7b22fe5ee008de322484ea137e008771a15481f548b0089be74a822109a1007dfa688b4533d130000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109715,0x8703dbf99bd0af60087120b3ec8f171f00871a134840582ef00817dfbb05ecf5b10081fbebd471a88e300831cf620bb45c53007538dea267ed59c00797e97b4ca6d19d007b05e1294ebb9390091141aafc43ea19008b4980993cb537a008f36b4c3853d601008961eca20301a7f008d24e60ae2d5a5100871f8c395fdd3210089a311acd7a4b9d0083308bd8488aaaa0085121a888f2eccd007b2f9b9eda9d7d90000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113169,0x81ccf6f9aa041910081e54c24511465800000000000000000007d36a2d227f181b007dab2677d49618400000000000000000006fd755593cb4cd300758a847d6ee9995008d0e082630e09ea00873e00d3703a6de008b257dbb1b57fcc0085485adc29d7267008908331f6775e400081f56d5e4db11b800856a2bc94860687007df2e4ed0c4ed08007fff6708f55ac9c007739122b57cac450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115893,0x7d95f2190a8caf5000000000000000000000000000000000000792958b3ebcbe5d0000000000000000000000000000000000006be606368b09b8e0087eb9469bd6981d00831e793f6897bd500870496933e67e5f00811fe88c754b7150083c7b7c02c1c3ca007da7cfe23437fa6008131a46b636f2f000798e27f034eee2f007bc87013ffe21750071d7a2fc322f5340000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117852,0x83aa3b741e6a7c8007ded2149142639c0081bbba6c04a2b26007be58d8fd1c0db5007f7a625016e6980007958cbb30c61547007be8b1279144ba300751a3b80b288de700775aa98b941123e00692283f31c136340000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3989213206255227767446218383568863200497060475041821683512184214

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
