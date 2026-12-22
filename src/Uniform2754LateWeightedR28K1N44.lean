import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,44,28⟩
def factors := Factors.ofNum 5022 8796 5623

private def p28 : Recipe := ⟨0,65537,0xd15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨290,65538,0xd79b8711bddb4fd00d79cbfe26cfb9e900d79d8d5520e6f5200d7d32c7524b33f200d7dcf089ef45f5b00d7e2810d0cc564500d72e98324f56ae700d77d5fdc9c77ac800d7a821e28544ed700db0bf3be1da9bad00d702a80bc619e7500db596f209f461f200d74c53033b87af500dbb3daa6e56be7200d79e194d8c1bb0600dd088dc6c028fb000d7e608fecd24f8a00dd235df6826c70100d7c24cf12baa0ad00dbadd6a1957d94a00d13da106175e43a00d79c2f305d00d7c00d79d68010c2126800d79e3573c00c7d100d7d3fc7ce0a8e7700d7ddc091ab3b9e000d7e35114c8bb0cb00d72f87f3e45219b00d77e4f9e317317b00d7a911a41a4058a00d93a5e110cc2c6400d7030b66896f99f00d99592af72b514e00d74cd5bd7391e6d00db0016c431fb13700d79ec16c2b4138500db3712ce2af01e000d7e6d906891aa0f00db54ae071957c6000d7c33cb2c0a576000d9d271431a7829f00d14505e5d56b9c7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨415,65538,0xd7a307f1439bf5300d7a586d5d1b8e1d0000000000000000000d748a87f3ab0b7900d753a675768195e0000000000000000000d364a0160d2335200d505eea5d659c0200dbe2119195deca000d7b50067d8df58b00dbf218c953cad8e00d7bf2bf8e82dd7200dbe86d02029fc1c00d7a73b6b1705ac900dbb40579d3e595a00d75ab701155a47a00db2eecea68318e000d541fff5a973eb100d577ccfd09e6c7300cd7ac81ebfcc6b20000000000000000000d7a448f606a743400d7a6c8d365b908a0000000000000000000d7496316822074e00d7546538205bbbb0000000000000000000d36219713a4dd5b00d504d0401840a3c00db1e969893ae39e00d7b65e37d8875ed00db28b4077aeaee300d7c091f3bdd516c00db238f74917f42c00d7a87e122f5523100db05105f628157a00d75b7869121ec8b00d96a74b23c4181200d540f8290815e0300d3ad138fe5091b100cd215dd4ea871ea⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨276,71518,0xd5f11a6803cf86c000000000000000000000000000000000000d52f06205b0e4d0000000000000000000000000000000000000d11dab5125d940600dbac737bf1a8a6a00d772cf8c8dc45c400db7d41f5303897000d7441d364f3324f00db38bf2def2fedb00d5f4e654d8d170000d9c17d6379bd0b900d53b546ad3992b700d7d6ef56b8d6db900d19da0f474ebd1200d1bc60fc589f02600c92e888344fdda1000000000000000000000000000000000000d5f1036f2f14007000000000000000000000000000000000000d52cb706ebc7b1c000000000000000000000000000000000000d10b3402a83f39500db0112646781ff600d7740c116df0d2600d9cb15ed38c050200d744db711baf03600d979c6cdd019d4100d5f4d214cf33a0500d910b72777be60f00d5390b8f9860adb00d71e3bb0a6d803600d18b165c3a3da0d00d101b21a085e91900c7fc6941a5cf1b9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨385,78699,0xd92b3ef406659be00d59d4c7056350ee00d7e3ceaf0def3e000d5439b1d8f2c50300d761720a6817f0300d3b078813ef63da00d5bb6fd80a87e7b00d1c2802aed2c1bf00d3813f21b3b2c6900cd9617d5739a5ef00cbdf8ec960ddfdc00c3d3f2578746b72⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨433,84196,0xd127c2cfb1449fd00d12f69a69e40c7000d13470291feffb200cdc226ddd13e17e00cf00ed7e3817e4800cf131390a8e4f3f56c70cd27b4e4479600c965928d863e08d00c9e3480e378421300d7b82318cf1fd8a00d36641c6a46cbba00d7483ff1ac5259800d3035878dc50ffa00d5b1e017252bc0a00d137dca6b1a3a6900d3dd8f7bcfb0eed00cf1e97cbb8d483500d1570f25490975300cb181bb39648e7a00c943383d7d6247b00c102dc3a6446cec00d12815aa65085d000d12fbc81520484300d134c303d3b3b8500cdc2d79e76286ba00cf0145de8a8d0e600cf136bf0fb5a1df56c70f8f09569d2bb00c9667a3dced766900c9e42fbe801d7ee00d70b16044b93acc00d36696cea5b9a1b00d5907c0868e8e1200d303977125188b900d509d5db1347d9a00d1382f81656763c00d326f1cece80f4d00cf1ef02c0b49ad300cfade600ffb043300cb188f8bba9596600c7879d2b75a209f00c10468596f0a096⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨498,88052,0xcd8d606985cd84400cd97229643316790000000000000000000cb2d259c761d90700cb54705c04ef3500000000000000000000c3aa1dafcb6c11a00c5ce5a38a78315200d5491c803ccb65d00d107324bcccd12600d3d51f8e744ff6000cf6b75177b180f700d3275a44639457e00cd9de961d14121000d13925693f63cae00cb6e8a1d78e924200cdc5c7741863efb00c74fcbd94d4016500c582a39f08ff92900bd2bbcf52db878c0000000000000000000cd8e16d5a72033100cd97daece378ba50000000000000000000cb2d997cfa9391000cb54eb5256e634b0000000000000000000c3a5d3ecba54d5c00c5ce055225011c200d390af52a0475d300d107aff265f69aa00d31f252e3e3d88500cf6c1fb4384686a00d16af5337dc693c00cd9ea3069d757ae00cf835667444c32900cb6f0992c44451500cd1b25d8663e88400c74fb73c7ed68e900c3e387095ae3c9000bd1ac2c9a9542b9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨539,90187,0xcb0440c303f780f000000000000000000000000000000000000c79549e214f521d000000000000000000000000000000000000c16026e6c9bf59900d1c198808914b8500cd641af3283f9e400d138e6d0dff80d200cbdfd94142ec57300cf7feb7b7c2ab1b00cb09524fe77d17200cd8bed97c9970c700c7c0d18da4a86e900cb1273e5fcd6a6200c350cb50ce77c0500c1bf1e0d390d4d200b934be6e8aff3a9000000000000000000000000000000000000cb04b55cf6661de000000000000000000000000000000000000c795667941f5873000000000000000000000000000000000000c159de1bdbb659b00d11225eb76cafeb00cd64fd9ef12ffd600cf7fb7d99ace57400cbe0edc9712d77d00cdd88c4d973c2e300cb09c8bb26c19c600cbea6cb823d79d600c7c0f9202b0985d00c956f16c19043c200c34e78ef1c86c7e00c1197e0a5f18c8700b9173c23a416ec9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨571,91726,0xcd63a3a5f607f5500c9cb684aeb084be00cbe89d8863ea0e800c92ed6a95a98efa00cb24d42a9665efb00c742961c5def6d500c9228284a1cd7ca00c3f4e6e758bb3fa00c570c1deb05431300bf113f5e28b38dd00bd26b67bbf934fc00b3de5116e12bde4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨448,93622,0xc3552f01ee4d21900c36099434d3481c00c368188441de8d100bf975e9792f4d9b00bfde333d1f0f6d700c103477c99eed8556b795ab07cd2b60900b9f0beeee829a4c00bb4cf5686933e6c00cb6777d5fc042d600c718621f8e0ff9c00c9dead138bbe13700c5670dfd3d7bc2d00c9128fcccad1f5600c36d341762597ef00c5fb8404bab8ec300c110158f9746cc700c31809ed7f19ec400bb80b9ccd4199f400b9a65ade0ca0b5d00b141e7d2675e49200c35c58778ee779d00c367c2b8edced9f00c36f41f9e278e5400bfa3e122c65163e00bfeab5c8526bf7b00c10988c2339d1d556b7d9056bdbe72ff00bb039e870071e7700bb583477f590fbe00cdaa7934671614c00c71d372802d02ce00cd1bf373443934e00c56d6190f03809100cb45bd8abf4048200c3745d8d02f3d7100c92d0f043e338a400c11656d530f511900c54c3d073c2309500bb8bf8dc6076b4500bbf5151e208b4a900b15f11f7c4818b8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨804,95165,0xbf8361f58feabe600bf8fa091483d0870000000000000000000bbe444b380095cd00bd1a169f65c71340000000000000000000b53cba3a1c09dfc00b747b4cfaba9f6d00c7a0bffacc9c0bb00c342dd208456b5900c7112b365024a0000c196f3e088579ff00c535462738afe8e00bf9829185fe1e9500c31fef207be771800bd34bd629c9c77a00bf5da48fec6ce4700b7d5f68053df17c00b7084632124b3bc00ad8475ebf9a09c10000000000000000000bf950e464690b3200bfa177480a847b50000000000000000000bd021e5fcf1057d00bd2a930563644900000000000000000000b58fd87c4c1bbc400b76d80f23e3832400c9ee6ec3d46fc2100c34ead6227c5a2d00c944167c57e4f3a00c1a6a8aaa2ede5900c76eec52d848f3300bfaa1cb1ec01ce000c5559afb51fffdc00bd458b3ee00c0c400c19ed114a046d0b00b7fde15d766ed4d00b9398907b7a431e00aded3890a374b8b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨897,95617,0xbbc3b2ecd7481cb000000000000000000000000000000000000b935489c6c28f27000000000000000000000000000000000000b30402ef673543d00c3d84a7dd7f093a00bf6d2966291f52400c334aac929e4b8c00bdcb7f32034efa500c15e0a365c4e1f900bbceaa8976da36800bf4977eb96f301200b95e496f24dd2b000bb9ac3fb2ef1b4600b3e0ee01e38cfb800b334e4d2f77203f00a98f594dc0b215e000000000000000000000000000000000000bbe60ec0b32ff47000000000000000000000000000000000000b955e10316b449b000000000000000000000000000000000000b353c0f0aa009e800c71829d03e8479d00bf83273e123300d00c56e33fed92bd3200bde9424fe18d4ab00c39f49adae52cf600bbf15e7cb062d9700c186e1be08fe1d000b9800e2d2ac111c00bde755332919d2400b51a2187a260cdb00b56e78da2a81cc900ab139d4a200a89d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1037,95668,0xc33cc0e1d1a598b00bbc20e9f4796c5800c19dae79bdc144d00bb1d02adb3a3e3500bfd3aa81c27704100b921b91c2d80de400bdb21f22c7d1a4600b5b29f7b1ef964400bb013553f95e2fb00b1140b72ecdfe5700b177bf83b8d4bf600a70e0ad31303631⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨579,111401,0xb702ca27d99f09400b70c3cd1d4648e900b7127154377848700b30ee10b169286600b33d12aefff0b0e00b35764c5a7ab3f056ab1308fa6beddbe00ad3429c01ff357f00ad9ceedef815e0f00bfeb3f3d8d42d2200bb2fee72c2ea9ad00bf136e030fa986700b9473b3f05450cd00bd096f1f9b16ee800b716ab91da284f300b9a292e4e715fc500b36818857c9dae300b59ffedf3be17b700addd0d9eb3d548b00ad31c2e3a5118db00a363a34a2a5fabf⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,109446,0xb3206f1c10384da00b32a05d5321295b0000000000000000000af44637de3ec24400af78eb8206ccad40000000000000000000a78d2dacaed8ffd00a98c0151ffc60a600bd0194ef677520400b73cbea8be76d0000bb26118c4e711ce00b55bbb8a3292ace00b9228649721fc5b00b330b6b9ba6705a00b5de2e68442b07d00af9bf2879854d2d00b306dd314268a7300ab1e2731e72c23d00a965e129befd0fb009f911cf0120214e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨309,108163,0xaf502d45cc3fe9d000000000000000000000000000000000000ab9ddaa02104a41000000000000000000000000000000000000a5364d96541da4c00b9196eecb7c68c000b35971d45d7ec6100b74595add4cf95400b181021422745c900b5479dfb76e900e00af5887b87217d9300b31361f4d3fb79600abd4124e32d9bd300af3468b0eb3df3400a71d3d470529c4100a597180ac8c0d9a009b98b8fa1bdddd3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨378,107669,0xb53e4fd040e65f500af849583a1068bd00b3718b2ace4cfd300adb263a7168e9d200b173ce1dde94c8700ab830a915e2b25500af337d7e37bc06a00a7f336504abd89100ab4360a9c47ae8600a1e0e270448ba5a00a196ef92fcf95fd0097676cfd7a477f5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,108547,0xa78856956c0315c00a79608b9a432d1900a79f07756706e4c00a39513320dfae6500a3dbaaabd88350c00a501f1c69b166d6569b673c736c38098009db2289fd584069009f23828c0cae7b800b16c6ab59713be300abb7601818b58b700afa22dac975b92100a9e40c60896183300ad9bcaf399bb09200a7a5284ba4395fe00ab47410d5ff301e00a50eb4ca93eb98e00a73b120b1955436009f510fe5bc3d87c009da46a6a403d2fd0093d71fb4a170271⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,109474,0xa3b7a4c26527d6b00a3c5f0f2a8a388f00000000000000000009fdfb6db4cdff3200a117a3c06c05fe20000000000000000000991802dd791674b009b1aa241bf3116600ad980c3f534ebb300a7e6b7da87665c300abd0f8794d53f7800a70a7edcbd9220f00a9c936ae322ae6b00a3cfe9541521a7c00a772ac88273da0100a1322d8147acdf800a389de1774cadcc009b9788959ebabe0009b04901b97f363800911bceb9ffb097e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨282,109587,0x9ffe6e424abc7a10000000000000000000000000000000000009d3113b2570c76b00000000000000000000000000000000000095bfe878b48df5300a9c9d1d503c0dda00a50f33dc29547b700a905139da4b71ab00a329c14457b0ea900a70253407d94df100a10584b7b6e67d100a3a8b5ec2af76ff009d59d74fc8f7226009fce482c98f298600979b453c11b6401009731560ac3f8452008d28101e189236b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109659,0xa7042e562a93ac200a13216385b98a6000a52867f44439f48009f4f9824f9b337900a3243bff665359f009d24b8fd7410610009fd8dc8ef1948db009970cafd9408fc9009be6f572675897200935e9921ebf24ea00932fc38796e29b70087eb45c904d5a19⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110375,0x992b7b75a03a128009935661e000807300993c044a2afb9d60095370e3033635900095695abcf4af6fe009585ca1e2968bdd008d19ef254526d26008f56f7b72914c96008fbc2c66d6a8edc00a325b5b85de9ad4009d589c0df5cbf6800a14b6fb6b9360f0009b753a2b39baf0c009f4145b3f43509900994066394cede44009bf717a2dc6a433009597a8daa2e61be0097e1cdc5b2f7373008ffc5cddec43239008f27ed0079ea54700855f9b749240391⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110734,0x954609bd855ba100095509344ebcba610000000000000000000916019dc8a2eb0800919a194f4f9d5280000000000000000000893cf0a24389771008b8ce6713f019e9009f3be20668fa9c400997186347ab160c009d6358d5f4b260900978f6d67a384cde009b593659bc8d811009557d15f539f5d600991465e63d1dd890091c0284ecfea4d900952152f39a0903e008d20507cf92afb70089de99fbffffdfe007bca467d74671db⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110521,0x91630ece6034b620000000000000000000000000000000000008d9775d6d04fca900000000000000000000000000000000000085508cfc94fbff9009b4bf8a2d31ab8000958430193734608009976713a5a56c3c0093a53659a0b094f00976da2de4f5814e00916c1f658327cec009526d17b0b18317008dd2a329e5e2399009132674cc9541840087da128c8debfb9008164e19cd4eb7eb0073e217ada7ff929⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110650,0x975cf98f64f3914009197d92280f069c00958834365199cc2008fb8235b7f160a200937a71cd9d7f4b3008d748f546170a45009125e4e28500b040089b11fa532fd7db008d0cc18a8376b1e0081894abc699bc260077db1e5d4b8c8b900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112290,0x8939bfb390ea30400894af96ec437898008954ba3ca04fa150083dc4b86b0b0718008537eeddf3514db00855c4253b76a23f0077e5f7cacbcbb67007d292205511a1eb007d96c45ac5c9a81009365c3c6c323500008d9f8253a3cdcf8009189910c28282a2008bb43867c9ef9a4008f6b20343b43b4600895b5f822dbf751008d0143358f1226e008573354721a40fc00876742de0867a9b007dd794fdbc08e5c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114744,0x851cfe1c141f7f900852bb83d2033f7a00000000000000000007f9f2c53b7ad5e70081150cf6574c91d0000000000000000000736e0d39317328f00793264e77b68499008f589b83e2f006200898c858645f880b008d721a2e52ebe550087952a9788495e7008b4b32cec3250190085357b2deb7a75a0087cb6809969edcc00813fd7af4e47e1900835ef9f18a70f080079e647d6db7f9b10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116551,0x8104a395d94c6840000000000000000000000000000000000007ba22aaa7043ee90000000000000000000000000000000000006f7976060a79435008b3c4bd614750d50085697b2a8e6e92500894e5c6d1bb7d4c00836b33b260e7fd20087262d8a7235b2a00810f8f20b7b8495008394b696bea79b8007d0e5e03da84ead007f45693e61c308200756e4984aebac8f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117809,0x871977c1390f1310081402af8ef0245c00852604e95538a9f007f3d5f8dbbb1b4b0081fc5d330aa96f0007bce225ba4623c9007f529ed32bc1fd0007797e11e29fda280079faf94089366d2006bc33ef98e837a60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 512137475220564148561596627219333656561864705677534417036119534

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
