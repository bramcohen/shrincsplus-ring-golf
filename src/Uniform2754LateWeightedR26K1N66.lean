import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,26⟩
def factors := Factors.ofNum 4265 5142 4425

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨48,65538,0xd5d43d707d2e55b000000000000000000000000000000000000d731277ceaaff31000000000000000000000000000000000000d764a30a9aed4ec00d910473e034110400d50897340e072bc00d96b6eedc973bad00d56150e2e3960e100d9e49db66c1477900d5d4bf265a6478e00db424b5ae25931300d732ca54804dc7300dba4f6082fc3e8200d770c30bc706dee00dbc2f07e7f1f68f00d30660f98a59757000000000000000000000000000000000000d7212da04393782000000000000000000000000000000000000d778ad1291a1453000000000000000000000000000000000000d7b709839c43e6000d574eac939dffa500d5470207cf414fa00d5f1b88af91e6a800d5b48fb5d7e2e0000d74bb2c9217b74500d7217f0b1add63500d7b89ab42ce93db00d77abadff51447500d91dda3f706526a00d7c6423115007d500d91ec2048fb677400d31a683e3276bc2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨139,65538,0xd79f28f02e1a22e00d75689596173fae00d7c4090a8941ac000d7721007681970000d7d9828268de9f900d778b4433812a3c00d7cd280c39fa59600d755f7c08051b6700d76c64d74d679bb00d57ecdf9b66b7eb00d38a95eda141f6500cfa97167727f111⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68892,0xd5f560be6fdcfaf00d5fc0afe54b1d3900d70035ce00f98f700d5339f32996c60900d54bccd01c8dac000d55993923f66fac00cf8cec1a0aada8700d1a0cb02d10d2bb00d30ba57d36dc2f400db894b3cf8aef5100d7586705169f03100db6c5a26ce5465f00d73a533c1c6795c00db3a5a9bbe7ad2900d701b389ec7955f00d9e2d20285aa4cb00d562518691bd6bf00d91b9cb95c11aec00d32fe86bdc397bf00d39918122f8dc3500c9ad86730e16b7c00d5f1fe3d17d855200d5f8a87cfcad2de00d5fd091aa9ee79100d5310aed80536de00d549388b0374b9400d556ff4d264e08100cf80c3309339a6500d19ab68e15532ab00d3089b42d8ff2ec00d91334e078386d300d7564886c52a9a200d7ff650512764e900d7385cdf55a5ab000d7ba66dc477902f00d7000249407703000d754ff7ddecd04800d55fbd4178a479400d590e136ef2aeae00d32cde317e5c7b800d10b2c79501ac1800c992910ffc35328⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,75997,0xd3f9080cfae295400d5000cca82b2c100000000000000000000d30dbf39f140b9f00d3222474cce26230000000000000000000cd22f088b52445c00cf16a007a40068500db046697a566f0900d5b88716f62896200d9b312435c9cec500d568b060f70032b00d94d39e26ee525500d5027c587db58e800d7bf4ad5ddfc07900d32f8714f3206e000d5b74e68f142d6c00cf80c29265e44fb00cf1fb91721b191100c702806eb5cc4680000000000000000000d3f137049bbbe7600d3f83e87cd53aac0000000000000000000d3082ee5b19bbb200d31c79a8fad47370000000000000000000cd0bb34de9e242e00cf0a11b522fa4cf00d76eddfcef1c7db00d5b2c80334e006600d733a044990a8c800d563c0f7299997e00d5d88ff856af59300d3fd16d0598a59f00d53e813c463506100d329cb7d981e5ab00d3399f816a1babe00cf73a18bf01424600cb8c43d08ebb8fb00c59e14bc6612885⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨493,81159,0xd1aab20b9f8d14d000000000000000000000000000000000000cf9ea403bf4b257000000000000000000000000000000000000c9ebe01aa57c6ab00d908c434aeed9ad00d3b537326610ecb00d79cca57633df6800d34c991f15a2d6800d722993a407be6300d1b013ea4cb45fa00d55f1ba49d09eff00cfbb01a81b84fe800d3274573289f62a00cba7989a830a76100cb60683bc5efd2700c30738889b2646c000000000000000000000000000000000000d19e8071dc3931e000000000000000000000000000000000000cf8e4b43273b024000000000000000000000000000000000000c9b0b2ab170a42f00d576b24273c670c00d3ab7992b377c5a00d52561a022f686800d344896bf5efca900d39e70b7931f4c500d1a3d08fc6a397000d1f76e6bdcb319100cfaa4d7127d531a00cfa97d34cbde48000cb86c2b0133de2500c7ea3f6d53921de00c1a0985359b31ea⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨418,85369,0xd34047a823ac1ef00d160780e899333100d1dba8d6190ac2200cff7c427b7cef7100d139b3567ba536500cf2a7dbec2f6e2e00cf5c01470fe653e00cd08cc4359963a200cbfda40dbc1e5f700c75aa3475d071a100c51bd385558a01800bd68933d026595d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨286,89154,0xcb6549947c1ce6300cb6fd98facb930100cb76c9757082f6000c7d9a76d913dcc700c91245654a69d2200c9279b2fb1bd8b182c11e69e486f983500c34a8e64135375d00c3b5dc4356525d100d340e8392bbd31800cdfe9430a6eb54200d1c21e39d81a42400cd59cbf1407087a00d113588ebaabfd300cb7b835da74498100cf12989d70570b200c935250af4932b800cb519689b6cc36c00c3f7880dab13a6c00c33c22b49f2d31000bb0cc87c80a510a00cb662b81e946f7700cb70bb7d19e341700cb77ab62ddad07500c7db50e6d13938b00c9131a21ea6788400c9286fec51bb41282c123971a6f3cc5500c34c44af3bd1ad200c3b7928e7ed094500d19aae0d39d59f300cdffa6a22b6856c00d121c006119761f00cd5a8842456c6ef00cf6449dfb7872af00cb7c654b146ea9500cd66da4eda5f1aa00c935f9c79490e1900c9c2e5c0a4e25cb00c3f93e58d391de100c1a22c3d7e2ad6600bb0f6b7235cccd9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨395,91914,0xc7bac2f235a624e00c7c70d9e949817d0000000000000000000c530b21d3968b5b00c55ca90980309ee0000000000000000000bdeef07b5cef9cc00bfd01a194f6d24a00cfa68ff1ddffb9c00cb4c0843c51714900cf1f978b3bca9d700c9b407156702ab400cd55b1164c21c2d00c7cf9ab6233f1a500cb519ca5f09d4d700c579ee4f2b7267600c7bfeb4d6ae2e5800c143bde59d7037e00bfc318606ca9b0500b76f7fe8874ac090000000000000000000c7bc9d7161eed9000c7c8ed573d591130000000000000000000c531ed0e5d1c94c00c55df508c64d6b70000000000000000000bde97699214937000bfd0e1671fecfd200cf0ef804b32488000cb4d6d0de1baf5200cd731598f4f03f100c9b5d59e52d4d8b00cbbacfac4b435e100c7d17dfe046c07c00c9b8de29b5a830400c57b452109328da00c727fc85ef7398f00c1444adc2c3efb900bf2c964441ece7e00b754b94ca3d9a22⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨468,93061,0xc516812ade38c61000000000000000000000000000000000000c19e7b0fdbecc57000000000000000000000000000000000000bbac8ed49e8a7f400cd085dc0c547c9200c79d594ae4c52ce00cb6417abec971cb00c70cd3e7ca8db4f00c9a4473fd740db800c51c6f0c45e5a5d00c7a0537eedc355c00c1cd8bbe10a067400c51870f68e67de600bd67d08d2981f2900bd1c9e0ea3fa21b00b3a8808ffa9476e000000000000000000000000000000000000c51dbd972b82e25000000000000000000000000000000000000c1aafe261d52689000000000000000000000000000000000000bbc0e747125fd5700cf2a1f39527863e00c7a76c3e841fba200cd918f71b05ca8600c7135a18871702700cbd9f118ce0cf3a00c523b03f1c01a1300c9d57c2832bf36d00c1da2b18a5d1a8200c73c3fe309b6c1800bd73b6923b70ab200bf40f57d228a21f00b39bf730137af80⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨957,93471,0xcb6eead7d742f1100c5099d75f4b07a900c9ebe4f45e840e600c35847202ff514000c9203db8d5fec1f00c16a6760498f3e200c719002cf4d0c5c00bf1def61d3b257b00c369899ded21fdc00b98d8e64e99c00300bb6cd79f000d5af00b10025094b45b9e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨595,98995,0xbdd341ba2b2121d00bde1bc0a770ba1d00bdeb3e3ddec47c900bb25506ed30a59e00bb51270c68feb7e00bb6a218aae393fc00b3a289233b67dfb00b5a64eb78dd739f00b71339cb7aa31bf00c72c52272fec4b400c19d261a8835e3400c57bbcd6e818e4600bff7d092eee830200c3a29351ed15d1200bdf1b8a57962f1c00c17de0b6150ae7b00bb79fb42019ee6f00bdc80ee1bd122f600b73a7038ee7584d00b5eb324e0dd26b700ad82517cea8b381⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,100106,0xbb2728009e3d3b300bb2f52095aa36920000000000000000000b789b14ac87a03b00b7be737eeb2842a0000000000000000000b14e3b75072deea00b32b72f455b401000c37e4a39135d91b00bf0201752ee8f8a00c1def4b77157c5f00bd3849c8fd5e81300c107760912aa23000bb3500ff8f89c9100bde9cd4de2b94fa00b7e189575aadefa00bb3c4c6c296dd4c00b39b8b5c3a81fa500b34ebaa559c610f00a9dc0e521232087⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,100263,0xb78081231332deb000000000000000000000000000000000000b5141abd5a4ddfe000000000000000000000000000000000000af1e6d1e977dbf100bfe52ac590967af00bb44b0ac10e382000bf300440cefd7cb00b989be1d88eef3500bd5014ed9fba73000b78865d3ad5822200bb3b31a7f33a31d00b5310ec26fd47f800b7996ace41ce24700afd33cbe03b714600afa2350cfce86e300a7107131313c37e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,100512,0xbd388fbb0b1d01400b79e26d10dfad5700bb866c0e39133c200b5f44ca871003e600b9acbfa629c845a00b3ed91e4338d28400b78a7cf699fd8d700b16f2db8ba47f9d00b3e5302c45e3e3000abdd04fc11c727100abe6171014c156a00a3184de35bcef71⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,101641,0xb11bde9aa65df4c00b1249a2fe9b0f9700b12a56744472c9800ad5a9fa49591e4d00ad8e8b814031fa200adac2106c8ebeac82a5d237af0f61e5600a7dded0734cc9b200a938cb9a4cf54c200b9945a5cad8f73e00b507cb0dfd6d64e00b7f21cc9886235200b33988eca1f464d00b70baea9ad1fe3b00b12e3ec64f6f70900b3dc0bce083ab2500adbee6e9684879200b113a6e6fa1c62100a965fb39ef122b500a922e3c2bb43bed009fa5bccfc7c242a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨289,102540,0xad664af65a60da200ad703050872e5c60000000000000000000a9d13367630a1f200ab07d006e0fb60b0000000000000000000a3874c97c26221c00a558790c0669e0200b5fdb495c0b334400b148d28f9025d7300b537be9f1bf606100af848cfb207c14800b34eb679722830200ad7713b5ea4595100b12f482e2af2bb400ab1c91f6e8f272100ad7cc10f3e4cda400a5d8d2a6087ca9900a59340ca49da867009d15c85b486388f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,102628,0xa9d2b00fd366bf6000000000000000000000000000000000000a7475ccc96b47ff000000000000000000000000000000000000a15431c4878404300b342939186f6de400ad9d27f724d9ce800b18af58ee0fffe600abe96add4fbb69200afaa6c8fbd972af00a9dc43808a40b9c00ad867e7ef968dbe00a7699aba4c9ab1700a9efc393399237700a3107eb51737f7b00a3015fd4f7e5905009944131977b17e6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102789,0xaf9ebd6ec4a7f4b00ab073579de69f3b00adfaabb88da0ea300a936fa8f233abaf00ad102a72bd2ec2000a72c39fc1c4814a00a9ea7b27611de5900a3b63d5081b274200a728ba32b737bb3009f1d7db370c385c009f2edef5f0eb4f800953bb8896034c15⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103467,0xa35e7183fa8656f00a3689d40510211700a36f66da81a13a8009fafc9513eb657e009feb8e9f26ce64800a106ac61f2cd76400991e366b8a1e58b009b33983fdc64a7e009b86019d0298ce600ad07ff20679576100a74e336e4768ca200ab3f9ea30682d5600a58672f10fc050100a9525c5982f763000a373e58c5769bed00a7293cfac70e69900a1114a7add0234c00a3585550300c5ea009bba4684f6a79ab009b54f2606137e9b0091db180806a9580⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103714,0x9faaa96e1adbf4a009fb66fe561c084700000000000000000009d11c07afe11d61009d3694e9bd568d300000000000000000009568f9c873f342800977eb9e21445a9a00a93d60397d8092300a390b90e988a86000a77f481d373f69000a1d38bcee8045e300a596ba9d46f70b1009fbe819ee2f9aa700a36c4f4fe2ce668009d4eaf1315c796a009fc241821e9f59500990b1a737811ef80097399423f391bcf0089f104a394c4e42⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103551,0x9bfbe03409c127200000000000000000000000000000000000099529bb55ecb4dc000000000000000000000000000000000000919257985e70e0c00a57064dc6b10ba2009fd0e6e5916b23c00a3bdb1524dab2b5009f0fe156cbb750900a1d9e659c5dda14009d0376d86d53158009fa7d7225d6dee600997a974a89e9eab009bfa5659f0818ed0093d4e4d37cc93ac008f62643f4b54b400083635965cc6f71c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103969,0xa1a912bd644801c009d0bbe78d677a3d009ffe498216e6845009b35e8b7059cfb0009f0a302a5b21a9b00991f1151e137589009bc5a1947215211009579778b6e45cbd0097d54f1251310d3008dd9c40c8d80eda008749351018f173200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105972,0x95040c87d3c819800951152599b814db009518d634d858cb8008fc09a4977176cc0091209afc7c8e61d0091404375cb22799008524b3d13db5e48008965ee5b442eb680089e9ff83e93f38f009dd82ed1bd759a30099270cdce65bd97009d140fcb1c65b4300974a7fb8dcd2cc1009b11d2ae20d38c200951df515491e3670097a7cae26dd2a9f0091544379ed5c579009356a7993e5a1d6008b1c09a2f61b41e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108697,0x8ff45b8c7e00e2200910601044c77bd300000000000000000008ba5969cee73f8a008d10bbb0ae34f9f00000000000000000007fb8f3a4a9ce500008571165c6a22ede0099e660bc12f10da00952caa2f72b1e4f00991485067fdd19f0093466f9088a0da4009708e27fd3a717300910dd9d2207bfaa00938fe2ec24abb15008d36e95304bc1d5008f5ef5665888fe2008724e407c66632e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110601,0x8be2ff815ecf31700000000000000000000000000000000000087bde0e02bbd4560000000000000000000000000000000000007bc6b21615c2ef10095d9b4fc485c8a0009122a7e7ce38680009508abaa287e335008f35dc7586a3ffc0091f1f0b53222fb3008bf54b3ac84105c008f743579b5eb8e0008916f10e553fc39008b51467aee098fc0081b93c4680c2b330000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111876,0x91bdf237365569d008d1044893634266008febfdfd8b76517008b1e1741c962b2a008dc60e4db2178620087c1fafe5118066008b473b09c034aeb0083bd94e622e01d800870cb11c44bde3c00790fca02cba060b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 80660189709771595044028610543403141998221006799401328320963231134

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
