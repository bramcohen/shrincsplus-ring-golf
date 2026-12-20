import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,27⟩
def factors := Factors.ofNum 5351 10066 6042

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨580,65538,0xd5bff5bb7c3813c00d5c0b41ef0a42d60000000000000000000d720fb35672fbc000d7238f416c267520000000000000000000d73c4d9d0646fb900d7501d72830d3ea00d9051396fb887d300d3fb8d4cf7487d000d95c77fc5d4edbc00d552dad806b164d00d9d06a0b0c4d9e200d5c135d4cdda50800db344399763193b00d725321901c449400db8fe3010b316dd00d75c3d73af26cec00db9d13a5be8f80400cfc5d347d632da10000000000000000000d91116344ebaf6800d9118b2cd91a0090000000000000000000d96026474f2e80a00d96351515407ea70000000000000000000d9809c7ba938c8800d998f48c6c5a26500d75dfe7196b7e9f00d735990e1156ec900d7d31c44829b4bf00d79d4903e587db100d937208ae1f981100d911dadddcea6b600d99c750f96f3b8b00d96553f95acfa9500db09ab17e84591c00d9a7da9fdd1a4f700d9fe9ad2fcbcf5c00d1d47828c2664f7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨734,65538,0xd715b1c939635ea000000000000000000000000000000000000d5e3b3b8c5ab6d6000000000000000000000000000000000000d38e91c846c739600db1873537850f0900d701a3f48d5fa0c00db2f80f0cebb98900d714d67c621012e00db3a7421830e01c00d7169d14ce48c3100db2b3fc6ae91cfe00d5ebfa71fd77c4100d9bca2e52b0d43e00d3e08c775cf795c00d3e2ff6ab58a79800cb9938d097d1285000000000000000000000000000000000000d9528c61cf7b92d000000000000000000000000000000000000d92697abee9b023000000000000000000000000000000000000d5e1d7cdcabace300d97c8f7e02033c300d93a50e06d0b4ac00d99c73b0631a5ef00d951a69a110358600d9ac145bfb04e5f00d953ad80dea0b1200d998883135e6f3e00d92bad5f69eb04c00d92f367b9fe186300d72349b2c7374d700d337af9cf9ddd9300cde32c79dcad69b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨520,69741,0xd97c02ae8d5307300d927c94eacd75ca00d95bd9a723b5dc900d90939128eaf68600d925b321c9169d600d7a4f8762ccdf3a00d7b17fd5edd3cb900d70dcc4a163b15600d5c90b86718441000d354f42e8f17e3000cf20c297ce4187300c9332df66525c90⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,77789,0xd55ef64f38cac8300d566690f5a4bc8a00d56b4d5bf28c0a100d339de903a2c83500d360053facdc61500d375c22c3c550c43ecb4c0a0fd6e6f1200cf122f53acb218000cf7bbac36fb30b900db9968033b69e9b00d757746ef16aee700db4beaa2de8610100d70fb3a9c1b1e1400d9e4dacade1962f00d56ea28acf5643a00d92ca381827c90c00d3838d795bd512a00d5fca6732720ae100cfbc52e22b7347300cd8b17aa7031a1700c527afb91e3f1d500d55fdac1d76ba8900d5674d81f8eca9000d56c31ce912cea700d33af7b24a8bf5c00d3611e61bd3bd3b00d376db4e4cb47ea3ecb58074ebf4a85f00cf13fb6d1524ff600cf7d86dcd825f2e00db1abfb7a93cc8d00d7583169051a80b00d9cc89352f3f9b300d7104e62b35d06f00d951ae4446306b700d56f86fd6df724000d7a579876575d0e00d384a69b6c3485100d567cd98533280c00cfbe1efb93e62e900cd0b76e0da2fae200c52af013c95cdba⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨619,83489,0xd3055c0fd52187a00d30ad69bc40dcd80000000000000000000cfb486c70c81d1c00cfe723a24309d1d0000000000000000000c7eed1cbb3c952f00cb48e4c07644f6c00d96f9feb4c7257500d52c3e96622321b00d91518b534b320800d3b827f54e701ac00d774fef187e96de00d30ea21edf8929600d5aa0bf4b807da800d10453c33fa850e00d34e1bb6492db0600cbf3a9d88f2ced800c9b0911206b9ecc00c147fdfe4d27b4a0000000000000000000d306bd9e1a6230e00d30c3ace3d4ea660000000000000000000cfb767bdd69802200cfea1b22ed0157d0000000000000000000c7fd283e60816dc00cb4c50361e9cd5c00d7fe4b12cb9ceb200d52d9e457d1321200d7828c16080060800d3ba40ec543701f00d7051afe19b3adf00d310081e0a1c50c00d52c0322be5cbc700d105d6aa42246f100d1d9f1d9f5474c500cbf76c09d27e7b000c9338c22d6a53eb00c1494ba276758da⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨659,87135,0xcf65a239e431cbb000000000000000000000000000000000000cd21ef74814bcb4000000000000000000000000000000000000c58eb27160f62e600d718920fa4bf6fa00d1c2aa87a6b139d00d5947d17e3db34500d13b12b0c292d3800d5021701d75eda400cf6bed817f4b72500d31445957048b7f00cd3f3532dd66f1a00cf86cda5435408400c7c62d775ea3a1c00c5e0052dc8d93ed00bd27abddca12352000000000000000000000000000000000000cf68892d25f5a41000000000000000000000000000000000000cd24b0cec9f9f77000000000000000000000000000000000000c599046f7828d1700d586a04c9f0415b00d1c5eb67a1b905600d51b142a5531ec500d13d6f7fc4d9bb500d36a9b5c86601ca00cf6edb13591249d00d186aa6faa7d1a000cd42116355e0c0d00cf16bc7f7541d1500c7cbd3e18f1df1900c559199086bf6f400bd2a6bb02b504ac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨722,90009,0xd30c967fb691e3800cf34394dabaf73a00d17796ab90c5f3f00cd9e0ef159eaf2600cfc9b3716ff691c00cbc0da49a64830f00cdc967d6fe6d86a00c95c8a33669fa8c00cb1950fcba43a7600c33b229596e217300c1459dd36a0a40e00b7a0b972863d18e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨601,93018,0xc7ccceea8512b7b00c7dcb0ff23f0a7b00c7e71f7b677246800c502b3d49300d0c00c533fcf83b1c88300c550120b21b68713ebb89531bf3dd98e00bf0f79a2fc3644500bf71070687c31bd00cfe6d9ba6b57de500cb7cca335f873e200cf459371deef35600c9e9317657a826f00cd74fea04755fe400c7ee3adda98a24300cb528b6072c063e00c561e3f8d1925a100c7570ba5545c82d00bfacbaf284105a000bd7c0071871850a00b50cc724abdef0700c7d0bf5c88e3ccd00c7e0a17127c1bce00c7eb0fed6b435ba00c506161f30986ad00c5375f42d8b422500c5537455bf4e2123ebba918e59fa2abd00bf14baa901f3efc00bf76480c8d80c7500cfdf0618761841500cb7f643a84d1e8b00cf4283b215eb6d200c9eca64e29226a100cd73a39e70d2f3b00c7f22b4fad5b39500cb556dac1770cf000c56546436f29f4200c7657ff609f282600bfb1fbf889ce05800bd862e63f64075100b513cdf74f4d4d8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨564,95569,0xc3ef62827737a9f00c5000cd3345b6ed0000000000000000000c11c4a4a43a408000c151e86319e9bab0000000000000000000b92acae61a8345900bb52efd7fea7a1600cd15ae03637207800c7ad831ff8ee85900cb694dad940046b00c70bf972cec4e4a00c9922a261cfb6c800c505e08c456034b00c769541e678c0fc00c175bce056c971e00c3939362853d86d00bbf42da9c3bb9a200b9d762dee206a0900b13c585e57b289e0000000000000000000c50115470a7baa900c5097c82005a4980000000000000000000c12c0e592b0135a00c161f1e5762911c000000000000000003eb98022c1fca80e700bb71088052525cf00cfe00aa3bb9ad1400c7bab43f6f484e300cf384dacb195dd000c7148ca5e607c8f00cd5b9f7ec1bd33900c50f582cb88004900cb38533de7f109200c185f274e7ab02400c75cd7bd80bb96c00bd09a1ef5118b5200bd9774ee37cf4a800b16ca744bab948b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1259,96789,0xc10f411cc8b5227000000000000000000000000000000000000bd55ddff882939c000000000000000000000000000000000000b5d3cf704c1c19900c92df2f38adadeb00c3d08f4a4fcb5b600c784838ae43c0d400c31ecf28c055a3b00c5ad23ca459ab1c00c1167a0c00dc3ce00c38316f98a45ff200bd8ad319dee590900bfbf044b9b7270000b7dbec03bb6dd8f00b5f875566c83ff300ad2ec2094a2da6b000000000000000000000000000000000000c12302a8f0aaeee000000000000000000000000000000000000bd7912ad993ed66000000000000000000000000000000000000b74077f59ac69c200cd04ffa8935dffb00c3eba35810b9dcb00cb4fd2d3e61808700c3309fb6ebd516400c972f097aefa1f000c12a6619efa30e000c74e97b3e28d50f00bdaf06f88c6d04300c382646e7a7582f00b9162ba45648df900b9b40b2c9bfc78500ada99324a02cfae⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1434,97276,0xc916d870fb8963b00c10e987ef38184800c764ee6f2af903a00bf4ebb2c193d31f00c58754aa453393b00bd46c26fa6a8cdb00c35afcf7128f8fd00b9c8e2f91f8cd6d00bf7bf02e00aa3bf00b3fd949b4d2125f00b59ebee1f1470d000a986a77c3619758⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨839,118655,0xbb403c90a968fda00bb4d206c9c8634100bb5597ad694af3e00b728686f49c353000b75f8a0168ab6e800b77ef3b9c0217f13eadc632b03ba6b4800b11e04833ae5ced00b1850e4f1b8116a00c57efc31cdf029d00bfbd233e19d9ba100c391f6d40dff67200bdbeb233d7af35100c165ed20f3d166800bb5b5c366195dfe00bf01215287e236f00b792e2b6796ef3300b9c1d8d6ad8c8fe00b1c41dbd6caeafd00afdceda7472946100a5d1bce7870fee9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,115749,0xb74a787e2076b5000b756cb258194f520000000000000000000b3494a364cfa72a00b385d46533bfe830000000000000000000ab2d91b5ad133d600ad59275c5eb1cca00c16e77face76a8700bba61a2ec5eedf200bf8a4975be8104b00b9b30fd47684e6400bd6ae6a9717661100b75f67a7ac954d700bb12d7d79b6c5bf00b3ae443a9de7f1200b70da9b2556939000af01a9c49b4e99900abf5d0ca528e16400a1fafe2555b603e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨315,113910,0xb3672066b4505a7000000000000000000000000000000000000af8b8d8c5e37a6b000000000000000000000000000000000000a7c2ef65614984600bd6f5b7c974d1e800b7a726b6003796a00bb92485888294e500b5bcec43c048afd00b97b347e3ab3c1b00b3713a6fa42562000b7272da1b35b95a00afc7c4f96e1bc7700b329e940663468700a9d931aa93ee05e00a90f0c51e656bf9009dcfee956ae53f0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨346,113081,0xb9802749b1d51aa00b3b88f0742a7a9c00b7a7558e9ade6af00b1d200a48b4f3c200b5903a818af0a3800af8223c6af3068400b332f68f352224d00abc16c8483533b300af212d8c5d256a900a54fb8ada1e776200a3fa2def55e1fbb00995204a10cc5061⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,113862,0xab684af2de9ee1100ab75f4ec62c5cb700ab7eee4b086418900a74783ccab89ef700a78710f0c2f51ae00a7ab46e0034d1943e9d938590db9277400a11bc02b9b7464000a183acf43e8e6d400b5976c4f6f2b74800afce0e5efb05fd700b3bc18822f4ffd200ade1c2ca4a7bb5d00b19a710be6b252200ab850b79c7446aa00af2c5874d21f88200a7c2413e3d9329f00a9f404ec43011b400a1c3474d9b25adc009fb881bee7e03c20095ba0e65f03a4ef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,114919,0xa7742f2610803c900a781ba8362698a00000000000000000000a36129df59af45600a3a5d068e6139fd00000000000000000009b29e1ad0391ef1009d5b8454a03c32100b1a6fc2741f76b300abda4f8dd0af18200afc94d949f3b6ae00a9ead583e1f5d8000ada51f335cf532100a78b2f6326cc69300ab39a7944f40b7c00a3d3b4d264b253b00a723616681394e2009f03219af2f4927009d057c50d3755150091fdc822f5e0bce⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,115195,0xa38eaac66842d470000000000000000000000000000000000009fa243089b1568a00000000000000000000000000000000000097c98630c7fc78000adb62d5a517314e00a7e7d240169f44100abd9782d2dc0fad00a5f959b34e119f500a9b61dd44521db000a399e945e23cb5f00a74b17e709b2348009fe58418639036400a33f45b3519186c0099e0e3391c87ea500992074fece9fdfe008dda7e28a80cade⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115340,0xa9caaa8917d786700a3fae7183bb878b00a7eed7369ba54dc00a3061f8da2f982600a5c84647353ad48009fa64be5cb7d75c00a3537eeb3606fa5009bd93e3446d3dca009f355d4f07ee8560095581f849b16e57009504a6128b2090c008950404763d58fe⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116125,0x9b8a13433d15e49009b9861a8aad582d009ba1edc209eebe100976614b51d9393f0097a6a02c002d9190097cb1d3a4e6b158008ddc4c862777b9000913d5839111cf540091a0ae697c30e2200a5dc8d1bb562bbc00a106969383187cc00a3fcf96d2891b42009f0c0370c1b3cf300a1cc9ab23ecf686009ba84051232d918009f49b41dede8e400097e20ba091b8774009b0f1e5207f0a3f0091dfaf6483945e4008fbfebc9b15ee8d0085d3e64237ea8e8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116577,0x9796d579ef4a0690097a52faf66b86680000000000000000000938610a8d42473c0093cd5b58bdc00c200000000000000000008b55cec9417934c008d8f6c519c4243600a1e17170a686127009d08d77776c614300a1009d54e625053009b0e3476631496c009dd2d303b35030a0097af128ceaa19ea009b5817ddf33f9ee0093fc39d47af032000973f9d0e61ac07d008f1e2b6fc0a30d8008d149594374550e008318d3e726f9f94⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116074,0x93ac41e966a99900000000000000000000000000000000000008fc1b93d221c89b00000000000000000000000000000000000087afe7514d94d2f009de1f0bd7ec187700990932058feef95009d022f75184565500971071ce0ad6d320099dab210944b8320093b80d7c3d641bc009764f69f180095c009104354808979e6009357d42e2b71fe9008b003dbad972a4600878976146aed9a50077f996fc5e4826f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115689,0x99dfc5ca01654bd0095080d1b8e841f30099018c12dfa8ab100930fb5c4c2fd4aa0095d8ac8d69584ea008fb377ef36c91d200935d1216a32c849008be0302c91aedf6008f35791f857108a008502808b6ac095b007d9e85da230739f006f960e26993d59c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116607,0x8b6b9350d6a9bcb008b7fb5a70122180008b8b1c0df0d7f61008715a849ed1083a00876775f117a6a0000878fbbe9019029a007b4328dccc2d7c2007f8788a14f1e36100810bd3b2b32aae40095d95cf235a95d1009103a1b0620f4a00093f5882b74120fc008f066877b5045020091bdcc0ec35e908008b92e0982d356cf008f332c36722830b0087a92d4064d8dcc0089ba89f4513b1c50081366dac2dc24e50073a6d5517bf86c300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118201,0x87503e575a7bc7d0087616004bdaeee6000000000000000000081fd1a5b0550a2400834cb41fcd013ad000000000000000000075e6d5c5ec838b7007b93bcc1bd043c80091c089df8eafd48008be926fe2218f5b008fd456aa61a06320089e676df528ec3c008d9960db5081d7800876cba91e8e32bf008b194962507caf200837cdd931c0d04e0085be771baa1de71007d402e53b40e3900000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119205,0x833c70f474807790000000000000000000000000000000000007f091eef77965ae00000000000000000000000000000000000071f602541792fbe008d9d751be3296de0087c13cf2c5590b2008bac429ae1bc66b0085bb2e75306fe73008973c0858397e760083493a6a453b64e0085ff9fd70fbc6cb007f4f2ddcb87d6360081a84e190ad6a6f0077e2a8a14362eca0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119913,0x8977060aedd46520083966d4656e555c008781b77305b7ad700818d9ca1f8078c600854ab12b4638090007f21476f1737c6d0081b9cc0ca35078e007b0707db7d67efd007d4fd13f9e8db86006f2c11f6f4a649b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 130047748087820757884218203581123688981877766968146300851765293

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
