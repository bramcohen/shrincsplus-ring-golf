import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,27⟩
def factors := Factors.ofNum 5351 10066 6042

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53c237305be85d00d53c237305be85d00d53c237305be85d00d73c237305be85d00d73c237305be85d00d73c237305be85d00d93c237305be85d00d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨580,65538,0xd5bff5bc021cf6e00d5c0b41f76891080000000000000000000d720fb35c386f7a00d7238f41c87db0c0000000000000000000d73c4d9d858097700d7501d730246da900d90513973ea2b1700d3fb8d4d83a714600d95c77fcba2d3cc00d552dad867a696800d9d06a0b8cdbdca00d5c135d553bf33a00db344399cf1256a00d72532195e1b84d00db8fe30185ede8a00d75c3d742e606ab00db9d13a667da18100cfc5d352c7e2ae10000000000000000000d9111634a0fdfe400d9118b2d2b5d0850000000000000000000d9602647c0a570b00d9635151c57eda90000000000000000000d9809c7c458d02500d998f48d08ae60200d75dfe71f0b13b400d735990e679469e00d7d31c44ff19c5f00d79d49045cab23e00d937208b382305f00d911dade2f2d73100d99c75100e1701900d96553f9cc4699700db09ab183a8899700d9a7daa0796e89400d9fe9ad3dfaad6000d1d4783634ffec7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨734,65538,0xd715b1ca75b1aa9000000000000000000000000000000000000d5e3b3bb6590d6d000000000000000000000000000000000000d38e91cd2ac166b00db187354797ab2e00d701a3f586e189700db2f80f1f54e95400d714d67d7e91df800db3a7422cec34e400d7169d160ada90000db2b3fc8183f34e00d5ebfa749fb67b000d9bca2e80ac231700d3e08c7c58ed6d000d3e2ff7cdf4559300cb9938eff01895d000000000000000000000000000000000000d9528c63530a9aa000000000000000000000000000000000000d92697ad8a1482c000000000000000000000000000000000000d5e1d7d3c6c3b6800d97c8f7f5e759f900d93a50e19edcee300d99c73b1f26e68d00d951a69b6daee5d00d9ac145dbd0e35b00d953ad826282aaf00d9988833214323000d92bad6106d5f2f00d92f367d93ed99200d72349b5d3f7d7800d337afa90bcc17000cde32c9fe73509b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨520,69741,0xd97c02b4ef3220a00d927c9536d6a57400d95bd9ad5f8514900d909391722fa57600d925b327915cb4100d7a4f87e712085b00d7b17fdfca307d300d70dcc50c69078a00d5c90b949ccf65a00d354f43ef3789d700cf20c2c73e7ddba00c9332e5e268dd9d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨388,77789,0xd55ef664f9dea6b00d566692540d15b500d56b4d71f1a93a800d339deac74d42e000d360055cd9a681700d375c249f3163633ecb4c0a3223b711900cf122f858f6ac7b00cf7bbafa657076200db996815b8cc46400d757747f5c7677500db4beab30a6d2b200d70fb3b7d6f3f1200d9e4dae54c4277d00d56ea2a0df349d400d92ca394f964ba000d3838d976a226e800d5fca6a19053c1800cfbc531c3c3349000cd8b18873dbc9e400c527b0c39eaefcb00d55fdad8589b6a800d5674d989f8e1f200d56c31e55065fe400d33af7cf73c1b9200d3611e7fd8940c900d376db6cf203c163ecb580771b80328b00cf13fba087bd51800cf7d87155dc2ffe00db1abfc46447bf900d758317a0dd7fec00d9cc894b866202d00d7104e714a1d0d200d951ae56996f21e00d56f87143df161100d7a579a28b8f81e00d384a6ba690ff9b00d567cdb8f290d3800cfbe1f373485d2c00cd0b77123b10bf600c52af12207ba0b8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨619,83489,0xd3055c37c2e8a1200d30ad6c3f95dbd20000000000000000000cfb487268796e0700cfe72404a301c9c0000000000000000000c7eed22f6377a3c00cb48e55c1e192ba00d96fa01409af2ba00d52c3eb97b866c100d91518d6780093c00d3b8282d67fe23500d774ff23ee3bcdc00d30ea24745e5c7300d5aa0c39264c50400d10453f55f2611600d34e1c004d5328900cbf3aa83580d59400c9b093516a75ba700c148006410735710000000000000000000d306bdc7c5d732000d30c3af8328521a0000000000000000000cfb76820fe8123300cfea1b890ced66d0000000000000000000c7fd2a13f3bf6c600cb4c50d656c03e300d7fe4b4b24e6a7900d52d9e6a4fc54c900d7828c443417cfd00d3ba41270e1798a00d7051b2135b2ae400d310084831e2e3700d52c0352aef965a00d105d6de47ada6600d1d9f2426e868f300cbf76cb9770f51e00c9338ca07ad7c3400c1494e0a0a70360⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨659,87135,0xcf65a2cd7a7e221000000000000000000000000000000000000cd21f01cf40d64f000000000000000000000000000000000000c58eb567d99af7d00d7189263b4f302400d1c2ab16a1d366500d5947d9b11c4f0b00d13b131da9dd50400d502176034f7dc100cf6bee15d30d5c500d314460df57128700cd3f35dec7de25800cf86ce96279746800c7c62f8aceb18d300c5e006fe5218ebc00bd27b23dd3a8dd9000000000000000000000000000000000000cf6889c7fc1556f000000000000000000000000000000000000cd24b17e70b996f000000000000000000000000000000000000c599082ad48eb9d00d586a0c1428114600d1c5ebfe961538500d51b1485b27d62c00d13d6ff273cf44f00d36a9be0887df2c00cf6edbaef48efc400d186ab1965a104f00cd4212169321fe800cf16bd2ad4cdbe900c7cbd605b03504a00c5591abd5589ad200bd2a72210702e1e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨721,90009,0xd30c974a80b3c0500cf343a50d20840200d17797dfcdde75100cd9e106e6c6735400cfc9b51ea9fc52c00cbc0dc3868a0cfc00cdc969e5dfcc6b700c95c8c4c237256f00cb1952e83ef2e0400c33b283d62b21f000c145c548779333700b7a0ef5e4e4944b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,93017,0xc7ccd3f0ef4e56e00c7dcb617101cceb00c7e7249ed33a83d00c502b896630c2e900c5340205f10d3d600c5501744168af823ebb898aa2c00385b00bf0f8522072e78900bf711445bfac08b00cfe6dd3be1608e100cb7ccd1a6b5db8300cf459605abd1f0200c9e9359c461cc0300cd750210e34c55c00c7ee4008eac88bd00cb528f5eb09b9b800c561e94d379751400c75712a858bfe4300bfacc944057cf3600bd7c4013a420aa800b50ce966cd71fbe00c7d0c4c9159c0fd00c7e0a6ef366a87a00c7eb1576f9883cc00c5061b3adb2886200c53764aa692995200c55379e88ea74fd3ebba954c6196842e00bf14c6c360d166700bf7655e7194ef6b00cfdf09879f72d1100cb7f6763e6043b800cf42863b676651b00c9ecaaccc12d4d900cd73a7053642c9a00c7f230e1111644d00cb5571a6b41e91d00c5654bf1afb3a8f00c7658706158cc8d00bfb20ae55f1fe1400bd866d2a3e8432c00b513f1cda977706⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨563,95569,0xc3ef6ecc6fca30d00c500130a67530990000000000000000000c11c55f6878bdff00c151f4a3a0f8bb60000000000000000000b92b0c42faac46000bb530b9e7e2350d00cd15b27d646b3e400c7ad8a7e2089e4e00cb695426fb1dcf600c70bfe9a61a9d5e00c992329a3ed04de00c505e6d00686d5900c7695dbe5cd537a00c175c981bae714200c393a3ec83c2ff600bbf44d94b7f201800b9d7c9c87cf870600b13ca66d67778170000000000000000000c5011d2cdc15b2500c509847b36f40320000000000000000000c12c1d17984828e00c162013f5ab6a6a000000000000000003eb98072244460aee00bb712ab8505237100cfe01260e5e9a6000c7babe03f7ed2cc00cf38534551bf5c800c714935ed8fdd5f00cd5ba6cd639b7db00c50f60334b4057500cb385b8fb3ae2d200c18602343b7e14800c75ce609484465600bd09b52c2e62e5300bd97cde2d4459ef00b16d0e24a1a53eb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1259,96788,0xc10f4d9cc705110000000000000000000000000000000000000bd55f6114c57711000000000000000000000000000000000000b5d446c75203da900c92dfc41ae14e8e00c3d09e63a5e7e9100c78490d98ece06c00c31ed9a9dd151a900c5ad35095d7f65e00c11686ac03a05ed00c3832a7be9bcd3f00bd8aec2e1acbc6c00bfbf254a3bc6ad700b7dc284f583858500b5f90a203cf20e200ad2f3596a679a00000000000000000000000000000000000000c12314074525e6e000000000000000000000000000000000000bd79341e3a05fd9000000000000000000000000000000000000b740cbf79f4578f00cd0507b3a5c102d00c3ebb8bedb86e3c00cb4fde548d7805d00c330ae6edda01d000c972ff80005946d00c12a779fd2eb38d00c74ea890eba1c0200bdaf2998cf8964d00c38280f3927b53a00b916564ca33961f00b9b48bc8adae1a400adaa0accad4e23a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1431,97274,0xc916e7ca7fcd4e500c10eade163f227200c765044e64f908b00bf4ed8a1f22528900c58770c9b177dd900bd46e56ccb821d300c35b1c5754a8c1b00b9c927555b035a200bf7c23e9848cd5400b3fe3c9411f765b00b59f80760feb96300a987cf167c40d4a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨837,118646,0xbb407241bdb87f800bb4d577f08b256d00bb55cfa7e649b9700b728b8edf9eae2600b75fe2bfcc25e8c00b77f512b5b7319b3eadc75c77d4bda9c00b11e923bdb1a14c00b185bdfe94ae22c00c57f0e379188d9a00bfbd4d053523f5500c392137c3002a3200bdbee808a4f70c600c166128c8b6d7fc00bb5b94cef969ea600bf0149a0b5ed99d00b793432399a2d0f00b9c253e36055fd100b1c4e2363789c6100afde528e02c2e5900a5d3e8ce063d42e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,115733,0xb74ad4b47f973f000b757292087377ae0000000000000000000b349dcb345b22f700b38672d6e27ad8a0000000000000000000ab2f2ed95af63a500ad5a346faf56f2f00c16e9760f1071d100bba65aebd851da300bf8a7bf47786a4900b9b366a8cdbd73900bd6b29989b3b43900b75fc6dd005dda900bb1320a3126bcf000b3aeea8fe85a0d000b70e199708cfd7300af0250d2f8faf9e00abf8f64308ab5f800a1ff44ddb4a1b8d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨308,113885,0xb367cacfee9c5c0000000000000000000000000000000000000af8caa6c13e33e2000000000000000000000000000000000000a7c6ad2555020a500bd6f9ae5b7a220a00b7a79c59e6f091f00bb92a9664a1916f00b5bd89116a1434200b97bb236970ed1f00b371e70098b05d500b727b48b1eacd3a00afc8f1e25f0186d00b32ab6cc0354bce00a9db7e015893a9500a91215bb631771c009dd795ab4d71bd8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,113041,0xb980ae4a3f27d2600b3b9757882a298c00b7a81ae881cdf4900b1d32eb3768597000b59133473fa7e4400af836ce5c91643500b333fc2323abb8e00abc3a1858697f5400af22b3d08843b9c00a553f99c003c5cd00a502be9119493af00995d4cbd894bb39⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,113788,0xab6ab912c463fbb00ab786eb1bd3ff8800ab816fb6856a62800a74b384697aef6800a78b154fd272ca200a7af78c4fe10b473e9da3b140ad10dd700a122415a14fee7000a18b7f38d28dd8600b598878e68d169e00afcfe038609639800b3bdad7d0040a8700ade41c4f57e179f00b19c6695b4981eb00ab87921b54bbe6800af2e5e4f21a9fb900a7c69006611376700a9f9ec5c4d1ffee00a1cbe7dee4c2e88009fccae8b349116c0095d70d0eb7f1332⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,114779,0xa7784170aaa13e100a785dfa25828f530000000000000000000a3678af3984b10300a3acb2d31c83b8c00000000000000000009b39d2558ad848b009d67100b9d8634400b1a8b9fcf36466600abdd450484ba89e00afcbdf76757a26d00a9eeb6b522c130200ada85e49d1b16d500a78f61881ede6e000ab3d123601604c900a3daec3c953b31800a7287a4b43258d8009f0a4293aa968e6009d15d50cab68c14009312cf9ebb135e3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨256,114972,0xa39510c1acca7d10000000000000000000000000000000000009fac9659484ca9100000000000000000000000000000000000097e5fd44e2c6b2300adb8f27ac1274b200a7ec6573714145c00abdd8ba593ce27d00a5ff5d9ab34e86600a9bb3e328bcbb8600a3a06727d2b3eb300a7507457f296790009ff08758d51018300a34719be2510ac80099f4a830e2a29f800993568aa7d9442a008f037829c026be8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115025,0xa9ceffa4b23686900a500e1969a2c1a000a7f515d5c3d3e8b00a30a9636c921e7000a5cff7fdc99ae64009fafc1d5195bebc00a35b5192ad662bc009be899b50c71917009f401ec730f11ad00956fb70b0a0a58e00951c1605f25b0dc00897a004416d9625⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115728,0x9b8ba7a3eed8e82009b9a4815c3677d5009ba40af06a9bf9d009763d86e1ec96e90097a67c1af98e01b0097cc284ad4b2576008d46b4ef076bddf0091258a0e8028a8e00918fafa6e38fe1400a5dc3b810ccd61700a107209910b6a6800a3fdbd922ff3e70009f0d28d8d63e57e00a1ce39986baab17009baa81c232b0528009f4b6a59b25f4840097e3d531e52d845009b0f29ec707d9c30091d302613bc7fd3008f13493f6906a82007fa6305559d6175⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116413,0x97841bcc07f90fe0097929ed25c1ea4c00000000000000000009361e8e91fbd4480093aa755880d7c09000000000000000000087fa2df8ec61403008d267302079672200a1d1edde1575ca7009d0072c67294ddd009ff00c98d360733009b051e1b006d632009dc111efe51384e00979c9ee7b36e0d7009b474501486e7d00093da2f315a3fd1800972351fd29bcbc8008dd6f81b1c8e93c00855cf3a656d59a600773937b26db6c15⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116504,0x93859a0354cc93e0000000000000000000000000000000000008f7b7b3b65cb98100000000000000000000000000000000000083f37b2ffb6980a009dc49e0feb45ec60097f20eb78fe44c6009be1db0cccb5d0e0095fb71413d08d2e0099b4ff72ca3fae00093912f021f4a5db00973f8b7be8b2b4f008fc15b9d35802a700931cbfc7dc614b70089569018f49bb65007b440cec4cef17100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116819,0x99b6164efa1c8a70093e181cef242c2a0097d02cd6e58743d0091e75acd4dd1d0800959f9ee7d547756008f78b53b2df1b2f00932471777cb2540008b795d632f9559d008dc8359a226d7220081223e794e1763e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118595,0x8b1f8b24fb61118008b30f5f92b7a649008b3ad293a18da59008567392576d9c4c0085e7cbeb785cfde0087138c3d6dce538007766a33d26f9d6f007bb68f5a7b618f8007d2c303eb22f11300959d3ebdecdbaad008fc33e35d34112e0093ac54df483d823008dbbd4bc776543a00916dce6fd5cd8eb008b418aca4a9bbd2008dd0e4555aa32be0087278adec334b360087f7f385cbd4015007d5c0561e495e4c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121283,0x85dadba893f67e30085f716fec686aba000000000000000000081064a84edb494700817aac00e8effe30000000000000000000730e241e1592d8a0077c43ab651d9efd00916e5a683fa156f008b8c21ed7fe065e008f723a29c6e10c200897a6dc6a908566008d316f79084f7d9008704e30cdc152df008977e413d3354ff0081c24ae4a8976c20083b35820eadb8e2007966de5002f5dd60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123602,0x81862a5ce1b9f590000000000000000000000000000000000007bc9a77cee207830000000000000000000000000000000000006f168fa0bbdd214008d33f4b14036c4f00874a34e69d06b91008b30ec9abceeac200853451b0106e7410087ea23a62ef32fd008199d40478717ca0085266819a40968f007d46fc6fcbaf924007f69db6038fa75c00750e509d435749a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125602,0x87f0263d6d1c8960083081860c2165dd0085e26522317f533007fe2d43839c968400837948454be84d6007d33c957454815e007fb222c1a1d11f600779ae239211e0ca007b04e8a2bd57872006b4d0369faa47f70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1938072652312408325584610760580777066527478823064485955839058778

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
