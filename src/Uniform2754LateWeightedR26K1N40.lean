import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,26⟩
def factors := Factors.ofNum 5109 9152 5740

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨396,65538,0xd5c5823492cb78f000000000000000000000000000000000000d726dbf27c35fde000000000000000000000000000000000000d754ece95036f1100d907d8ced0466aa00d50073a24cbba9300d9602a2542f6f9200d5566d7a94fd27200d9d561a3931433200d5c603ea70019c200db37ab2e36e00ba00d7287eca11d3d1f00db94d363d096ab700d7610cea7c5081300dba55410a8d009b00d123e75e757e252000000000000000000000000000000000000d7f5b5eb3bd855f000000000000000000000000000000000000d94607391966bf1000000000000000000000000000000000000d9783ef04b3847c00d741975719603e200d71bdfcb9405c6700d7ad3370f0889e500d77af2cd79419e000d91de746cd9295f00d7f646d468fad1400d97b27bcf1d4ea300d947db25f28d12000d9e91c3ec1ea5ee00d985cab19a7cd6c00d9da4c5568e521100d31370549241d64⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨618,65538,0xd95dbdd04cc6fe500d9211c0d568308200d97b54692fdc41000d936e5ecfb1ec0900d98a60825b62d1400d9397dc7904c5f700d979e97c2bea0e900d916363beea96d600d91c37997204a3100d716e530725c4bb00d368953374eeab900cf344df92aeeba3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨450,69568,0xd781b1d4a6c1a0500d7873dc35b7496d00d78ae2558993b3d00d5ba2a634795e0b00d5e181a781a924600d5f7ec1fe47e49600cf6b84ee41007a100d1f3e4f8258d09600d35047fd7b7bc0100dd3cd0a59d990f500d91498f4c17a5b200dd21ca927c83a9100d7f1979aff201d800dbe9cda30e4729b00d78d5db042b7ae300db6a87e7a9392b300d70312c6a90a84900d987ee70375e5e400d3851e4ba44e7fb00d3395881e3622b700c95efeff125125f00d78248c830caca300d787d4b6e57dc0a00d78b7949139cddb00d5bb095fdff8bf000d5e260a41a0c02a00d5f8cb1c7ce127b00cf6f4823bbaf50400d1f5c692e2e474800d35138cada2775a00db8ad6fe07b0e9400d914f8d92f94f4700db6a55f53f0397100d7f248bb7cb27fe00db332e9e328f6fe00d78df4a3ccc0d8100d9c8d9e876ee07300d7038244f53bf3a00d7ef9a0f9abd9cf00d3860f1902fa35400d170b1acda151c500c9651596af72e37⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨587,77226,0xd5624d77dd0613f00d567d1f7036c7820000000000000000000d35ede7632b29e700d37db7081d8e4e50000000000000000000cd05f7783703d0a00cf347656d19139700db86a8bbc655f1d00d74895557b241e100db3ff9fa5ba66d300d7072278ee241d700d9dc23d78f55acd00d56ba02df2dcba200d931d6ba849cd3f00d3920275ee359c800d7161fa3284eb1600cfc4fcfa603c31b00cde12098d8c17e200c595781be9adcb80000000000000000000d563661230226a100d568ec50270b7520000000000000000000d36016245a8a34900d37ef7a685513fd0000000000000000000cd0801f41e8c49a00cf35c5c097ac21700d9ea5b61c12691200d74984b6545a2a400d9934fb63e4331300d707e6f2a7ca88b00d92d0ea69dee29800d56cbbb77fe253700d784b1e6d3c287800d39348c0608473700d56302039862f0000cfc679c8dac95f500cd2b73240c655f200c56ec9e450d9868⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨545,82602,0xd3130dcbe76e110000000000000000000000000000000000000cff2617c26c2814000000000000000000000000000000000000c9ab6a2c147470f00d96e5229ba6913c00d52c6477c8f0b7400d9176b0eeaceb5600d3be1f2c791027b00d77da21e2fbc2d000d316f0d7f0a8cfd00d5b98cf30f2cfd600d10d3030cf65cf900d3580f3c497172400cbb6a4ec29cb19b00cb16ef25f5e798a00c1780145489f5a2000000000000000000000000000000000000d314353171af863000000000000000000000000000000000000cff4323b4984e42000000000000000000000000000000000000c9a7fd564ff6d0e00d7cdf6ab7ed035500d52dad092d620db00d7621127a953ffc00d3c005e1f92474500d5e559be79e489100d3181acc18d5ef800d51a77f41e15c7300d10e23b3653ad5700d1bb2b59ba622bb00cbb5736fe39b56e00c969820d3ade84700c15854193c5f8d8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨613,86802,0xd56c7808e167a3b00d1d1b953ab60fd200d508cbb77f091ff00d145e0d61c3fe2c00d35262fbc9b304a00cf756e233535ba300d165ed9a9dadfa700cd3894e0d5e663a00cddc88c6bf0257300c74b41fd1f982f500c563bf89f29f31f00bd105920412b8f0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨493,90660,0xcb9bf57d84cf7ce00cba92c54dfa185100cbb1da15bbfac2200c7f1dccd043b4d600c92521d992cc49300c93e513d16fc9884ebfccddecf16492400c3273d2febe7b0600c38dc83e498722500d38deeb6b55a6f500cf3a847d71744ac00d311a1174a92da800cda08fb7a47b91d00d145018f13981d500cbb7c3c02659d8f00cf352252141f35200c94e4c85346505600cb54a4241ec806300c3cc8a1bae6041d00c1d95e28ebc55eb00b95e984f261501800cb9f86a26f13cac00cbacbd79c9e5d2c00cbb56b3aa63f10000c7f84841c81293800c9285793f4b7ec200c94186f778e83b84ebfeeb459924ead200c32ce2b445eab8f00c3936dc2a38a2ac00d36d9878fc8c44f00cf3cc0b12ffc1c400d1fa04930c0ad4e00cda398f1364eb6c00d12e2e53693bda800cbbb54e5109e26b00cf22ac96d90cc2500c951823f9650a8600cb497fc7fcabb3a00c3d22fa008634a400c1c3baa88c6b47b00b96c6756a610d2a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨553,93657,0xc7d52bc52bfac1800c7e3bd134e225b00000000000000000000c522ada9927cfa900c5541ee4c5e50030000000000000000000bd6218c0f460ac000bf7db75817c8f1500cfe72e0fcea5c1c00cb7bf3c5531a01000cf442b71fbc478400c9e62997746ea5700cd741dd414229e800c7ede27ad0d212200cb5cb0de8bcd5c600c5751d69f44ff1e00c7a2d30708d89ca00c11488c3c6c7f5f00bf255d515e6faa200b5a5498d98daae70000000000000000000c7dd903da106cda00c7ec36a98f0df370000000000000000000c529c85f15b945100c55b7b7b23836520000000000000000000bd7f85bde6b321700bf8c311a04175e900cfc09f8608afece00cb81a2fb0a3f3a300cf2c7bcae14b7c100c9edbe4e1e0c6a000cd5a9dda8fc700a00c7f66a74008e22a00cb47af904284f9100c57ca3ce26ab15000c78ff492ff85b5e00c11c4de3d4b931f00bf18567605982d000b5b6ac5ad4b73d0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨615,95071,0xc50ef59abc16d74000000000000000000000000000000000000c16d87d42ec6a87000000000000000000000000000000000000bb1f81aca68840f00cd1978414f3bd6a00c7b44d2d667392100cb719b219bd968200c7139baf52ca68200c9a4105d62e268500c5158c775b858d300c789ede7584bdd500c19fd0bced2fbd000c3e3b87d6667a4e00bd13e6df4fee6d200bb4e3d20b3d28d900b1aecf90e65217a000000000000000000000000000000000000c51c88935a23c88000000000000000000000000000000000000c18598002c2fc7b000000000000000000000000000000000000bb51c498fe21d1000cfc730799e22c4f00c7c6d114df4418d00cf2adc702d04cb600c71fc3b14d48dc700cd53a93b82f512500c523348e561fa2c00cb3e875e106558000c1b86cbb178f22600c787222d65cdce600bd2e49143d8e4f400bf0e436d716740800b1fb944a1ec7a50⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1413,95663,0xcd014785640e6dd00c50834ff89bc61400cb4fa9995d9f8ee00c34cfa84388eb4700c97a073f98533c200c14eb60cf8c6c1700c75bcab3a39d03d00bde92c9cbe8f91d00c393ce92f49c30500b91db7baa9f92c400bb10cff4f79e51000af099276e39407b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨811,112760,0xbf2d98ec85fe02f00bf3916e834a39e900bf40a31e0fbd3c000bb2e09ab5cd08f200bb63d8be9bee55000bb8281982f871584eb323aec1966567100b5443a6babb1abe00b5b28c502996cfb00c92a4cb37a7e6b100c371ed105ca7e3f00c74a03443d0340e00c18831d337aac7e00c537ea97cb1346500bf45c784f85f89100c1de932dac191b300bb95f631743d7a600bdc4751caf76b5000b5f610961f899ea00b5366ded8e867a200ab5b0d1daa9c33a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,110641,0xbb44afbf7e2ebce00bb500b8844556010000000000000000000b75dc518d398c4400b799e105ccccb240000000000000000000af9030d5f18e12800b1989f89b2bad2300c52eb36e813168d00bf733b92a46c44400c355463f35454cc00bd91c01ce8488f000c14b1cd9c9875b000bb57f9db513ab5000bf09cf8ed8789ca00b7c1fe7c465a69a00bb18da71a2c626f00b3291b740b0754f00b159a5b6101e2be00a775188cd69edec⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,109253,0xb76ef19360c33fe000000000000000000000000000000000000b3b3ed8b832cc74000000000000000000000000000000000000ad316d20b00927400c13ef4ae2090e2700bb868c5fe7d7c6800bf6cc61f385113300b9ada1507e311bf00bd69233963460b700b7789236ddafe9e00bb29257a5bd3ea200b3f0e088e10756200b7428316564663a00af213628bbf9fd300ad7bdbd2c1719d800a36dcc3f0570fee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨359,108635,0xbd5cf2e9a11945700b7a90819401238d00bb9102530f0d64000b5d5b48ac6407a400b98dc4d8f1dcd5200b39aed4bcefdde200b742d2bddad825c00b1018f4787eda2d00b349cabafbbf5ea00a9d1486c9bbe5e500a97798873ac3a9b009f37d7a84741818⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,109393,0xaf9422e1195220700afa2ad659b80cc400afac3a3d708818c00ab943d7aad7c3e000abdd14cbb53525100ad034ae422042a74ea3437f51d8b93b400a59a8d27c86fe8f00a7154a9ff8ce33000b983137eb6342ba00b3d216c38d426e400b7b830faea9fd7a00b1fc33092598bc300b5abcc5a14c25a900afb2bbe52d6ac7500b34d9dcc5c426a700ad10760245fa16c00af35ee70c33f62600a7415da3a2fdf7300a570078ea14ff9e009b941835415358b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,110265,0xabb8d3c92037d4a00abc7b85d052cdaa0000000000000000000a7d118c8ead47ef00a9110c36a220b2e00000000000000000009feeb8876cfcded00a305b0a527088f100b5a5614ce54be0300aff5f09c439723f00b3dc1e565e3a93500af102b221caaf5200b1ce5966b595b4700abd21c307b4ce8c00af702ad0d27929d00a92c14f5ad55b8900ab7b0597c97173000a37da3dca94ab3200a1c01a588684cde0097e0b9b5ea77351⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,110359,0xa7f2d4ab1648ce9000000000000000000000000000000000000a52132b65591c2d0000000000000000000000000000000000009d86ae36c7cfdfe00b1cc1856eab7fa100ad1026d28ef52a300b10437024a95bc800ab27f944985108400adfcb75a11f1c3b00a7ffb127869525b00ab9b1b3c632f97900a54a1ae2227bfbc00a7b32676ec25e8f009f765e4bc462dae009f01afff7597eeb0093dc262dacf4cbe⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110418,0xadfd3d8d555893a00a92b0f340886a5a00ad1fbb123505b3800a744dbfa7d5f36300ab1853ca1b0575600a516f2325d8c36e00a7bdf475aea505b00a15616632734ca500a3bdec6e089f2cd009b2d8e33bfecaa40099ed6a885605d5e008f7bfdceb3ff73b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111141,0xa11510dce82ba1100a11e840aea576dc00a124d27b47c4bee009d1644e5f68d73c009d44ed04092e7b0009d5f4d45aec5b680093cdb57de76f8270097212bdebbc8a92009778385fa2ef34b00ab17e61a2f4a43000a547ddb6e5e5fa100a939410e7d4132400a35fb4db94341b400a72bdca748874ff00a128ff9d13eb56600a3cc9a5723b0aca009d6fe0bcb0f5e35009fa7ffe83a2ccc90097af6e37af935d30095d03852f83ad27008d0d9f326d270a0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111537,0x9d25f2395bfcc59009d2fcd28aa8c130000000000000000000099325b7f97408900099675f72c5666ae00000000000000000008ff93648c8de792009349b806859c87f00a7259c41380590700a156dd6743210d300a5477b48af4e1b9009f6ef3ccdb762f700a33a11bb899fee5009d3694741268b84009fed643cc98f11f00998a2f0429625f5009bf31789c8e2c460093e3409cec6e94700916be96d862376d0083380115a69e1d3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111338,0x993951d4f695a84000000000000000000000000000000000000955cc91e37a0d040000000000000000000000000000000000008d09c163e7f63f800a32d879c067489f009d5ff360f8f182b00a151319b5264b03009b7a217e527c0c3009f452ab4cd84fb3009941a29038f4043009d01a436f3ddd3700959222e255231ea0099049eb61549d5a008f882813dd9c2b60087e90c3671f7e9f007b2ef2837a47405⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111416,0x9f35fc0babc4837009969b1cbb80d311009d59a8c2e33f81f009782da27d9f539a009b49ddc41fdc683009542d1395b1be660097f8c5f19d48dd600916ebafd8f1b9c30093c3965f1b88c2d008936362b7d6975f007f2a113064a391f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112958,0x910b12db339b72b009119ffd1aef23eb0091227342b7f0144008b8ca87cabfea06008d04cdd9f1075cb008d238fcde95ca5f007f7f4f76c30e03a0083d4bb25d9dfcc8008540d7144822ceb009b379a19cabec5d009569738391141b40099547dd0c36edb00093788f4b5d78aa100973729929a84c5b0091283562c3ad4670093b3114d03d7de1008d36fe304311f7b008f27f8a7bf4bcb7008573f6a161bec0e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115307,0x8bded2ab40e5287008bf8183e43501f000000000000000000008753b6fc58549dd0087c8caebf0e0b0f00000000000000000007b20b9c4184835b007fe3573f681ddde00972742afd2151b400915376cad04cdd600953b57f7be94645008f58a30aaa47958009317e5d291bab9e008d046ba15d56252008f7fa4421686e340089087423944f7ce008b1dd8088532ba400817f8e9a029102e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117053,0x87b080034337d100000000000000000000000000000000000008351f66d0ec1f090000000000000000000000000000000000007729b990fbe3c3200930b35396fa5bce008d313424ee8f0690091190e34706eb22008b30d979c405cc1008deac04a47ee7f90087c30ea08cd6932008b4da9144a106960083b8b76ddc778040087069a24733c478007d20e952f045e0f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118292,0x8dd557307b4ffb300890acd5c4bec8ee008be7e98fa4f06c9008706f699e57b2910089a2a7a3217dbdc00837ae90cf2d2850008713ce99accacdb007f4789ccb67a865008196b0bebc4a14f007363ec59ce2a34a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5341349241375986332808289909527159945681893282829804160671477637

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
