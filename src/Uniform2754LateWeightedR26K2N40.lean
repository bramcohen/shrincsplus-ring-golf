import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,26⟩
def factors := Factors.ofNum 5109 9152 5740

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨396,65538,0xd5c582342990dcf000000000000000000000000000000000000d726dbf2342989d000000000000000000000000000000000000d754ece8ed9f29d00d907d8ce99b6d1600d50073a214b0cb700d9602a24f82843e00d5566d7a48333fb00d9d561a32c6d67900d5c603ea06c700100db37ab2df07c4ce00d7287ec9c9c75df00db94d3637020f1c00d7610cea19b8b9f00dba5541024b935000d123e75a3edea88000000000000000000000000000000000000d7f5b5eac648dbb000000000000000000000000000000000000d9460738c8e8d57000000000000000000000000000000000000d9783eefdd12b7400d7419756d6dc66f00d71bdfcb5569a2b00d7ad3370955b69e00d77af2cd23780d700d91de7468f04f1e00d7f646d3f36b57000d97b27bc9c0b59a00d947db25a20f28600d9e91c3e4c5ae4a00d985cab12c5746400d9da4c54c7e94dd00d313704fdd3ba90⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨618,65538,0xd95dbdce5ab7a9700d9211c0bdbd9cf200d97b5466fe69aef00d936e5eb52832ff00d98a607ff28d23000d9397dc5c3441c800d979e979a69a0dd00d916363a176498a00d91c3797132e3cf00d716e52d3650a7d00d36895272c69e3d00cf344de7f0fe428⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨450,69568,0xd781b1cce0a089500d7873dbb8d2b4ae00d78ae24db5eeee800d5ba2a57372d18600d5e1819b2e9c6e400d5f7ec136b790f700cf6b84bf42abb9500d1f3e4dcf5d649200d35047eee34c93700dd3cd0a097cb94200d91498f02b85ab100dd21ca8d9ef36b000d7f197923a42ebb00dbe9cd9a18d45c800d78d5da86b6c88800db6a87e010dd1e200d70312c0607bc2600d987ee655a7da7100d3851e3c6f3f76200d339585e4e626bc00c95efef4b2f31ad00d78248c041da4a900d787d4aeee650c200d78b79411728afc00d5bb095392ddfd000d5e260978a4d52e00d5f8cb0fc729f4300cf6f47f3b2ca28300d1f5c6772de580900d35138bbff542f200db8ad6f7c88e36a00d914f8d47fda9f700db6a55ef2e6c4b000d7f248b2881f01a00db332e9898e014100d78df49bcca649c00d9c8d9deec74b9300d703823e8e5434b00d7ef9a01dfde2a100d3860f098b4711e00d170b17ffbd257d00c965158bf8fefde⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨587,77226,0xd5624d656a2737b00d567d1e477fc8810000000000000000000d35ede5dcdc717500d37db6ef269bf240000000000000000000cd05f72e566363c00cf34762c870a11b00db86a8ac077a76700d7489547a8e738e00db3ff9ec9a41ceb00d707226d116226e00d9dc23c10e09e9a00d56ba01b569e98d00d931d6a9eaaa2c800d392025c9960d6000d7161f8fc58b50e00cfc4fccc6483c9d00cde120166e50fcb00c5957801c9febae0000000000000000000d56365ff4dfe4c800d568ec3d2bdd7770000000000000000000d360160b800088900d37ef78d1651e700000000000000000000cd0801a9c06ee3e00cf35c595f9dfb0400d9ea5b4e0bc481d00d74984a8211b48000d9934fa4f8de6e200d707e6e67c1b98600d92d0e98703d13c00d56cbba47393d8100d784b1d1c9bd4d000d39348a6921774400d56301eacb0d6fd00cfc6799a7f3bb2800cd2b7318d6b00f100c56ec91377a2e74⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨545,82602,0xd3130da4046f05f000000000000000000000000000000000000cff2611c5b1ff66000000000000000000000000000000000000c9ab690fb8b708300d96e5200bc3661b00d52c64549a96f5000d9176aed990656900d3be1ef483fd4c500d77da1ec0def0d500d316f0afe39460a00d5b98cb021acc6600d10d3000164f7f300d3580ef7307a82000cbb6a450fb57a7b00cb16ef0d9acabf800c17801090cf6264000000000000000000000000000000000000d31435086c37bb8000000000000000000000000000000000000cff431d853cbad5000000000000000000000000000000000000c9a7fc20de6b38000d7cdf677f0a436000d52dace4f0fb46500d76210fd997fd4a00d3c005a865f6dc600d5e5597ee9c7a4d00d3181aa2e8505e600d51a77c9613013100d10e2381133bb2800d1bb2b00542a15c00cbb572c8074402000c96981ed9ada8ab00c15851c580a9170⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨613,86802,0xd56c77a0fdfb33e00d1d1b8c4429758e00d508cb66a1f5e0400d145e0698adda4e00d35262882bcbc0200cf756d90e1c0c9b00d165ed0902c7a2200cd38943a85cced700cddc87b0386e4d900c74b4012902aa9f00c563bf34eeed7d800bd105879bdd8ede⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨493,90660,0xcb9bf3dd190ab4a00cba92aaf4651db000cbb1d86cbc1705d00c7f1d9a14ae89b800c925202c319c86800c93e4f824f631904ebfccdc2e5f25f1900c327399abdf56fe00c38dc41140579b900d38deda1cbbac8d00cf3a8397da4be3a00d311a048206b72800cda08e692e2938200d1450074b765d5c00cbb7c214d55796500cf3521032e712b700c94e4ac1ebfa58000cb54a1d76e2948500c3cc8591b53867500c1d95c9b646e00c00b95e96d99502c7000cb9f84e4075115500cbacbbb634983bb00cbb56973aa5d66700c7f844dedda470e00c92855cafafa71300c941852118c103c4ebfeeb269a0881c600c32cdeea6f6fdb800c3936960f1d207400d36d977b950736c00cf3cbfb91f8105d00d1fa031633c557900cda39789802645b00d12e2d4e9e6807600cbbb531bc39df6f00cf22ab5f082355100c9518060b55842c00cb497d9c1f1574e00c3d22ae166b2d3000c1c3b927a1e4e9e00b96c65d8a3afb82⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨553,93658,0xc7d527946dfcf7900c7e3b8d6f5424a60000000000000000000c522a9a71e97acb00c5541ab218171e10000000000000000000bd620c55aae035800bf7dae0b0b4c4c300cfe72b1066ecbea00cb7bf151100177700cf4429441ad946a00c9e6261f56316f500cd741af43bb08cf00c7edde3679b3e3e00cb5cad93a722d0300c5751917cf97f1200c7a2cd71c8544f700c114837122c41b000bf255b67174b73a00b5a52ae34cd16c70000000000000000000c7dd8b9e25a877600c7ec31fdc74b9c80000000000000000000c529c3fa89e7c9a00c55b76e4276af5d0000000000000000000bd7f8343fb9266800bf8c26fad9507ff00cfc09cc66e681a700cb81a03dc56c5b000cf2c79c8ff3dca500c9edba745523d1800cd5a9b3182dc79900c7f665bfc19e89000cb47ac7e0c6e43500c57c9f164c42d5f00c78fef4c29e975300c11c48232af671600bf18549523f144600b5b68c5a31c5750⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨616,95072,0xc50ef08660faf67000000000000000000000000000000000000c16d7de52a94cb2000000000000000000000000000000000000bb1f6c295f401e700cd197487dab820500c7b44718332511500cb7195c5e8e7d8b00c71397737429a8200c9a40967d77ef3600c51587583f03e7f00c789e604cc5f85500c19fc67711306c500c3e3aafb40cfb4000bd13d9c96144f9d00bb4e17801474bba00b1ae6431dd017b1000000000000000000000000000000000000c51c82095f97776000000000000000000000000000000000000c1858b606cbbf99000000000000000000000000000000000000bb51ae53fc86da400cfc72a73b3b5c4300c7c6c90e34e087400cf2ad81b075378400c71fbe2e0d7944900cd53a39af73fa6c00c5232df89799dcf00cb3e80fde1413cb00c1b85fbdec2770100c78717412967f2900bd2e38d0e5085d000bf0e2500908a63c00b1fb1687a80c4f2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1413,95664,0xcd0141b34e63f5b00c5082ce2821a03600cb4fa13aefda4b600c34cef41351986f00c979fc599435b2600c14ea87906d55ec00c75bbe3db4cb6c800bde91128386f46c00c393b8f0380ff4b00b91d97ab682fdea00bb1093ec367851000af09673fa4427cb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨811,112762,0xbf2d84d38afb81a00bf390257e1660e400bf408e3f5aaade900bb2deb44d2dafad00bb63b752efc656600bb825e73fe00fb54eb32389312aa42a700b544035c2decd5f00b5b248dfb9d920600c92a4268a45e4c700c371dcfa707bee700c749f5a95ad33a800c1881dc78b72f6200c537da915bff70900bf45b270dc95c2c00c1de72aacfa71f000bb95d1f5b8c7f6200bdc445aec79af6e00b5f5c592440fdf900b5363e877ce28ad00ab5aa93b4ce0441⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,110644,0xbb448b663ed742300bb4fe68a83788130000000000000000000b75d8b75f697e2000b799a2ef44c4bbd0000000000000000000af8f933e308d67f00b19831bb7ca2e0b00c52e9ff888c67d700bf731fa433c21ba00c3552ca296ba29000bd919cfd182ffc600c14afeb93f9c55900bb57d46b7d098fe00bf09b106c3d425200b7c1bd763779d7100bb18ad393ad556f00b328d860a6964f900b1590237f1a376100a7741d7afbb2dcc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨323,109259,0xb76eac329df5392000000000000000000000000000000000000b3b378b7c7992f0000000000000000000000000000000000000ad30a18a648a5f200c13ed14d55aab1e00bb8658fba17f90500bf6c971b78eab0900b9ad60280873bda00bd68eb543214ca700b7784c02273995100bb28ec38631d6be00b3f065944b6aaf500b7422ce33fb506400af20b771fa72ac500ad7a764a6d3f54a00a36be0f89ea6a31⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨363,108645,0xbd5caeb6de9b31b00b7a8a4015e7031c00bb90a6eb9b03cd400b5d534ee986696600b98d57525d88e8c00b39a62f3b61a31600b74261f48bb342f00b101161ce0d74ec00b34920d19d4cf4b00a9cf5bc010d302b00a974e7583dbd480009f34a84ebce76ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,109414,0xaf931312fb406ab00afa198b2410035900afab2252ff1746100ab92915edecd21800abdb466b70a233400ad0259f0c8e79d44ea33f765a362734200a5975ed5a77c3a400a713673588eee8e00b9828818243608300b3d149b9580c0e400b7b775b8c3e473d00b1fb2e11312ff7100b5aaec09226c84700afb1a1c9f80678600b34cb80cb983b4400ad0f7edd037936e00af34983775f6cdc00a73f4b8df50889700a56ad4fc4a98832009b8bb695e860fea⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,110305,0xabb6f7f30fbe83000abc5d45fc76dc810000000000000000000a7ce11b9918fa8300a90f6c17d6ebba600000000000000000009fe66b3c2b129f800a302b4f8a0bab8100b5a4797cdee425900aff4952bf09801f00b3dae02f9df5bad00af0f4ab300c3f7800b1ccd552d33fe4a00abd0329045be7bd00af6e9473da3ae2f00a92a6211aef7bfa00ab78961d2fb306200a37a0565c2a872400a1b73f1a8495dcd0097d4a8d675ef319⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,110425,0xa7efc6829b71fde000000000000000000000000000000000000a51ea161201c72c0000000000000000000000000000000000009d7ee0f860bdb9200b1caa0ed8c8a3d400ad0f0fff1cdb71100b10333aadb6445700ab268e92170bd3a00adfa3c219db8d7600a7fc9842c3d162300ab9881784d1efaa00a547614f270511c00a7af3881855909d009f710d5bf96ba33009df7404539fdbc90093cd9adc5ec38fb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,110512,0xadfaece3e456e8b00a9295e1ec14a67c00ad1e23bebaa8f7c00a742ab07f4f792e00ab16660755d3ba700a514956c2e82bee00a7b9fef3f94caf600a15217190425e4700a3b841854c10423009b26d51ae3ace660099ded144d2947fb008f6d4d96af201d1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111261,0xa111c94cd05769c00a11b27fde01dc2500a12168c206cbeaf009d11a748e88831a009d3fc3d66c6dde5009d59d531fa7d63e0093bfced4465685a009719d293d7de29400976eee42376d75000ab160273700ba2800a54541c35a5ff5900a936bf080d4718800a35c69ba15eafec00a728ee5544e8b2900a1258cd5df6de4400a3c6db6a0e73f36009d6a371377e0e20009fa04dbcd1551980097a4e8fecb442ee0095bfa5ae6887b4a008d02b27262f468d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,111683,0x9d2a8396b2113ab009d3443d0af2b5c10000000000000000000993ca519f741ecf009970efd51c62ea000000000000000000009151acd246fe72b00936f75f808d3ff400a7287e72171f6cb00a15a530ff89600d00a54ad0f66ef379e009f72dd29260b9d800a33dbce74d212bc009d3af8e04d66d7a009ff4d4894692ace009993468860f1241009d00b1d229b6928009502b43c0f1fd7d00931e10ad0cbd17600893f3b7d7b548ca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111177,0x9949a61c7f71ec2000000000000000000000000000000000000957bf8fd3a551650000000000000000000000000000000000008db8017ec0caeea00a338447070385dd009d6ce25efada17c00a15e304ff25a930009b896a75756d58f009f53c21676113e0009951fd6be225b64009d108e7eb8b64950095b149e34787a3600991e62131dd4d47008fe16a25b1782e8008daeafb02f44709007f6e692ac44f1bb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110865,0x9f456d603a1d56200997c41ee4acaa62009d6d66b9700bfc000979a3ac853caee4009b6140acc5e66ae00955cd9131db74be00991567e21c727f40091a0d5822f8810900950a4c88aae804a008b09d2acc01084100851a049ee1a3db500775b3e5d2b73fce⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111883,0x912f9de0db07d7000913fbef2af81ceb009148e0d732ded8d008bf674afb7ebda3008d423d092f9504e008d6532bf43e9e0100814eb2a43d4addd00859337f487efd25008713b5cb1bc92a3009b4f0f6cf05c48b009585f9fcaea346a009972b428ef5b2db00939c89b2a7e433100975a7580ed1100e00914f19d54e915580093fababdc4d7912008d7b48be58cb059008f8ebb3d506e06000873f84a078c59e9007b56fcb7f2f091800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113596,0x8d21f6ae0b60e80008d300294e1d68b1000000000000000000087de793e8d6c6ab008933ee5a1d42d2500000000000000000007bf83798acb7f4900819fc9515923591009749b3cc57dae0e00917d3f8d2c916d2009566d1ecc7aa119008f8c0527a246733009348f7b478dbcb5008d395342569935a008fde4363773667900895e47175c5a904008b9bc960e3b63d40083499ae9e3289310000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114693,0x8918dccbb99abc000000000000000000000000000000000000083fe29a30373b340000000000000000000000000000000000007903f76c70f943300933a57c57c71b92008d69fb84150dd11009152f7258a30cc2008b74829e7ff9147008f34292d45fa43600892399bdf50a200008bbf9fe855b6d8b00853d7ac5ff0fbcc00878e1ac1075446b007df11026da3d86f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115476,0x8f262049e339836008951b4189243ae2008d3a986aedb2a3400875834726e9d348008b19f9edec6254900850751c20ebf2c200878c3381f571904007ffff152eab5c8500833e733cc0d60e3007536c8b2f5a73680000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1578095146504551634232144996340531272907803589011215587709872853

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
