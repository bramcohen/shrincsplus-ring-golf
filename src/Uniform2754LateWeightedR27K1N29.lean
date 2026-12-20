import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,27⟩
def factors := Factors.ofNum 5476 10506 6188

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨688,65538,0xd5be28b41358ebe00d5bee71787c50570000000000000000000d71fc05dc25d78f00d7225469c7543210000000000000000000d73a88d8f0d3aee00d74e58ae6d99f1e00d904088200f179a00d3f98a0681d064d00d95b1418558bb2e00d551833e839289b00d9ce8cdb072f9e800d5bf68cd64fb28900db32fe5567c0ed300d723f7415cf206200db8e11a43fd327900d75a78af99b382000db9a21351a70cdc00cf9769313674f170000000000000000000d91c195a52125e700d91c936fc831cfc0000000000000000000d96e45a29cc555e00d971942046e30020000000000000000000d98f90626a5878900d9a8f8dce4ed7c600d76bd5345c7c5ea00d7421958830269800d7e59561d7e844700d7adf96cbe7d12400d9436c4b175d61400d91ce69c8e530eb00d9acb5739398be800d973ad4761f3f9400db14026d017a9b700d9b885a865cc05100db086687a434ff600d1b625ab192b497⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨855,65538,0xd712db0329edf56000000000000000000000000000000000000d5dd7f8d99dadcc000000000000000000000000000000000000d3822c5ce17fabe00db1602ff7e6dfa800d5fec643afb25c500db2cbeb983ba56900d7124a5a79dc88600db3759e09bef1e000d713c56650aeb7e00db27c97a94601af00d5e5be44a23155a00d9b51049b581d6900d3d3d1b2412d99500d3ac183aa8f533900cb5b2810002ca6f000000000000000000000000000000000000d95e0252701431b000000000000000000000000000000000000d92fc78bc1bf7e2000000000000000000000000000000000000d5e7e5e141c7ede00d989bf82b200c8c00d9457006457ae3000d9aa94a2a29f2a500d95d6fb785df95000d9ba679687a411100d95f2eeab8b747200d9a57ea18732d7100d9351102cfb031200d9372129c0808ab00d7284d9d278656300d3202e2134a755600cdac85d309e7454⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨544,69814,0xd986d02530e0d3b00d9303320b51333d00d9653a25983912900d9104dd3f4e81fa00d92ce12eb703d2d00d7aed0a59080fd900d7ba0e8159fa0a200d71228572fa219600d5ccc2113b55dd500d3519a11d42ae4200cf00cdef11aa7f300c90cbcb50ea4d8f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨430,77954,0xd56226b22de56b800d569c609468437000d56ec79ee494f9200d33878e13167f2e00d35f3d61aee2c7e00d375543a34cb0ac38cb3255d9c70d76500cf0a92fed08637d00cf7314cc16c1bd500dba1351dc3acae800d75dbdc296ba6f900db515835d1c3b1000d713d5aa575ec7c00d9eaba9f2635d4100d57230c16d3da7f00d92e259f16536e100d3835896f8dbbf100d5f7a4622ec6fa000cfb30a58bbeb29e00cd5f665c79d481b00c50ab925b92f80200d5632d016c2e37600d56acc5884cd02d00d56fcdee22ddc4f00d339ba53cbe5f4500d3607ed44960c9400d37695accf490c238cb3fd6fa4304e4900cf0c994f7afe42d00cf751b1cc139c8600db2cc6c5144f28700d75e968b393ed8200d9e8a1eea99c55c00d7148768e45182500d964d180a1c128f00d5733710ab8673d00d7ba518afb8332000d3849a099359c0900d5743b5b56ccba700cfb510a9666334d00cbf122f873ee8d400c50dfb0ce930b7e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨662,83728,0xd3040a07f1853f400d3099685b6c2d160000000000000000000cfac765c50b53a600cfdf5fd1162a8f90000000000000000000c7c3802a16f986c00cb3b02d6c7637a800d9722cabe7bf9a000d52e015e99e96da00d91610eb706b85f00d3b907801eb20c100d7746e2937ea5e100d30d6ea22834eb900d5a64643995e93200d1008d0cbe2197300d346fdb363b783d00cbe32cf219d33e900c98583dda60044d00c125245f88d8c570000000000000000000d305a01ca99e39400d30b2fa2dde73df0000000000000000000cfafce3492eff2800cfe2d16e9f578a20000000000000000000c7d4f78d421ba0b00cb3f25c5621ec3400d90c337fd53d57400d52f92c26ec5eb400d794f789d5bb79f00d3bb6dbe1533ca800d71032ea165e59800d30f09d04a015d900d536801b09e700700d1024e08b557dfd00d1e484defbff44000cbe7b195b55958200c920517cf01706f00c127a1e96a2bb80⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨704,87406,0xcf5f436a9886ca2000000000000000000000000000000000000cd1939d1b9fdcdb000000000000000000000000000000000000c568dc4699b1cdd00d716eae79d5ca2700d1bf7a190e9810800d590a8be0d9c17100d137954d4796cfa00d3fcb1e16e0192500cf65907fb6b991900d30e51747fda1d300cd36668c60275c300cf79a90ab23e81d00c7adc60151aad8600c5ab0862f8afb5b00bd02d86ddb67ae7000000000000000000000000000000000000cf62a08ceeaa305000000000000000000000000000000000000cd1c7dadfd6cbd7000000000000000000000000000000000000c5760345a780f2500d59563afcc11bf100d1c330ebd5f26b900d524bd6b372488100d13a4b71445193d00d375189025c34ca00cf68f53c4e9177900d18f21e81b4dd1800cd39c96df7b528b00cf195a5a99cb04d00c7b4e9c1593273900c53fe2ef7054d1e00bd0713a556a1d01⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,90292,0xd31339b464d32ab00cf2eb004f5c87f800d17f7e16680b5a000cd95087c355192400cfd0e212963f17d00cbb433b50399ff000cdcced214ab32b000c94ea2a6e75500e00cb16f1ea2733fd700c31e167a34c180400c127aeed2c843dc00b75e50c0ef8dbf8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨654,93318,0xc7b8df71b92355f00c7c84eec9706a5300c7d27224a7f386700c3e4b4fbe48406900c521ac49f7db37200c53ca290afaba3100bb5517929a9e46600bde62c6deaef12200bf4ba5b436f768900cfd8c8e58560a1500cb714f4e416144800cf3af333876d33900c9d8548b62f8f0d00cd66a7a66afb53400c7d95a3f9eca1ea00cb423e2c500a2c400c54dbe808ed31f300c73df33db8cf1e600bf81d8d8163b78a00bd4283b0e5012c300b3c03f75f63b62100c7bc9b675acaa6200c7cc0ae238adf5600c7d62e1a499ad6a00c3eb1150c247cb500c524da7466bd19900c53fd0bb1e8d85738bb71d0130683b0a00bdefa0beaae4a8700bf505fdc96f233b00cfdfbfcdf554d5200cb73c83cdedc29700cf41c903c0624a700c9db9d78516502300cd709d533cb838500c7dd163540716ed00cb4f582d43c97b400c550ecaafdb501900c756951d8d33b2f00bf869300763643c00bd55f457b0b55d000b3cc035d4ab4049⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨595,95938,0xc3d1e968a9977da00c3e1fed01fdd7b90000000000000000000c1047e17b3bdcc600c1377ce1c1d01990000000000000000000b7fda3b8cf5346400bb2b439d3e3374600cd0a02a368fa03400c79acfdcd1e448600cb58808cd7e501400c5fdcfe9b47fd5800c97ca055452931d00c3ed362654df57f00c751dd678aed6e700c15994efbc91b8300c36ff8583af2bd400bbbd0247a67622400b98a0ff89e6ddb900b1049ea6bc6c8090000000000000000000c3e3156b75eb8d700c3f340ee2f4cd690000000000000000000c112bd509aadca600c145fd604e668120000000000000000038b94b4c5a63eca2800bb459bbff0e8baf00cfda27d3e60e24100c7a6f1d25c28b1200cf3308518649b0d00c706c8b879c2a9900cd533a44feeb7ef00c3fe8754025bf9200cb2d1dfacfe92b900c1683ed9a0ed21800c747f2ad624966800bbd83e8a7f13eab00bd5f33cbebf298c00b12a78fd77cd6d4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1306,97241,0xbff529c2c5d339b000000000000000000000000000000000000bd3409d45b78478000000000000000000000000000000000000b58afbcf5b9518b00c91cc4bd17f53a100c3b547daebb83bf00c76c5e02ee47b5000c30c37ecaa13fb100c58f07a3cb03d3c00c101724128602c500c3634c412b1564f00bd65e709ac2884900bf9123c56d52ec100b79f68a9eef461000b59fd44f86bb06200abe924e0ccf9041000000000000000000000000000000000000c10c42aa4a94f19000000000000000000000000000000000000bd530d1c86635d6000000000000000000000000000000000000b710633b5aedb5400cbfb976e4dc44c300c3cdcca58053e4c00cb44bca94cad18500c31c4a769d0ce9800c963a127126721300c113470f34f2df300c73ca76df48dc9500bd85d2ba5a16c2e00c36582896c36ef600b7e4179fc939fbe00b9729a10006b9ea00ad55637154d2801⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1512,97785,0xc90a78698a3dc1200bff2e4ada6d19ae00c752ffbc718ce0000bf325c20ac4f71800c570474ccc28def00bd275ae974d144900c34233c0d10280a00b993e9f6f2c3d9600bf58e0a530df96500b3ac3588986e7ca00b5594bbfab8671400a92f3ccb0dd2776⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨888,121375,0xbb2d1df19bf6e4600bb399a9bdf8139a00bb41ce164ae0f5a00b70aa90c4fd8b8a00b73db3ffdae688900b75ac95ebad4b1f38ad6f9e913dea28900afe3abc294c7e7300b14a7161e95c8ff00c587e079bb3bfd600bfbc2d21901d9cf00c391ad9ef15b6d400bdb2b23c8435c4c00c15bcd3ef0cad3600bb476472907c0c800bde36fa6f929e0000b76d3def6c34aaf00b99378a8aa820b300b180abdfeec8cf000af7ce4485648e5f00a56583c1e215521⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,118128,0xb72f1d6bc1de44a00b73ad785051a9c80000000000000000000b3210a8247cee1b00b35877fd355eb880000000000000000000a9e21e1465e0e1200ad1fa1ce16b4fe100c16bfa9beaca01f00bb98d5160ce0ebe00bf7f49c4ea1dc3100b99bdf33c17faea00bd57dedb1f19e8600b7430a5d740015300b9f95e7cc43170900b37d830276854da00b5db99c0ff55c6200adb131a38e14dde00ab8ad01026d8ea900a181d78e400bcc5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨307,116097,0xb3421b1aebf4ce1000000000000000000000000000000000000af54f7adc95281b000000000000000000000000000000000000a76509ce4dddb1a00bd62cb69f0cc32c00b78ee0aa7ffc79700bb7ccd9e7f994c500b59a90fb939f21600b95e8903f6b9be200b34b8a34c3d9cab00b7096569cca216e00af8b77570d96d3400b3024194742c5a800a985c72f94f0b4800a7a51bc38b28c3d009d5ab86254d5f60⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨337,115129,0xb969a7e7f53ae1500b3951602b9f5c7900b787142b56771f000b1a4009a5ae045900b5699b9b93c021300af5336a174176ba00b30e2d468012e3500ab7d4955db55b3f00adeb54e7f9c5a4800a507b900eb9d11800a381bbe1616a96f0097d8c67694de713⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,115831,0xab35453b8ad327100ab41461c01a2a8600ab49284978c55f800a70e842ec13745400a7446ebfceb435f00a76327436e0e958389d2d9a1659a95e3009fb8111a0a9730800a12dabaddfa2dd100b576b3206a2ebd600af9f45dd039162900b391151e3c7e08400ada8b7f40a065b800b16abd1700df25800ab4e87420477ecd00af0267b128bbd5f00a776a5cd546511900a99bce641734aa400a15fa21ea28ad60009f42deb5e674b7900953b81d166affb8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,116848,0xa738bb7504be29600a7447699b00c5780000000000000000000a31cb6a842c71c900a3565dfcb780cf8000000000000000000099b8f37156c655b009d0a4f30100b2a900b17c4eaa22080b900aba103ae80a2b9400af93f6068c6f39000a9a7805644681f700ad6c2c8056a104600a74ca815951fa2400ab082eb976771dc00a37ced92ba2882f00a5d78340fb1f7d4009d8fe59f948d706009b7e5ab19135f130091693c95e8b72b6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,117096,0xa3481daf47bd6d00000000000000000000000000000000000009f4b41338b8fefd000000000000000000000000000000000000974fe5ded799fd500ad8121fa67778c700a7a389606fd265100ab98f84bef245ed00a5aaa03b4c28cc900a97295ca13f673700a351b3fd572598800a711002aa99e10c009f8321a00cc301800a1fc3432d54f5f400996cd25af5bdf470097a03e2342739eb008d4a9bcc756cde6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117205,0xa98a1c043d336fe00a3aa6cf5940372a00a7a2046b5cffeef00a1b11b009142da000a579abb89acc5c5009f54aec8c18881e00a3122fc79132c63009b713584498aab2009de348d0e9b8e220093f5615df43939f00937250c8acb45660087c119c3beb173e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117968,0x9b36f674e03e106009b42810d4afbdfb009b4a34cce35ab7d009710d1c2bade0840097432cd6e3a9b9d00975fa46ec059af8008d4fff4f15c5862008fc8dfb2dfae74f00912ccd7b61859bc00a590d6bd42b8c11009fb086debb99f3000a3a4fffbf7c8aa8009db1a5d1620c59200a175618be577ab1009b4f4e8dcc95128009f04a5714da2fc60097718854a4a050d00999c1889746840700915ab3477f4b624008f34438c3fc34da008536b4c917bd6bc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118401,0x973346646ea1a9a00973eb2b6e7fc17500000000000000000009315e994712ee1000934d086c13469b7000000000000000000089556905015830a008bf615d088b134f00a18749757309884009ba4e41a3ddfdc6009f99a098dc9330f0099a51990cf3eaa3009d6c2acc64b09c3009746921a0cc1341009b0483240582dc500937148f6d1cd87c0095cadc1032a4367008d78835cebb9bc50089b9ceda389b9560079fbfd538466c33⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118164,0x9334908df90b5550000000000000000000000000000000000008f2e009f65f1961000000000000000000000000000000000000855f5d4c0bc015a009d786ddb73820ce009794be202b20bf3009b8b4142b275822009596c0ae19e8417009961d4f93d3a92600933db532776fd880097007a046674dd6008f63866d1bb29770091cd0d2e4bd82f2008927dc20591fed9007fb564bcd682984007182a4b280fb0ef⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118089,0x996b6cd63d49ee3009386db0369ec87000977d4878ce1fb36009188062b6cee56c00955317adc2f710a008f2dea8cb7d94990091de140ec4ad93c008b341bd9f399892008d824fc44c322270081993effc9533e7007598d1e4609be6500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119412,0x89daea1399418560089f6d5382ad5239008b0351fa391f04400853f52cfadb34780085a84ce3cf9a30a0085dbfb80af5fd720077f9ae7a706aab3007d352fb0b597297007da7448dca457f80095596ffc89e5eea008f71b94622c5c600093643db660246ec008d6a7430b004cdc009130aacef15b61d008b08b4a8beb44f7008d8a77b7919fec60085fca1f769373d80087e0d62c34f6fe7007deab6482d955fb0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121521,0x859a8ce41ecc2b10085b18ae398e37ca00000000000000000008104920331453d2008165c4c79af199e0000000000000000000737ce699f19db6800793ed2c00e40b7d0091385b941f68301008b4bc608d1bd2af008f3bf283cdecd4300893e33012ace128008d07a50d7fde6370085c0c41e2daa29b0089504f418612a6a0081a19eba675d8270083c19a9b833af030079fa01c5c6578d00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123117,0x81667f3c29280a10000000000000000000000000000000000007bf42c4b7e58a6b0000000000000000000000000000000000006f88c5e2c145cec008d0fb1b1a15497000871eee2779ca88a008b0f2b4c702fc9200850f4483408c6580087bde7b3422c80a008176ef23ba2f61e00851a621bb2f5b06007d4e4261a65a085007f9216322eeb8ae00757d255795909530000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124332,0x87cc17ee62d6f780081e3c9557a99a690085c623f81286def007fc3917ba30132800836f2a0a841fc74007d2fdf5866d4511007fc310f3164a6e30077db736cc750042007b31cd87170db75006bd58d147eb13f60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 248114309633152796508424647932150873375130365824261009197306954

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
