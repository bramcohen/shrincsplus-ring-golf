import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,67,28⟩
def factors := Factors.ofNum 4263 5128 4421

private def p28 : Recipe := ⟨0,65537,0xcf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨37,65538,0xd713e1c674ebfd700d7149824e05fccd00d7150feb2e7d6e800d7532d902a3966b00d758df1756a18f800d75c1d921c81ae400d72fa16cf4ac4d400d75d8f04be73a1f00d7767c77225128700d94ec1c00627a6700d54480b3bc8637600d9b942c7e5aa86400d5ab5e7c5a3486600db2086ab894ac8a00d715618534696a700db7404188208d7b00d75e2c90351d0e200dbcc2669502fd5400d785bdf6c4ddd4e00dbbb8bb8961330f00d1b6be86f5ec31a00d7107ea65bc927f00d7113504c73cf7500d711accb155a98f00d74ebc8f5a31ab400d7546e168699d4000d757ac914c79f2c00d729e9b3b4c59db00d757d74b7e8cf2600d770c4bde26a78e00d5c97d903bdf8ef00d540ae61269099e00d72d947fd305bd100d5a6430ee7c0e2500d78a61ea519a4c000d711fe651b4694f00d7fc1d8330557ad00d759bb8f651552b00d93838abc240dc900d780063d84f725500d918f961170135e00d17da0e6dc38f54⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨59,65538,0xd75367535af870a00d7551105c14d0e50000000000000000000d7216337965777800d7292294497650f0000000000000000000d3a5afbd00c3f3800d5172f90735f5f400db61678302b3e9100d743643db1162ce00db7a1822d28fc6800d757778d959ee9400db83bcc405161bd00d75633cf7a41a5300db6f93fb3c6946c00d72e1a80f935cd100db19335fe3f030300d5463222bab8f5b00d71ea6fe5b53f9800cf78996d5d641b50000000000000000000d7492b5f1f31acb00d74ad00e2e1c0c30000000000000000000d715d50b4401ed400d71d7d9e1a862930000000000000000000d3720ac823dea4100d3f8f751fd291d400d7e8f9d4626637500d73b4280648658500d905f6ddf913a1300d74e500dca7dc7100d90d19b0af10aea00d74bef6d92164bb00d7ff83e32cc411000d7226714d4a63ca00d786c6a510b4e0b00d52af444dea53e700d37dcd267de46a700cd7fb64baf1c380⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,69870,0xd5d08a223e76dfe000000000000000000000000000000000000d535c44d39a1b21000000000000000000000000000000000000d19a199e84be41a00db6bf3384cb4d5c00d73dee0c589d75a00db4e39a8707423800d71f894881534b300db1e0f8e60b219e00d5d38b229a0f7aa00d9b59a597c8b0b200d53fe8b4f3705f400d902b0bff3a0d2700d3077a44fc9237a00d3bb0aa9971d82f00cb755bc41689a6f000000000000000000000000000000000000d5af8f79e273750000000000000000000000000000000000000d514da5bfe20350000000000000000000000000000000000000d12b3866759a95700d7fc4b67255604f00d72e5ca602259e300d7d42c0b797bd4000d70f5e1ea30285f00d791caec9f2187000d5b27ad7e2f1ec200d73470d6517608700d51eab56874402900d56c8e73bdde20200d19a36d7c21c86e00d128d956913faac00c995ab13804fd72⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,77185,0xd74d1e5bc03452d00d56cbd1c38afdb800d7169fc7766cc6700d5248bae6cfeef600d5abbaedd59c99a00d39580c9c2d5d6100d521a4b46c935f000d1c0a6c49d8fd3500d323f4b89bcf1fd00cde2acd8e5f19ab00cd4cfd49b2b377300c5b59dd1d9c17ec⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨386,82583,0xd12f7905337ce9100d136a5b6536bbed00d13b5bffb8b748c00cdf9297a2682b7600cf1c4d53daa660a00cf2e60540ff62cd00c778e89b1fb4f9400c9cfbf47b81cf2b00cb3294d3a93650d00d7a1b08b45d4c7f00d35670c0405a78a00d73e99c5305f31900d1fc747028dec1000d5b309caa9c1db000d13e91d57e9d4c500d3f77009043352c00cf39d87508f5bf700d19041e7f6ab69400cb604d99a9ccd5c00cb16cd633641b1e00c1bca905c69c83900d12d4bd739c9fb700d134788859b8d1300d1392ed1bf045b200cdf44887faa93c000cf19dcdac4b9a2f00cf2befdafa096f100c76a67cd994b93400c9c87ee0f4e83fc00cb2ef4a0479bf7600d52721914233ce100d3544cb2823e28400d3c46ac29a05bbd00d1f93bbffe1bf4f00d33613ab6305a6b00d13c64a784ea5eb00d16941362c8807300cf3767fbf30901d00cf2215dfb0ba80a00cb5cad6648327c400c77cca252897c1100c1ab7ae9f2dd32e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨443,86257,0xcdbc80fcca251d500cdc64237bb088470000000000000000000cb700a6315f91a800cb997350063d33f0000000000000000000c544ecba02ff60300c740d77311fbadd00d5526f02f27a1e800d110d37c312936700d3ee4f8351958aa00cf833bb5f711cd900d3424b98a974b7700cdcd0652dce2c3800d167577c40768fd00cbb4e3e34b2979800cf1b06d9ac000e000c7c0d7c6931555800c74506caf7f9e7900bf16fbbc3c52ab80000000000000000000cdb53dc7474422900cdbef21fba0a2940000000000000000000cb6793c3dfcdd6e00cb90caa05a2aa7d0000000000000000000c5299769b676cd800c7320ee41cdb66b00d1dfb68e2bd430100d10d344156dc2c100d16017ad17042dd00cf7dced9a17589600cfccb218e64bc3e00cdc5ad739e3615600cf0243c7f8f77cf00cbac1b6ec1517d400cb99746df58db9000c7b1603e3bbd74400c3c58e5ffcc32fd00bdd1eee008e0268⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,88371,0xcb3ad3a3e0169aa000000000000000000000000000000000000c908a36316ad395000000000000000000000000000000000000c31dbfe17ecc86b00d1f5a37faf8e2cf00cd90a6d79830ac400d165c9f01b0821e00cd156fa25b625c200cfc63bd46d506b500cb40440a6c14d5f00cdeac2e4af0eae200c920dd72644177f00cb6e7eabe4314f600c3ef121c9bf7edc00c3960e3e167e63a00bb2fe6e52a256fc000000000000000000000000000000000000cb31a2f8c27f3a6000000000000000000000000000000000000c7fba1136f7b1a9000000000000000000000000000000000000c1f7c585688ae7d00cf641c0ce1f2df600cd87a332c3ff3eb00cdfe97275baed1200cd0ea241cd7ca2a00cd453378e4cb6f200cb37022ad527c6900cb615b5d922010000c915c183ab03e9800c909b0be98ef1d800c3c95ee31fa1aaa00c11ca008c85f08a00b9e32193fbd27a0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,90060,0xcbf3eb0511432e400cb0d0babd7b3fe500cb5f718f7ad512b00c96adf978216b4300c9b33ba1244cdc400c7904536adba0b500c7c41f21e03690200c54855bcb0a8d1f00c536e49641ebc9e00bf99d038fb1cba400bd534eb60d50ec700b5a99ae07ebb908⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92082,0xc3c50992c04f0a200c3d3338e0583e1200c3dc80fee7dc1cd00c1216e5de65525500c14fdc166ac1a3700c16a5068bb4332884b9577a8b6c01b0f00bb8ade3ce85f71500bd04dd4797c017200cbbe9b8f8974d7c00c75ea6740a2acc600cb2f08d92fdfd3d00c5cab21ec40df8300c9651b18f73629d00c3e2d7749b7d53300c7570f0149fe91300c17b19e1aad0f3c00c3984a6a5793d7800bd2baf2b4d763dd00bb78d687c3c2c4000b33f1c17890922300c3ceb0ef9ceef5300c3dcdaeae223cc200c3e6285bc47c07d00c12a2b5e040371300c1589916886fef500c1730d68d8f17e584b98b2757f49c32c00bb9c3afbb3581b400bd0d8ba6fd3c6c100cdd0536b7340e2900c764f6176e2bd0800cd3b0e8b0dae0d000c5d30e688e10ab500cb7345f42cc4e7f00c3ec7ed1781d3e200c964ab31af1612800c183d6e1c87f3fa00c5a87d1e1f9d4d100bd345d8ab2f292e00bd87c9ca969ef6000b35960addc2c031⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93651,0xc1121eeb372748300c11a0f8a776ad930000000000000000000bd71507697a042500bda77d502ab31000000000000000000000b7274739b5f095d00b916eedb82b08f200c913b28e124bbe900c3adef680142ddf00c770419b9e8a31700c314c5fe1608aac00c5ac77b4f679dc000c11f96b72b8adfb00c39eec87f64dd3000bdcb9195307d42800c10e29cd2db76cc00b983b7d387a489700b90a6d0197d9aa300afa0824925e50640000000000000000000c11ee604093424500c126f3367f4fcc00000000000000000000bd89b4d5c8ce8f300bdc09506c1cab580000000000000000000b766f3d5694043e00b936c4598e7a57500cb1ea29b85358fc00c3be3d3d746dc8a00c97eddb5f30c5cd00c31fca2e0c8e64900c7bd7754bc6121800c12c8ddb0135e3300c5af629a3b2b59900bde51b1981ac57500c318e1a5b98fbbc00b9a530417d9b16000bb14fee4b007e4e00b10805903a3296d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨706,94046,0xbd54af88c95e5f6000000000000000000000000000000000000b9f4f4e1aa22202000000000000000000000000000000000000b5009b5f4d82a1c00c54ce27d575bf7400c103198ad6b573b00c3bba3efad8e9c000bf4d4df0af6454b00c302c3ebcdc161600bd5c28938d8805500bffb083b14b316400bb1751e53c6932b00bd521850e9e4b8600b5b092f79a29de800b54f3ef93647fad00abd724ac54c0339000000000000000000000000000000000000bd6f5abded27bee000000000000000000000000000000000000bb15344ad3a4b98000000000000000000000000000000000000b5455f3afc3f26b00c75a1759a05b35600c11341cec2a9ed800c5cd3da8a7c94c600bf639e61b4a7bb200c50d0801a0a315700bd7712abbe7339a00c30792e3565ea8900bb32eaf63d36ca000bf5f8217dfac33700b5fb56509ac1e2600b75c8bd0c95745d00ad43aaf17dfb7b3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨789,94027,0xc3a1b6272aefbaa00bd560cb42f18db100c31658d4f3b2c8300bbbb62e0c2c0ad600c14421bde4c8c8900b9d4982645fa52300bf3a1dff1a5661c00b77796dc783978f00bb91e29c595218700b31611ee2cff66c00b387b1d049795e400a96312c0f4013aa⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨478,98905,0xb733fee2168e6d100b73d57ad64c695500b7437b3232a2aff00b38b88e7f560aaf00b3c51085957749000b3e5d81dc789ab584ad23a8262cc789c00af22e3ee4657ced00af7c7a7c050be3c00bf889733ff85e0400bb0cc7c83a063f800bdf170831beccbc00b948d062458950c00bd13b51d7238f9800b747a9dc7dda0c000b9fd06f703c539d00b3faa51f0d382c400b73826066c7d3f500afb34e9f47969c500af5a7b22fa2ec6800a709412429946ba⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨324,99769,0xb38bff1cb1fea0000b396af43bd6ab330000000000000000000b10d1f4294ef7fa00b1302a6174c954c0000000000000000000a9cfff48860b63400ab9d3da21adb17800bbf909a13236a5c00b7548fcaee0b04f00bb3dc3bc43d533500b59e6c7ff96e32a00b9602a8fc9bade000b39e1f75c1f7ffc00b74b03295f44f5500b147750157036e300b3b2bd28f7502b400ad1c9403854570800abcfc46f16e095300a34e9b5d69daebc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,99890,0xb105658283c04ca000000000000000000000000000000000000ad7bf25e7a5fe4e000000000000000000000000000000000000a78eb726dabfefe00b945adb301d607800b3b3954392a279900b799efdedd9c2de00b3097006ef2dd5100b5c8050e7f0c72200b10aa38b6e2a1a700b3af15759c9ea7300ada2cc19f0f812300b11aaf0edb89bd500a9437863d0c2b8b00a925a23c0009a9f009f7e7faee1c5b62⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100230,0xb5a99160cd8c50500b1199f928f4d10000b50a9efd6545e6400af5566d8f50cf1000b326079a555f66600ad5295eb80bb9a700b10fdcd8918282900a9fb125c19ba55500ad50334a955952000a54c60b0888bb3900a55545c77758191009b8ae856011dc07⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,101478,0xa9880a2f788a8e000a99405601561a6f00a99be3d1632672e00a5e0d5434ff6fc500a71444a093d72bf00a728b21fc131b8d849f448a9ad6281b500a14d20c97b1c1ab00a1b40497ea5d85900b3162100dadafd600ad6a43057ee980800b1573bb8ef807ba00abaf74e6b33a7e600af71d7bb1378d2000a9a1403e81aac0400ad49ea7664527ee00a735a8933f08a9100a97fdfd075697d100a1f2fcc62e4070c00a196c77b0af0d43009927294d47a12e1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨294,102475,0xa5f0fa19f89b0c200a5fe9d1172f759f0000000000000000000a34398897464d5000a36ec92c3deeeca00000000000000000009d10824d59d8cdb009de02b5f30ef4b400af613f0c6dd692000a9c6b9405b86e9800adb06e1b5eafb7800a90ce9ff26a442f00abd0e4c9042e1ff00a7040d6764491de00a9a5fa0fd11b98e00a38b81ad90f659400a709979af37d08e009f498713a9bac34009f1a161592980d200958476da14e9601⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,102634,0xa344aaae52acf4b0000000000000000000000000000000000009fc822c0c3e1d6900000000000000000000000000000000000099da236de2a684b00abc194abe98abe200a71f219de39e00c00ab133d170fdd74d00a5542f2e7d2ba2200a929491557a08b600a34b4a4715b280d00a7106aac89cfbff009ff79b385d547f000a35a387edec15c3009b7be7524c8f374009b6849a384525f30091c50f5257fcd0d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102851,0xa92235b5784bbb100a36f3895a3991ea00a76257589b80c0d00a1b1aa31725ef9200a57c8fa59b46df2009fa2a44d4f32ef200a356dacd6b7550f009d319a810aeddfc009f9ed45babf636500978e1378d6a3c1d0097a81e3cbf3f610008db8492844330c5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103570,0x9be9709b00bcaf9009bf79f4e696cf7f009d008b20727c7f200992d54bf676ccf30099570303ca7c8ca00996e93232794a6500918f4f7242f871c0093ad02b504aa19b00950ff5f8335523300a572755bbd582d4009fd374ab287718400a3c0149380958e6009f10d15d3a34dcf00a1d9f7fb913cd88009d03ad670ac186b009fa00dcd041e28b00997d62087599ceb009be1a299c7c3b9800953466d7745e00d0093dced2f4cde8d1008b4b1af714ce903⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103846,0x993836f508bbfcf0099406ee3d18d0cf0000000000000000000959ac1a32da1d910095ce23cb80e739200000000000000000008f58c91b6a33de500913967b5784f27500a1cca644211a963009d224e90c6ef1e600a116722a3df4578009b533af58493336009f28765d679aaa7009946109a179e305009d0b5023535b3370095efc40857e9e120099512c56d9dc5f50091a3063a83b322000915065327b851be0087bf554f15cad26⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103300,0x958a6a1403624000000000000000000000000000000000000009313348c00ea41d0000000000000000000000000000000000008bec26ca10f4e8c009f18178d46581510099613d2f87ece9e009d544e52332506e00979f60e89a3e027009b6d335ceea7002009592579a797180300994c94296563a8d00932fc989e35ae600095a259609c9f5fc008db92d494021e57008d29957eb2f81bc007fdc8c92c07efae⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103226,0x9b4ae41744256870095a0f2b420a482f00999157be0717e390093e8c80fc5af3290097aac4e3898b0440091d127d2e57c2f9009579582500b5ee0008f46ddfdb3cb8280091acf2407e6247d0089349f9c16470fa00855180d10749a6e007950934d9fd4f0e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104547,0x8dc5323e5405e18008ddab3f71467088008de6e152981f9bd0089bedd9c4b4dacb008b171debfd0aaf8008b3287fba55712e007f94d6e740d62780083d83448c4a7b1200854222508d1a47700977e2002254f17e0091deee6b61214bd0095c6ba0de9a26800091120761724123e0093d132dd166341f008def2d6d416bfc700917df1a04e28167008b43d9a7eb815a3008d6ddd588f860ae008574fedd3d6636a007d39db69010bf8b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106543,0x89d9f604668fee80089edf3e2c0185e3000000000000000000085d65e53817fe1400872343096de85b900000000000000000007b30f137407137f007fe6ec18ec46d0d0093a0702c380db52008f02e7ea157738e0091e57cb2404ca0d008d21a783f8ff110008fe4c92a38e0d270089fb3bc37e5967e008d88dc2030c54bc008745dd62781a784008990c1d2782abe00081811a9600ddff20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107852,0x85f0c2acac691360000000000000000000000000000000000008309211e1c23d8c000000000000000000000000000000000000773a726966129a9008fb3972d7ddb697008b0d6a727586424008df5b163d7a52ba008929a558815eca8008beea74d589c1e2008700910812b63ce00898cf4dc3abec7800833e2ca6042ae58008593555a24de246007d230d5c3faa4250000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108920,0x8bbb6f4f330ccbb0087111e2d4b8f9060089f89ef85564f6f00852978617adc35b0087e7419f66ee8820081f0e5958419b550085758db4ccb08db007f1110d7a0cf0a600814aa9a3e04248d007377ea00cf695950000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2336082794429026237169407683045196454359646490668078826055519329

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
