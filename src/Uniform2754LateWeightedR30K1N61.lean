import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,30⟩
def factors := Factors.ofNum 4277 5216 4447

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨54,65538,0xd5d1376a3a51626000000000000000000000000000000000000d72f0654c4cb055000000000000000000000000000000000000d7615589c47bd4e00d90e90a8e90c58400d506ee57d33288f00d969234b85cabd200d55f17116cfa78f00d9e18004c42c5f600d5d1b920178785800db401a7ac20a71600d730a92c5a68d9700dba193bffe9bf8900d76d758af09565000dbbc8ba32967f6800d1da74efa3dde8a000000000000000000000000000000000000d723cba4170b929000000000000000000000000000000000000d77be48bfcb153a000000000000000000000000000000000000d7b9d395a09a05400d577e747bf7ab0f00d54a07672d20cf200d5f5b1e0835858c00d5b894a7012a94e00d74e4ebd1c3ab4000d7241e3ae2e50af00d7bbe6cb458b13400d77df9ea85384fc00d91f9da7d2d916d00d7c944571ec292d00d91e71849ec84f800d3020dcba71b468⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨153,65538,0xd7a02188318e0d100d7577c4290e06c300d7c4b2c9a7437af00d772b54202c69f400d7d96c994aa9d9a00d778957b4935b7e00d7cb77ca8830cc200d75435d24f2e77f00d76751f713208e900d57465136b573da00d3637bc051f057100cf706cb36117029⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69037,0xd5ec7b3e1e040b500d5f324f2975b64500d5f78534b3764e200d529df96a3a462500d541ed64699f36c00d54fa2065b7f3a500cf60dff271294d500d184d503622fa4100d1f81c0abaedc6f00db863356ff2036a00d75572b168a2ceb00db687c7d5763e5f00d736a583e184ecf00db35a236523def900d5fa806e282974300d9d7db42b09a19e00d558547a2e1671300d9106c0add7c70300d31f5484bf3f15a00d3631fdf11f2ae000c970805dc90d6bf00d5e978406b78eae00d5f021f4e4d043d00d5f4823700eb2da00d52798791c5aa5100d53fa646e25579700d54d5ae8d4357d000cf56556ecc5fde100d17f8fc18fcaec800d1f2d6c8e8890f500d91502dd610f3b300d7538d76bc0f8da00d900ae2c9a7419d00d734e4ef401cc3000d7ba2b9d49b820900d5f77d70759e53c00d75239a156b60e900d5560d5ca6ccb3e00d5870221ff8e7b500d31cb1e3d60cb9e00cfd70dc74848ed500c95a3b3434cf8e3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨612,76263,0xd3e5f18b57a552b00d3ece8a368604f70000000000000000000d1fecd7e7bd910000d3135d545c63a140000000000000000000cbfe9abe782c58700cdfd3fe6e34ef5300d9fc72c0243eff200d5ad86312b99f3200d9a6ee7f90f61db00d55dfe0e4d76a7300d941e7669dd622000d3f1b5bb398a1ef00d7ac0a26f6b8d2900d3207928c8a98ec00d59d814d83e68e800cf644e70ad745f300cdee54439cd960e00c5b4c64d9d11fd20000000000000000000d3df21ca602eabe00d3e60ff850a2d3f0000000000000000000d1f539ffbdb4aae00d30e7c3529fc9fc0000000000000000000cbd7a22e0e657c700cde8240695e740600d76b68a1160a50800d5a8759dd52b88a00d72f7284943454000d559a91c6d12a5c00d5cf45da0a3aa4c00d3ead6fd55b665400d5355cabf315a9300d31b8934774223300d32bba26376c4bd00cf5941541a32fd900cb59b93fdd8bfee00c562045ca86684f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨487,81482,0xd192a99f8e629f3000000000000000000000000000000000000cf813f238122fc8000000000000000000000000000000000000c9aa429c8052caf00d7fb950e58a39e700d3a26f8fa9d3c7400d789c8e88b8d3b400d33c9f39192256600d7135cf51da2d0900d197dfbfbad9b6900d54981bcbcee7f400cf9c9282a93aa1000d3105a733bb3a4400cb7c74767c0008500cb29c3db69081cb00c1b15644d94e6e7000000000000000000000000000000000000d18844c747c1779000000000000000000000000000000000000cf737f44364e7fc000000000000000000000000000000000000c979bab9f3c6ec300d56c702f53ef39c00d39a039ad3d763a00d51c01e3ceecdd300d335b0d4fec3f9f00d38e8a964b5330200d18d6b65aea341f00d1df8a24691fcce00cf8e837faf2a88000cf8e7dc8b1083bc00cb616fe65b52c7e00c7a4a56fa2db00c00c15c27d319ef3e0⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨436,85713,0xd331cec8c46211d00d14c4c4ffff5d7c00d1c3e8c812e2fb200cfd8724049f304300d127e23e136c74700cf15877d84c21f300cf44a5f925abab900cbe4d93732b462a00cbd10c0c248ebd100c72b85407d5997600c3d9300f08bd0c400bd1fa13a3d035dc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨301,89547,0xcb44e84fc70db2800cb4eba66f8f966a00cb552d95c50026c00c7a3d645c54748000c7e865c8a59387b00c907bb329d5996978bfd574124e0ebe100c31833ac7ade16300c374eba8f87918700d329a594ca6337500cdd8b8dbeb8b2f900d19f4a2137a166f00cd3e39c3290f2e400cff801bbd9e27e300cb5992865aa4f8f00cdf012c5f54411e00c9142036659004700cb27cfe2eb8639500c3adaa47fc8636a00c1fbee68090384800b9a14768901531000cb45b4fa0b4a7cd00cb4f87113d3631000cb55fa40093cf1200c7a5523f09eafa800c7e9e1c1ea373a200c908792f3fab6fc78bfde5e5f04819e100c319aa0d0ac4dad00c3766209885fdd200d18015d5b3ceabf00cdd9b47403edf4800d10d968a7553ab700cd3ee5a046d09e300cf48e2632c7695b00cb5a5f309ee1c3400cd470dc10622ce900c914de3307e1dda00c98f59a1201746c00c3af20a88c6cfb500c15320f0d1797d000b9a57c4138fbc8b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨413,92393,0xc789580e298102600c7949a994a17dd00000000000000000000c5071945fa1ec6000c52ecba7785e5790000000000000000000bd8c14a71e229c500bf812395659f89c00cf8051a516febba00cb2d547624c386900cf03eb52bdee22000c988d8aeb9321fa00cd31dcc3774864000c79c708f8c755b900cb29c856dd76a2400c5493df4a43f34400c7807b37ef3dd0800c10f49340b0c25800bf60c836e26505500b714d63f03494c80000000000000000000c78b08bd611457900c79650041ebc3100000000000000000000c5084285c4d4ee000c53004227bfb39b0000000000000000000bd8a221f1e5aae400bf823693794d64d00cdf10668d7b315a00cb2e978c9a02bdf00cd523d338d3319000c98a7bd48f0ee9b00cb8fd27887611fc00c79e2933d7eedf400c9885ee6433ac2b00c54a8019f65b97f00c700a2a070ee2a300c10ff5fc7bf354800bdda72d5bf282c900b7076ddc7f92f80⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨461,93618,0xc3e36317f85b577000000000000000000000000000000000000c15e6c30911b709000000000000000000000000000000000000bb51db114957daf00cbd67807576d45900c76ee09eba3030200cb3a995c0134dbb00c5d95642055e58300c96f6ffbeee81fd00c3ee0e9e22e976300c7668d1c22e264b00c1884ebd4e10c3000c3d71d7da0e2e4f00bd2524c1cdcab3e00bbb1dfb4fd433e400b33cd59384f282a000000000000000000000000000000000000c3ef8504aa654a1000000000000000000000000000000000000c168e15b127ead1000000000000000000000000000000000000bb6442c2dc7231700cf0b65382c309b000c77765368514b5a00cd659c53955f15a00c5e454bb3b8621200cba1ac4b6091dc400c3fa393d426343300c9979266fba758700c192ddf67ef4b5e00c70bc342e6f0f5100bd2f68dd12a3dba00bded314abbe36fe00b3367c7216a1e06⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨974,94073,0xcb418116c59a48400c3cb913077ae0a900c9abc79b6fc19fc00c327549419f5ad400c7efec7ff50e7dc00c1329138ffeed7100c5dbff29cb2391000bdd88c4074f99fb00c32a10ba166caf000b93633f498457c600bb12cd446a5263a00af6ecb10e6e5bcf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨591,99848,0xbd82d468de4251900bd8f2e3861a511400bd974ace97eda2100b9d63943d5f434600bb0f8a5cf9844d900bb244c098c8f39400b33c41ca9608bfc00b541fd8d082761300b5a6425f6bb5a7400c701805e52212a300c1607b9e2ad777600c54266ba9dfbacd00bfa92124c6bbdd600c35e84b589531ba00bd9cd192586733800c139902183abbc600bb3177e783ef6ae00bd6945fb9b07ebe00b5e39fe7c3ad3af00b56bbed04d402ff00ad0fb5daad5cbf7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨316,100975,0xb9db0366062ddf900b9e8ab9e57064b50000000000000000000b7329e59a71739200b75dc4aa3a0b45e0000000000000000000afeb07ca73752fd00b1be9213f698ea900c33ea7763657b8200bdac01d80fa594e00c18b4737efde08b00bd0028c6abed64800bfacdfdf7691c6400b9f22e8592b646b00bd871bd338b908a00b77a7c08f39923d00b9e9c17b53fd5f700b3363328f4df5f300b1dfcd40a362d2700a947d0e94f7b5f3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,101132,0xb72d1bd673be634000000000000000000000000000000000000b3a42523f55fe99000000000000000000000000000000000000ad9a62995dfc2e000bf88ddd45c4148e00bb05ab36053991300bde786e5295723600b939dad57844e2000bd09ddb99c9089100b733902f76943d400b9e9d42f2bb6a2600b3d2b917ba4e35d00b7357f1fc1719b300af55c1ace42122300af1ff5870ab4df200a56b026d419c591⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨453,101353,0xbbebb3f207e564900b74446b7a6a2c3500bb302fce2104cc400b5839c7ace355c900b949babb7c167b500b3782cce14f5d9b00b72a0d4b9cdf50c00b110a444c0c9d6e00b36414433f2f55000ab4eac6af6b4e4f00ab430713b321db600a1640a3b494ade6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,102481,0xafa31315b5e6f2e00afb062ca693f01000afb920dfd9520fd00abef8f2174fabb400ad1e553103ffca500ad344cc5107494b78a533f174793ff1900a7445aae447703700a7abf46c2caf8f200b934e3a4e48558200b3912be7d36f30600b778e3d5b75294900b1d7baf1d60801400b58fa7ef2f485f000afbf15aa76ac7ef00b35ca0b60b9931100ad423d4a7a4be5a00af85ddf0de8732e00a7eb5bf3043c6a600a7779cac315ed4a009f029044d06f5a6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,103406,0xad00978007cffd700ad07f9f5275d8310000000000000000000a94209084cb554e00a96f9e275d980950000000000000000000a1fb1746087715200a3c55f2aebd5b5f00b57a045ebf6d52600afe579ba19e8a2100b3c9e6017457a0100af1bb1e1523920700b1e4e662d79eb4000ad0d1e72df5af5b00afaf00ae3ffcae100a98df4aae30f3e000ad060277517146200a53bb3e7e8347d200a3f9f348ae78c2d009b4c32e1dc1d8d0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨348,103516,0xa9447340198a5de000000000000000000000000000000000000a5b906ce8b7160a0000000000000000000000000000000000009faafdfc5290b6600b1d02e5b62d728500ad27e660d519fa300b119587793a436700ab5a9f74faeb67000af2b8f5cdca52bb00a94b6d1ead7244200ad0d267199b6b0100a5ea22aed1428af00a94b5d425454c9100a15e1f9fd7d45aa00a13389cb2534e1e009775c87bf5fcf87⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨419,103691,0xaf218098057ec8400a96dc40585f101100ad5e1e9f21745bb00a7ab4affe6589a700ab72de093ad226f00a59529cd106724400a9479a933c3549d00a31f0db2f8a098e00a57f375b071ef92009d5ea11b7f72473009d5e4c0cb880389009379982bd0abfc3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨278,104733,0xa1c55e835cdfca900a1d3b4d19c619e500a1dd1f5edd8e2b5009f086444f5cdd21009f30fb9a996abba009f481c71ce147c278974da48d9ca6629009958e7293f851b30099c57158f81c96000ab6b249e9f2bdd900a5c45a562130b7d00a9b1af4f6fab4d400a5045582888405700a7c25ed2e2f12ad00a1e389a9d13352100a5817175e113f81009f56c99903c483f00a1a9ebd8eebb30e009b03ef5cc89e0b60099a3cc37c842057009118699140a6db0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,105505,0x9f17d2cc40a06e6009f1fccdb4c15d4000000000000000000009b5b9eb19c89654009b8be4c6724c847000000000000000000095162f5ede9204a0095e8d785e4d9b5600a7bcf958798281400a31274497fde2cf00a70846b15f87d2600a13aa378b34aa6e00a512c1e5770cfbd009f255ad4e1827d900a1e09de87d86a29009bac03991fdd9d1009f2117182baa32c009752293aa54c97300971dd34295f4ab3008d6cd82213c6d33⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,105458,0x9b652961fd6bf6c00000000000000000000000000000000000097e0f887a1ade0e00000000000000000000000000000000000091d89548be72aa900a5127c985b81f38009f508c182da46ab00a346ccc8e657032009d835b42dc40d6400a1563938446fb41009b6cbd2c766a08c009f2f15d5a595b1b00990aa81f91d5bbd009b71ada23a1257200937d59f2abe9d6700936026976a50a700089a096961d4b4c0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105515,0xa158a7cee3d4da4009ba33acaeeb3ace009f99da97b7a97a10099e1c7ea594060e009dab8a067740cef0097c2875ea3131e1009b74d718a4f586900953c6201cd838800097b1399f6237590008f866711b344b40008f9569cf4b9593200858bc7a34bde663⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106160,0x950164c64577a5f00950906655e4768700950e1e250cbd12a009130cbcf804c78400915bf271042f4df009174575488828aa008977e57234c1873008b9ce1e5a938cfc008d06ca0949ef660009dad95096c7b02e009904a09d5f23d3a009bfa79fca7f326b00972848fbf137746009b046532b0eb0de0095117d872a107f20097bad36b2afd042009183abf06c929680093ec312e5d1a0ff008d2a8714f5f9bbf008bbe69a665f4bd400832690a7f3f4505⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106382,0x91342b2cd643bde00913ce134bf48f6800000000000000000008d7c34c138ed5e4008db0db07caa9ea5000000000000000000085d167440594dc60087fb0bd166963690099fb1a90404e87f009532e34a5bdbf0100992a4da3a73c77200935c912db3a43cf009733a842242bb9d009142da1cc4839f300950b04983503a52008dd3530172ece8900913d96aaaa7d2a60089646511554bad7008792555da684994007b1daacaece4668⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106176,0x8d6a29c70912ba100000000000000000000000000000000000089d1a3c92fd781600000000000000000000000000000000000083010357bbf6494009721ee3e95ce09900915ec895187256c009555dbaca98ee96008f8f9a30775f1140093618a2129ed180008d723aa9abf29da009132c49a367becb008b0521a9da50087008d61b71bf6505ae008534fef835c06fb007fa934c88bb436700738576a9574af86⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106550,0x934a0593b3e13fd008d8eacd164635fc00918262ebd72223b008bc1cb95f73097b008f8878fddf37ebf008994f6e42ff2206008d44e09f0628d41008701867a2f5b6d7008944caaef8dff7f007f2e2564fafbc090077778ee0b59748500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108539,0x856ac5a91a5b5bf00857d7ef113ba11800858818e9bd2e87300812de2ec69e183a008185a0f9457eff80081b0d3765255249007575582424fb0240079c88b436f60b52007b387f8f5695250008f6a56a83e2ceba0089b25434868db8b008d9d76d653a19640087da834982c4caa008b8f87869d8c6c800858f5228763d13b00892c63b3f066a240081cc1daeb648cf30083d314954e9b5c4007b6a4ad566e10900000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111286,0x8159b51eee6d3fe00816a48638596bfd00000000000000000007d18303f2e299a1007d6c5ade39fe18200000000000000000007119380065dfb410075d6c61ecd3e4a6008b717a87f9312c60085b634ce8adc47800899a2406c5e0a140083d0334071d1bd000877edcb043e622900817547a1eeb59c9008518d1a2e8326ed007da03a8198d796d007fdac0ea9c531c000777595a3258c30d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113225,0x7d4ab7ce8730d6900000000000000000000000000000000000079260fd2231c4d50000000000000000000000000000000000006d21fbe723cd89b0087647c38b16203f0081a3aa89ea1a9bc008584eb31772ca5c007fb488f96c0af980083648496889a2f4007d5773c4e0e0cd000810302976bace11007971d4bfd6805d7007bc5b1b6a86f3820073196652b1d46f60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114524,0x834c87b2a64fcf2007d858856c94854500816636501031d91007b8f6c381d498a1007f423edfe575859007931a01e69ce7f0007bc3d0ca710ca63007524c7c958185af00776833ee563271700695aab5150af5cf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 364739450921503735650784073011261777120313345832458203069772329

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
