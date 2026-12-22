import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,62,27⟩
def factors := Factors.ofNum 4275 5201 4442

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d346b0ea93fffca00d346b0ea93fffca00d346b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d546b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00d746b0ea93fffca00cf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨53,65538,0xd5d113f90053d3f00d5d1d25c74bfed80000000000000000000d72cdf393cbfe6d00d72f734541b69ff0000000000000000000d74e2dee788ea8700d761fdc3f554eb700d90ee885d233e6f00d50743762a077a700d96998feffb022d00d55f8934af9d45900d9e21fb2341653900d5d2541251f610a00db408a8e1b0559400d731161cd75474000dba240197810f7600d76e1dc5216e7b900dbbdceb1c48fca600d1e462ef57f3f5c0000000000000000000d722cae1efff52500d72343c2048193f0000000000000000000d777f72bdc7ddcf00d77b3d485f8b6560000000000000000000d7a0194742b76b500d7b9415e4776ead00d5774c45d9be17b00d5496aa69ddf97200d5f4e392e7c10bf00d5b7c412342031400d74dc737520fe7a00d723961c031b5af00d7bb3b3e566748800d77d511e3df61d800d91f4148af752af00d7c8a6c1c48620700d91e7e63eae0cb500d306e566eadb5ae⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨67,65538,0xd7328a3eb9fdc41000000000000000000000000000000000000d71276677a7a00c000000000000000000000000000000000000d50ce670097aa4500db306464108f18c00d717cfb7e359bdb00db4ae422b4383e100d72e36028fc94f900db59d0f5fee2d1b00d7337e2ba36e77400db4f542a63fff1c00d716c07b123b33700db07fb40b91e61500d537931e3c7724200d7208a4e192da9b00cf515cb01f1d611000000000000000000000000000000000000d77f48fd5972acf000000000000000000000000000000000000d756bee8636a27b000000000000000000000000000000000000d54c56e88f3b66400d7aac18dcb7b10600d75e22eb1ccb9b100d7d088347fe92cb00d77a1483e868a6d00d7e63c585e1511900d7807eb85c9d57500d7d89c69e1ff0d700d75c3137e44be9300d773636032dd35100d58286cc80d924600d3823bc2bfe308c00cf975d908437c64⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,68956,0xd7c2b3ad2cd2c0400d75f407ad14350e00d7a2f7ec7b677c900d740bb80c352f5c00d76b1a59966043d00d7074f7985a162e00d7195188f987d4000d56ad6048bdc47e00d54d6241280765c00d3244a6d7023c4400cfec6b35db8268e00cb52a1a4bf9a730⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨340,76054,0xd3f7ba2074d3ca800d50085b4aed0b7800d50394ffcc2b60d00d1ffb99141f9a5700d319841d20b674a00d3282216bf8681100cbbd098eeb1d4aa00cf15f780491f91100cf70728d35cbc5800db09ba7b9b7cbe300d5c15ec4145d7bd00d9bb17eac9d6c5f00d56f0195195470800d951e543b81e91d00d505aaa6da4188900d7c1b6f247c19a900d331689cb03d64b00d5b62e8e42f656400cfa7d28801bd71a00cf75157ad2b716d00c5f506b6927c5d800d3f48448e7731e200d3fdd591d040c2900d501fa14057b0ab00d1fb83632945d3200d3176906145c8b800d32606ffb32c98000cbace880316211800cf11ef3c9ab0c2c00cf6c6a49875cf7500d77ab22323a8e3000d5bed376dcabe6400d73cf201d73667d00d56ce56f32d02d900d5e4dc49928c96200d5040fbb139132600d5442c3ebfc998000d32f4d85a3e37b800d33d1a987feff0000cfa3ca44534ea3600cbf8febf09bde2800c5db351fc960ac8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨487,81104,0xd1ac17d1045778400d1b3b1d2d1e79e00000000000000000000cf9329dd24be6e300cfb8c9feeba16e20000000000000000000c965ecd61245bd200cb71e60c905cf0300d90c0e0cc1db30700d3ba9b57a8d482000d7a23b8523eadfe00d3512d9fc2447d500d7279e6dddc414000d1b8f3994441a7e00d56a17e9d88d96f00cfd19ae277d458900d33e16056d229ce00cd06314a893ce3900cb622f7ca0c4b2400c3354929171f3d20000000000000000000d1a5dfc20652f9b00d1ad70432ee228a0000000000000000000cf8b26268830d3e00cfb09b1037b972b0000000000000000000c948acc7dfd102100cb620810fdfacfc00d57fb5b461e0d6600d3b54835558fc6200d52ca1234ec5fde00d34ce8cc6ddf21600d3aa42a43bf0d1300d1b2ab90490f32e00d3064e1477c266500cfc95086e3c85a800cfceda885fee4b000cbfbc2022e6943900c7f26b40a3ef8ed00c3012ba747b77f1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,84660,0xcf4819a5aa0dbe0000000000000000000000000000000000000cd27102f8894be7000000000000000000000000000000000000c734a7d5492ffbc00d5cd3f079f7a7b900d176ab0789c723100d557fbaca88401f00d11000d37abd23d00d3cbe306a16d5ca00cf4cfb77e38ecd300d3063fb780740a100cd3ed32fc61980400cf9bb8f186499ef00c916e9011b1255f00c7b442e50525d7c00bf3e5907d9e1c5b000000000000000000000000000000000000cf3f73d0c025f34000000000000000000000000000000000000cd1c3f8b40fdb62000000000000000000000000000000000000c71116e7e4a0e0900d34b19d809e06bc00d16f00b7e19aefb00d1f03433992226300d109f25c700f7ef00d14ccf65423619700cf4447353810a5d00cf7db4a09756f3900cd33bed774f05da00cd2d7c156a5256100c9030c47575c34300c534ed1bead077500bf0048d9e2bf837⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨438,87718,0xcffd71e9e8e048500cf1286aefbd216700cf6fa635a78855300cd7cb479dd826ca00cdd4978d8b6b46800cbb1b6db8cf4aed00cbf3b702315de3500c96dfacc6311de600c95bb6397a742de00c3b6d10fda4aa5600c1614626117305f00b9a8b517cddd0ad⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,90804,0xc7ef5458ec2001300c7fead4aad72fd000c90460dae0ca66400c53a402635441c200c56e009c41dfbbc00c58b7d671cff9337abd6032f90bde48800bf9e2e6186667f900c113028e95e7ea300cfd8a994461532700cb753a094df344200cf450e12834765c00c9eef1da49f852000cd840f81f52602500c907cfdda78030800cb7776bb54e1bf000c59e339883b2b8a00c7b80c0b9363dca00c13c93c51d53d2300bf7c37cdd6dea3d00b7387cf3c075fee00c7f08df604e762f00c7ffe6e7c63a5ed00c904fda96d2e17300c53b5dd4b8742bb00c56f1e4ac50fcb400c58c9b15a02fa2d7abd66bb17274341c00bfa05488f1dc36200c11415a24ba2c5800cf30c5926bea33800cb7601366314a2600cda5ccbb9011b8f00c9effdc46feacee00cbfa2ec00709bf600c9086cac33e3e1700c9eedab0556cbdb00c59f514706e2c8200c728faaa6ca232f00c13da6d8d30ead800bdfba697e7055d800b73b97ba83061a6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨372,93166,0xc52887f181de29500c5312f89c0ff0260000000000000000000c1884f6e94cfc0c00c1c406b7c6c35540000000000000000000bb348f30b05681d00bd1e904b080cf6100cd28ca9b4f3c4bc00c7cfd061dc8045900cb8e0e807e8d90d00c72ba4bead9d50c00c9cfea5e8b37b2600c53735e85d3b45e00c7bf415f0504cd800c1ebd104c4e559500c51de6e5c64927e00bd923be442c273a00bd12cb7a2232b3700b3b114201b2e64a0000000000000000000c52fe6f19c983f400c538922a26d98cd0000000000000000000c19541a6ad9569300c1d10fd71a23e6b0000000000000000000bb46c81a11e738300bd2c42b8838ffd600cf50d32f924465d00c7d9e2bfbca0a6900cdc3bfe5439f99800c73236c5a27b1c400cd073ef9cdf786f00c53e9b0133c181400c9fb95a85e2a1b500c1f8e8acb08cbcd00c7447772f4b036200bda0222c7d6904f00bf37dc7c739f9a300b3acaee8161c6e2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨812,94078,0xc16a77822120703000000000000000000000000000000000000bf055bac50796e8000000000000000000000000000000000000b904e535f7d9d1a00c965a6630a7ff8500c51654875f1b71500c7dbef62ab7037500c36537e676ed97500c71465939f0e78900c172939f003ae4d00c50c4f7bcbd0a9b00bf24c60df90689300c15f5bdc8e63dfd00b9b73b3ba86aef400b94e914f9f3201f00afbfd820a904567000000000000000000000000000000000000c17d31df3fa113a000000000000000000000000000000000000bf1772ec0f99f11000000000000000000000000000000000000b92cf3844c3195200cb95e47c96828b500c5225eba0d4a27d00cb0e1102795019000c3755f96ac62f7f00c939ade7309ae4400c1856d279c5c9bd00c730809476a6a7200bf3739d3f2334f300c38ec0b8a678c8900b9e62dcafa3f0a200bb7bb25964a338c00b123e996c60bf03⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨905,94331,0xc7e3e9d2ad80a5600c162a1e7f49d1bd00c74116575d708f400bfc80088e31abba00c5734123586b7f200bddaf14994e6c5400c363b7274d29bb500bb729a2d689c7a900bfbe38a6f2996be00b7029e51aae1c1800b79408759f953a700ad3649428b513bf⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨528,99715,0xbb3087fc6ea89cb00bb3a15bbf30350400bb405c0815da17900b77abf9153d2f4700b7b3d58f3f6073900b7d45c69aa624fc7ab1097116142015e00b30b1162eb1466500b35e9fa92bf4b3200c3915c2e090d22800bf121032d6db70200c1f7b200549c92600bd4b9ec81dd4e6900c1134cd9e55a08e00bb44a26428db91c00bdf22d5df59cb0000b7e90055d013e0200bb27161a8733ec900b391c2afd2134ad00b3344c6257fd29500a9c80fad66ec60e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100619,0xb77cb383867378700b787635bb2db3df0000000000000000000b3f60d6fb2ff78300b51d3fae5cbf0170000000000000000000ad99c19765c135100af739556bd8396f00bff629e86870d3600bb5147adfa6166a00bf38e26d317034a00b995f48e48e76f300bd5613b35b0752d00b78ed43b034b1a700bb3bb6390fd0cdb00b53402dd743ec0300b79334c5cd8fe1400b10219dd41c763000af92648aa9319c200a717592550b3e08⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100701,0xb3ea1f6dad914b6000000000000000000000000000000000000b15b3a94b303386000000000000000000000000000000000000ab58ed80334159900bd3aa1fb157c6c200b7a349354f4c20600bb886c03f4d652400b5f9d6ef6a6302200b9af27da334a21200b3f45daf9df235f00b7911043fa7314800b18091c20d4ddee00b500bef6cc1c97b00ad1dd1c22275dfd00abead47e56f66f200a337276aa8949d9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨446,100968,0xb9902e53ec9d95d00b507fe6d52f2e0700b7f149b6eb5680600b33d18642d6b3fd00b70f1f72dc33c9100b1360b05e8203bd00b3edcabaa7f325400adc61f49980b88200b129d989598758100a91b3c5e162f99200a91641ccafb376b009f36c732bcd8d0f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,102171,0xad5de390bc6fa3400ad68dc31680000f00ad7010d1bc46e9200a9a213930b5a28c00a9e24acb64b315f00ab0370d1a50c27b7aa30b76e3552cf3700a5164381fd0a4c700a56df0fc832d45b00b5fe15ea647e42300b14b4c4841979b900b53848f146adafe00af871c96fe853e200b34cc6e5aaac9ca00ad74f98d021c2bb00b1242caacb42f4c00ab0f0cc018c1cef00ad4a3c64476cc4200a5a399ce5bed7a800a5493380d6b1ac2009bccb943b784be2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,103143,0xa9b129a3c302b7800a9bd706f7d0d9270000000000000000000a712d29540bd6e700a738ffe8187f0b100000000000000000009fbc0c37d88dea400a189fe5b19310cf00b33bee08dca7ff100ad95d13caf68c4100b17fd884fa89c2800abdbe9da9df619700af983f36035027b00a9c5fca36ac7c8100ad6d0ac145fa89b00a75266f1c1d0ae100a9c05be7ccfc6e600a310afcc7845dc700a1c0781c47977ff00992b14d5cea6159⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,103271,0xa714be82156b49b000000000000000000000000000000000000a37c2da8523c0a70000000000000000000000000000000000009d7a5e869c0217200af883e5143ad38e00a9f43332fc3767f00addcd92da3d91be00a925ee2adc79c2600abfddd27cbfc41700a71a9842decbf0b00a9ccdb3a84bbce100a3a591921f0326500a71ea575e0a4f6d009f3320464c84bd5009f15a6b6cd678f4009554f31d2fe1971⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103439,0xabee4e59f3dec2a00a73862c5add22da00ab2bc8565fb53d300a56e2aa4197037800a93ef28b5c5725d00a35d3969372eac400a71b989e879062a009ff3f46e53a395500a34fbbdda34313c009b38dce27ccf9e7009b3f4a473f85b8f00914252912f32f84⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104131,0x9f8ecc5872a9e1d009f9aa1048a8cf7d009fa286338a677c9009be08fa293eb95a009d125fe06a72dfd009d25a6075f04fc900952d0ce7d6864be00974ac8bfdf72d650097a518d988c1c2100a93466f7fb17f4800a384c16716acef800a772a83d2e3f87400a1c27e4da8d757b00a58473cf775f57c009fa7c0b141b9d5900a35077675e77c64009d31c2e74e27f4e009f7c579c76993060097de60aac4799d300975e6a9d7bdeafd008ddf9ad362c0b8f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104389,0x9bdce27dd876d70009bea62543404c730000000000000000000992b4a30b3ed170009954d8ef0eebabb0000000000000000000917455d52f437a1009395ff1925a906600a56c04616e0c569009fc9a513670886a00a3b465b3e7f9a1b009f08d08cec49b7100a1ca83659e2f013009bf3a3ad96f2cf0009f9538ee6633ba90099700e32b3a679d009bea5ba1471397c00951d6dfb714349700933b5437581c7670085cfa1b64a364ad⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104209,0x9917e62b380820e000000000000000000000000000000000000956e3f3acbb98f90000000000000000000000000000000000008d9b147bfdc5a8f00a19fe6cacaf971c009d0551c8dab5135009ff39cb5be28740009b2f43a296299ff009f07251e1277bd400991e24d701bb283009bd10730d748b7900959ae6e8af43871009910e50b52156a3008feebc1c8392041008b4c6817fa95d14007f3b5505ff9934c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104579,0x9dd8ebef516d843009928af5329594f2009d1a0c9f7fe95a10097550049e86c751009b23d57e38d2c00009538b1db772553b0097ec12b5eb54a6d009194eb8362cb1fd0093f4ebc6b76350b0089e33b39d645b0a008324b89e901ed6d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106526,0x9117e60e73e28290091265b34bc2a74300912e8acf1242126008bda665a8e6170d008d322e4833fdf0a008d542430cc73b7800812a8ce8180209400856d151261234370085f3c9b73804ee3009b035f9498988a9009542ec06e631cfd00992d8d8667fdf5f0093677033139f15b009728da2b6fba6cc0091341eb5cd0827b0093c6b1d7e343390008d6998954e676b3008f67f861506e678008721b66873e2ac70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109216,0x8d0a99784aaf005008d17647948c78ac000000000000000000087b812086d68a1500891e31879620bf900000000000000000007bc1c2fc4525ef200817876232cdd9a00097084a9324192dd009145934b16ad4a100952aeec63ef40b0008f5f687fa6ae92000931c4f371501284008d1fe1493039255008fa8e1b59edccbb008946f7d0df43fe7008b6dc3d48396a2800832abe15393be510000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111113,0x87fdde5081883cf00000000000000000000000000000000000083cdb567dec64d400000000000000000000000000000000000077cfc7b986052240091fdb43204f04ce008d37a1040a4175c00911b5128dda2ea7008b4a4cc34835251008f089f63ae20374008908c239b324a4d008b87b984479041700852266b58e0457e00875d74d738eab14007dc20d119a48bfa0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112385,0x8ddb39fc51e26a80089211e6009d7a1b008d04d4f24eb3db700872e16ba40551640089de2c9343fcf450083d703f17e877b30087558acb66aa4cf007fcb9fa69734260008315677c8961618007515382274eedad0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 18279599037678150234227782067252167018949641147695843363838192571

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
