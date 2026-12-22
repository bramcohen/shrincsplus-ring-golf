import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,67,26⟩
def factors := Factors.ofNum 4263 5128 4421

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨46,65538,0xd5d4d88cf7a2288000000000000000000000000000000000000d73195022b553ca000000000000000000000000000000000000d7654ded8d61c4200d9109f054709f3f00d508ec3ceabc5f900d96be4934ef360f00d561c2f89db9a2800d9e53d8f71a489b00d5d55a42d4d84bb00db42bc07a796b2b00d73337d9c0f310c00dba5a51fb41a9d100d7716deeb97b54500dbc43efb1739cf700d30b844e9d35a5f000000000000000000000000000000000000d720b1ff968d984000000000000000000000000000000000000d7781616b47b8b6000000000000000000000000000000000000d7b68b5fb47e84700d5745ec4cc2a7bc00d5467300cb5f99c00d5f0fe4f09e944e00d5b3d1819e332ba00d74b38bf632564e00d7210331ae46bbc00d7b8017ceef8d7a00d77a22759b4ba3800d91d8a93124aff500d7c5b9712c3485600d91ede8fc387bbd00d31f5c6d0a12591⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨137,65538,0xd79f0585c755ea700d75664b126700a400d7c3f703e8fa5e500d771fc2c21fb32e00d7d9983f3de639400d778c86fb413f8900d7cd90d6967fd5100d7565fbe153fc2e00d76d7a9feac1b6d00d580f94eb6c61ab00d392a335506411e00cfb56b3d0e98145⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68863,0xd5f743415fa7e0000d5fdeddca49518500d701275b2a8c5ad00d535a926ba2274800d54dde1e77c5fb000d55ba9111277e3000cf9628756c4fe6900d1a6a5ec0c17bf900d30ee8e5ebc9ae000db89f9eee1f764900d7590cdf41f4c6d00db6d3068c91d73900d73b1e18ceaf52200db3b5c2b13f486f00d702a52b877d79800d9e521382e1889d00d56469adf19000d00d91df3fd119e32100d333606f410c06f00d3a4744c7d9028600c9bae317d5cb31b00d5f3cd082edb08400d5fa77a373c840a00d5fed87d244bdde00d53304d2d77f7a400d54b39ca952300b00d55904bd2fd4e8b00cf89a7f272bf50000d1a065aa8f4f74300d30bc8c52d6588600d912eceb37bb15d00d756e2a755c119300d7ff26c8573ce4900d7391cafbd3487e00d7ba94ba7cd920e00d700ea0eef170db00d755a928efba93700d561c55a0eed06800d59301615bfa33900d330404e82a7e1400d111ca29ae3d87600c99ea5f0fc49d2b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨633,75944,0xd3fd0879f23f22900d5020fd3d2b24ba0000000000000000000d310c17da0fcea700d3253e1879c0a0a0000000000000000000cd2a86ac4b2a3a600cf1bb5fe0e4281300db05b36e91c0ff600d5bad79841a02bc00d9b59f25cc1f95300d56aef4eb800e2100d94f99f3c1a191100d504814ea519bd900d7c354b729d1e3200d332afb057173be00d5bcbc3ead6f4bd00cf86c6caf64589100cf288b2ddd1663600c70b44734d88bad0000000000000000000d3f5010ec6d2b5000d3fc0dfd4378d580000000000000000000d30b06718db985200d31f67f00bea2a40000000000000000000cd127128b36efd200cf0eb4c84afcb4100d76fad477aebf9500d5b4f42e852f45800d73490edf88875100d565df8c6f50e3800d5da9832814fb2500d50074fbdd6fea600d54077e3665958400d32cc853cfbdbc600d33c93a2e58dfb300cf792ec06402d5a00cb97314c022522200c5ab11eb2063b46⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨494,81095,0xd1afc12db6cb875000000000000000000000000000000000000cfa4da7d6f0a6bd000000000000000000000000000000000000c9f9f6e0434a39000d90b11f09a96c3e00d3b9287680c846500d7a0c854446ff5e00d34ff480113e19500d725cda3793eed800d1b52c3d68a8fbb00d563a9fe8ee315700cfc170199485c7500d32c2251882dca400cbb0d0623d7eeae00cb6c54c0201c7dc00c3118e592426e5a000000000000000000000000000000000000d1a32ba48b18656000000000000000000000000000000000000cf93ef64c16cdfa000000000000000000000000000000000000c9bc6834d85360c00d578e7d38479ebd00d3af22ee46c20b400d52763dcacafb2d00d347a6b9f3c922700d3a1d52cb351ef600d1a8847a357b5fa00d1fc84137c5f12800cfb026e7e5bf97b00cfaf3cc6595eafb00cb8eaddabd79e2d00c7f95800874358700c1af91391d77c8d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨415,85301,0xd3435d08c7ee0b200d164b64a54d7e5600d1e0b79e35274ff00cffe5cebf1ce4e000d13d7ea7dcf90a700cf2eea759e4dc5100cf60fc1eaacf1dc00cd0d8a1c4af714d00cd03982f074bb5100c764bf9116fcd5900c52624ad1edef6a00bd78d8bc285badd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨284,89076,0xcb6c2cb05bd787d00cb76e4c09d9f68900cb7deef98e4dac600c7e52f0a9aa6f7100c918b4d9133963e00c92e6c709cd4d8f84c1299bea9a1a8cd00c3557e5fb58dbdc00c3c3ed7806fbaac00d345d35144c90bb00cf034b3d6b31b5d00d1c97e98386f64e00cd5fa3f01b6c78b00d1184d48f8e453500cb82bad11ff31ad00cf1841e4f4f9f9200c93c345b8a8449000cb5a90caf30e49b00c503c1cea0c25c100c349c02a7c26d9d00bb1a3b746e336a000cb6d1306e98e1e600cb77cb172b55ff200cb7ed5501c0442d00c7e6e208f0a162100c9198e583e3699600c92f45efc7d20e784c12eef24c3400fe00c3574244f1c4c0900c3c5b15d4332ad900d1a050f02764a4c00cf03d6ce8d1fd8e00d12606f1acef50400cd6063a5b51f03300cf6a1c703b4b93f00cb83a127ada9b1400cd6da0bf3ae2c1a00c93d0ddab5817e900c9cdf2ee72d6e0f00c504a3c13edddd800c1b366230ced8ce00bb1cfc0f70388c3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨392,91820,0xc7c55d5db1aa5a600c7d1e01a1e46c780000000000000000000c539b20e54ea9fe00c56691cbaa2531a0000000000000000000bf02621c396fc8000bfe173397f084ed00cfaeb4da9398ed300cb52933f662141c00cf257f68de1bb4000c9bd408dd4d877d00cd5d5cc2896718600c7da940f7aabcc200cb5a2ddb014247700c5847118696cfab00c7cdadce76c8c9a00c14f365f0c0779600bfd9147ccb5188b00b7843d7485683b30000000000000000000c7c7403fbecb8ab00c7d3c84fc4498990000000000000000000c53aefeba03081800c567e118c8c4be30000000000000000000bdfe814b967b8e600bfe2258d8025f9400cf13c09df724f1400cb53fefd132baf200cd7a17ac3f5920000c9bf17fd5f90a2600cbc401b5ab4ade400c7dc7fe62325f1600c9c3482ac3ba0cc00c585cb761d76bcd00c7307f578521b7e00c14fba20e6b21a700bf3ab3ba2affe9c00b7663df63bca9e8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨469,92953,0xc51e7a14436e824000000000000000000000000000000000000c1ac793892c4694000000000000000000000000000000000000bbc0d7371d13ad100cd0e9f400526ad200c7a756302e435d500cb6d067eb41a2a600c713c25abfc48b200c9afb20cd94acc800c524887a41eea3c00c7ace01a3d035f900c1dca642cef9d5600c522483eba1757f00bd769d5be61eeec00bd2c0f3ee57c08300b3c177f7a41b602000000000000000000000000000000000000c525f7790ebe067000000000000000000000000000000000000c1b96e063307b3c000000000000000000000000000000000000bbd594bd1956bce00cf30b6cfd5cccc800c7b1bf58346252c00cd9b02902a4a76300c71a81893a6681300cbe6143af7aa78e00c52c0abbaf2c8e300c9e2e7558b330c300c1e9b7c0f5ce63e00c746d9d8a108c8d00bd82d951169c53500bf51dc2a91e4e8300b3b3e1617239bc9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨953,93355,0xcb78be20e43d7bc00c51164aa0cd3dac00c9f9cd5c36289b900c362efd109a4cb800c92903212c6285a00c176a0765cf7b0600c7226b740f6ec4e00bf28e7bfd78559b00c377982acf1d5aa00b9a14dba0d6f8ec00bb81980239bd28300b111822287b2ca7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨596,98835,0xbde51c2b0dd9a6500bdf40e196f1a53d00bdfddedc8c31f1f00bb32645227d492e00bb5fde93a63a6f400bb79c82ce0488d800b3b9eec7e84eb0000b5bd54814ac2bee00b721e35b2c4cd2400c735b97347011ef00c1aa7f0b317ca4900c5885c567c87cdd00c10496c966bc1cd00c3b19ed869a6f5b00bf0247650fdc24000c18d15ac1140e3d00bb8a399e7ad79a300bddd7469f9be69400b74b0778856401d00b705d2d4c66b5f100ad9d8de13d57d05⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨324,99941,0xbb3419d3599e94500bb3c8f8589f68cf0000000000000000000b79d7e3952bd15000b7d464c2cde0e770000000000000000000b1634796c1d522b00b33d186d004789000c38c62e25cd44cb00bf0bc623869e98f00c1f18f80cf05c4a00bd44cd04732c15a00c1126b3e66f214f00bb427308719640500bf0004096980ea700b7f8e5f0362dcf900bb4c968ca71b35400b3b2ea7dceba65000b36524c7bf6793a00ab00148ee8721d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,100098,0xb7936f1bdc26b01000000000000000000000000000000000000b52342c980463c5000000000000000000000000000000000000af31b6423b9a4e100bff9d889c0bc1d000bb52d56ab4ae7b200bf3d919ef2eb03e00b99bc026b2a80e100bd5ff5cb950cfc400b79ba6104f5e9f900bb4b341f4ced44e00b5417c94c98f14300b7b071e02f7195d00aff08b0afa703d200afc185ffbbbf1a900a72643e918769d9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,100354,0xbd47acab3c1271c00b7b288512e8ddaf00bb9a07a65a45b3200b706fab677b910900b9c3604e26769bf00b5043bf6534afbe00b7a0adbc348470e00b1850d0b43362fd00b5019f1736caad100abfec45af3f653200ad06836894dc4f600a3313074edd9428⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨315,101486,0xb12d08699a5ea3800b1363dd491ebeb900b13c4a1d6e15f4200ad71af315ef4ba600ada8b2d5751a84600adc80b8013969ac84a5f763e3607b76500a9011b953cde64500a95029dc5d749be00b9aa2b35bbdae7200b5163dc571533c900b906f3f31176e8300b34b5b30132a14d00b71b5013d08ae9700b14068f36de947700b3f999dbb7a96de00addbefaa782832200b1269bca208ad6000a9808bdaf349dbf00a93b44d6bfb998a009fccde257a61f38⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨291,102387,0xad7df3ecf1aed0300ad886d5ce78c2960000000000000000000a9f2c8feaef13d900ab1a8f8e3dbc07c0000000000000000000a3a7ae7fbcfea7500a57449c516da7d000b70e0b45bd7bb8c00b15cacb24aa505c00b54ae66e0787ef200af9ccf8148d679500b364250471b9e4400ad8fb7b051de50d00b143c94a1ccde7300ab309dbfd9416af00ad98b89d21aabcd00a5fdf3ba5acc6a900a5b6ebaa96f3dcd009d30a574ce6bb45⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,102477,0xa9f401762768ccc000000000000000000000000000000000000a760894a6e3c79b000000000000000000000000000000000000a172335057c56de00b357a730fef490900adb8712f8b1d24700b1a57a9b8ac66f800ad055d59b18f76800afc820677d2ccf200a9fe2f277f552fb00ada304246a89eef00a7850969f7c87c100ab0b4f04257bcd000a32794e81ce29f100a31a40a10a9daa2009965304b9882f5b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102644,0xafbc35f1c6bffc200ab1a13d45316a9d00af0fc7456897ce300a94de0cfb0c4c9400ad24a480f9d955400a74343c457ff51600ab08857db755a8b00a3da1037bf39a8d00a741ba94af4fbb7009f37cef7579e9f4009f4ded53f44264f00955ec3fbce4f4e7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103324,0xa37b6ddc99f1cdf00a3866165dfd1d7000a38db0564ac7599009fd5f87798d0a2800a10b504998082bb00a11d96e9696594600993bcaf540cba44009b518c426f14f35009bab8e7183ce14d00ad1c3a4586703e400a768054e48e379400ab58abdb30f2f1800a5a562556e09be400a96db91e2163b0000a3928754e1ca5c400a74254c5c8ecd4a00a12913331cc2db400a37793735e69012009be4a4d7b89fa7c009b7a6271e39e73d009308af2f143a3ea⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103571,0x9fd009aa836d62f009fdcc3702ccc36a00000000000000000009d2b48e3c79710e009d533c3d3c227a000000000000000000009590394d7c5bf5d0097a5730d3e2e4c100a9574ca346613fc00a3b1b438330e18900a79f4002b06660900a1faef9c9127a2000a5b9a3d469f8dd7009fe57b9dff8fce300a38ccd3e694a7b8009d6d607f0f4092e009fecd9c1aabfbb80099259776f94b7b100975deb848402846008b1a4ee387d8058⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103413,0x9d1525142f05f6300000000000000000000000000000000000099732ee00b1d3e300000000000000000000000000000000000091bf2bf47a262ab00a59012f93dd0769009ff9294dfee763d00a3e4c1977554e38009f27ed35affe34300a30240b899b123f009d1b2394cddc962009fcf381623effc400999eaa6fd0982e6009d15d636a72d64300950287942558671008f92430a1373aff008398a3775625cd4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103844,0xa1cf511cb7fb493009d23faaf6044caf00a11678fa3f7a2c2009b527778e9c8524009f230d0f65256c400993a3a1632aabcd009bf12ffbe7fa68600959ea4187ed39800099022824b4d36e9008f076549b57440d00877a938b35d729300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105861,0x951d805d4be0e3400952c07a61fe8b49009534418515e29fa008fee8e95d71d68a00913dea5846c7869009160b0f87031a07008545767181e9c6e00898dfdf0b9c73f3008b106b916cb8b31009f022463792ccf9009942bfe91c71a5b009d2e33217dd08e300976a00fe14d4c21009b2c3cd8da5edbb009539dc6ae8115d80097d1c1dee8e9a5f009176a9386f7311800937a786e1b4a111008b3bd3ff07622080000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108595,0x91135a2a05bfabd009120517cc261c7600000000000000000008bd245bccae0c5c008d2d3fd41ab647b00000000000000000007fea4df7c17fd4000859a6599406c319009b0a9f100d0416f009549c4536b5951f00992f7c7297f23a20093667798661f5ba00972329b14522b99009128ec35c8104e10093b88e9a66258ef008d573bff685cc6f008f84670efa5263d008745ac0d75cc7de0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110502,0x8d0a6c6ff4f044900000000000000000000000000000000000087ee1a5015a1d590000000000000000000000000000000000007bf9963502458d000970452902cc61d400913f9477ad584fc009523326d310e508008f551a48e66909900931256a8dea2959008d1478f6f10f1ec008f9b08c198235e9008934b4d839c4859008b75ca81b61e1870081ea9ebaae8d3840000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111778,0x91eb4ff1c49deb8008d2c145956a64ef00910f4ab41276a04008b3bad23a81eb2f008df576a8d9b87ca0087f17542051081d008b6a19ecaded25c0083ee3c5e6feb35200872a0a28b7abcfe00792e356bab168910000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 92332152064447546389468143813234874398679803547778165705828331085

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
