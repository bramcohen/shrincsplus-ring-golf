import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,26⟩
def factors := Factors.ofNum 4263 5128 4421

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3421b108878dfe00d3421b108878dfe0000000000000000000d5421b108878dfe00d5421b108878dfe0000000000000000000d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨46,65538,0xd5d4d88e36932c0000000000000000000000000000000000000d731950303486c4000000000000000000000000000000000000d7654deeb1beb2000d9109f05f4dd9a100d508ec3d98b0fdc00d96be4943a2079900d561c2f9893192100d9e53d90b045d1100d5d55a4413c94f200db42bc087f6f4e400d73337da98e640600dba5a520d8778b000d7716defddd842200dbc43efca32251800d30b8454cc1aadd000000000000000000000000000000000000d720b2005e33f6c000000000000000000000000000000000000d7781617c2d7809000000000000000000000000000000000000d7b68b612284dc400d5745ec5b9a3e1a00d5467301a52859b00d5f0fe504b1fea900d5b3d182c4fed3200d74b38c03cbbb5b00d721033275ed1a300d7b8017e15c47f200d77a2276a9a798a00d91d8a93d9f15dd00d7c5b9729a3add300d91ede90d1e3b1100d31f5c74c7c8155⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨137,65538,0xd79f058ce642b9a00d75664b67100b4600d7c3f70bdcbdaf600d771fc3204f30ca00d7d99847eaac23f00d778c8760fafc4400d7cd90dfa2ed46b00d7565fc494c0c8b00d76d7aa87d032c200d580f95a4dcdc3e00d392a34cde8e28700cfb56b62b552738⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68863,0xd5f7435e9e987e100d5fdedfa0051d4100d7012769e1df9e500d535a93e00a0ecb00d54dde3633e1dd600d55ba9291197b4600cf9628d98cfc84e00d1a6a624b8ab79800d30ee9040d4f14200db89fa01d625a9800d7590cf053c518800db6d307b22d6d2d00d73b1e2927198ff00db3b5c3c0e5b21900d702a53a454214600d9e52155671491100d56469c61b365c900d91df412cdd61bc00d333608e7b9f49e00d3a4749eb586f9a00c9bae3330339f0700d5f3cd23718c2be00d5fa77bed34581c00d5fed89896b2ea500d53304e8972675e00d54b39e0ca6766800d55904d3a81d3d900cf89a84f39f092900d1a065df8f2580400d30bc8e1788c17800d912ecf86bda39800d756e2b72be7ef100d7ff26e1f5a4cbb00d7391cbef06d43300d7ba94d240f036c00d700ea1caebbeb300d755a93d79236aa00d561c570b1bbe5b00d59301800e6a14600d330406be6dc4d400d111ca63547e9d400c99ea6eb5941c46⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨633,75944,0xd3fd08c5985628e00d5020ff9d3c589d0000000000000000000d310c1b178bae5000d3253e4d67923a70000000000000000000cd2a87585613aab00cf1bb65ee4b25ea00db05b38e320842300d5bad7cf4d5034000d9b59f5d77dd60c00d56aef7e6d0d53200d94f9a21f23d4b100d5048174c5a806a00d7c354fcfec517900d332afe5f785ae700d5bcbc93f7b9e2e00cf86c7332a5930c00cf288bd4bcd588600c70b449a40524c10000000000000000000d3f501542eed63400d3fc0e4301c29120000000000000000000d30b06a2047ef6700d31f682189187b70000000000000000000cd1271db1e6db2b00cf0eb52bc09563000d76fad73ceffd4400d5b4f4607f6204100d734911518b731700d565dfb7e90f3d000d5da9873a35b45300d500751eda0f5a400d5407814e5338d500d32cc885f597d2700d33c93dfe0eb32c00cf792f2ade9407f00cb973247d98612500c5ab140c039e6e6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨494,81095,0xd1afc1e0c68d887000000000000000000000000000000000000cfa4db5c4ad8c69000000000000000000000000000000000000c9f9f9ab6797cb400d90b124a52f46cd00d3b9290f34698c000d7a0c8e79069d6a00d34ff4fb01758be00d725ce141a4fb3500d1b52cf1234213f00d563aa98d877dfb00cfc170fbdb269bd00d32c22f82e8a79a00cbb0d1e43b10da700cb6c571342a5b2f00c3118ec2efbccfd000000000000000000000000000000000000d1a32c481735ec0000000000000000000000000000000000000cf93f0347e2a5ba000000000000000000000000000000000000c9bc6af44ee084500d578e851d78e55c00d3af23779384c4800d5276444bb2452900d347a729227a27a00d3a1d5cc7b5301200d1a8851e5eaea5f00d1fc84efd9f40d200cfb027bad60f09700cfaf3db742bf33500cb8eaf56da88ce000c7f95b92269b89300c1af978c2aa9854⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨415,85301,0xd3435e1d3b30d2900d164b76e478797800d1e0b95120727a500cffe5ead5acac9e00d13d7fe43a132c600cf2eebac714dca100cf60fdb83b5871700cd0d8b8bc50194700cd0399caaefebc400c764c41f79f806d00c52625788bab39300bd78e6b9f62ff82⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨283,89076,0xcb6c3099f9fd61a00cb76e8b53b797cc00cb7df2f5656ddc400c7e5370fdcb526a00c918b90faae7e9800c92e70c4d02f16684c129ea0622430a000c35588e10b395e900c3c3f9626cd825a00d345d5d6eb47c6d00cf034d51aae7e0700d1c982673445e3200cd5fa700745f2e400d1184fec248798000cb82bed1e2f927500cf18451c3def3f300c93c38c287a811a00cb5a96d56889f0d00c503c83250532af00c34a178c136c4e400bb1a87012d1f5d600cb6d1700a8627da00cb77cf1be9de98b00cb7ed95c13d2f8400c7e6ea2d71efc0500c919929e758536400c92f4a539acc63484c12f3ea69e1a69200c3574ce990c9e6100c3c5bd6af268ad200d1a0542629097d100cf03d8ec613695000d1260960ee246fb00cd6066c34f8b88700cf6a1fd36255d3900cb83a538915e43400cd6da4e8675cd6300c93d125152455e700c9cdfad5dc5f4f900c504aa36931b6eb00c1b3d8e07e8393900bb1d48688933f4c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨392,91819,0xc7c568bc83f3e1100c7d1eb944c480d50000000000000000000c539be097f16a3000c5669e3bcc5ab210000000000000000000bf0283eca856c0b00bfe19a226155fcb00cfaebc90f437f8600cb529988b8665a500cf25851870ac9d600c9bd49993c48f9500cd5d647785406d400c7da9f9c7b6aece00cb5a3732fcac0d500c5847dd4ac91fbc00c7cdc07240a3c3000c14f4b9ca9134d700bfd95bfe7df7b5600b784927dc95aebb0000000000000000000c7c74bd22a1241e00c7d3d3fdeac1b7a0000000000000000000c53afc08bf585c600c567edac209cf800000000000000000000bdfeed8cf05d78200bfe24c9167f21c900cf13c58908b490d00cb54056d7d9145b00cd7a1ef47aac0f900c9bf213b1387b4300cbc40b9e991311800c7dc8ba75d67f5000c9c3543f2ff047c00c585d85661b7dba00c7308b6f848418300c14fcf6f59ec30300bf3adf3c9c4b98f00b7668a456cb71d6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨469,92952,0xc51e86f9b3ea75c000000000000000000000000000000000000c1ac956495b28fc000000000000000000000000000000000000bbc121cb068bba500cd0ea7cb12657e600c7a76414fdcda4f00cb6d132f151b72f00c713cc70554099400c9afc3711295a7300c524957c0f8889c00c7acf59b69a288000c1dcc35ed59bf8900c5225d79048b89a00bd76c8b5a739e4300bd2c5106603032100b3c1d09f0b2f28c000000000000000000000000000000000000c526058e8ff0561000000000000000000000000000000000000c1b98c521e2f34e000000000000000000000000000000000000bbd5f6627fd660700cf30c06e6776c7900c7b1ced50c94dad00cd9b10d9c38428000c71a8caa9a9547400cbe627d0112d01900c52c18ee088101c00c9e2ff8c3db141d00c1e9d6ff851db1d00c746f1bf835e1db00bd8306b7521f85900bf52263b6dce44700b3b454ba9a2bd7a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨952,93353,0xcb78d43b305f1ee00c51177845b8064400c9f9ee06ba2bfdd00c3630ad31db2fcb00c929194a94d97df00c176c29c2ee27f900c72286205e0757a00bf290c3fda53df200c377c912353e87a00b9a1bab20adcf1500bb820951a3bf5ca00b112090ec1dd9f3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨595,98830,0xbde56da5b64ba7f00bdf460f0d4aa8e100bdfe3298fc6a84a00bb32b224431630b00bb6031fcff0ad0f00bb7a1ec5b96d55800b3badb63adbe19f00b5be0fe82d20ba300b722529c5ad72b600c735d6a8dc3bbc300c1aaaf2e92a706000c588878fd7d1f4900c104b8de031e64300c3b1d92da1376fe00bf0271914dab90b00c18d5b57f9cb77c00bb8a923cd0e1bd400bdddf4e4e6e6d7700b74b8177e8b011f00b7067850ca9b40500ad9ec2ce002cadc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99932,0xbb3477ec4670df300bb3ceed229533c00000000000000000000b79e32f831c8b2f00b7d5237995d37e30000000000000000000b1649c6cbcab5ad00b33df5880cade8700c38caa31153567e00bf0bfe6c79a36d700c1f1f74e7e3d38900bd451bb982ac3f800c112b00fcaa539200bb42d3299e5e72d00bf005468958889f00b7f9ab2ecbc9c7600bb4d26656f9c67900b3b3ed10e2adfef00b366a63addc8ab000ab016d03939c6d4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100084,0xb7944e179d97b6c000000000000000000000000000000000000b5241cbeb8a0411000000000000000000000000000000000000af339e5072ec5c200bffa8e87e15464500bb535e6462bdaf000bf3e128d2d7725b00b99c7bcb3b6c7d300bd609c829e4577400b79c8701d06883600bb4bf220daf29da00b5425eb70db496700b7b1be2d3f02f9200aff2cc69db6b57700afc51e3e81c39e700a729ae8f6cfae53⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,100330,0xbd488bd4dc858a000b7b3d55ab95c6f300bb9b40db597e94200b707dc99c95304000b9c4f15070fa08600b50547eba23053800b7a271b57ad2e7700b18720be26cec3e00b50325aa9561ae600ad020026bed537200ad0ad97f494fde200a3386d96cc5d943⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,101438,0xb12f7dda6651a4300b138bcc0c147ce200b13ecf43daaf4a000ad761e180c5cdac00adad6ceba0416a100adccf06d33f5ec584a702f218732be1500a9065603a09506600a95633afe6c752d00b9ac551e93e1eea00b517d8d2cdaaa7800b9087634f92cb9600b34d840918d256e00b71d3a991e5963100b142f257ff80bad00b3fddfe1f4948f000ade0efc6d5838ee00b12a4293973f17700a987149bef3e86a00a9457daadf2c523009fe090702062407⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,102294,0xad830075b9bea8500ad8d8c11fbe3a2a0000000000000000000a9fc2915a3c044800ab1f862ba20ec720000000000000000000a3b769044c62a5500a57faf39adb81e900b7103ecf0ae97eb00b15fea6a5eea65500b54dfcc22d5275700afa1322e0f0654600b3681759ee09f4d00ad94e2efa18d56f00b1483f0748260c400ab35c285eb0f26c00ada07e39fe1820300a7059fbe8e315af00a5c9c5496148b87009d413d417a412d3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,102332,0xa9fda7eadcf3f60000000000000000000000000000000000000a769af3a4cd1136000000000000000000000000000000000000a183ab3fec9a52300b35be44de4a9e0300adbe9204550d44600b1ab6b12636df6400ad0983f6a29a53900afcfb3e985ec87100ab03f898b436fc300adab893fde6726300a78e9f1118fb7ae00ab129464393a64a00a3330cb9a7c6e7400a32ac77c1d4f27000997dc2b4a722160⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102442,0xafc40139f6ff76a00ab1f9f9ecf613dd00af15333c3ca8c7000a955569d42147e000ad2b7986037344800a74be5082eb359a00ab100981618f93200a3ea6a389c98b6500a74dec2ee40528b009f48ed8c40ec336009f65cd839ed2c8e00957f59d4e3dae77⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103065,0xa3768a093e66e6200a381c86a864299300a389494d5e4227a009fc669b34ef110300a104a65d6c9cb0a00a1178e5dbb395700097b813f7b7a4f21009b2b88d6ef718e3009b8a7c20514c3d800ad19b3c9cb594f000a7650b954e5779800ab55c9e5856c8ac00a5a211fc9bda8a700a96a6f321d782ec00a38e415f87a206400a73e96fa4a1b53700a123701252a8b1b00a36db0bc30c2039009bc6b4e93cac4f6009b05b363398aee1008de558c86d69d4c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103691,0x9fb1c4b138f2ef4009fbe7f744b67e1400000000000000000009d0b40be397bdd9009d335ebe71fed5d0000000000000000000938b1a396f62abd00973c1ebc0ae2f3700a946ccc07f87b0f00a39cab4815b361b00a78a4262d3abde300a1e0b6612d8542800a5a092854be000b009fc73a48ffea4e900a3712024c566b1d009d4da6f0f4f35f9009fb702eee006a7e0097e0b6994966d5c0093500dcba277a13008746545c9c87b8f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104000,0x9bf587f47fad210000000000000000000000000000000000000993bc7f826316f70000000000000000000000000000000000008f8ef4cc77fe67900a576a1a1e5d9bb0009fd8711364d4f9400a3c22a757b38fce009f11f0f1646af8e00a1d85d529480412009d00894d6ce89d6009f9b8b184a4d8a4009965d99eb14dc22009bcd7b01773dd0d009372386fc815fd0008b2ddf8fd3e4cb900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104981,0xa1a52c38e38a0c5009d0886fe06c57c9009ff35966116bfa1009b2d9f2af784265009dfe07b5d6020a600990f430992a95c9009ba233d263e92e300954d1c2bf3200ef009789f3d44336880008bcfa8e74d10c570000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107521,0x93cafd59578839c0093e412d2dc4c7f90093f246aef7e3e16008f57edd98b33d84008fc96c9ad8a55b9009100a6671c8993600831e756cc2661b500875e4bc338805ca0087df8bba71b9299009dc1c2ea661d5b3009917a5ed50436d3009d0237085c592de00973278a34736a330099f0a7f1049e1ec0093fbf415a6ca2b200976a656a6efcd700091124cc156534f80091e333570696e93008915fa8f8b9c45e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110894,0x8f96c8414d51176008fac486a49eaf4900000000000000000008b1762baaa540bd008b805ca3ea747e500000000000000000007daf8bb0705acb700836936d844c74780099b76185d93f86a00950d99acc3edbbb0097e754b2a24e61000931c0fce3ef8f420095bf9bdedcebf20008fba88fa7118aa2009338f737906d535008bc10038342f2c6008dc26ccabd631a600851ea49c02d81e30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113557,0x8b65f78e96afa12000000000000000000000000000000000000870b34d66bfef2a00000000000000000000000000000000000079bcff144efde1800958f9599ef843b9008fe55312221de5f0093b05741f6ee415008df1be67a720f0e009181bd56c44ad00008b75be95ec192d7008f07e9a10486b6d00876601d9fb7111e008991c1bc3e90966007fafd2c5a5de2720000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115475,0x915a312f58d8152008ba162d342a4855008f6fce99efdbcad0089a36458ee4e769008d400808f288fdb00872fd1b538f4f3d0089a5a3b5092921a0081fb0255b3abfd7008530ff8824b2fed007709fdd27020a380000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 434271053551440078600836571313590552689227332136304512372011290535

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
