import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,53,27⟩
def factors := Factors.ofNum 4808 7882 5322

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨228,65538,0xd5cc7d658dd1b8e00d5cd3bc9023dd280000000000000000000d729a3b3cc64a5f00d72c37bfd15b5f10000000000000000000d74921405241ef400d75cf115cf0832600d90c4626687db2a00d504bb06ccac16f00d9661460d46382500d55c265eaf50aae00d9dd5c64ce1c1ff00d5cdbd7edf73f5a00db3d3193566cd8500d72dda9766f933300db9d0d389c6522500d7691116fb21c2800dbb3d62e7b6879000d19619cd5c4e9c30000000000000000000d7b54f8672ac56b00d7b606b583a09910000000000000000000d91a76c3a17190300d91cf1d571f83330000000000000000000d9375b36930ac7c00d94a6b1eaba84a200d7199cc5a46401400d5ef83b120b705d00d777d9b3c91b7fa00d74abf1a93d6f1700d7f4d58bae6f5ac00d7b68382cf07bfd00d94c5708ed29dd300d91e84d37f1c9e500d9addf31d81be7300d95615a9cc66a2a00d9a7b593b953f9300d34ce8bfadf7223⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨295,65538,0xd72a6c9efaa0480000000000000000000000000000000000000d7090a54fae8a7c000000000000000000000000000000000000d3ef96d37a0ee7000db29d2473b8ab2a00d711ba14ded96c500db434fa1354740f00d7272eb4731761300db510372ff5a6c300d72b5e3bb8d6fc000db44f575f90c50300d70d49e240cece100d9f704deb03d03400d521fe40aa2083500d5d56537a5399d500cdfca7f7ef18e81000000000000000000000000000000000000d91b5edd11c720f000000000000000000000000000000000000d7f6c208d7af478000000000000000000000000000000000000d5d17bd33fc039400d93c683748b18b800d9041d6ecff481300d957f696a22927300d91870178df4d7500d9671de54f39af800d91c4755318b22f00d95b24051552c7500d7feeed4125148e00d90c43097b525f600d71157f40ae049a00d3dbb624c5750f800cfd297080ae2ab6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨344,69188,0xd949c7e8095142f00d900cf2ee3a3cd100d9312d6cc8c9de800d7d2805da1eefbe00d906794b339ef9c00d77b40c373936a500d790fcfe2b2e23400d5fff6500e9c59500d5cba82acd7309900d382830bc770d9b00d1199ba992a347d00cb69c0853833e27⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,76555,0xd55e25d05664dc300d564db9badd414b00d56943ce68c742000d3581d0e87af67b00d37c4f91cb4ca6700d390ef808685ae300cd0c5b8924718ba00cf62a007529015500cfda45c9900852b00db7bdea3cb0483f00d7407f9929550ed00db3a2fafcd00a6e00d703636a668d12e00d9d967d97932b1b00d56c4470ad060f400d934f6baecc07f500d39e05f539f0d0300d7221375989875100d111bfba314462f00cfa325147a1d64400c72c642ddd0fb2b00d55ded11944b25f00d564a2dcebba5e700d5690b0fa6ad8bd00d357d40f216823800d37c0692650562300d390a681203e6a100cd0b4fc62651fe200cf621a25d3804e900cfd9bfe810f88be00d99a6596aa04aee00d74051e0556d03d00d954cdd84b2f08900d7033db905310fc00d901992d118985700d56c0bb1eaec59100d751fb3a8c2e1f100d39dbcf5d3a98bf00d53eff10d8c5ff800d1117cc971bc7f900cdb17a592f3edd900c72af5e39db065e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨505,81745,0xd3204bcf566f57b00d3259fe74980a130000000000000000000d107fc0ac8a527100d121da00ed6dea80000000000000000000c9b642fd4a2a57100cbd3a0e70083a8600d9741492588edbb00d5324ffb30a46ad00d91f9729c26566900d3cde914268c30300d791601bb06db7700d3294fa2b22396a00d5e30f1183cea9d00d132eddd7dfc2f700d39d56b2054f43200cd4ebcac7f8fd7400cbae0ef2949c72300c373ca7cdfb0d960000000000000000000d31fbaa90dcc78800d3250e1909cca6e0000000000000000000d1070d4f97fcef500d120e858a6043a80000000000000000000c9ac41dbe2b755800cbce77197b06b2f00d793d04a5864baf00d531eb9fd76921500d73983a08e323b300d3cd3c35fc1b4f100d5b6ef797d254b500d328bd620375b1600d50977bdaf4a57200d131fa59de43f8800d1c893bdd33460f00cd4c1b274e916de00c9cedfd6303f9cd00c34894ac28d3cb9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨531,85241,0xcfaf990b61aa780000000000000000000000000000000000000cd7c461d73cbc96000000000000000000000000000000000000c779d589b8627d700d7372b24d0423f500d1f8272614c948d00d5cc4b0f9249a7b00d16ab4f8e7de16400d530638f9eae06800cfb641b0c20cb6b00d3566f712e57adc00cd9c465cd788e4900d107a014cbe1c2800c95dc219696fe5000c907c4f5232ab7b00bf7c880d8731792000000000000000000000000000000000000cfad759fee93f20000000000000000000000000000000000000cd78d9fec29b883000000000000000000000000000000000000c768e7ff377a86200d552b0d8d9cf43500d1f6be185024c9a00d3f7743bf6e3dee00d16973977600ff900d34e124baf9a57100cfb41bb929734ae00d179ffc24e7b76f00cd98cbff35e193600cf24ede7a1df96d00c954bb5db4b90a900c71bff4079e501e00bf4b969845bc2c7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨504,88134,0xd1fcee47366ca4800cf72d5110b4ab3900d16cdce3648631800cdffa30e58b247400cfccfea062e948400cd21983b8a2865d00cde60aebed8a73e00c9e578cee587c9e00cb4c2a0ede660da00c523a0581975d6500c3401f3e672244d00bb2950905ecb2e3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨391,91057,0xc9484b41720857000c9528aa508bbedd00c959459c8da8b2a00c59f9c885fffe2400c5e4429c803679b00c705b00a70d15df68bdd9301fd2906e200c112830baee3f9900c16cc97213f6de300d13ba76fce2938b00cbf20c9b7e66b7300cfb0fac6697083b00cb494d427954a7600cf01ac23181878200c95ddb75136110600cbf15c0b837016600c7121922a6b9fa000c923688018b92d600c1a40933e6fd1aa00c1007808b91677300b7a0ae53bc7d04e00c94af4ae4551ad900c9553411dc0544600c95bef0960f209000c5a476e4a0cd46300c5e91cf8c103ddb00c7081d3891380ff68bdf4e31bc0be07f00c117363eaf4192f00c1717ca5145477700d106477f54a649200cbf56dca7be71f600cf6a02e01ad6b6f00cb4b934f608beb800cdb11bd4dc11aa000c96084e1e6aa66e00cba65216afecf8e00c7148650c720abf00c7faa4f6296d22a00c1a8bc66e75ab3f00bfb93022a1fbbbd00b7ae8c4b32925d9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨470,93297,0xc5875e4957c4fe700c592de92f818a4a0000000000000000000c302633123a066f00c329f1bcf0f99110000000000000000000bb81b3d240efb3d00bd77b9e3844ae7100cd892b7fce379e200c9331b2e594bdb400cd074da6f95a71100c78c43194824dda00cb3269b7613946d00c59ae06eb02828a00c9271233c90780d00c3444db6ae6c62a00c578f9c267c086100bf08aa2519bc57500bd55ec6b32c098600b50b506eeae8d360000000000000000000c597b69a0ec378900c5a346a5b527a180000000000000000000c311116ad5aaf9e00c338d1c384542570000000000000000000bbcbf01a70f4a3600bd98ad30cd157b100d11f7035279ad9100c93e07ba32574ad00cf80fdba34780d600c79aae431be04f400cdc00632f1580f500c5ab533dc7aa73400cbaf70cd57dfc8800c3534d573d36bc900c91399580829d7e00bf199533ea0fc9100bff3f23e7da53ac00b52829596b02d93⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1032,94148,0xc1dc53c30f99456000000000000000000000000000000000000bf5652ffc83e06d000000000000000000000000000000000000b94654ee209e43600c9d72165667c47e00c56e9d119792afa00c9393d1eeba7cfa00c3d626c6fb14db000c76b71e562b072c00c1e70fd85eacae100c5604f072b0a9a500bf7fde76ccd7a8b00c1cbab85e316c4300bb1c827cfe2024000b99f43247135cb900b115549890a3a6b000000000000000000000000000000000000c301ca5294c3ee3000000000000000000000000000000000000bf7c814ca0c2db1000000000000000000000000000000000000b9a9888499c3a9000cd586f0249b4cbd00c587835b864e0de00cbca012e45f0cde00c3f7cc7312aee8800cb09b4fc5aee4f700c3074c74a96f9c400c90190c6958f78600bfa6efb6300322600c5500e1d99cd1cd00bb4f420e83c8d0900bd2f96ee1c63fc200b18a37b1675f810⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1119,94400,0xc99896954c631a400c1e17db0911727000c90ede190949dc300c13625ed6c288fb00c738adc78a0298100bf44440d922b2e400c52aaab9cd4e6fd00bbfdffc9f55058000c17356ab43d327800b76d958e462a2db00b940e18e8f222fd00adad7ac8528221c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨614,106766,0xbd127ead6ef3a2900bd1bc63002f318f00bd21de5ac7ffab500b93c705fd5569e200b96e1f7dc7d4f2f00b98a6eabb08889f68b19855f0c01520b00b39d24adfe6581400b510fe0247b38d800c5be346396058ee00c11ec864d68598300c505b4f0ade5c2d00bf43f6429f2522500c30a6a94d42089c00bd260549369915700bfc1796d1e0bb7100b99c657885f9d1500bbefa314f3777ff00b539a46559640ea00b3d19e995df119f00ab3512b1838aaaa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,105503,0xb9477abcdcfea8a00b9515df8f2d6f320000000000000000000b59477c908e3f6600b5cefadf55649090000000000000000000af2ec5561d7b6a300b1155946b587ee600c1fc33750ceaaa200bd4375e5618b83200c12dcd84616001900bb7297490c0ff0300bf39428ec6ef06000b9584244ed1d5ae00bd120fb0ca9e67200b5f5ee3396fba9900b94955b90346c8300b1873aea147eaf600b120eae6782bf9200a7677d557c1ad50⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨327,104563,0xb595e226c4bc04d000000000000000000000000000000000000b30f373226dc5aa000000000000000000000000000000000000abe79b3ca56b67300bf2aad7e9a7ef6500b97b17fbce4814100bd666931e0bfdbf00b7b77daa685af9c00bb79649cb317c6800b59ef87902ccdae00b94f4a226ef606d00b32e821c1c9b6ef00b595b5d14b1246f00ad9e7650eedde2100ad4fef0cd209b4a00a37f895ce0f0ae8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨403,104338,0xbb69d3b0bc5a6b500b5c813aab314ccc00b9b292bd537946d00b508661e121039000b7c808c013260ed00b1ef68faa8ef58800b58d733a95ca8c800af5775030855b5a00b1c3ee71c0aab0200a985412463d121600a966e93847fd758009f6d106a6d0ed8e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,105358,0xaf0ca46f49c410b00af15685a4d9b54d00af1b2a180b82e8700ab2e42091f56f6000ab5ed32dc05867600ab7a7f69fd52b3b68a3501e191c96fff00a571f8d7d596f8a00a5ea77f0d0a8e2100b7ba4d922024d4900b312fbc41cb16c400b706334d8e210f400b139dd57cd0778a00b50d332b70ddaaf00af1f1624d7fa40100b1c4327aa18231d00ab8c0ed0d2d783500addf1e75c3d81dc00a71a1b4f813ceb400a59a6f4fe33bd99009d032f11918822a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨244,106269,0xab40aa219ea4b8b00ab4a3884b54f8c70000000000000000000a77ed3ac12441e700a7b774f27a6eff60000000000000000000a1140355483f79d00a1fb98dce0e33b800b50775fddf48a9300af4440374b5ff2e00b336327ac40fc3400ad6fef62565c16700b13e1c56ac62dc700ab50e0ce236a1d000af107082e4a47f900a7dd2c0e1b2362800ab3b6b622c5d02f00a364a59253d9dda00a31005363843a580099493815ca13994⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨281,106338,0xa78b92643c4643d000000000000000000000000000000000000a500bfedd6ce9940000000000000000000000000000000000009dca08d0ebe589e00b13a91f4086544f00ab80c64091e4a7d00af72d311dd15f3200a9b5d8fe7db888000ad7ea1514e45e9900a7946b8586fa2df00ab4bbe75d2b96ac00a51ed0f680363f400a78673aa14c9236009f81ad9b535478d009f4b97f91e7bfae009570a005b1ea68f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106418,0xad7ccbfaf71844500a7ce7ecb35488f900abc049596873ab500a706b2ec306b03200a9ccb136433aedd00a3e1c65880051fd00a7891b17f49921f00a1472af17385e3e00a3b785e0b85cdc8009b72ed87f20e8c7009b6841acd21b30100914cb0633b75ab6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107099,0x9ffb5987a1196d500a105d5e0c17785100a10b480c069d4f7009d17e9ba34d6aa8009d4488eae399cba009d5dc2aed8f19b80093ac18689cc1c48009740bccf4fc7ae60097abcfd456fbcb100a9bdae311fe190900a50d80fa829135800a9036376ff6e47500a32dd8c2250cbc400a70555467a8259f00a10ee34f32d584700a3ae31d1160c7c7009d6d9d131a28f25009fbc974372f361a0097efb924869ed0b0095cf83f6c29a869008943f92807a8b54⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107763,0x9d166634e53bb36009d1f3b6aeda7cf00000000000000000000993893f97d035ef00996c550a8bafb5d00000000000000000008f6a70e08e7616a00934ad723c5e02e500a5e9330afc73b8e00a126b063b9ca7f800a51b1810f2386b8009f485f55a5ba24c00a31c5ecde6d2713009d254c9627b1347009fd9500ec5d8fce00998e49056152184009d017aae8694c5f009500ae899155474008dd93393e9c9598008169aca8a8e1449⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107991,0x9933d4e201c07a40000000000000000000000000000000000009566753db5694350000000000000000000000000000000000008b69fc920d5e2a100a309ca3ea5dfaa9009d3fe9b39a399ab00a132e116bf7958a009b6399eaf6f0c50009f332a1b10b30a000993b81726b243e5009bfa4d832c9c76c00959b2fd53fb81a400990864f38f04d3e008f8218c237a0b4400855be2952b5366800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108739,0x9f1d014ab43ecdf0099560aebc282bbd009d45b303b7277210097773145c262edb009b3edddb3e6bb760095419995d755bee0097f213f78f4a794009172c1e3854b7ec0093b95fd14829a250087a4b1bf60e830d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111049,0x9107693c446eae800911647ca195854800911eb3129bc4e53008b72acaaed1c42c008bf0ff1fdc9d9b0008d1797f9fde3740007f03e9eaabe107b00833dd5e07d682e70083b31bb762ee186009b24e55cf2ddeee00955c621638084b70099453211fbe6f800093708bdc48618c600972ce55248f8b940091246fa39347f760093a3a26bc50249d008d2b3cfb982ce6f008f03caf566a43650083f8706f70830180000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114269,0x8bc78882b7b2647008be09233cb1eb27000000000000000000087215684561555f0087952a1be41d318000000000000000000079878e5c0a0c247007f47bdf3477f2ab0097159a4748bb5e500914625763585d6400952a70350251744008f4c8bb4b2091000093086428ee449c3008bf128dfc68acd3008f61cb22924b6fc0087dc77e36efe8a00089d71a525fb4a9b00810414ba969e3950000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116907,0x8786e22707e14b1000000000000000000000000000000000000830bf018badceee0000000000000000000000000000000000007593c2aa2f4868a0091ec06950ab48c8008d1e28aeee415030091022c43429e849008b1c21c8ed9ea48008dbc493a9e550bb008798eef0af3016a008b2252864e113f700836f1fc6d4f94e900859a0747fbe4506007b87cedafcc939f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118916,0x8d9f95f8dc72e3d0087dfc59266b340b008bac079ce6e21a00085d2596e40ea78d008966bb43a88eba5008343008e9badd510085c2a7e959aa50c007df31a32a798307008131f87e99edf890071e2afb15badd0f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 61596436381898281421986041688868228774285756482081037174499624570

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
