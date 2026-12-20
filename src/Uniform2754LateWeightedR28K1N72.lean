import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,28⟩
def factors := Factors.ofNum 4253 5065 4402

private def p28 : Recipe := ⟨0,65537,0xcf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨33,65538,0xd71318cb97fd20600d713ccec72a52e100d714433a0d2e2dd00d753093fc08b60300d758a8dedff9a4e00d75bdd25b7e33de00d7327691c569f3f00d75fd3b6ebb712600d77872c31cee48000d94d1f93dffaa4f00d542f42c1ceec1600d9b762b6e40f71700d5a9a0a62aa7ef900db1f97f6ae8367b00d71493d36e2fe0400db7372be212ab8200d75de5aa60aaa2b00dbccf6aa562295600d78784479eae71a00dbc026d7656e52f00d1da93f4645e9eb00d70f67799be5d8900d7101b9a768de6400d71091e81116e6000d74e30f97078dcf00d753d0988fe721900d75704df67d0ba800d72c372e9dd53ee00d7599453c4225d500d772335ff55992f00d5c1a7167ae829000d53ec909c37ef2700d72898b3c28d74d00d5a40f3a55b6e6400d78441116148f3500d710e281721898600d7f51055c0271d600d7590d6410981f600d934ea7364486d800d78144e47719bc900d918a16c561d14c00d19bf0163cc03ca⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨52,65538,0xd756fc4f64c180300d758a4a1a4492870000000000000000000d7262937b3ee8fb00d72de4dd99fc16f0000000000000000000d3bd3442a4e26b900d5231da140d8f4e00db637dd4893c17500d74567fd564d2a200db7cddc29206ab700d75a2448fab654400db877069f59079100d759c6790b56c3800db748a3bdc2a8e600d732da44f1ac16a00db1fd89e71dd2c300d5522ab4dd1671000d73d2adf9554cae00cfb1ebb38cd3d750000000000000000000d74badab197d1ea00d74d50864739ed70000000000000000000d7194df54c315ae00d720f0bf75308ba0000000000000000000d382d99b96a4d6300d504f9fc000d8f500d7e5c97822c9a2d00d73c76750a0d62600d9049e37234ec1200d7500f6341fcb6600d90c4c4ed4145a200d74e6ea4810c8ea00d7fff4fc7b46b9200d725d660999c64400d78afdea459836000d533704fc201b2900d3a1908a634d02000cdb20d5badeb2c5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨41,69750,0xd5dee732c712561000000000000000000000000000000000000d543a8a39d25985000000000000000000000000000000000000d1c45925dfc468c00db734f14e77c26d00d7449a66d1f01c200db560228ef4e4a400d7269123200c6ef00db26291cfa91f1600d5e1ef2666bed6c00d9c5fd1cee1c85f00d54deacb6dee30200d911e3f8d5980e400d31dce79ef0b3ed00d501f9d22018f3a00cbca1d97eeadddf000000000000000000000000000000000000d5b98ddab11eb90000000000000000000000000000000000000d51df5d95831428000000000000000000000000000000000000d142a9f862a929e00d9000fda668ded400d7332efcc8b178500d7d915a4ab855cc00d71463f07d17e4f00d797f71a65a95e000d5bc7deb0848d6100d73be69cd1b8bd600d527db5cc5a7a2600d57ce752aa13f3900d1b357d2de0465000d1554453b085c4600c9e1dd5fc9d6e15⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,76967,0xd7559d94d8cca7400d577aaf6d34881c00d71f4142b47c6ca00d52e8f257daf71500d5bcaa1e0fcc54900d3a66fc8392aac200d53147a5ab4a33600d1d9ea80120aa7700d33c6818ede1e3d00cf0ab7b6820e7e600cd94a25f642772000c710ba1e5d5a322⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨401,82238,0xd143c1eb2eefa3600d14b3b4f4bf342700d15023f8642a2b500cf13e9b1f6e23b000cf356b92aae1de000cf488321713972000c7be980c6c3035f00cb07c537a70567200cb5a55af9f58f6700d7b54a4c7ac5a5500d3671733700883700d74f46b0b1a37ba00d30c2991415a93200d5cd71ecc57402200d1537c1feae81d600d50e7934ae7d12600cf54a09978c80ad00d1b9d2581da485d00cb8cdd61781af3e00cb55e8cf4b34d9500c311c0bc4aada2900d1413a1ccfe3a8700d148b380ece747800d14d9c2a051e30600cf11098b510f76c00cf328b6c050f19b00cf45a2facb66add00c7aceaec6f7a71000cb0359efa7d7f5f00cb55ea67a02b85400d531181604e3dba00d364a1b8d9fe73600d3d60d4c6eaa9c400d30a4dc4038a63f00d344aca9fdfc43400d150f4518bdc22800d17f0deb4955e1100cf51c072d2f546900cf3ba2d463e893500cb88721978ed82c00c7cbc2a7db5509c00c30688781c7e5c9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨457,85800,0xcde5e42f2a12e9e00cdf03ac27e5e0be0000000000000000000cb9bfe24f90465f00cbc876f881fd5fd0000000000000000000c5865ed149847f500c77488b87d27a2900d569c4e136b464d00d1244194d8faf3200d509e48f768484700cfa1d323343294b00d35dfbe69639c2d00cdf765e5ee25e1700d18b92e7aefb60d00cbe5e9bd84a9bd700cf3ec0c88c287cf00c901b4ce91a227100c78e4b04c73b5db00bf5c5bc8e11f1260000000000000000000cddd3959b80ee5c00cde780f20c551480000000000000000000cb91b487825564500cbbdf2568b71b260000000000000000000c564010b6262e4b00c761fd615a2b6af00d1fa4c3e95d8aa300d12002ed7f4602d00d175f0c6751788300cf9b6c491aa22ed00cfedcfa9763829a00cdeea1e0b9964a400cf188ff35d5c2d900cbdb3fa83e3f65200cbc6c93f718380300c7f009044c1d9b700c5120c628f6d49100bf1f4125187245d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,87869,0xcb5ffb9bd425475000000000000000000000000000000000000c92e20fcd79a053000000000000000000000000000000000000c35ba8760a06dd600d3123f55e0497ca00cdb719da258205300d189dc259e4b4ff00cd325cefba14faa00cff8c223a84467100cb65dd22aa9d1c700cf1439be9004fe700c94892a79a35a6600cba54a90fdb6f8d00c5244680ced9a8a00c3fa3829facda2800bb84ba085597da6000000000000000000000000000000000000cb54b9e0debfb42000000000000000000000000000000000000c920a25ca21b312000000000000000000000000000000000000c3302429d04255e00cf806decd1f921600cdac47993ebf94e00cf156ea813e9c4600cd2a21b4b9a9f3000cd64b5997da318500cb5a86f371db86900cb88921ed6ce6a800c93abbda4c9590900c92d44f2ab1430200c50c2129d01861700c15e0658b8f923b00bb3081151eb1f01⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨407,89569,0xcd13f7bffe831de00cb2c7bf0688f47000cb868dba1b64bc800c9981d65743d74100c9e826407581bc800c7c7287f239bf0100c900e131a1b505b00c57c30b577e029f00c56987032c4f6fe00bff3fd9b9e78d1c00bdad0326549134900b7177f15202b10e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91588,0xc5079f18a427b6b00c50facb25fd798800c514f6b2708c9f000c15956d293461ab00c18f19b4f359efc00c1adbb9c4c1ab178eb9b2a39ae2c2d7000bbeae4fdc4521f000bd42d5c7513ca1500cbfc26b16a5b3d700c78fdc219e37d2500cb5af8851b8d84600c70768123d445fa00c99ca6bd5dc4e2000c518912b1803d0800c791f5b2d78817300c1c12bcd2a2f77c00c3ec456e005e8aa00bd723272d937bd600bbeb33dc0d1c32200b3a904f97c26ae900c50d96fef42cc9300c515a498afdcaae00c51aee98c091b1800c1644eda704120a00c19a11bcd054f5800c1b8b3a42915b758eb9f4c77917f6c8500bd00cb44c2bfaf900bd4e2e8d31d341400cf0790f1b57223200c7978ce3c2dc79800cd67ee6d9464fda00c70c87bcd452c5d00cbac10b7d0958cc00c51e89116808e2f00c9a0f97055b51c700c1cc23d5072a7d900c5fea8c5ec4212a00bd7d8b38b9ce5d500bdfd8cfbf5598fe00b3cd16f0ed94cac⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨625,93122,0xc1465f4d71ddb7100c14f8a6a05081840000000000000000000bdc394432aa836300bf01906101009b50000000000000000000b77f453d5ce388400b961a71a2fcb26500c940634521d99e700c3f4d04397e94ea00c7aed5f2d265a1b00c344e1361a7195100c5fa421b7bc05fb00c155ec030eac24200c3f1672f359605100bf16b646a3c3f0a00c14c286b6c3890b00b9e73c9385dab9c00b96209f0d06209900b11a366172bf5860000000000000000000c1569225128427300c15fe096c8c50160000000000000000000bde3211a83eb6f700bf11c75c301733d0000000000000000000b7d41cdb6574d9000b98c4a8af9c22c200cb4c5afa66ed4fa00c5048b3764ca25100c9beedd0b4618d700c352ad7c8c96b9f00c9069599d147dfa00c1665a42369555200c701fdccf48337d00bf2734af1cddd3800c35890adef736d900bb0a01cbd9e678200bb6f436fdf2ab3000b1680f84ac55d94⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨703,93478,0xbd9eca5621847d8000000000000000000000000000000000000bb3861b90951bbe000000000000000000000000000000000000b55282e6d18e64300c58b8476f67b93200c134a1ae45fc4e000c5096f5a26efbde00bf903aef692c75300c338d1df1f0828a00bda7930ced71d5a00c136dd314ad3a3900bb5aae477f5165200bda825f98e0586a00b716b7eb5496bc800b5c66f43cfbd13a00ad47d931aae8f70000000000000000000000000000000000000bdc174493b9eac7000000000000000000000000000000000000bb5bc9c6184e669000000000000000000000000000000000000b5b014dc0290c8b00c79a4a99a81090b00c149314562b96a600c7135992f50412600bfacdc669510a7300c544813604a0e6b00bdca8c5e609ad8a00c34279d4722f2b800bb7f3497404074500bfb7fde4b0639b600b7499fde2e5ec8b00b7d768cbc82f93c00adc5ccb874d85ef⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨773,93447,0xc3fa9be67ba023c00bda3553f324d63b00c3540648707ed2000bd122247d9f292d00c1900752193df3600bb25cf0fe26187700bf89471d2d5158400b7e1e160b476da100bd01b6cc9b8c2f000b377147273ec0cc00b51000528b70a9f00ab027756cc6cf1d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨481,98105,0xb78b1059333c58900b796b3d90d9f27b00b79e58b2a75e78100b50536294d264f400b529f1a40c1fbf200b53edf9d78e92c700ad9652d969d4b2600af910293e5f18d900b104c8d9fb8ab3b00bfe78aed58331f800bb4f1784a2b95ff00bf37c77c3b7e8e100b99e3ebe84b767400bd5e2527b8eb7c500b7a38de2fc9b0bb00bb4932010d5bbb700b54c2797ef8b7d300b7a0c2235b83e6800b129ad18a42eae800afeb799b39ce87000a788e7b08a2957d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨329,98981,0xb504e85f72e1f2b00b50bb214ba4cc9a0000000000000000000b16cd765152039900b19a493c395337a0000000000000000000ab4d8d02fcf146b00ad23079e43d70bb00bd4286a8f48365300b7b49c3d648647300bb99926d970de5f00b70c5debe50184900b9cbaac159e0de100b5106aeb543e2e200b7b77a20c1f343e00b1b878470147f3100b52867e86c0981800ad8cd6b8aa2204900ad565f8c6a70cea00a3fa094ea4beebb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99134,0xb161351501991f0000000000000000000000000000000000000af072333abd8649000000000000000000000000000000000000a92471943a13c2f00b9abad1f69583a300b51f0002c73798400b90f811bcb6d7b500b3612b54496369000b7319bfe78bea5000b16803ae0cf29d200b5256e3d8bf224500af20bb3811311e200b18a285571e680400a9d0135af60a1af00a9bcc0566d6393200a12a44c56fa5b4b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,99522,0xb71f1c380820d8b00b17d2ec7a7bdf2400b56aafc17f68e4500afd249703a30a4200b39478b5e25b68b00add506ee519c49e00b17bc5e501251fe00ab673cf70a16c7300ade1f443c5fafac00a5f05df2a138baf00a70adc820506ce3009d41dee3ad70cef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨324,100773,0xab17946d531b84100ab1fe0d8731954e00ab25541a5023b6700a760f3a14792fd200a793c00c2d04de100a7b0b1c98abef048e9ffc9d0fce98ec000a30009c5837fab100a34cdd78fc93b8800b38160587c5301400adf78bac9c123b800b1df7b30c195c3800ad2ea1ce1d5317f00b1055d2e852707d00ab290aaea64a1ea00adda4ab3da71c5000a7c30fbe0d7509600ab1cd659756671200a37be244f3a946b00a3456b1dade88030099edbc4f97f95cd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨297,101742,0xa76c809f2dcf80400a776222bb4a69da0000000000000000000a3e9228177de26200a513a8a451772c800000000000000000009db5a9d4726c0ab009f7b1e6dd2879b500aff6fabbedaf21100ab44c390742424a00af367990f8aa9fe00a983cb9ec5e991b00ad51d87730f4f2700a77cd582d82a2c600ab37ef40f42a3a600a52851ae7285b6100a793feb02db849100a10108805848468009fd06fa2a093b4800974cf7de1c8a6fe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,101878,0xa3e9835819d5f5a000000000000000000000000000000000000a16171a557c58760000000000000000000000000000000000009b8736b4aeda7cb00ad49334ecfba24400a7a5d657a53302000ab9693511b7dda000a5f8a5a30a3203e00a9bc8378bed0c6900a3f314e5154ae3a00a79e2df4813f05700a18435378d0e47200a50e5e80c80df2c009d32a82746243b3009d358db4b0b6106009391a48f80378ad⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102088,0xa9b542dcd7090ca00a515886fbc462a000a90d4539a49b69200a34af469c97577f00a724c334bd16d1700a144891a4a5c0ff00a50c5caf8eb3ebb009de6316b232042300a14e7796a742f5000994f6f3f59e0f29009978ea5fa055063008f9a01f23a7319d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102779,0x9d87c566b047a3f009d92c3f5757318e009d9a1a40cd509f60099f19ac7efe5046009b19f5336a2bb43009b2cb389118228000936533568ff260a009573dd39cf223200095d4b157ed49eed00a71f3e2e18c3bd100a16ba670da9198600a55e94c729391e3009facd4c4523e54a00a377b19b8ab27dc009d9ef61e52f73cd00a150178d40d07eb009b387b0e2fd6c24009d92b7252ec2a720097090d8bec8fb190095b93e9d5880633008d39ecc75f50336⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103023,0x99ea5bdf338444a0099f76090cb73698000000000000000000097442a6453920bc00976dbbcc39325c700000000000000000008fcfef72491a51f0091d892565f2a6ac00a3634aee2309910009dc09ef1781badc00a1b0826dbf9ab86009d0821fbd434ca0009fd076424802240009b002553b6e96c8009da7311201314f8009788eb0bd49bee4009b0d1024bad5540009346391a3aa6cc00091a383dd57e956000857028d32f7ce6c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102890,0x972a251e56f59b0000000000000000000000000000000000000939799dbaba461d0000000000000000000000000000000000008d067169d6c6595009fa692874993891009b0a9e92a8000e8009f018ec083860a300993a8cac7501b2d009d14dd85767a59d009730649321790460099f6bf42b6881510093c574b247cbf210097336a4165ae504008f2409c6864447d008b06243f87077c8007f1ae17fa77389c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103386,0x9bf29ca6371e23c009739f1406430c0d009b2d39d781082c600956e13c6aae9c2900993d2f1460cf18b0093572c579cceb5e009711bf0428de242008fcc330bb3b3b3a00932143bdcad4ca8008935ed7208e2ca9008306f94e3e544bb00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105481,0x8f3c90d904877d5008f4c6ebfde2f3ec008f556a9c8718bcb008b177fd62016d35008b65e5c06f08910008b8c7e8c1a8892a007f7ef59a41cbf1d0083d44d42cc18aba0085408bdcf34e74500991a4cc373a8c20009360871a01e47f400974be25fca0938f00918d60e0db56a2700954be48a5bb29bf008f5b89b0d2adbb400930408bcc4bc55b008ba4e0c20728c37008db09550b2f70980085739f6ddf100270000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108267,0x8b353399ede75f3008b437c87ebd0af40000000000000000000870bc2ab84b783f008757c7a2810d82000000000000000000007b207614205fac0007fe2e5ef8af86f60095279bd2d960634008f6d19d83813dda009351b7e603813ab008d8ea2f7ab5ad70009145f745e966f62008b4cf7db6e55f24008df20789647b44f008786a51048040440089c03f51818084b00817f34aeb4141660000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110190,0x872eb832a1f69bc000000000000000000000000000000000000831e78fc616e6c4000000000000000000000000000000000000772973c4ec9ddf90091244acf59febc3008b664b58ed1a6d1008f481a67dc2c2aa00898010641a7932f008d36eeeef803ad9008739e4fab2517600089d62ad5ef46dc8008363af0d00f40ce0085b264c816053b0007d20a597d227f010000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111481,0x8d172e699ca4f1500875481bf1badc50008b3552f0016dfae008567a399387c39500891f6d382eeef5a00831d8d7611380300085a2610126ff116007f1fda6239268f100815bd0dcd23515600736398e8f34128f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 15691103803738132392555392874272669107807060101910717772362842554

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
