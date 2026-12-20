import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,26⟩
def factors := Factors.ofNum 4265 5142 4425

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨48,65538,0xd5d43d6fe79b4c3000000000000000000000000000000000000d731277c8563653000000000000000000000000000000000000d764a30a11c04e900d910473db1d217c00d5089733bc7d59400d96b6eed5b3f50500d56150e2752f9f600d9e49db5d6ba69400d5d4bf25c4d16f500db424b5a7d25f6800d732ca541b0139400dba4f607a6a7ca300d770c30b3dd9dec00dbc2f07dc56864d00d30660f6a37d64f000000000000000000000000000000000000d7212d9fe5b0bd1000000000000000000000000000000000000d778ad1212764a9000000000000000000000000000000000000d7b70982f00f07f00d574eac8ca520a100d547020768e4eb000d5f1b88a622f83200d5b48fb54d4b08e00d74bb2c8bb36c4200d7217f0abcfaa8400d7b89ab3a25166800d77abadf75e94cb00d91dda3f12826ba00d7c6423068cb9f500d91ec204108b7ca00d31a683a8de638e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨139,65538,0xd79f28ecd6cccde00d7568956e59746000d7c40906cdf5c2c00d7721004a49eb7200d7d9827e56b2ad700d778b4403bf2f1a00d7cd2807fb0862b00d755f7bd737e37800d76c64d3485160100d57ecdf446d5c5700d38a95e29c3a8f500cfa97155eac3d02⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨420,68892,0xd5f560b0bec055000d5fc0af0961025000d70035c71d382a400d5339f27b73b84800d54bccc50327dcd00d5599387068c68800cf8cebeb68ef64200d1a0cae8667df6400d30ba56f2a3163100db894b3417c100700d75866fd1729b6600db6c5a1e362cb1e00d73a5334745172200db3a5a93cbb2c6f00d701b38305b19d200d9e2d1f4da405e100d562517b44ecdb300d91b9caf35dab2e00d32fe85d4bbd0aa00d39917ec022ea7e00c9ad866686a4c4300d5f1fe30534153600d5f8a8702a9123600d5fd090dcef152e00d5310ae353bc2c400d54938809fa884900d556ff42a30d10300cf80c305586a38c00d19ab6755e3b60800d3089b35a61018300d91334da4480e7f00d756487f58c743000d7ff64f90a65d2300d7385cd8361bf1300d7ba66d11f4b07200d7000242cff21c400d754ff743ca36b700d55fbd36e16d82f00d590e1288f34cd400d32cde23c79bbfe00d10b2c5e76bd18e00c992909c4a275fd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,75997,0xd3f907e9b2514fb00d5000cb8c8dc7b90000000000000000000d30dbf21cd51d0a00d322245c26da35c0000000000000000000cd22f038eaa546f00cf169fdab28e36e00db046688dfab0d300d5b886fd3f73ebf00d9b312295f03ef200d568b04ab12bf3400d94d39cce2acd4400d5027c46b521aaa00d7bf4ab5543a01c00d32f86fbf986f4400d5b74e414867a9f00cf80c26204070f400cf1fb8ca0e70fea00c702805cd9ba67e0000000000000000000d3f136e437728e100d3f83e6740ab2660000000000000000000d3082ecf1d3b41300d31c7991eba24230000000000000000000cd0bb2fb1fcd23d00cf0a1186f4cdd2900d76edde82bd244700d5b2c7ebd88345600d733a03247e1db500d563c0e2da4a9a800d5d88fd9de7bbe300d3fd16afb14392700d53e812525a28d900d329cb6639f966800d3399f64fa3fdbb00cf73a15a7a880a400cb8c435bde9118c00c59e13c1269e4e2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨493,81159,0xd1aab1b86f96315000000000000000000000000000000000000cf9ea39c6382ced000000000000000000000000000000000000c9ebded025c11ca00d908c40aede73fd00d3b536eb54af98a00d79cca12e18015300d34c98e5e89c77600d7229905ea3948000d1b01396cd065e100d55f1b5d02c0a5d00cfbb013f27f06a200d3274525fbdd12d00cba797e80bede8e00cb606729c0b416f00c30738586b10f94000000000000000000000000000000000000d19e8025d1828c0000000000000000000000000000000000000cf8e4ae2b8d1e5c000000000000000000000000000000000000c9b0b16597ceda800d576b2078009f3300d3ab7952c053f7b00d525616f9b0ef0200d3448938361df9900d39e706d1e7899700d1a3d0437295bf200d1f76e054e0dbdb00cfaa4d0f3b2d6bc00cfa97cc4e961ccd00cb86c2001fb334f00c7ea3dc754cb46f00c1a0956bb99e794⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨418,85369,0xd340472799928e000d16077870736dff00d1dba80c02739b300cff7c35744a6e1000d139b2c39f6d07200cf2a7d2ebf04c6200cf5c0089344cdb000cd08cb995da546c00cbfda290fdf9a7600c75aa12d9e2ebc600c51bd328ae9ca1b00bd688cddbaed480⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨286,89154,0xcb6547c63e3dc3200cb6fd7bc563d91500cb76c79ec13283100c7d9a3bc261eefe00c91243748b6db6c00c9279931409e47182c11e681bad8245600c34a89939c9790700c3b5d6cc691448600d340e70e96d46e600cdfe92446133ef400d1c21c7741ec2a700cd59ca86ced9b1100d11357570052e1a00cb7b8184b03341d00cf129721e1af5ad00c9352303d2956ea00cb5193c2a23304f00c3f78230dd667ef00c33c1fcfea440b200bb0cc69854d9bfd00cb6629ac24d6b6300cb70b9a23cd684600cb77a984a7cb76100c7db4d26dc4944d00c9131829e682e1200c9286de69bb371782c123954911eb3a500c34c3fce7c3f51d00c3b78d0748bc09900d19aac907e4780b00cdffa4acef278de00d121bee5940961f00cd5a86d1a1d903500cf64484eb64236e00cb7c636a96cc34c00cd66d862fac768500c935f7b92daa99000c9c2e21cac4111800c3f9386bbd0e40300c1a228b47db05df00bb0f69821c6b05d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨396,91914,0xc7babdc9d3a444200c7c70869906e1ef0000000000000000000c530ace43db1aa300c55ca39a95f691f0000000000000000000bdee75c20fc874f00bfd00ca1fad62ff00cfa68c653ffd90300cb4c055f77a424f00cf1f94ef309b3d300c9b402f00bad4d300cd55ad93336fb4000c7cf95786dd312400cb51987c4d8c09d00c579e8bd2696adb00c7bfe3c7041d94200c143b657e05d62b00bfc2a9d6edd9c3400b76f22c87ad9cb20000000000000000000c7bc98310f25f4d00c7c8e80a1bdad7b0000000000000000000c531e7c61df591600c55def8a0372c830000000000000000000bde963ad1879bc900bfd0d3ee924396200cf0ef5c052893bd00cb4d6a175a6db4d00cd73123fd62d21900c9b5d16189f78eb00cbbacb25a9c107800c7d178a813516ee00c9b8d8c2cda91d000c57b3f7ecd0a93300c727f7957e8825d00c144434c49b46cf00bf2c4c9611263c900b7549fcccdaa383⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨468,93062,0xc5167a37844a818000000000000000000000000000000000000c19e6c52a28d14c000000000000000000000000000000000000bbac32b1cb5fbba00cd0858e73b2b1ec00c79d516f52edfef00cb64109e70c8fd900c70cce5494e7ba000c9a43dd4a06c26900c51c680c02e126e00c7a0483f9a4a8d700c1cd7c961a98c9800c51865ea8ea8dca00bd67b7b8383f6f400bd1c623f7269cbe00b3a82556cfe07db000000000000000000000000000000000000c51db5c009db731000000000000000000000000000000000000c1aaee2f6496b5e000000000000000000000000000000000000bbc0c059e31e86400cf2a19c1418930600c7a7631ea9e48ce00cd91877dabcfa7700c71353b38715bb600cbd9e679b6a7f5f00c523a85ad82336300c9d56f79394df2600c1da1ab5fe88ecc00c73c336df1c00c400bd739ff43eda49800bf40b20aec55ae300b39ba14e928e767⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨957,93472,0xcb6edf54d352b6d00c50993915bc5b9800c9ebd3fa7da71d200c35839157b8721900c92032302d743ae00c16a55d65da649f00c718f20e3b2d5ab00bf1ddcb1418bd8300c3696cb4a34c37a00b98d5a4613c207100bb6c849bff9cb6900afffdbdb40fb241⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨596,98998,0xbdd319bc837384300bde1935970d150900bdeb15170a8cba300bb252b3d2dc5e5100bb50fefd36f3a1e00bb69f7d984b2a1900b3a1e8f5dde239f00b5a5f83878ecd6600b71306258b69ed800c72c4375d582c4000c19d0e0da632ea400c57ba73ec50e76e00bff7aeb95b6aa2200c3a27670b3ccafa00bdf18f2e62bb69b00c17dbeb2606022d00bb79d0879e0f60600bdc7d1f66150b9000b73a376ef02f81100b5eaa01d83b97cc00ad81877b8621619⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,100111,0xbb26fc132e76c4700bb2f258354cb8340000000000000000000b7895d6754be9f800b7be1ab6c758d380000000000000000000b14d88a5ff58e8500b32b0a346f62d8900c37e2aa6c1b9f8100bf01e75f039aeb600c1dec5f5ff2799e00bd382506c20263400c10756b35a33d8800bb34d41014764ef00bde983a38f5ec0300b7e12d596b85a5e00bb3c09e9e60d9a900b39b10fb01569bc00b34dde1c094271800a9da8ec1f777737⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,100271,0xb7801ba178ea5dc000000000000000000000000000000000000b513b6a10bca423000000000000000000000000000000000000af1d81a203590af00bfe4ddeee5c06a600bb4473cfbbd329400bf2fcc8bfa9093600b9896989fc7db9900bd4fcb83bc925e100b787ff644a518e100bb3adc8af9bb20a00b530a6c22f0e98500b798d2e8069e00e00afd22f16a12c69900afa079b12b8bf1600a70ed0b6139e06f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100525,0xbd383038dcfad8800b79d93bf359952200bb85e3be7309d1f00b5f382d4c4800ae00b9ac0e8f82a054f00b3eca03888fbc8200b789b2c7c9e788e00b16e3c2ab611f0f00b3e3ce359894f2000abda9a47cefe81700abe2295c9ee704500a3152a75654055e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨319,101665,0xb11ac496b1ec6ae00b1237be554e2ff500b129355ac44c6b300ad58a1eec13b5f300ad8c6ba324396ea00ada9edb24de30a482a5cb93991bfd96e00a7d947ba701127c00a9361930d000ed500b9936804ba673f900b50714d53f11cd900b7f0c7f042c2cce00b338925ecbb183e00b70ad4a3c302a2600b12d1bc303c973900b3da22825a2188b00adbca73b4ae508100b1120332c4556da00a9630e34ff8861900a91e4596eb18f99009f9cf61e8143744⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102587,0xad640d3ef06ba0c00ad6dea720014dd20000000000000000000a9cd0c6c3b01c6e00ab059cb632f1a9c0000000000000000000a38081bfe08e0f600a5537b8e591b71400b5fbca6e31e66df00b14764c48b9adda00b536645dbc71d1400af829bbcf3a37fd00b34cf963a79b49100ad74c8371e5cfd300b12d4fb03ff8dc700ab1a49d4238a78400ad7952eeaa36c3d00a5d2f903be9018200a58b2a2b9633f4e009d0ebb247724bd6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨354,102700,0xa9ce71efbfaf89d000000000000000000000000000000000000a7435c0975ab317000000000000000000000000000000000000a14cba4d90f0eba00b340ba505e4a5c600ad9a76fe03de4e100b1885c1d945f1d500abe5c3e8cb978ca00afa71a4ef22ba4b00a9d7f9196ea0daa00ad82c31738b85e900a7656814116a86100a9e96dc397b6e5400a30b8ad21479e9800a1f4c5d44236fd1009939c27b25a4f16⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102889,0xaf9b5c26f3f58ac00ab04cab6e0de63600adf5f62bc7e409c00a933ba4343d99cf00ad0d332f817061900a7287994d6c73e600a9e3f9a9f4607ce00a3af2d2f98644f400a7237e3db062636009f163dd4fb2bd7e009f24eb062e5895a00952e7284e808fc9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103594,0xa3587debfc4d99800a362891f281562d00a3693d02e11a89e009fa64c610387ff3009fe11b136719d8800a1012ce74c59b880099140c81ad2fd7e009b2a5604037f792009b7aa7a730ffd9700ad04f98829374c800a749fef45719b1100ab3b80b60231f5c00a580e90406e0cc600a94d51978ca5ce400a36dad53b92c5cb00a723ebcfd5c756900a10b9f31a39e7fb00a3503d76ba0ff2c009bad98c6f151dfa009b472384f1b22190091c58284c5c9b3f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103864,0x9fb51161566f52f009fc0a92d16245ee00000000000000000009d1e3b39ba9e1d5009d425f03a66361e000000000000000000095da60c4d48f83c0097b1e0dd37bf0bc00a942a2d1b2cd1d800a3978536a5055e500a785e109964e32800a1dbe40544c740e00a59ea1c2672fcb6009fc89b20654103500a375165da53cb28009d5a0637ae24c72009fd4a0fa1a83370009922a004eb306ab0097cbb14f7c6d57a008f3126885673bad⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103313,0x9d12c96a40830c7000000000000000000000000000000000000997e0c7c696f07d0000000000000000000000000000000000009351661ebd3cf4e00a58654d800b815d009fed52f2a69cfc100a3da14d98c9625a009f21e501e7f89ac00a1fc421f41ef0e8009d185a807334edc009fce073a021b5960099a62059a338f78009d2191ffef2e62700953078749e13b270093942fcf92e1eeb00873e4214200571f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103229,0xa1cb270c083867f009d21eaba2b13af600a116651433a2dca009b53b9f3a27afc4009f27caf89cfd934009942ddff544df84009d051e0bd9e529c0095c46838f34f761009927ca3deb23d35008fa67148c843f3e008bc1e0f14da4bff007fbb9a08da07970⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104539,0x953951289ae94ad0095483eb646a4a4b009550b27cea2ffb8009133c0bee2916a1009180d2d444182a70091a6c451b7a7f1a00871473f947a9ca4008b430561ba37c07008bb8c7fa01dd174009f081688a970eff00994bbab1b1257a2009d3a3b7740a25f200977b7fe0c060b9d009b413e6107c6ab800955674d74a0ee3300990752f1cc52bc00091bebcd592b1c560093f62aefd894f3d008bfe66733c8d60f00839c83595d1558800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106525,0x914695560d110590091546d550388fde00000000000000000008d42ceb3e29cd6d008d904c43710c1a7000000000000000000081a078e6f01e76b00874d16d4f247b5c009b1ec73bae68075009565651dad40c8800994e538e23db80f00938fc32b0f3b43100974da521d93587f00915d9f85228262400950dfe572d56c09008dc01ca338c7e830091127b1bb3c4f0f00890778ccfdcd0120000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107827,0x8d5553f7ead3ff3000000000000000000000000000000000000896b3feb5a970ea0000000000000000000000000000000000007dad7404c3c7bbf00972af9cd42d3cdc009172aee174305270095585fcf3d474fd008f997c6f5a8f79b00935364a5abffec4008d60a3030dddcfb0091101371e11070a0089b46f36523b79d008d13e2f1b49510e00838e335264345ec0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108882,0x932f7346d27d135008d76ac1ea52d25b00915967983a3293a008b981ef3fd8bb78008f4d774a1146146008954aa7040a98c3008bff05b5af02f3a008575cfe8b19ce900087c3fee3f29df67007b00b36257e7e3e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 24794242187035732338410333411958248123320246439590691211102764707

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
