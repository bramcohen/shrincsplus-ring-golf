import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,28⟩
def factors := Factors.ofNum 5476 10506 6188

private def p28 : Recipe := ⟨0,65537,0xd19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨612,65538,0xd7d4bf28dbfc40600d7d634c9c0b718b00d7d72a2d35d274c00d903f76e25537cc00d909cc7ca86e82a00d90d1f35d4ad9a900d726f840d36737f00d78510a5080fac100d7b822a5743612800db36b9d49288f1700d72baa9bc1d885500db8e6ac1272b88500d77eafbe282d9c300dbf226324281cb400d7d7d15baf9547d00dd296f9c6e4d90200d90f3b0c7df5b3a00dd3bef3e5c8f6d300d7d7640b4bb7ece00dba01776545db7600cfaad49472b449900d7d699fe3d733e400d7d80f9f222e16900d7d90502974972a00d9051be3f42508b00d90af0f277400e900d90e43aba37f26800d7298a936359f1500d787a2f7980265700d7bab4f80428cbe00d9b385e2d47de2700d72cbf61d74ecb100db177703854d0f200d7801f5bdb19e1300db5dce71f85647000d7d9ac31110c45b00dba22849790015c00d9105f824cc73f900dbb9cc5c663988f00d7d9f65ddbaaa6500db0ce4b4e0f072f00cfd02bd24b6b83c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨775,65538,0xd7bbdf16f0b956300d7beb8775fca3d40000000000000000000d74fe5cb2afd3a400d75c4383a08e2330000000000000000000d32778eb774377e00d3dac17828a391500dd082d9aafa9f2c00d7dd9e701b3306b00dd0df7bfab3899700d7e2e439eda212800dd04a6560a101c100d7c0aaf338d0ea900dbc68d19c7afd9600d76437b9e276c5600db2d9381bf7ea2200d52edc165f47dd400d3d92a28272dc9e00cb84d0ee21c82170000000000000000000d7bfe79f5a7b46d00d7c2c3be89e559c0000000000000000000d7538268e08708200d75febda82b015d0000000000000000000d3301ae2b09faf800d3e42e35a90de6700db77653c96d2bd800d7e166651f6ac7700db8074ae8e90bd000d7e6eaaf27a357200db740d4343d29d100d7c4b8192a8cb2500db457ce8370780b00d767e781349a8ae00d9afba2fdc03fac00d533d081e24a79700d3420d89fd994cb00cb547b1cce885f6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨405,72284,0xd5e8c1e3e8748cc000000000000000000000000000000000000d51b3559828d6e9000000000000000000000000000000000000cf987626624716a00dbb87b95723b55200d77bc3e71d2313700db82a9e090b8d1100d746f739cdbd91300db36e5ccd65b72d00d5ecd1e1961e9ce00d9b0a09fe9c88e600d528310df561d7a00d7a6892ae3bed8900d14d3892da0131d00cfcaabeb27383bc00c7113f17f2d22fd000000000000000000000000000000000000d5efeb74b499f74000000000000000000000000000000000000d51fac19874a2e8000000000000000000000000000000000000cf9c7c05231b8f200db3be994da90a5400d780b9a47fa3b1e00db16571f456620b00d74b71a2e0b0de400d9c1238715fd7c800d5f40420319e24e00d93a1b5c5ce02c000d52cc388389b23400d733bd88ebe28dd00d1507e3364fc4f600cf3fc99559931ca00c7067cbb91efa23⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨515,79691,0xd9593f1965f285d00d594210982059fd00d91224679ac4a7000d537268144a6e5100d785b39ee63575f00d39407042d204e400d5d3411e85d9ec800d18e88c6178a27000d36ff284c7c530d00cd249efad9c87a700cb0906102ba35a500c1a11d8084880dc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,85528,0xcffc28956394ed400d1053a4cbbd70d000d109ec325661c9500cd5f7eb0435adcf00cd97d9a0257915f00cdb7f5e5c0fdf0138c52c7f44ca3ea0e00c7db2cd7823877500c9482ba52b6b46b00d795ec7ea0e7c1000d3486ebd49e998a00d72901f0107e03900d1d139c8462175500d57d2fa5aadcaf900d10d1f0a7a7f45600d38f78637c231dd00cdcc562ff052a1900d100b25e7f0767500c97f9ba4b8eda7300c73607dc1b799b100bdcfa70b85a85b900cffdab6afa3420d00d105fbb78726a6d00d10aad9d21b163100cd610962913cce000cd996452735b07100cdb980980edfe1338c5376ee3f7f2bd600c7dead12be33c4f00c949ebc2c968ed800d7268a8ea4ad4f300d3493a1aa0286ae00d5b17d3926a51d200d1d26525b7312a700d5178ce56e8872400d10de07545cedf300d327bb73e0b72d100cdcde0e23e3492b00cf83e07319aaee200c9815bc256eb4e200c5cc49e6584788200bdd4b55f2fd7b1d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨667,89783,0xcd391f2259a5d4300cd41b967fa40f910000000000000000000c9ad414219af00f00c9ef071090ad59e0000000000000000000c1b58e769213ebe00c51d34d92a04a7500d51a5567a825d7400cfc01bdb8472e5400d38924e71b2f73d00cf2d3bac45ae47000d1ddf658ced09d100cd47b47276c770700cfe08d57992818300cb0d6a3ad7382d300cd3cdff3c3c56ad00c5b03247d02d84500c3645ab0e50bdcd00bb02bf4ae29505f0000000000000000000cd3b0984a06129f00cd43a84347a14a10000000000000000000c9b0b560974c7d600c9f29ad3aa7204b0000000000000000000c1c41ced86ca25500c520c36c614be6600d39b21abc0d34ff00cfc26b19ae5e44b00d31ff8b19b675da00cf2edba7475dd1600d15fa4acc5df3a600cd49a659dd5ffd800cf6445cd2bba4a400cb0f3e2691c008e00cbdbab6219a9ea400c5b41554541344e00c30b20ad8d2529000bb051996a949336⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨708,92161,0xc97a2845a18fa13000000000000000000000000000000000000c70d5f117668ba3000000000000000000000000000000000000bf595981338b9ea00d164439ae48432f00cd17b944377fb3e00cfe37651266626c00cb6e3f65ed791a300cf1dfc9908fb1e400c98282019c36fa500cd1835c947546ec00c72fe69f41c247400c96543cf8648f2300c187aa8d397f7f300bf870e76298cd4d00b5d34d5b8ccfdd8000000000000000000000000000000000000c97dba2921b66b2000000000000000000000000000000000000c710806a6f5d365000000000000000000000000000000000000bf64962e732d81900d103e009cd61f9100cd1a02b6c90d9c600cf62cc9fd64a7db00cb71615345e043700cda57c28a4a1bfa00c9861d65cd7f83200cb9ff0063a7f7c600c73329d155055af00c90c2c8ef8803a300c18de0c4918d56600bf269d84194fc4600b5daabc6f131b1b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,93734,0xcd370ffa81316a400c94fe9cc768475b00cba0da0a5c4779200c7aedb5f734aaf100c9e20cb7f037ee800c5b6f6fdb758e0d00c7c662b71d0b13200c33be9649906b3600c5074cf0f534c4d00bd0f6326ac98f1400bb125f404375e7300b14704d8d0a8418⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,95620,0xc1a9f8544339dab00c1b980d64b9e4a900c1c3b47e67a6c9800bdcad6be0cc895b00bf12175f1d47d1300bf2b8b72d24247f38b54c2d123297df000b7cc916c55264b500b93a4b3c8f782e100c9eb35c25cf17fb00c57bd2f043a51a400c93f16d1470356f00c3d8e32fbeb4ee500c760f039968b44600c1caa7cc47e7b2900c53474ef77be12f00bf3bb2513ba610800c12d0d6e1889bdb00b96db568a9c240300b738995391b7aec00ada84d867ce352d00c1b0f9c0e09fdb900c1c08242e9044b700c1cab5eb050cca600bdd6712d73446ea00bf17e496d085bdb00bf3158aa858034838b5825f7623b32a600b7dde0f61421ea200b942f3016ef5fd700cd34534e6fb6d5d00c580bb5d0530a4900cb909344f885d1300c3df3c0e0d66f6000c9bb11924b5d15300c1d1a938e54db3900c7833a4c1ef23d000bf417f88eee3fd100c379eebc160dea700b9765d2d89400fa00b9886d7b490df7000adc367ec6008ca4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨854,97295,0xbdbc5a98fd3927000bdcc21534dde0800000000000000000000b9ed9fa6404a78800bb270104c0e015a0000000000000000000b1de0cfc1f8678400b51b768afee24f500c70785e33739ba600c1948fd83da9acd00c55089d1dc3c20000bfeec95dc628b3200c36e4fe946e1b3000bdd7237ac92be5e00c1415523ba269c000bb4738df60d96a200bd5c8ae97d8116d00b5a5a8f7c50e49b00b365bb93a5c706800a9ee3a0993615220000000000000000000bdcc254ef78a78900bddc158251db0c60000000000000000000bb03fe46358bae900bb34a689e977b950000000000000000038b340a1f8b154f5700b535cddef493cc500c94ad1b41d7418900c19fcbba23a7d6200c7a67b03d3d9fa800bffd6ad34fc582c00c5cbdb91795b96100bde733eb1e3e1d400c3936441b9d037e00bb5529f35e5dca800bfb58ce2ddededf00b5c1a1fcf7256d700b5c1165a7a3cb9d00ab2d4621c80231c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨982,97938,0xb9dbef2d25395f4000000000000000000000000000000000000b723e6788a43333000000000000000000000000000000000000af73f5e304ecaba00c313377d582f1f400bda5550df26c1a400c15dba69d0a070f00bd00a249b75c0da00bf7c604e11a55e200b9e933b90932dfa00bd51175080704c500b7530e4f856a3f100b97c035a3cf4cbe00b1897da7ffb915700af89fefeadfcdd100a5ceaa61a65ff67000000000000000000000000000000000000b9f7dd1913553e6000000000000000000000000000000000000b73c4f1abbfa966000000000000000000000000000000000000aff27712eac570900c5597fc8fa9427c00bdb8a57f1dfd6a200c3b709e4964769c00bd0d5890694615a00c1dd83660166f9200bb02b8e7e084b9f00bfa72ca4af3cf9c00b76c7819a57ee7900bbdd0eb56845cf700b1c01e0552e1def00b1ee9c7cf7ab50000a7300ed1c655af9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1213,98105,0xc166900f9dcdd0f00b9d2f35baa3f49e00bfc6c2a872091e800b91d8aad1c9975d00bdec9cbde5dd8d200b7119d0a5982b4f00bbae37d37e809ef00b372bb5c7bcf2dd00b7cc1bd828e5ebe00ad7c99ff8d6e26700adcc31e4512c0d000a3044a91a862e7c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨706,121696,0xb51488460e91b5700b52019a0343f00d00b527b28ea34df7d00afe30f3be55778800b120611a0205f2400b13b12d353ecf1b38a7388f9d91e270000a9aa1625ac9bbd800ab23cca9b10d9cf00bf6bce2d0885f8800b99c44c8f9a1a3d00bd73bcf4663ef6300b791fee7a9b7b1100bb4058df2231ef500b52cdfa03b3c60500b7b9f348f5d4ac100b14c0342fb154ea00b36abc3f8bf593400ab53ffb9299cfc200a944cd2b9eaabe6009f35b69770164dc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,118284,0xb113523f91d4dee00b11e21097e9323f0000000000000000000ad02fba658b7e0e00ad35994696d73160000000000000000000a3a430e111dd48300a5fba8822a51ad300bb4c1060f6a65fe00b576beae69a414d00b95d0a5442e507700b37897a75c4fb3700b737f1b349f4fc200b125afa0682fc7e00b3c77197927df1100ad576f43c3b7ae900afa6fb2f85da56700a77ed9359008f8700a559d131835d640009b53b2b8a71e144⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,116196,0xad21cdd4cfa8aca000000000000000000000000000000000000a92f9b872524987000000000000000000000000000000000000a13941242d28d2200b74004903d0d8ac00b1698241588836f00b5570255d8dca7a00af735e3ce02f5fb00b33abfba86de09a00ad2a6f5bbc7a7a200afda25b07655bb300a9611f517b251f800abc968ac1bde54100a3584bd5e96453700a172b4aa5eee87b009731b50901ba64f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,115173,0xb342e06b0ce684400ad6b6bd48bcd23600b15cdfb8c0cf8d300ab7854b58ae0e3300af41e5e6498375f00a92ee344cfc60c900abdf630ca5e75cc00a5525f064ee7d9c00a7b1c65f5b8f1de009dcfbcfdf852656009d534a609f3c92700919fff2e1d15a71⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,115805,0xa5125aae4808e2800a51d127d66422bb00a5241c8b8ee90ac009fde567f7f4028f00a11f044873d7a5d00a13a479d9018838389709ea0d0b9e19e00998335bdce3ec91009b0961b6a71c25800af4bafc5fc0a50c00a97174a106c9bfe00ad630587f42c3b700a779b2ce346b41b00ab40bcbbfa40ee600a528e845fb033ad00a7c80e628f155be00a14b94731885e3c00a36a148c5c571ff009b354f452b3e2d500991b56773a8a84e008f155992f9ccd4c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,116748,0xa11448c8bf96bff00a11eb7b03ae3bcf00000000000000000009bf5de4f6af47f6009d2e06cc9afad86000000000000000000093841d7cb8059b80095d4adaaa9b16bd00ab4e770999133ac00a570a6d78a0ffda00a96381fb66d5d1e00a3768b3c0c0680100a7407c4a5eb041a00a126014f2325c7900a3d0b0c3560f4f1009d50339503cacd6009f9dd6f6dd3271c00975fd1c8fbb62ee00954ed6306ab13b1008b3da65fe52f856⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,116938,0x9d20ff24a05799000000000000000000000000000000000000099236b7591f8b47000000000000000000000000000000000000912783a0805bb8e00a75115661682ac600a17122ee0b0fa6600a56661ddd1cbcac009f77c2b4a5491ef00a344f88e4f81b37009d297e76f8c071d009fdeeaa1f88ebd6009954de0738c54c7009bbd84187b99ab7009340f8d4dc2831600916c755e5483b00008722bfaccea397e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117005,0xa357b20336af7a1009d75dd6f7c60a7000a16d21610a61d72009b7c476596c68b9009f4a4ad4f4be2b000992b602d005a540009be007017c69cd70095447f6b87055f50097a75683c458024008db8efa911b8d3a008d44154038edad300818acd79c3036e5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117732,0x9510bc145334eb800951ae06fb2da180009521a51d49f0044008fdf28070792f1400911bd5fab810916009134db0b077b0a5008727209512226dc0089919d0229da5b6008b0872c50433fe2009f5c91f7e7e01a800997a2eed05d4956009d6ecf01907db9900977bdad998a50e3009b45db7b16a5581009526208c50b5b110097c79c4951b8f4300914494507066850009368a923663ac51008b30d0106416f9500890d9e5effc04fe007f1121d3eccb261⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118133,0x910d32be32f10c2009117397eafb9d7f00000000000000000008be7b93fbd722f8008d244aaebe11d160000000000000000000832babb0b1265690085b936bc1cb158f009b538f76fb91c4f00956f4a4a6a1f42f00996443ed3cc6b8d00937043816287b5300973d603e6ee6d6900911e22884d6d4430093c6f6a7509205d008d4424dc8380d7e008f915d0d1beaccc00874aef4f47e329e0083821179f8e65ab0073bd000d1532124⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117874,0x8d0e1fbfda68cdc0000000000000000000000000000000000008908df85e35c0490000000000000000000000000000000000007f345a1c4eee26700974633173262e84009160b98a7baef3b00955758a1a202164008f63526ce5d11a400933412882fdb01e008d162446eb81ff8008fbf9b11bf3649d008937e24c22d3c0e008b931fe1c1a1fbf008303f8f4e52b27200797d15677212cf2006b51dd032abe80a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117783,0x933a9c1ef0f2176008d544b73c37622d00914aeaeea134213008b562d7151fbe20008f27073154b5df1008908268aacf0220008ba0f2625caf9fa00850e25b5e6f3c6d008751aa883e31810007b67247311fec1e006f6327909c196f200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119092,0x839f4952120716c0083b7b673b7306fc0083c58afecccd5b0007f17df0b65460a5007f73ea051e970e3007fa13a83be392de0071bbc5753e69c3000770f55346b79aa100777372899cdc105008f2ad0dce1452c0008941ab4d879f8ba008d34fb56512b59e00873c2c8927d1b74008b08ee4711a7a280083cef7731ef3ce5008757df60f39fb18007fbddb25f4ead020081a416da5dba8570077aea26f4b21dff0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121188,0x7f66df93a421e39007f7afbd416969bc000000000000000000079c88b12741788a007b397c36755afd700000000000000000006d4e44728419c44007317ca396c1924e008b0e0d7644b007300852080343feb8e0008911e6ad1be20f100831571d1547993f0085ca54e78ffbd7d007f884c8d9bd2f3000832513f62047ba0007b6df4e652810b1007d88adc5e0f9a2e0073bc0e8dfa811ae0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122775,0x7b3944fa506b65d00000000000000000000000000000000000075b604968317fe60000000000000000000000000000000000006958afa261b17af0085d597b3813d2d6007ff2cebf4884ccb0083d5fad350d73aa007dd8debad6847000081837396ace1529007b47a47859efaaa007dec00001ba4a09007724cb4b15f1b4a00795f1546f871c27006f4e7b81bdbc6440000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123985,0x818d765667b8bfb007ba45c462148bf3007f89688d09edccb00798971e5b2b695c007d3eec002b24ff8007709736e98daf5c007988d0ff43cf6c80071a0490d34c52f000750af69c3f8d1d300659c1075015746d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 27075163813860968835715575423554468208803190437593775602057521

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
