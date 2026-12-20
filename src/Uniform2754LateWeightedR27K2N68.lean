import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,27⟩
def factors := Factors.ofNum 4261 5115 4417

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨45,65538,0xd5d4b54e7e7d3c500d5d573b1f2e955f0000000000000000000d72f6e992eba68400d73202a533b12160000000000000000000d75229833041fad00d765f958ad083de00d910f6c845d67c700d5094141870e6d800d96c5a361bdceac00d562350baf8ec3e00d9e5dd71435198300d5d5f567d01f79100db432cd3279fde000d733a57cc94ef5700dba654c3ad815ed00d7721959d921ce100dbc58fc0eeb18d900d310b0819bbcb2f0000000000000000000d71fcd844d81a4000d7204464b6bb0310000000000000000000d774592f4ac54ad00d77791700d382520000000000000000000d79d653e1b8e69800d7b622d804cf3f600d573e4afdcba0b200d545f3ce111e87900d5f05c066897a5400d5b3287213aebe600d74aceb186dc98300d72095621c9248900d7b77d976b2301b00d7799c7aa4deacf00d91d48e6707b33800d7c5470f7b916b800d91f09c7edc363d00d32462504cc517a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,65538,0xd739124b42dbd5d000000000000000000000000000000000000d71a0c64ccbff15000000000000000000000000000000000000d51de3f091a8f2a00db35a4794ca164b00d71cb11cd3084d200db50f5e5967940c00d733dbecd46cc7200db60e088ce15e9200d73a080cb3a981000db57a7591cb236e00d71e5ece38d9e6d00db11fcfe2e6cd6f00d548f0b86304b1c00d74bf26ad340e4200cf97b35adc17da7000000000000000000000000000000000000d7806d5db6ac5b1000000000000000000000000000000000000d759e1c7e8af987000000000000000000000000000000000000d55ae9c21b63f0100d7aaeb8b0a09f4d00d75dda86a29c5c700d7d13246322a43b00d77a3d924350bdd00d7e7e6b18e7912b00d781a042b73a30c00d7dc3b3f5806d0c00d75f4771eede43200d77af1f79cb6b1e00d590ac47e2a532500d3b541e0e28dd8500cfe39d33b644e37⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨164,68778,0xd7c8deb797e40c500d7642cd7ddbcb0200d7aa36f2094dc0900d74694863d29e3c00d773946d403683700d70e27624ee2d9200d72303c3a69033600d57a21f5b08de8700d5618dad99bb1d000d33f7618ac9b9fd00d128596e11e0df200cbb360a819b71d9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨348,75666,0xd50a9deba497b2a00d50f658f39038ac00d5128935e68b37a00d316209ed85633500d330dcd1e0323a400d340188d1dd67dd00cd0d921d1ca95e500cf3cfd522e28d0600cf9fe18c4dd3c5500db131736b080cbb00d5d2126a86693ae00d9cd9f9e82aa8c000d57f63791a4d42f00d9636b2b96db49100d514acbb8f05cdd00d7e05389e17cea100d349c32e52ca91500d5e1eeda47f432200cfdc674a2a85ed900cfd81f6ad4e043d00c73bc0f1fcf2b4200d508b67a545306800d50d7e1de8bedeb00d510a1c496468b800d313970554c9d0400d32e53385ca5d7400d33d8ef39a4a1ac00cd03869111a067700cf37f78c28a454f00cf9adbc6484f49d00d7816b3c3c09df200d5cf18e755a197300d74493df665ac8400d57ce873c579fd500d5f53b3a8eeb6ef00d512c54a3ec121c00d5542a1132e71ab00d3473994cf3e2e600d356557b117ef7800cfd76184250172100cd392c55ad1d77200c729c7640726d9c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,80579,0xd1d2fa43043b9d300d1daf76ee741bb20000000000000000000cfc300bdf36f5ce00cfeb228672ee0ec0000000000000000000c9b7436652b5d9300cbb0609dd88302a00d91d0f6509bdade00d3d7dacffb431b900d7c030bca56d42a00d36a8a7bace27eb00d7403798a0da31c00d1e07d499c820c600d58e3296361735500d102ca5d69d354100d3666c456f6e23f00cd2ddad9828a2e800cbbc8b4b62c224c00c38cf0906a39e030000000000000000000d1cb5cc9be3599a00d1d34eaffa89e9f0000000000000000000cfb8fc6182c3b5800cfe0ea15db7f4eb0000000000000000000c9913187b9a07fd00cb9bcba4481d6f000d5911f0aaebd4f200d3d177aa6e5551700d53ca587d93d8e100d36561323e3a72300d3c5c3d5c2f29b700d1d8ccdcb63d95c00d31b6b87312ae3100cffb3b3e214855d00d10015729c657ed00cd23172c1be02b900c93313fe731117f00c3447dc7c82f68b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,84116,0xcf6f6512f6288cd000000000000000000000000000000000000cd51d39f8eb065f000000000000000000000000000000000000c780341660784f300d5f829963b8368300d19a965441d594400d57ad6be8a8f92700d12c9295f22558b00d3ffb4822add7dd00cf74a901c46cd6d00d327e6767f127c100cd6bb47ae7c856400cfdb7145e25d82c00c94cd22fdb5ea7400c91779d83fa6d9b00bfa4f20df1b473a000000000000000000000000000000000000cf647846faed1ac000000000000000000000000000000000000cd43e2f9c1e15e3000000000000000000000000000000000000c750b498a23890c00d363c1eb8f4fb2800d1911eb7df3a05c00d30c90e891e892000d125064e424f39e00d16bf0c3abe231b00cf69aa9d481247100cfa733af8d7a69600cd5d6fe8a42f9c200cd55ebf26f159bc00c93267b958579a200c584acdd728d4c700bf4c7c6898beb74⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨417,87200,0xd118da33977d24100cf3357fbf73f74800cf9843db7bc15f600cdad7083f854bbe00cf06d0bff0c580200cbef1b039674f1900cd1c65257915a8a00c9aa5a8d8724b1000c996d34ffd9f95900c511cb47c09392400c1cbcc8eb5b355000bb2314382eab4aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨283,90266,0xc92292e43e0ce1800c92b556e1ef64ad00c9311643eecefe600c57c4b1642bac6d00c5b895167b0af7b00c5daef2bc2db99486bdd2ed7592443c700c10855cde4f35e400c15d170e710403400d10e4200dd299cc00cbabd8e520dcb2800cf76563a6469e4300cb1df65ce1a24fb00cdc393a09b8cedc00c93501b2b82069f00cbbc2593dfd93f500c5f0bb94ac36dd700c90ded7a2ac91df00c190f5f48e60a8600c1020379f64c02500b7b9f6e4bc7e7c800c9234b60f975a0200c92c0deada5f09700c931cec0aa37bd100c57da13fadd8c3f00c5b9eb3fe628f4e00c5dc45552df996786bddb179db56d94200c109b14eb3175fd00c15e728f3f2804b00cf5926ea1b0753c00cbacbf86c08283e00cde0fb4f6805e8f00cb1e927081b631000cd2393d33ab5f4c00c935ba2f738928a00cb21a2cfd46a74400c5f211be1754daa00c767cc03040152100c19251755c84a9d00bf54affc608fc5300b7be35b9a9aa0c2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨380,92555,0xc565c907b9631df00c56fd8b992cbea00000000000000000000c1e9c1a83e9eeeb00c3183b265baf4740000000000000000000bb9ac998efc4f7300bd77050ef4dbea300cd5bd82b955d34600c9108bc05379d2a00cbd63a24d9a9d0900c7635ac9fb3644800cb154804b7d1e8800c576d915c75107900c910285c929988900c32fc4f9ecb959200c56778e259bea9500bf043cf695dad8700bd781afff18395b00b535b281b9ef2830000000000000000000c56f3095c365ef400c579448bc601ee40000000000000000000c1fa886f7c43d9700c320ac412e850590000000000000000000bbb55f37f78ea7900bd8957206519a7900cf871cd7413984500c916dee8419f27800cf085bf82f8e84100c76ba827da8cfff00cd37c5b20e0f6cb00c58047d00f808ac00cb3202e1d675d1a00c3383ec8d4f7ca600c7942fd3c19878c00bf0d86c0425ec5c00bfa6e39bb7b64bf00b52f68c1738afda⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨799,93389,0xc1c1b3a57f983ea000000000000000000000000000000000000bf4e7ea04a0fb83000000000000000000000000000000000000b96461af1263b1800c9ae7a432564d2100c55009eca66316f00c920ed1cd82bcc600c3b393b813f521100c753ddc5574f46d00c1cb55dc2813ddf00c54fed0bc70ed9e00bf74557a894dc6600c1c51568dca9d1700bb253e1b7b2d9e200b9dd3be2d05dd5100b14978e94beaee1000000000000000000000000000000000000c1da638800eb293000000000000000000000000000000000000bf66d7bbf102cb5000000000000000000000000000000000000b99d7e595fb11a700cbe406486f9394900c55f92aff23f79300cb44dd9b66af7f300c3c8972b678663a00c97e24635b638b300c1e42d5ec541e7100c779b63036199ad00bf8d25adb827f5e00c3fd714a9fdc91200bb45e35c868c16000bd0c4c66e77c80a00b1ae95dccafa09e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨883,93604,0xc928b8e32a55bf000c1ba5e2388395cc00c78d55e7e2ca4e200c11f65351fa9d4d00c5d167380f63a6f00bf308617efe877200c3c62cc36ef7a8400bbe8fd2d457b22800c125b337b83143b00b76ae13b8022ae000b92627d8698d1d600addfff8fbaa1c16⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨534,98687,0xbb90c7a9f88a1ce00bb9ce948649cdf300bba4e0f6e381dce00b9027786e7d4f1f00b927e1a80c6a7a700b93d3324d8fea5600b18358547de81f400b380c586e04b49900b3f5a0f2676966f00c3fab85d981f9cd00bf5bfe6673f1c6b00c341c12b11a3d2700bdaaaf3e3c10b7700c1658a22e79231100bbaa4e95f98427a00bf4afea6932535400b94aba4511ebb9500bb97f34e327cd1800b51e92b76a06b2f00b3cbe1db09e749600ab67b7a123574d6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99605,0xb902bc4c613180200b909aefb8a7bdad0000000000000000000b561966ed24869200b58f44728a854e50000000000000000000af35b7e821a57bb00b1127b13f3c6a0d00c147df09d8b70bb00bbbada2ccc7f77a00bf9d532d4ac3f9000bb0df7ba1b1c0e000bdcb1f60d6c046400b90e84cb2fb395000bbb0e6c1a5e289b00b5ada0131674c7400b91de03fca34d1600b178abb9399b24a00b137825d271acc800a7c27944316f127⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,99727,0xb55730e8a34e68f000000000000000000000000000000000000b1f593ea273e44b000000000000000000000000000000000000ad0acc33aaa0c9900bda8c0260896c5800b91c734daf3bbe300bd0bd0b86736d8900b75b6276ffc0e8900bb2aa99044c528000b55e0705f00b6ba00b91b4c502d2b5cb00b3142e4b1e1a45a00b575a85590badb700adaef4cc9ba5b5300ad8adedc6bd30bc00a5032b67777a0cc⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,100057,0xbb16dd64d48f0a900b57198cf2f42f7c00b95e1b3a57eb3dc00b3c104c1535821a00b7831f5eebe092500b1bec99b7b7eda900b567434aaee211200af505ba8f256fd200b1bf11a94c9ba2e00a9be1a8de5de62300a9cdd3d4111dc5500a10da1f08f9dc74⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,101292,0xaf042dcca65364e00af0c157c58dc96400af114695c405ee900ab4121ae5869e3700ab70b1d6da243cd00ab8bcba5ea737cc86a3b7062844d98a900a5c12ae2f152fe300a725a18c4518d0b00b76e5d0803d1ef300b1dddf86e938d8100b5c51088bd6364700b11d3bce2b8392d00b3e99445345f88500af14d0176a71ea400b1b67794c9eddb300ab9cfe2200978c700af00df1d8dfcba400a74fe3789a641f100a71420627ad12df009d9457db0047ede⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,102282,0xab4b9bf425dcae800ab54a438b7dc7460000000000000000000a7b29136951108900a7ec0a6a54e62eb0000000000000000000a171a5ed3129f9000a3451a5b08b999300b3d3d5efa71654800af2d8a79d4fcc1c00b31ef670ee3370800ad657d4118f70f600b13563cb93b6ee900ab5aed7210e441100af19e8379e5a9e100a909208ff7ffcc000ab64fec20730e8400a3bd57ebe7ccc5f00a3808aa88ac24b2009b0af89f24383bf⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨355,102443,0xa7b37bbcf12aabe000000000000000000000000000000000000a5339d2f8868fb10000000000000000000000000000000000009f43252caa71a1b00b12b5ba1d8a4e7100ab7ee5b2f6261b400af6f4ed47b49abd00a9c6b002b5c919300ad8dd35bc62a82900a7bc4bbb7efbc6f00ab6dda4e1d9db0000a5534ca76fcbdd300a7d376acf8ab2bb00a102213a42d2218009feeb95863ee28b0097392650099e7b3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102667,0xad849188f1407f100a7ec520844c874d00abdb6320f92158a00a72356c7eaccbe400a9ffea675b5c40b00a51a29d69ba98d000a7cecff2551a64000a19e01a2d8f4e7c00a51988c887b486c009d104a192efa8e1009d24d4b646c0cab00933257aefcdf7a8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103389,0xa14baf4b46be56700a1553e605ffafc600a15b9f6fadd97df009d9aad718fa5c25009dd324a39af8c02009df31075b60c4db009713d192462b741009926caa2564faa3009975646bdb9761e00a9f2992cc1186b800a53afa5ad4177c400a92e216972a80a000a370756a2873c2600a7406ee3207c84500a15fd8e64b0382000a51a4ae81351b07009f039006a239db400a148c578186c43f0099a73e92868881f00994b348ac5e6b4a008fcdf841e742266⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103667,0x9da94409e9d134a009db4627421c171600000000000000000009b194b3df49aec7009b3c31547b22258000000000000000000093de62abca186ba0095b07c16fec40f400a7379413aa55e7a00a18939034d31e9d00a57968a2640e8e1009fcc7977dc64a3f00a392de5fcf558a8009dbc00b60c6ab0a00a16c80a28a127d7009b530747d56917f009dce3311b2b63e00097209be0f70b3d90095d4d4a741ed992008d3927497ba6954⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103125,0x9b0dbb4d058f2e3000000000000000000000000000000000000977a400fbdef04400000000000000000000000000000000000091567ab98ee885b00a37ca36a956db64009de0a60acfcc04c00a1cf57080b55026009d1b2f45468e6e7009ff275a0e1f9a7f009b131d9d81f1db7009dc7607253361cc0097a12fa04938bf2009b1fc25380e666700933137d0734719a0091a0fc30d8e6a35008553e75ca410165⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103061,0x9fc362bf17093f3009b1cbd2ae39a71c009f123be49b2fd2000994e71cbacfd965009d244774a3d075200973f2a95f4052ba009b03355651088620093c2761af73caf10097280a370d444cf008dae2fe3b9926530089e0d23027b4034007de5cdfa9ab9653⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104389,0x9338102f309bed8009346d1ef02b8c5d00934f2ce854c8ae4008f353f1d8a4af95008f81fc575cd5c9a008fa7c40de61d00b00851ab9de8288a1f0089493e7e8da9c580089c129c2b0f1a82009d058bdb612635a00974832126d0f8c0009b37c2687de629f00957841e31426c9e00993fa4a379128dc009354de5c68b48a40097073b9f5dd1ac6008fbfa22d38ea3a10091fb287e257b070008b04077c228e7890081c4b1e5a759b9800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106390,0x8f475446e454538008f551344e2c6f0500000000000000000008b46851cd9b8402008b93e9a938c68ae00000000000000000007fa9ec28bd8e27000855381998a404eb00991defd0a5c8312009363f4ad4c2573b00974de0b8259884d00918eee2d8fd412100954e199d2b1835c008f5e351d651e98800930f84d9b070032008bc3ab7d5385aa2008f1640c465da0ff00870c7b6b1fed1b50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107704,0x8b57ef524cdcebe0000000000000000000000000000000000008770aec91fcb0770000000000000000000000000000000000007bb732ae4efacac00952bf8071af5c55008f737d030adcae700935a0334553c602008d9b18f27d4ef42009155d481441fa25008b6337d35e8d493008f1301100e0a34f0087b9fe2abd52e09008b185cbd2fc5ce4008195df3694947590000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108783,0x91322eb3d499c0d008b7993ac9d08b74008f5ce7f19a5dd5600899bdb210ec8b84008d517a8884cfd03008758b40e3c2a21c008b03425d3dcaf9500837bff38bf99c8a0085cc0505090b9c4007906868a36a50ab0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 13388505969010569728794906183048285611128040351186820641968653085

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
