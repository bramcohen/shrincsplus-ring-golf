import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,27⟩
def factors := Factors.ofNum 4285 5267 4462

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨58,65538,0xd5cea958deb6a7500d5cf67bc5322c0f0000000000000000000d72b2cd0c69456200d72dc0dccb8b0f40000000000000000000d74b91192308dc400d75f60ee9fcf1f500d90d897d14e92b400d505ef68a6e38e500d967c2d4907628a00d55dc14caed613400d9dfa2257fc3b3500d5cfe9723058e4100db3ecb9efe82db300d72f63b46128e3500db9f92df98d814500d76b80efcbe8af800dbb8d160a5626bc00d1bd1ef0664f7030000000000000000000d7253c8c834210300d725b6f544e470c0000000000000000000d77af6eb2127c6500d77e47aa55c9c880000000000000000000d7a290f3ca8b41d00d7bc0ac41fed73100d57a22f350c486000d54c3c1b083f04d00d5f8ab36b1e50ef00d5bb848f2a5cb3900d750445b47bf88800d7260a5aca9677700d7be682c9b0307100d780623fed7dabb00d92105d956a2eb700d7cba22ba1d292200d91ea1317e8949d00d1e7ce3fe9de237⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨75,65538,0xd72e45d4998c4e0000000000000000000000000000000000000d70d8b9877b0f35000000000000000000000000000000000000d5020aa21997bf600db2ceeca8201ba400d71498f3a75b32000db46e74661774fb00d72a80bd20d7dcd00db55329a5d2fa7400d72f3889a0d5aa000db49ec096ed732300d711d025acb67b100db018f09b7b406a00d52c7845ebbf56700d70547e48a41e2400cf26d220bcd4560000000000000000000000000000000000000d77f1de467a104c000000000000000000000000000000000000d755383c6dcc951000000000000000000000000000000000000d54359a83306c3800d7ab45a7520c9f500d75ed81d994150200d7d0c7a38f454e500d77a8adab64a08e00d7e5de0fe8be41e00d78055fc8fefa9c00d7d6f56d63f7fe600d75ab522c16aa1800d76f0b89984c82600d579e8844ad30c000d36207c0c9cfaef00cf68d149c46204b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨191,69073,0xd7bf55933d5e8c400d75c8ecf687d6b300d79edf536fc140300d73d688c4cec01200d7662804922068c00d7034805f773d5d00d71383483a632a600d56194fc2aab6ba00d5411d5f81814f200d313af4ac71c9a300cfb0765ab09c59c00cb1c3b4ace7e6dd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨332,76309,0xd3e5d4789da1bce00d3ef0141c8110f700d3f507df4ea9d4900d1e4bc9dc1c1a4b00d30b5e23e54a52500d3199cad5f52a0e00cb86a8ca614390100cdfdcd5d421903700cf543dc3792f7c600db041db8d522ef600d5b75673430d8c000d9afec9c744c72400d5651d5715869b900d94749e0ae1088a00d3f922d885b516f00d7af295229dd30900d322a6a38ce4e8d00d59bd3968eb2a0700cf88785bf60e7cd00cf3d047121a107d00c5ac0d0755dab4800d3e2fc37436c6ac00d3ec29006ddbbd600d3f22f9df47482800d1e10b0eec76b9300d309855c7aa4dc900d317c3e5f4ad2b200cb78d432e4f64ca00cdf6e31183f261b00cf50c89d9a1c2b900d7777d4d48119e000d5b51001f56935500d738faeca17421a00d5633bf0b8e76b400d5dbd0921321cae00d3f64a972b7fc4e00d53af5d1303f5d500d320cddc223f73100d32e37629c618be00cf85033616fb2c000cbb3a51e49619bc00c597a3971aeb2de⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,81454,0xd194af214454eb000d19c0d332554f210000000000000000000cf769c2fcc4759600cf9ab7a350b75980000000000000000000c9374fc28a6514d00cb4d80f76c3aa3700d901c37b43ca5f100d3a8e907f01bbb000d7901fe2eeccae500d341db3edc7b4ba00d718c9f497ba18c00d1a125d5a36565c00d5547062cb39c1700cfb28bbed32d2ca00d32627e4176d5af00cbddd79c79c205600cb2f67d75d4140600c304ca065431e390000000000000000000d18f49fc77691fd00d1969fa2b773b0a0000000000000000000cf6fc0cfd6d1b0600cf93b65c35b3f300000000000000000000c91ef9e21ece34800cb404563378a4e500d575c63b118756b00d3a43a4d9ffa2fe00d523613abaff0a200d33e1f2861819dc00d39a36e3ed1084a00d19bb28897f784000d1f3d134267888a00cfab726a734faf400cfb1e78788f0b9f00cbcff52c8a20a7700c7b0dde0bb0a02500c1b6fabd28922a9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,85027,0xcf30c09d168064c000000000000000000000000000000000000cd0dea297f8de40000000000000000000000000000000000000c709da23b9e7cee00d5b37c1ad8256b400d16120a7cc26cc800d54320243cc528a00cffddc3ed998c4300d3ad04d9ad77b2000cf356752b14196b00d1e4ae47e46f00900cd2467b3f4298a700cf7680fa067482700c7efdb3a5f4f78b00c7704d6b6c6647d00bf06ecfc59fb8f4000000000000000000000000000000000000cf29680d0cdc7b3000000000000000000000000000000000000cd04da8644cdee7000000000000000000000000000000000000c5d9930066c761b00d33cacba3bf340700d15a8431c94b99400d1d837f62edddc300cff379c36533f8800d13a8e38c2d0dc500cf2e0235415d0c300cf65698f6641bff00cd1b1dceec4edb200cd15f8c6784cc9100c7cf4bc80a846ac00c5095507be4ccac00bdacfbe1bf61580⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨454,88070,0xcfdede23556fb2000cdfe1565ff0b47000cf57eb31d13d0ae00cd5fe096aa30d5e00cdb35a87b0712ad00cb8d9d43999617b00cbcba961683ce2700c94ad60f9dc478100c939d18dfaeb24600c37960bfb0fb54c00c12749277fc647000b9557a8fd341a33⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨312,91172,0xc7bdaaa53412dd600c7cbbc90ed1010700c7d4fa34653a1a400c514a28bde89bee00c5436ad01b662e000c55e12b9e8f4dab72bd221521dc006f600bf5ebc2e771268700bfd38e1a9232bfb00cfb0dacfcca90b300cb553938ed63a6c00cf2840e398c191700c9c20937e97915d00cd5f264152e207e00c7db45e5fbad0fd00cb4fe665a142c8100c56efcefd82644500c77f949d577835400c10d866378f7c8c00bf33e87725fe95700b5ebc00fb1d367400c7bec3de2e296e300c7ccd5c9e726a1400c7d6136d5f50ab100c5159f94b5fa53d00c54467d8f2d6c2f00c55f0fc2c0656f972bd27af5bd2940b800bf6090d51ad0c2700bfd562c135f119a00cf192ace3c40ec600cb55edbc4d6705700cd834e7af2771c700c9c2fb0b10182fd00cbcd8597f927c4d00c7dc5f1ef5c3a0900c9be398ee8605bb00c56ff9f8af96d9300c70554624f2171f00c10e70b6cad6f5c00bd9e90182c1e72c00b5f0be6382d7d43⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,93589,0xc505ae718ee1e3600c50d84a89f02fa40000000000000000000c151d4a3f06a59700c18737445c695b20000000000000000000b9f6258084b52fd00bbdd1e5ec15d4cb00cd0b4721ab329cc00c7a0e632a0caa1100cb6485f9e8942c100c70ba682e185bbf00c99c1820165c52300c512f9a41369a0000c7884f9eabf2f8500c1aace880a1e65200c3e9f1d80d48bb200bd518533658349600bbb697a478802fb00b34f3c7ac58967f0000000000000000000c50bed12309f6bc00c513c689ab4849d0000000000000000000c15cad36ff80c6000c19224209c40b850000000000000000000bb0b8b88af06fca00bbf386f18fe9c4b00cf317bd4a34360d00c7a9862906df6e000cd977c8099ab1a400c71141160919e1c00cbd70032ec8e94b00c5193dbc3e48ed700c9c063c042573b900c1b5c843b38b2f500c717fd6103b76c300bd5ce5a8f2914eb00bdf54961a319c2700b34e22e75fc30df⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨817,94561,0xc139b344181c2c6000000000000000000000000000000000000bdba5084f6ccc60000000000000000000000000000000000000b7a274b24176f3300c93c3be48f7aaa900c3eb2379c1fb3b700c7a244ee86bc68100c338fcdbe83b0c000c5e17d801c7865700c140efa5a79e8e100c3cd70abf64c92600bdf1d43689f16f300c127c4cff7ed77700b96869dfa8ea45c00b9048e9659557d200af55f34203d74f9000000000000000000000000000000000000c149341373d7e24000000000000000000000000000000000000bdd7d24ff950590000000000000000000000000000000000000b7e369bd767698500cb697014435d1b600c3ff5fb141ec0d600c9de0ef8ff4ee6700c3467ccda19022500c913288452451d700c1508aef56c23aa00c707b33f8584ca400bf07f8e972d65a400c3520c1a124611200b98dcb37e66f71700bb29cd58272a8d800afbc41a669871ff⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨918,94847,0xc7a69b25fa0abcf00c131db876d455fc00c7169f66a68968400bf866110b3ff90300c53f327d81d4a5800bd919dcd0f6e6c800c32dd770fecd8c300bb32f5eddc973a800bf724f928e70c8500b5995ccef443f5300b7371832b67118400abc97abf159627a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨524,100454,0xb9f9b053c8273ac00bb04fadc80ccc1700bb0a52b7b61597600b73242ffb15c77a00b761c419dc8338f00b77cd554c698dc572af97b64ec53a38200b19f1432f67199300b311d2d7c9d538000c3575c25014f83400bdd2f9bd467638400c1ab4528b5c261e00bd17dbf90114e6300bfcd95db7fc6e9500bb0df6a1029707700bd9ac9dcd945ecc00b78e025f43c038700b9d8ca26bea94a500b33a63dae7dbdec00b1d1fe2011901d300a94b06ef19157a5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,101353,0xb734e38795017be00b73dd6e3b3f156d0000000000000000000b38cce01d6e19cb00b3c50bfb7821d860000000000000000000ad35bc854ef1b3e00af1b91c4d940a0500bfa3780036537b300bb189c9f58c43cb00bf03323751ba55600b94ea057ed93f6d00bd1825395d1fa0b00b74412db76b649600b9fd20d150f96ab00b3ea7a1bafaaa4400b73d305af6d4c6c00af8d7ab4c92b3ce00af28c7cae0565a200a58ed4459c953da⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101411,0xb38526a680451ca000000000000000000000000000000000000b10d6724021f161000000000000000000000000000000000000a9fe58187d2763700bd009f738ae34a900b754b4b4e121d5600bb3d858db422d5c00b5976728bb40cba00b959179437bebda00b38d92b3c62785800b73c704913985f900b12baf8c9c468e000b38c57e0e40c80100abad93a0ddf203800ab5eb335a9fc7ca00a1b129b0d0161af⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101639,0xb93ed7c3daff97f00b3a33b3164246d500b7893b2e87698b100b1f35925abe1b5800b5a85eea8ce46ef00afe1e827b66d47d00b37d0a6a7671fa700ad59a2a9d3c63b500afc12073e4ac60a00a79c2ad1d2664e900a7830139aafe510009da0e0857597c79⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,102832,0xad093ccf8fbf9ab00ad11c3912f3f99100ad175d239963e6600a9351224a83cef000a965f224445002900a981cb4ec5712c572a17136acdbf706e00a38af8c5b13fc6d00a50547d0df3f21a00b58d2266e43d4cd00b10112151a103d900b3e2a46103d9f0500af2cf124160776e00b1fce7acd365d6900ad1b2dd26f9902d00afb8246a3a41fca00a993773887eff3200abe3ff12bc88f2f00a52c52c96f7621400a3be1fa6e4c8092009b2c1e3de39b780⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103817,0xa940cc4530a3b6e00a94a2f2b296465d0000000000000000000a58c623a4ba023d00a5c5c3ee603f5da00000000000000000009f2f5e300bee34700a11117fe7f4868500b1e0c6486515fb200ad33ba1dc96438c00b121db9897d46d100ab65d1152d4268100af30ff6dd4e9acb00a950b8cd742ac0a00ad0cab3120fb90100a5ebf80985013cc00a941ca3bcb95f8500a17e4cb280547d200a12a90185f3e1e000977fa4c968cc171⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,103955,0xa5908f377a6a215000000000000000000000000000000000000a30c65937d8a2b60000000000000000000000000000000000009bf88a7ce658b2400af236de5e7fafd200a9726e0a48d362d00ad5f957af4fe25d00a7af9e868bc2b9b00ab73e73ece9106f00a599579be68ea7800a94b3a55b7b1bdc00a32b13f754d082100a59242c51df448c009da1d91b94a973a009d657d67632f6970093a8aca94abf4be⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104130,0xab66886969ac8e700a5c3b3d050295bb00a9af8775d5defab00a50671adfd409de00a7c62037105840600a1eda0ff0600d9500a58d9781e881c6f009f592879a0a4af800a1ca4fb0805fd7d009999ae160a9ebee00998d95376785353008f80fb4ff41e098⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104851,0x9f12344846f05d7009f1a90cc5447e23009f202545541772b009b41506b3460f49009b7063bfd73fe73009b8b009d98df626009375f0701cd19ee0095a702c04d25cc600970ea2bfd58f6ff00a7b49369ada298d00a3123eb1484df5a00a7043c45b52214500a13ae484bb0402a00a50d90a0acb3087009f23d740098cfd500a1cb1b43f9d582e009b9bba2bb9e47e7009df7025445b5607009734238f20974180095a589947651295008d1a4688bc9e906⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105141,0x9b4dc7a578771ac009b5726497122ebc000000000000000000097a1987da1c70480097da2de4e63ace70000000000000000000913576bb80c17ee009329367d5e8efaa00a502e4d1ee27de9009f44e1db004dcde00a33478c8e3a5777009d756fc43a5ff4000a141aad47f42ee9009b5d93d6401cae0009f19b51cd5ac53e0097ff3ef452ea512009b52b5aa555f4170093943c3a7e984bc00931fb3ff8943e8f0089710cf0559820f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104581,0x979548a8482c51d000000000000000000000000000000000000950ea086ec826f20000000000000000000000000000000000008dad05f35df61ad00a12d90b6c150373009b7aacd855dad66009f693be3e0858e60099b63bb016da53f009d7c0a0d75e0e3c00979dfe6d4d24b36009b50e60411da81900952d44f4ea622d70097965af6b2535ed008f981f0dea0c368008de372573333ab80081464d171720e00⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104432,0x9d578add36caa280097af24ce1ff35c2009b9b3016bbe70150095f1f0bba7fbc750099ad458489cdb810093cf03d94ad1b4b009772151f39010cb00913966b142a5b860093939ea9ea9e40f008b095ecea88e3970085d0c320b2fea3f007999c2213b84e11⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105677,0x8fb407b41b84192008fc97016dc7845c008fd58f19fb97289008b9b2fa8b1f625b008d02fbacdb2018e008d1d449ca80515e00815631f015e41240085948c7ee02792c0087143fc3ac0188300997fb3a3aadb9120093df2143c8ced1b0097c309b7be6c21300930e5a9159fe08e0095c56fd12056758008fddd16e599b5de00936af1af11ff22a008d2ddfa14714710008f4a4fefb8c9d0b00873ffb80afc154c007d7db6d57a0a2bf00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107613,0x8bbb375e090996c008bceb8eb89ffbf2000000000000000000087a3ca1a5d0be16008906f0a8ee5dd3500000000000000000007d01c17e570f40f0081a12878ef0027f0095959e2efc5eb36008ff6a123893ac2a0093d37c3504336ef008f1580ff66b10460091cb25a6110e9ff008bdbac7e5c7968e008f6b545d2ce4639008927a94b179c1b8008b638344c1a5a9900834a3fdacf59d540000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108873,0x87c554df624902f00000000000000000000000000000000000083d1a9a230a7d280000000000000000000000000000000000007909ca2df07ef3f00919c6b057df73f0008bfc86b7006ddfc008fd5eaf008e2625008b15793897f686f008dc845ba612fdeb0087d4f6e425398e2008b669fd047503b700851a5809bd1dfdf008761ad6fd07615f007df2b3f2f608e940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109845,0x8d9923af39cc2a70087f69112909e942008bcd33498dd0c3e00870ec3e4737f7d80089b78cda91e038d0083bcb9e3527e56600874b6e423d9ad9c007fdc0e27be2443600831fe7b36ae354900753dbedd0b9693a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3050518925612965657811720857000276039817428674243582654767664088

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
