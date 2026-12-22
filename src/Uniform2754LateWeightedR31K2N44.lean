import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,31⟩
def factors := Factors.ofNum 5022 8796 5623

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨337,65538,0xd5c72c0f079b0d400d5c7ea727c0726e0000000000000000000d725f17fdc7b11500d728858be171ca70000000000000000000d7439272ef84f6b00d75762486c4b39b00d9093a939e9f86900d501c9a0a080e5d00d962029be7b7da400d55836a1b2b35e900d9d7de142efb84800d5c86c28593d4a000db3961edeb116f000d72a2863770f9e800db97591e9b7009300d76382499864c9d00dba9abfca62d3bc00d1461be7173ac450000000000000000000d7e3779f178d47e00d7e4440c212ed9d0000000000000000000d938053966870d200d93ac9efce5b7730000000000000000000d956856046ead5200d96bcb28a14436600d736b36027ac8cf00d711fa35262757d00d79eaadd2543c6e00d76dbd74e8e4a3f00d9143cfb96900b400d7e4cf5247145ae00d96e6a04fdf34f000d93c8ba909214e500d9d90a08cf5781e00d978d005e37e28f00d9ccefb18ebf85e00d32894e6a91f74c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨439,65538,0xd7216a191ca5772000000000000000000000000000000000000d5fdb1a76adf3aa000000000000000000000000000000000000d3c40704d8cbd8000db225bf67d8396800d70acf9516eb24d00db3ac4fd266029500d71f433e5b3331900db4739ad53ac1e800d7225907876b57f00db39b0c0803eab400d7030c583f592c500d9dcfa168d6f76500d50bb03e57e098a00d56c5ce3631f5b300cd679ec024c42ee000000000000000000000000000000000000d9335f75b414da1000000000000000000000000000000000000d90e60563f8d156000000000000000000000000000000000000d5db46a88774a6000d9584546cd538cc00d91b92cf54c5bf300d975bed8475932c00d9313c6d46c329e00d9852ef1a19e37700d9346001f2fa11c00d97612e56251fdd00d912e3272f21bcd00d91c07030f8c03100d71a62ac8a31ab000d39ba597ee51c7800cf7128d071b561e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,69431,0xd9605846339b51800d9124af7d1ef8dc00d9447ea990b624b00d7ef738b1513d8100d914d4a784a840e00d78e914e5e98ff100d7a0977fdf7418300d7070e37c811f5700d5cc97cf99e241f00d370ad72588469100cfb9e8a6cadf80800cb03f05ee0491a6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨335,77095,0xd5603554b1ca0da00d567429bec77c8c00d56be443a1e680800d34ca6b76ef0dd200d371d9531bcb9e500d3870b2d448a01256cbc051cf69fbcd400cf3fd2f0271c05a00cfb1f3621bf63c100db8a4fcfdeca59d00d74bd9c24f3ffba00db434a128abd3d100d709e9b913741b300d9e0996ac06877500d56f0c0b070ae9b00d932d1be825721900d3947e3a6231b0800d713aba5408309100cff7cc17402ead000cf39f2b3413eb2600c5cce878f72858900d56095b40fd9f9f00d567a2fb4a87b5200d56c44a2fff66ce00d34d2022142b68200d37252bdc10629600d3878497e9c48c156cbc5a65361fe26a00cf40a6e9fdafcdf00cfb2c75bf28a04700d9dba1c6e2988ef00d74c28a2c89994300d9879dfb5ea5a9600d70a2a6911704ff00d9241ea846c8c9a00d56f6c6a651ad5f00d7771ee3ba8d28800d394f7a5076c3b800d553587d256452e00cff8a01116c275600cd6cff0dad069c700c5d092a77dcb6d3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨500,82496,0xd315e82f4e92b0200d31b5310978a3fe0000000000000000000cfe9f061be061da00d10eb5f233438ce0000000000000000000c964cc7014f2f8200cb96b3eff7d037500d97412f6482b0bd00d5314107e096cfc00d91c7be3b89f8d100d3c6c1b1d35335600d786f30df7cce7700d31f130dbfca26900d5cc39c004e27de00d11fba103fcca9800d37bcb70732c32100cd29e12a4ceabce00cb4e6b6191c3d3600c312764b28dc31d0000000000000000000d3166e16759b4eb00d31bda1501967c90000000000000000000cfeac8aca2baf3400d10f26f59a2c0a00000000000000000000c961f18177cc07800cb96a965cde886100d7c2ec9f216d2cd00d531d51922434a000d75a6332d2ec08400d3c79d4bdf9964000d5dd9d2c07ba54000d31f9ad482a730900d51aa58d9d2b04300d1202e2a4a2d38900d1d53f2b262b4cc00cd29efe0046168500c9a007390e629a000c1fbd17ffeab6d7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨537,86031,0xcf90c34a2368f62000000000000000000000000000000000000cd556bb8194a65f000000000000000000000000000000000000c72aa869b3840a000d72b52ce2bfbb8b00d1e32fe6f5ac6e900d5b5fa12ba0754600d15773954a5334f00d51d53ea371078400cf974b15dad11b900d33a759a5ea04dd00cd745d3358a973e00cfd3cec06ec844600c926f04ca65bd7400c7891a3352aaa1400bf109caebed6fbe000000000000000000000000000000000000cf918a085ebce10000000000000000000000000000000000000cd559a50f66d854000000000000000000000000000000000000c724f9b0ee4141800d56bd2c10bdcc5200d1e46f11e53a81a00d50b86f300fb98a00d15844ff12703f000d35dd00fd20a2fa00cf98146177d48b400d183dcc7b2bb0c000cd7494cb313398e00cf22a7156bba78900c924beb8225f8fd00c5ec682e13772b900bded86262d3615b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨577,88891,0xd3076c3f6e1353700cf59730a3bdbe9100d175cf34907a92b00cdd778efaf6ec4300cfd15c493953e3100cd064a914ecb67100cde0295e2441c9300c9aae641e451f3100cb3af69730f226300c3d0eba203bd25900c1fc4e275bd33bd00b99b8e5c863d023⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨459,91833,0xc91e14339095b4900c9275c40f604f7900c92d74c6e70a5db00c55a93462f88f0c00c596f107b57fa3500c5b9565e926adfc56bd57a32334fdc4d00bfa6fe218f6be1100c11b74c028c029e00d11d4be74ea04e700cbc09d84deaf88600cf837473e6ab8ae00cb2544d5164cd0300cdc660564d8c60a00c9319bf37301a0e00cbac7519fc5e88500c5cf29ec0849ea500c7dca273f0e910f00c1477ef9a6f2ef400bf66d0b3c71a7da00b7114c6e2028d9600c920941c92babf300c929dc29f82a02300c92ff4afe92f68500c55f074b28ee16c00c59b650caee4c9500c5bdca638bd005a56bd6f6cf4293311200bfaefd8942ef00200c11f74740281b9600cffe99964d2623b00cbc3d8d0d0e9ac300cf5cf3b5705691f00cb276dcd7b99e1900cd9b701b8c5107600c9341bdc7526ab800cb883c8595b3a3b00c5d39df101af10300c7c0113d6aad7b200c14b7ead80b47ec00bf4d26a2225708b00b71bb6391e185fa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,94165,0xc547e860ec30eb900c5521065cfa8edc0000000000000000000c19beb554d04d3600c1dff92321cac830000000000000000000bb0edea7c106b8700bd16f15aff987c000cd57415851cf44f00c90b19c36e0c98600cbc6b010479eab400c75448c021e244b00cb042cffa092e0a00c5592390df937be00c7e87b11f8760a400c306af5fb02083500c52988bb835f65e00bd900090eb570fc00bbcb5ef76502bb300b35187a448d185c0000000000000000000c55590c91b9dd4800c55fc79a40acaea0000000000000000000c1b3e3661ca6ddd00c1f84c994b68cd70000000000000000056bb4ef7fd10977ea00bd3089a38cdf62e00d10e187aeedf87d00c91468472c42f7a00cf65c729cf5aea100c7607d9c20c861200cd997250c9d325400c566e4da3a77cc200cb805e56f3f161900c312f61a545491d00c7d43d0e185ec1500bdaa59d39c4842200bf697689ca8b56300b380b9e17c33577⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1123,95129,0xc17f8fa99d6f120000000000000000000000000000000000000bf071e799134652000000000000000000000000000000000000b7bc8dc5694954500c98c3507884107a00c532fe7c0ecb0a700c90436144fcd47000c3843427a687f9e00c7287f0e36ce8fa00c188c3090d13c5a00c517feb7b38383000bf2a06c868c23c000c15d9ee03e9532800b999b966af69c8100b90984db8a6802d00af5525ea6babb43000000000000000000000000000000000000c19eb3cbb2e582f000000000000000000000000000000000000bf247d226807eb1000000000000000000000000000000000000b929b4e5c1e215e00cd37c2fa1d46ab900c5475290e7dc81f00cb99809b37162d200c39f657dd25653000c9d29af37e8052700c1a82421db3165b00c7b8a2fb58a196a00bf4822550730ac300c5131ab3933e85f00b9e3e9b88814d4000bba1daf4ff706f800afe77611f45f2d5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1235,95451,0xc963683fe0aa6fc00c18251de94c8b4500c7d1267cc33f44b00bfea6c27300bfeb00c70773ff0a836ab00bdf452a0d6ff96800c3e9c9e3c55f1b400bb79865c93c58f800c12281365b52eda00b5f034a86ae5f9c00b7a8e801afd4d5500abf392773984e00⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨691,111096,0xbbc1a8d2a300a1f00bbd1f99d0612c7500bbdcb0cf5955b9400b7ddc334c46a5a500b91701a9a3d2a4f00b92dde8ac559b4456b100da017cf23b700b317644eb93dafd00b3758e887ca0ee100c5a4d5fbad3c43c00c1056fa34e2fdb100c3d972bcd44308100bf1a80cc108f77e00c1ca65205e6697200bbe3fdbb3e1b47200bf6c468c9ce02e600b93c6091c9479fc00bb70d4187d7bd6d00b3af2fbe6e287de00b31b25f5273486c00a94bfd480afafc2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨283,109107,0xb7fa15a630bcd5700b9055a8302ce23d0000000000000000000b520e665786779300b54ed15883d89fc0000000000000000000ad6a760a1d05ce600af6636b6d862d4a00c1bdd9bc3b9514600bd128c828fb891300bffedcdc1bbe28400bb2eaf081340ed400bdfb7fc2b56248300b90b2710debd12700bba5387c15ef3a000b56d6d124fccc8d00b7d60b4d46d258200b1029016f22012400af464619595271e00a56e7735f78b29b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨311,107789,0xb5296af40796223000000000000000000000000000000000000b172512c3ae5183000000000000000000000000000000000000ab18f0e65dc949a00bdeb53167c8794500b92e0e19db5ee0000bd1d53016078fae00b7522897418abc500bb20b1c43bdca4d00b530b4be9eb1c3400b7e8eb1d60018b000b1a1fb2110e33ce00b5148a4afeec71600ad016532194c51100ab6f0f0ba295e6300a17105604c96a87⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨386,107324,0xbb1830b31ecd07700b556925de9157f100b9466bc7d31e53000b3806e5b411994a00b749e5a9a66cc9f00b158645508f031a00b51249e053a256f00adbf4429fa300c600b1221fcd25e3b0500a7b11e6d53df6d300a76b4d9f7007302009d409f95aa1d464⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨312,108283,0xad5e1d762792c7e00ad6a4d3fec98b3e00ad724e3cc208df100a96a5d0a406945f00a9a99c132552fcc00a9cda581681166c56a13d28f25e1056f00a383ba21690954f00a504e6aa9794d9d00b742d22d623b29d00b1859af9ce5c32f00b57360df42a3d2300afae64b27d171eb00b36ed1881a3c9bf00ad77c232ea35f4e00b124720311f8ba600a9e483a20d0343700ad1a3980008a4ba00a52dedb586f66a000a3727162f46e30200999b40eacbcaa82⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,109318,0xa98863926901b7300a99522692c235af0000000000000000000a5ac047a61d9a6400a5f34221fc3712100000000000000000009dea8b34b535810009ff4e704ae33c9300b36b03abb717a9d00adb11c393228b7200b19e384f1e5f8f300abdaf8083823e4500af97e6d81a2137600a99e059bff077eb00ad4b0f3126a02a800a711643c877a79f00a95fab9e75ec35300a16aa21122259df009fc66c83a026f0c0095ea786cf1f644d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,109537,0xa5c6e392b4a3553000000000000000000000000000000000000a30f38aad81260b0000000000000000000000000000000000009b863529217c2f500af9826788d59fd200a9e3557219ccb1d00add1a5d96fc919a00a90966673af9a2500abccc7e00e51f1200a5d22250b82063700a97a8b7751d75f100a333aeac3fb03f400a59adc24759c6cd009d6a6ecaf17551b009d086978d7f580c0091fac204b5e2b55⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,109707,0xabd010f1e0de56c00a710a78df39ce4a00ab082a592417a6b00a52ab432d9bddea00a9042494a5c612500a3041c1078257e800a5a3f239c1b2174009f46493df7a490300a1ade58736a1afc00993067eec9965d900990ae7bd17ea8f5008dc26536a30ee7a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,110803,0x9f05f3cd7cd8c7c009f0f28177f4a508009f1533a294085f3009b07b4c32874118009b35d850f5efab2009b502260e77a4ec5691cac29e7d17e60009513c0fd07ff7f1009571fc21be335b200a90882844e96b8300a332e658cca78bd00a72939d2b78ecd500a14aef6fc9089ca00a51e40b4b236f01009f1951f7484c5e800a1bc52ab6ace1b8009b60d108e3c297f009da0f42a5e78e7b0095aba7b2435200e009511cfb249331f0008b2557111d13741⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,111759,0x9b24516f4366986009b2de315e38aeba0000000000000000000973784e928fd2c600976b70509371dfb00000000000000000008f65e2674c3e0d80091677167871af1600a5267c24ecbbd47009f521703391636500a348a19b5503ea7009d6a7beb1ba0eec00a13c3cca82f8dad009b348f7a56077c4009df5781baec9dfc00978e1370953d4aa009b044e312026a2f009302df329ad96b600915236879cc8b3e008762a43443e20c0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨273,111825,0x97526dae04220e1000000000000000000000000000000000000938bd55bbd5bef50000000000000000000000000000000000008d1e08b67c11b3900a148b14ef938b9a009b76faf01e7d3ba009f6f569d8db8ce900999357c56af0115009d63ff39d9735af00975ad5c731fa57b009b1e8f09fec6e240093c0f4fe1a93c9100973162427168a85008f05b5e5bac5c68008d8ca445946982600837091b9de73f6a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111835,0x9d7415453454c490097a5b0eaa24293a009b9f9f30c32edc80095c549164f4dac2009991b1485eef93d0093837ec9d1b863f00973e9589768f263008fde802e25dab30009341ca2c0ea92ad0089bf93ab0912624008989d5cd5d7473d007f345850d352d3a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112511,0x8f8c2a0aa26356a008f994a9f2deafd0008fa20d4dda12477008b9405a2a07260e008bd548accb36b1f008bfa2d8280e1e0700836845b14077e390085b6030a1c87a5100871b9b2704317160099a307c298b69230093d9ba15031e8a60097cfe1c81e3f9f10091f750c6440c7f80095b91c046e4a817008fa7da7a842688b009352e60c1b064a0008d08ae908b4626f008f3ed8332e0b53e0087449411e5f20440085816dff9d41a86007bb9ce671a1be00⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112830,0x8bbe2c3fa2a89c5008bcc1d89c7a8ec4000000000000000000087e4c4ee361e96600891806d32a9878200000000000000000008117e93b21af10b0083242bf89d887710095cbf647041e666009103b02a28a8dfe0093fcd6a916ad1b6008f1428bcd2833070091e70cd5cd7b48a008bd5b2df48368e9008f81750f0333956008930ba27200a8a0008b942199f7b5be0008396e8ca61515680081f71fc074f28aa0079158d1c7b7861b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112230,0x87fb1b31c3308340000000000000000000000000000000000008529f0ea54b93460000000000000000000000000000000000007d73ceab50bd2c20091f29ad96ad2d1f008d19b072a7b39f500911560f58cc43af008b2dcc24bf804bb008f0c4b69b57c3b1008903a8dc37e5e91008bafdd31e7180bb00855103497047ae20087cd2184fc6e0f2007f8426cf98edd0a007d883806acdde2f006f6f663d23f842b⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111918,0x8f0ad66a367629e00892d7d1e6f2c87a008d2930cb8b0c23e0087431314859ff1a008b1e313ca811573008512cac1c4d95e60087c2301fc5d9b9300814c5ad812820750083b5a08be1441000079c43cb8e23a8440075237ef21e2cbb300677ea317d996b5d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113016,0x7fea5b1709f4861008101e210f9cfb8700810913a788c7b11007b9b451935061a1007d0640fdf9d49ca007d2220e0c99c89e00711e674567a8b840075576aa76dee90c0075d57b797b4f32b008b19b8ecc3a35c700853cfa242055eab008934eb92d6adb9100834cc6d686679b100871f4c97076110f00810dfa79a7bec750083a47f8de660aa1007d33bcfcb0797ce007f510904eb904a4007710017ac2e6ef9006b886b80c0a811800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114845,0x7bdd93f225d3bdf007bf405678f6bae30000000000000000000779098d233b80260077ff0806d38a0ed00000000000000000006baf765de9172940071621ed83c6875100871b81f6169881d00813ccf0818849710085318188ecdaec8007f463e2139c4e5c0083165d478fb910b007d0174876b9b396007f944d4227f7f0b0079218fa97f9c93a007b60d8abf239eef007318a0aeed1bd400000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116023,0x77d6b5e05b29a3100000000000000000000000000000000000073b0da65e40a83b00000000000000000000000000000000000067bce917a5068a2008313d60a2e55fb8007d32e2c407c0d63008126528827fbb62007b38ddabf52673a007f09b365ae159d90077e81f19b2344fb007b80f47691a423900750b0164443fd990077586f56eec9aba006da757c91d1909c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116882,0x7f06f5197a6e24a007923a0815bfcc8e007d161bed04d33ff007726388d5a995ee0079ee725405d57450073bfe8bf76f3d85007759a3f6f3d9df0006fb51f8c9596e7d00731528875a9b499006509f0adf7ff93d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6476295459148703387936062049249801875032074077313655229416068

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
