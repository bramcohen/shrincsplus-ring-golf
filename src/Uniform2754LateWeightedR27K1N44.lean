import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,44,27⟩
def factors := Factors.ofNum 5022 8796 5623

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨337,65538,0xd5c72c0f5cacb2e00d5c7ea72d118cc80000000000000000000d725f18016939b600d728858c1b8a5480000000000000000000d74392733ed328f00d7576248bb996bf00d9093a93cb40b5900d501c9a0ce0fd1200d962029c24b6e4e00d55836a1f0f23b900d9d7de14826e31a00d5c86c28ae4eefa00db3961ee242064600d72a2863b12828a00db97591ee96ae0f00d7638249e7b2fc200dba9abfd10af8e300d1461bea78d3bb50000000000000000000d7e3779f72e49a800d7e4440c7c862c80000000000000000000d9380539a4e826700d93ac9f00cbc9070000000000000000000d95685609c11eb500d96bcb28f66b4c800d736b3605bf726100d711fa3557122cb00d79eaadd6cb756f00d76dbd752bba63a00d9143cfbc76f8c300d7e4cf52a26bad900d96e6a0540c90ea00d93c8ba9478267900d9d90a092aaed4a00d978d00638a53f200d9ccefb20b81b8500d32894ea4a8a92f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨439,65538,0xd7216a19fda78b8000000000000000000000000000000000000d5fdb1a9452fefc000000000000000000000000000000000000d3c407084aea91900db225bf73a5a11600d70acf95cb84f1d00db3ac4fdfc8adce00d71f433f274809000db4739ae42833e500d722590868984fa00db39b0c1821e27900d7030c592d3eae400d9dcfa1894fe26400d50bb040186988100d56c5ce9d05e5a900cd679ecc64ae53d000000000000000000000000000000000000d9335f76a4d3837000000000000000000000000000000000000d90e60573d2f7ac000000000000000000000000000000000000d5db46ac35d86d200d9584547acf45e300d91b92d016147cd00d975bed94518f6800d9313c6e212b6f300d9852ef2bcdb21300d9346002e3e6c8000d97612e69499a6600d912e3282d8f3be00d91c07044477e3e00d71a62ae696a37f00d39ba59f70a168000cf7128dd6bc6dd1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,69431,0xd960584acae1d2400d9124afb2a6746a00d9447eae03bb8d700d7ef73917d8595d00d914d4ab9f76b0800d78e9154230547300d7a09786dcc7c7100d7070e3c76a377b00d5cc97d9bfa20b700d370ad7e29ea42500cfb9e8cb589f90900cb03f08bbe7e48a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨335,77095,0xd5603565487118700d56742ac9d3e28e00d56be45463d4ed300d34ca6cd6fa0b1300d371d969c5f79cb00d3870b444f47fb756cbc051ec874a85d00cf3fd319805262f00cfb1f38f1db521700db8a4fde033584c00d74bd9cebbfbf8400db434a1ee433ce000d709e9c3bc5fec600d9e0997efca268600d56f0c1bd4a99c500d932d1cd8e3454200d3947e51aa375a300d713abb7ae71f0300cff7cc467f181de00cf39f314f2e6e0a00c5cce89b366bdfb00d56095c4d8aaaba00d567a30c2d77bc000d56c44b3f40e80600d34d203854a990500d37252d4ab007bc00d38784af3450da956cbc5a670b32270c00cf40a713c90baaa00cfb2c789666e69300d9dba1d7e629a0400d74c28af5e0cf6900d9879e0a45bb9d100d70a2a73dbdba5700d9241eb487ac5b700d56f6c7b64e32f800d7771ef60d67ae800d394f7bc8f4039500d5535893c13fb8900cff8a040c7d165a00cd6cff856667ee500c5d092ca5eff6bd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨500,82496,0xd315e84fcaa6e3a00d31b533149b412c0000000000000000000cfe9f0b05dd486900d10eb61a9d7bf700000000000000000000c964cc8ac00173a00cb96b46ca9ffb1c00d97413173fcf28400d53141240f6675b00d91c7bfeb3ad64d00d3c6c1df0c6788800d786f33712e85c300d31f132e9704e7000d5cc39f83739d9d00d11fba3960461ef00d37bcbace04249300cd29e16e9c0c38a00cb4e6b8028fcf4a00c3127676e9e7ae80000000000000000000d3166e3754ddde800d31bda3617832700000000000000000000cfeac8fbcbf7db100d10f271e4baa7780000000000000000000c961f234612a09200cb96a9e1e828b9d00d7c2ecc6f5b48e200d531d535c43ac3f00d75a63538866be300d3c79d79c0accc000d5dd9d5e0bf96e700d31f9af5be09f1300d51aa5b001d2c8000d1202e53b38c2f100d1d53f75d5f345500cd29f024124d82700c9a0075eba1736900c1fbd3b2b2d65c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨537,86031,0xcf90c3c9569f0e1000000000000000000000000000000000000cd556c49986ac76000000000000000000000000000000000000c72aa9abec9e0c800d72b5316d52b85000d1e330616f6396700d5b5fa84312790000d15773f2c11744b00d51d543bff120fe00cf974b95a6880ed00d33a7602da61dcd00cd745dc7a27632700cfd3cf8ec2c95ea00c926f12dd779e7f00c7891ca5597697000bf109ce8866aebb000000000000000000000000000000000000cf918a896a085f5000000000000000000000000000000000000cd559ae502eb464000000000000000000000000000000000000c724fb56c2f781900d56bd3191b69cd900d1e46f8e72cc7f100d50b8738077b08f00d158455dfe9bde100d35dd073c2a900100cf9814e31d6be6100d183dd484f39ee700cd7495620db2ba500cf22a7960e3dd9100c924bfa706e258800c5ec6887f21809100bded8ca5563ff91⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨577,88891,0xd3076ce0ed59e3e00cf5973ebd6bca4700d175d02a09ceda800cdd77a3ce3b67d700cfd15d9f8c09cb700cd064b6bd68d15500cde02b02bf4709200c9aae8258caba4c00cb3af81cad9084e00c3d0f1028b8826100c1fc4f2fddfce1d00b99b9043151257e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨459,91832,0xc91e169524d2b9400c9275eaa45e303100c92d77354b1252100c55a97d92a9c2a800c596f5df14f99ed00c5b95b5ce9f135656bd57a5c29c5424500bfa7087a340be0100c11b7ac189c024700d11d4d8c8b40dee00cbc0a039de4a92e00cf8376e122fce8d00cb2546c68d4423b00cdc663988bfde3b00c9319e654cd48c200cbac78e94d8c0d600c5cf2f031a4187500c7dca9115ee63a800c147857d6c870bb00bf66d31041f379800b7114ea89f7d6bc00c92096a713b219a00c929debc34c263700c92ff74739f1b2700c55f0c28c7932a800c59b6a2eb1f09ee00c5bdcfac86e835756bd6f6fd8dba1c8100bfaf087311befee00c11f7abdf899b3d00cffe9c853bd079200cbc3dbb9c60b24d00cf5cf5e1a85048400cb276fe1e8fc24e00cd9b730a1398d6000c9341e773bb3ec600cb883ffa1c809a900c5d3a352b73887600c7c01752f3b1a9f00c14b8579db609b200bf4d28dd4430a7500b71bb87fed081db⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨510,94165,0xc547ee80f6e115700c5521696e64033b0000000000000000000c19bf707e06077700c1e00561355c4490000000000000000000bb0f0d8e5fb84e000bd16ff15f4e04cc00cd5745c96ab548c00c90b1d662b10d4200cbc6b6819052d7c00c7544dda9b2b0ac00cb04313822f532000c55929cdb46b16e00c7e884b1d721b1500c306b5ac3d958ff00c52990e52beb78200bd901035e95c7fd00bbcbad1bdfc2ad100b351c4178e513a00000000000000000000c555988aa858baf00c55fcf6dcb94b8f0000000000000000000c1b3f20e450e64a00c1f85bd2efe31c10000000000000000056bb4f326b7c5cebd00bd309ab027b3c1800d10e1bf9ace705700c9146cffd82b17a00cf65cc3b93002fa00c7608424e84462300cd9978f538039ec00c566ecba28af5d500cb8065e9afb793100c312fde6904664d00c7d449e6a77e30a00bdaa6cd7ee8e27c00bf69b4069ee1bf100b380fea3a27991a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1122,95128,0xc17f9e9de909475000000000000000000000000000000000000bf072d3470d3aa8000000000000000000000000000000000000b7bceb1936df7d400c98c4019f64d26d00c5330773db7d76f00c9043dfbe40ba2000c384409ce2960ff00c728895044922c900c188d21cd281a6000c5180a605f36b5f00bf2a1601882c60300c15db3288554eca00b999e184b7174a200b909c41a983966600af55950c9dd904a000000000000000000000000000000000000c19ec8bc547e57a000000000000000000000000000000000000bf2491d2f609df4000000000000000000000000000000000000b929f5dc5887a0500cd37cbb06dbe55500c5475f4b35adf3d00cb998d0bc881ce700c39f7704250b58500c9d2ab1831e989b00c1a83938eac50d200c7b8b55469d739b00bf4837994019e8a00c5132aa9326a02e00b9e42276e19fff000bba23e7d5a4f55000afe814ec81a4c7a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1233,95450,0xc9637aef419d3fd00c1826e91b1bbf9800c7d1413d103b3a300bfea9409c1a1b3800c707856739becaf00bdf483196a3ffd100c3e9f1b4553409700bb79b7fb05336ce00c122a4525a30a3500b5f0c6bf9d9aab200b7a9974bb2fbec800abf4c3da0744a97⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨689,111090,0xbbc1f0addd1aa6100bbd2430ce55836e00bbdcfb48fb0281d00b7de3c9ba4065d000b91743a327edb7100b92e23858b303f256b1017d17a45ad3800b317e0a8f1411bb00b376269bf35cd7700c5a4f16e444e58d00c105891a8f51c3a00c3d99ab40d6101c00bf1aa2618bfed4900c1ca98a46bbe69000bbe448e9ef2a42300bf6c8043dd9d96100b93ca774b3aa14e00bb713594f152d2000b3afd8c9779521000b31bef1b116b71700a94d38a4208ba28⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,109095,0xb7fa9bb7858b5c000b9059ead8df5d920000000000000000000b5215b4c0849ab300b54f4ea17c4ae410000000000000000000ad6bed90443508300af6727a7327d78200c1be08f9c2dd73e00bd12b7c0b863de900bfff250ef769b2000bb2eea7d6fc448500bdfbe011cadaf9900b90b6c044b3df5c00bba5a5f87b3262600b56defdecb66b2d00b7d6c1be71ec9ed00b10323eb77b23ec00af47c106eac289700a570b9685157999⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨307,107771,0xb529edd3a0754fb000000000000000000000000000000000000b1733b45c749a6f000000000000000000000000000000000000ab1aa1ac5cfb89000bdebb98ee71871700b92e631b1daff6300bd1d9e0e7876c5000b7529be09fa3be300bb2112dd7e40f1700b531391fbbaa1ed00b7e9c1a75c3070a00b1a2f132169d37400b51537521150af000ad026d4767b96bb00ab7206786fb527500a1752ee70ee3df1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨378,107295,0xbb18a037948dc7700b557413356a17d200b94709ba32c72e000b38156c5be5f7a500b74aac84edefb3c00b1596a6c19685b100b5131fd0e26e72000adc11f2d54f94d700b1236ec2be1bfa600a7b5053dc74c75c00a770d25f15b9a32009d476ea6c084210⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,108234,0xad6022d24e1763400ad6c5be24df385f00ad7462f676e873100a96d9ea55035b2700a9ad20d9ad7442f00a9d1508daeb907f56a14543b5b42bf7800a38a131708f3f2d00a508adbdba5aca200b743c86988797f900b1870f385a91fa500b574b53c0118dc500afb049bb723289d00b3707467298ceac00ad79db12faddf2f00b1262a5c19cbce300a9e846f79fbdb0a00ad1cdbb1a4b47ac00a5321365b3cfae500a37d232faa61d010099ac270b7b2e345⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,109228,0xa98bf6f8037ce3200a998c54f477554b0000000000000000000a5b1f0b0f7ccedf00a5f99dfbde1613700000000000000000009dfb4857aacb58b00a10062910a52f5700b36cb2ba1118f0800adb3a58358ec22900b1a08ff24409b3c00abde4a21940211f00af9accdb6c00b9c00a9a1b3399468dad00ad4e24471b3b56e00a714b6d0437786e00a9647c056851b7900a171d8b5c3356f2009fd87b0c0fd0cae009701afcea9732df⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨283,109400,0xa5cccbbb0dcf1e2000000000000000000000000000000000000a3143ea13435dd80000000000000000000000000000000000009b95c49ab2623be00af9af120c002f5a00a9e777cc39373ed00add58795196f4fb00a90c1c5e6eb368e00abd192b3b03c11500a5d81f0d8c8085f00a97f9de5683ceab00a339034717b16a900a5a29e35dd9481e009d74f9ac61a61f4009d149fb8b87542e00930c7e20a22a27c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109519,0xabd485f6c8eaa3900a713e0ca308667300ab0b3b495dab1b700a52ee5b21cbd3a500a907df0fe3999a500a308a890a60cf1900a5aba3856102bd1009f4e0a8f0785afa00a1b8fe83716525a00993d9e29b0193490099132d5d77c6dbb008dbd1e3ffc740dd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110272,0x9f0f04778f53186009f17fbbc7f4fefe009f1df77bd06e014009b19b5cc369a8df009b4744fa90002e1009b61066a80ddcfc0091febdee67aa5b9009536af204d220e00095925e9d03d0b1800a908fbb7d316b3a00a3372e3861d219d00a72b4e2306426f600a1515b8652d65d100a5226dab91356fb009f21eddace1314400a1c73c81a1507d0009b7136121ed8a77009db4360f77a39640095cc854bd39e05500950bf11f262bf0f008b3e865460abb93⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110660,0x9b2723743ddd6aa009b30abc78b2c1560000000000000000000973edeb15a59e0400977366625bb07cf00000000000000000008f1f0e023c4777400916785cfcbb5f0000a51d54034bf3469009f4e0a09da2601a00a3412fea0e6b759009d69503a68f577c00a1383c88b982301009b37390ff6eb5d1009df447d17b30fad009795dedee527df0009b05ef8389465ee0093052b9bb4bcfa9008fb14934299aa5500819eff9467ec077⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110468,0x97416f709db55110000000000000000000000000000000000009370fea0388a4c50000000000000000000000000000000000008b30ce6fbe86ab900a12c0b0f7cf4509009b5f18f789ca585009f5296f5cba19ce00997d2582e4621b8009d4ac7a51d40598009749a37a4c121e5009b0ad1e06dbdd630093a6974948f690200971563bafd2ff3d008dad6bc14c6a4a6008742facae0d1f790079b47247a5c4107⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110608,0x9d3b7e9bac8052d009770f5ee5f79a1c009b62b581a840fa900958e51d8c590a5b00995663ab3d72cca00935148655f8b353009709fb3dc6dc4d3008f8839e594f31e80091e6991511fadd300876431b95f7c125007daddd4cf646c9f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112253,0x8f1c08d6b523b07008f2ba1050cf9183008f347567d3ee9ec0089af4ce090afa66008b1a77f30f82217008b3b5d502baaebf007db820e3466fe6600830d1b0215572a100837065f41d11c0e009943787d6235dd4009377eaf93d585f7009763f5380bc531600918ac8de8cfe0bf00954887f9bcddab3008f3a79962e0040c0091d1a54e3c7115a008b5025866a35ede008d45362b24da04e0083ab19789a49aba0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114709,0x8b01fea067afe50008b0f53ba860c6b100000000000000000008577eefa79cb2690085f5bdde4cf069d0000000000000000000794b85fef4e2678007f157e415f1fc03009537947047c1997008f66be13570a68500934ebc346591377008d6ead3d3e672b600912ba3cb1a98873008b182a0584a2d44008d9fc0306615ca00087219f1f4ecc79800893db3999852bfb007fb86962665bdea0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116515,0x85d7e194c5f20d8000000000000000000000000000000000000817aa181841afbf0000000000000000000000000000000000007555db49d201e0600911dfa77ec2a368008b470903888fe76008f2e6736ae45266008948b0d981115a7008d0a23a52b357bc0085eba71c2b19f7700896e3e0bd11add70081e99f4137b4b3b0085268d6e0685742007b4bbc9a79e357c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117773,0x8bfcf6ae7c375bd008721a6a112b38c4008b09e8d1b77d3a400851f3539bc344650087cbe5628eaac060081a25410bb4172e0085326c03daca6be007d714f3ff4f00d6007fcae3cb6f89922007198ae84a2a2c4a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3707956698893764037484442454015847017685900819071185758414731938

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
