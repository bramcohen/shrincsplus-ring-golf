import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,27⟩
def factors := Factors.ofNum 4294 5322 4478

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨64,65538,0xd5ccda5718ed8b500d5cd98ba8d59a4f0000000000000000000d729e8a618da01700d72c7cb21dd0ba90000000000000000000d749a1a0aac122b00d75d7176278765c00d90c825d08ff3e400d504f086707a35700d9666289b7888c900d55c6bb5fe052f400d9ddc4f33bd41f800d5ce1a706a8fc8100db3d7e17ef8d57f00d72e1f89b36e8eb00db9d9746f31caf200d769917753a0f5e00dbb52c2906d4f1c00d1a06c57dc374f20000000000000000000d7275b51141e1cb00d727d70110b09710000000000000000000d77d9659854bc7b00d780eff5a33eda00000000000000000000d7a4d630d5aef5a00d7be941b98ee10800d57ca0c5c41a0c100d54eac34bbc1b2500d5fbfcf5e53616d00d5bec3dda778a4a00d75275158efbffb00d7282b4586f6d2d00d7c138c6e2b2e2d00d783102b00050bb00d922a2bc7a411fd00d7ce55311edac7600d91f0a09a9e1f0600d1cc083e2103286⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨82,65538,0xd72b1ee42e2b946000000000000000000000000000000000000d709eef0872405d000000000000000000000000000000000000d3f44ac5224053c00db2a5cb419c633300d71235cc89753dc00db43f22e4f6e67a00d727c121b93a6ac00db51c87a1b98ba400d72c10afc8072f600db45f1e607fd3aa00d70e2f5e488139b00d9f9bf8d2a8576100d52464531ade96b00d5e36ade20a6bd000cf0921f13e3f180000000000000000000000000000000000000d77f5c9b944afc0000000000000000000000000000000000000d7546c33cdb0d11000000000000000000000000000000000000d53d0658e6002b400d7ac0e02dbee40800d75fb431cd5ea1800d7d166aa9fdac0600d77b3f83bb3fb6f00d7e60e49260c7ff00d78096c6bf13f2600d7d63094395ee6500d759f26a690e8aa00d76c33bd31449e400d573ea602ef937600d34ad1b9483982b00cf4818bc119614d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨200,69159,0xd7bd443a78ee17400d75ae5e3979b43f00d79c3f1237270a700d73b43345a50f9200d762dd9340f5fa700d70092f1cbc809e00d70f899c844481c00d55b2cf0d06605b00d5388dd89a55ff200d308061e007321300cf86ed5c95e2bc000c9f07a4a078afd3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,76500,0xd3d9601b7f91a0d00d3e2745e2e392b600d3e86ae02d8d14400d1d1e924b98539900d3018072959983100d30f7cea11da52d00cb61efb21f253e500cdde23a3a0f584300cf40ccd1a8a732500db0044f5325a8e300d5b071eec2a587b00d9a8379d300c29d00d55e464fc84845000d93fed5a3b02ea700d3ec7ae00f882af00d7a23d94bdd2f8f00d3185cf33c40d8000d58981faabae17900cf72d1de65d848200cf17b8cc881db7000c57b62f88ba1dba00d3d6c9b8ed927be00d3dfddfb9c3a06700d3e5d47d9b8def500d1ce93ad0cdeda600d1ffab6d7e8ca6f00d30dd22e3b8723300cb55a9e8f56067000cdd800bf0c1318a00cf3dbb5f5e35fc700d775dd48942f20700d5ae5cb1e233c9000d736ae93b61b19700d55c8ea135c2d1a00d5d620cc77b55eb00d3e9e47d7d8906000d534df51dc76da600d316b23765eda8500d324164a782c12f00cf6fc06c1b6712400cb8532380f8ea1600c56a6f9c66406cc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨455,81716,0xd1846e74a814dba00d18ba2fb6c642fd0000000000000000000cf62e13d5b193c200cf85ee2650ace0b0000000000000000000c917f2608b2a22f00cb34be5015b4f4600d7f538512f9c3cd00d39c9b5bd7de2fa00d7838932282607300d337348e42f2dfb00d70e7cbf9c280fd00d1909f1bb61083f00d5456f9e7618b0d00cf9d1254ebf5eb500d315aed92175a8000cbbe065621b636c00cb0d925576c0aa900c1c9d3a11c19c240000000000000000000d17f9a0256c658900d186c6e073cd1c00000000000000000000cf5cce26c25671d00cf7fb8d9966dbb30000000000000000000c902d8be556058500cb293f90ae4151100d56f478c1851c0e00d3985f6093cc2c300d51d3ebf35af96b00d333d73cbf8c8d700d38f6ff7e50fb8a00d18bbdc8f5c71ce00d1e303cc348d54a00cf96c752993356000cf9e347eb4fd42e00cbb1f3866bcd70500c78aa4fc7102b9800c1852218dc94654⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,85304,0xcf20abec43de933000000000000000000000000000000000000cbf968fd8df5591000000000000000000000000000000000000c5da98b38c547a100d5a1a2e475a090500d1523615975bd9300d534b31d7e2da4000cfe642f71285fdd00d397b9d781e71d600cf25299aff8387b00d1c954965869a8100cd12507085077c100cf5d25a0f9aab9600c7c61a8fb9f4a5300c743aafeb63879100bdc6a0465f17b4f000000000000000000000000000000000000cf1a32db7a9ba53000000000000000000000000000000000000cbe99c260dc8794000000000000000000000000000000000000c5a8e71ab7eeab100d332f081439dafe00d14c51963dcbc9d00d1c7fbde188802a00cfdd0c0e1d8de5600d12e2b7fb077b9800cf1ea547569f07000cf54ea7307fc03900cd0a362e6d6552c00cd060bbf16a83cd00c7aa33ab78ed2ad00c3de3c7df7e15ef00bd76b9852ab4d75⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨468,88338,0xcfca2324bf33c6500cde343cba573a2b00cf47d4ede848d2900cd4c1556ff6ceae00cd9cd6e68926ad500cb74ebd62105db100cbb098484e16f7500c932f5aeb2b5b8a00c92310d6368ab5600c350873c511765800c101a09cfd1aa4700b920f730a38053b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨322,91453,0xc79c14f3e03516100c7a9472edae4cc700c7b1f1e87a99b6700c3f6f93f647673300c526e48fe27d3df00c53f9ffe2c0438c6cbbf4afed029f84700bf352de3b9b66cf00bf9d5a9d556f52100cf95aea677be6db00cb3f65af9ed03cd00cf14a4d1bf1ff8f00c9a37f2bc98843800cd461d51c802fef00c7b7d982bb10d4700cb353ad9810793800c54f51b11ad844500c75a0215bddad4900bfdd1c18a45a5a300bf0635d0dd1206e00b5997ba0a685c2100c79d1846aef052900c7aa4a81a9a008d00c7b2f53b4954f2e00c3f8c785d10fd0300c527cbb318c9ec800c54087216250e756cbbfea9cf5909e1200bf36ccda4c9a03d00bf9ef993e852e8e00cf091fa8038675d00cb400d7669bb7d400cd6be7238452dfe00c9a45f4383aee2800cbaf4db3ffc420f00c7b8dcd589cc10d00c99d79a2ba71e5500c55038d45124f2f00c5db22e2f9d684c00bfdebb0f373df1000bd63772a4d5e9f800b59db60a1b3231e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨386,93914,0xc3dcd4e8a3a33a200c3eb652eba9f6120000000000000000000c12deeb21dd188100c15f0c9e7f939d40000000000000000000b9aac4465458acf00bb9f4bf8b00045500cbeeb24905c00da00c78140df08c89ac00cb4890c47affc4100c5ec4b60e31696400c979601507f3fc100c3f589ce9484c3900c763c2b73e2d9f100c17fced1186380000c3b43006351129b00bd278f1151b8b7e00bb6f2fa340c5f5e00b3123e8e9b69c0e0000000000000000000c3e7db8305ab72c00c3f671c84d4c86c0000000000000000000c1376c8fec2d26600c1689d0416c08060000000000000000000b9c8ea19294cd5300bbb287cc3d10eed00cf1c5dabc9b62de00c788ee05470cae200cd79bceee2a82b500c5f63d5901283c000cbb1da462db4afb00c5004d3f08ad12700c99900cb4aabd2f00c1896af8ebda52900c5f5777622e24b200bd315417cd712ee00bda623745f6796300b312c0abe473c02⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94935,0xc11997add543212000000000000000000000000000000000000bd86110d074222b000000000000000000000000000000000000b7608d6b717f92e00c9209e01c65cc0900c3bf810be647d9e00c77bf53979e70d200c31ba784447748100c5b25f2f28c3fac00c1203dc8e2b76bb00c39c249bab37ec400bdb8b0b78c6f29f00c103ccfaaacc14300b9364baf5743d2d00b7adb4ec9d32ef500af164b725ef9b5d000000000000000000000000000000000000c1270a7e07534d3000000000000000000000000000000000000bd9f5d94d829a57000000000000000000000000000000000000b797e9269dfa85500cb4bcfa76a5c82100c3d142e08f9527600c9b4d25ca3f571400c327734bbc8335c00c7f3610de78dcf100c12dc80620469de00c5d9d2d63747bac00bdd2862aaff901600c32aae97ee7bbef00b955be0784f7b6900b9ee041046799e900af68710c9923ff6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨928,95248,0xc77e44dd60420cb00c111edab855f77f00c5f592f8891457600bf5ba060a624e9000c51d42af48357d200bd623a876eb1bc100c30b01d08cd1cfc00bb0a64e15c9745c00bf41ee95579e9d500b5561bb61f4415b00b5fe368cd4dcbd100ab69a22b82bc31a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨518,101050,0xb9b83255dcb368e00b9c6a37164ac11800b9d01f98f13acce00b70502009f3d12a00b72e68538b2c6a800b745ff1b51d23836caf4dcc411513fdb00b156abb2ffe522800b1c5b1281c0bc6100c3322098709a9b800bd9ee943164657a00c17a602a5af49b600bbed9374f9e343500bf94f34ac54a4ac00b9d695e2009589f00bd63a898bd04fb100b754f719a6d97ee00b98fdc1d3d8152600b304d1a99fa43d200b178bc77335d98f00a903a33479463ec⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,101942,0xb7083661a9ada8f00b7100e8fd83e0f50000000000000000000b34c68f64d26b3300b37cf3ac044a6bf0000000000000000000abf66b3ca35fc9600adceb34bd10cb6a00bf6f34cafcb50ea00b9e9b705f0568c400bdc2d1e1eb85e1900b921d792243078600bbe2d552467841000b71585ae1e8434900b9b1576440aa5c600b39d45a14219e7700b708b82d088bfc200af4647a230c326400add86ea97f466b200a5362fedebf584c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,101976,0xb347ab88796fb14000000000000000000000000000000000000afbdbb538c2a14f000000000000000000000000000000000000a998f1c8828236400bbb9509ad0e336e00b7241c0c370feb200bb0f50e1dc05fd600b55ade1beb013bd00b92461cfa57014e00b34ef2e72fe346300b7092497205b35700aff17e3a53e3bf700b346a28faab58f900ab5b75c1d69a85300ab1564d77e7897200a14da4ab0a21c13⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,102155,0xb90d9b6bc3440de00b361a800884e66e00b74aa2863abaf2f00b1a29b871024b2200b5621b7c5353e4d00af90287e658c92000b33abfdd405c4ae00ad1ad6619ecd90400af6d3bf4ef95cf200a7484e5ba54f17700a72ce1c3004a75b009d3fa1d6944c685⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,103292,0xabb2dfc7d6ff9a200abc108bef12066b00abca5584f47973800a7f406bf644e00500a92202160a93c6000a938cbf6f4f8c8e6ca121596cab7ef2600a339f18a451e99b00a39f92af74ddf6400b54af6595dcdd2a00afabc12ede88ef500b3903aa0dc16fd700adf1fa03ac4d91600b1a324eedc93a3e00abd0ab863e4b1be00af673282c5660d300a94741ef50ccb6c00ab852311b6d29f400a3ddc565120687300a35b04f7ce941600099cde9bb6b47be1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,104210,0xa904646271e4e8900a90c1f0cba667e50000000000000000000a53e1112743d77000a56cca3e6a1596d00000000000000000009ddca3f262940eb009fb16460dcff33100b18b8758379d37c00abf9c4b9374660000afdaf140a8a8b8500ab24adf8270aa2000adf0ec45e1fc9f300a9118174921ac1400abb280fc8854abb00a58be79bd62c88300a90157499ecfbbd00a12f9ea5c46da50009fd0c09dccfe6c000972821c5a7824e3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨312,104269,0xa54287ac5ecc5fa000000000000000000000000000000000000a1ac952ded38dfe0000000000000000000000000000000000009b8ceede7afa29900adda04e82b1d93a00a92d20fff4b919200ad1cfc2e1973c6e00a75d9329da579c300ab2c1bce75a0aa900a549b3e90ce780a00a909c8d34c3afa400a1de4f0c1cb83dd00a5404bb3bc02125009d4afa1104765fb009d18f056102b3b5009349dfe4e51e400⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104350,0xab2085474d2c93700a56bb71379ac08600a95a765f4bf1f5100a3a58c5e2735c9500a76b723a4cffd1b00a18ad9c10e6d7b400a53cee418c05073009f128d20d037c0800a16b486cfe485f60099424fef670cf06009936707c4073c4c008f2c820e8b71669⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105000,0x9da246eee8fdbdf009dafa74d9c13fba009db8948e34d0d060099d99665dc55bd3009b123d43bda4a79009b276877338aa470091786d4ede73cbd009517cf621b0a213009574d9c803fa3b100a7533ef95f5ee7000a1a9e355b1dd0ba00a592e46ab2447ae009fe6ccbd725209b00a39e84d6f699c8a009dbe7debd1403d300a15cf609741e109009b34b62b848cbbe009d72915d22369980095afdc7da6e038e0093943d67c10d37100872b3df44eda290⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105629,0x99cd6cc33f943180099dbf557f28f5b700000000000000000009709d4d43df5297009735682c297d86700000000000000000008d4024dd2d68e0900912118ebfa9da0300a3760f1bd5d1724009dd3d9b075b2a9800a1b9cfb302a987a009d0a16fa00b1df2009fc5549744d166a0099e5f0919e83917009d81e3137a4511f009751fd8dda8e6110099aeb07673b41ba0091bfe62fccc7b0b008ba4da840b5d0a4007f53ad5b1fdd74f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105844,0x97003c97cc48d1f0000000000000000000000000000000000009331bfdadc9c392000000000000000000000000000000000000893ffdaa859bf2c009f9873bf17c76b00099fe64fb0717e7e009de1470ed14eded009921906de4e3c48009bebfd534e8f66f009706932e353c43700999e7d9eb78cecd00935e45cc8f6171e0095bb393432d9ac1008d51758353b886000833af00538396a300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106595,0x9bb7fc1219fb16e0097121481f89961d009b0080e125f522b009532cd907d554140099005cd43f3538700930c9f5cce330250095990e93fa48a4b008f3ccdd122db8a8009172aaf6d7e06ae008573e33d58b43f10000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108890,0x8db967ab916b99a008dd23eaa1a604e3008de04f25cc97a4c00893d88ca2dd9c8b0089a9794905864f20089de9d47e6553b8007bcb8519034ba07008118f63fe89c378008180a11e4713b710097c5e07f40a29cb0093182fae0408589009700fe9ff4b1ab400912e5ee4c82a2730093e54f1e0eab533008de9e471a09265600915987b76a48c19008b0017d0a10b8ec008bb5c2d3a285fef0081bdeaba2b2819c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112076,0x897e7e3b847b6a9008993712e921da1b000000000000000000083f152ce9edb2c700855bb32eed0450e0000000000000000000775a213fd18ff04007d21b81a00b3d190093af706cbdef8a1008f070b2b1e260f70091d8f22c7bb9c4f008d11855df2aedfe008fab6a3ceb4d43a0089a152849c758d2008d23e6f4e45ec23008598ab78036e80900878dd1e4e589186007dcbd0c9d39f9f30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114679,0x8548e52f78082d30000000000000000000000000000000000007fcdc9d3285503a0000000000000000000000000000000000007364eb16f0f94c2008f7f3ffe84d759e0089cea78092a1f35008d9a0de4c9d5fea0087d46d94f9eabe1008b67e51a9873bab008558058598d261e0087e02510d63a51e00813bc549a74185300835af64d474d87700795a5a434198a070000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116652,0x8b446bff2a5777f008584b18f5f3edd4008954aaed3c049be00838145c88d98e64008723400ccd0aeac008110611b560df5d0083758c7ee301f41007baec7e2734c5d5007f034ad5b56c7c9006faab00a3c876ea0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 27334904794042649029791439747590994194913563374400623298605422669

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
