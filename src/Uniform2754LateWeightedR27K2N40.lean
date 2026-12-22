import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,27⟩
def factors := Factors.ofNum 5109 9152 5740

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d51f6ed0d9a1c7600d51f6ed0d9a1c7600d51f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨396,65538,0xd5c4c3d0822c72a00d5c58233f6988c40000000000000000000d72447e60c4cd5700d726dbf211438e90000000000000000000d7411d13411773e00d754ece8bdddb6f00d907d8ce7f494cd00d50073a1f98b91f00d9602a24d3ec31a00d5566d7a230181400d9d561a2fab4af400d5c603e9d3ceaf600db37ab2dce6408e00d7287ec9a6e162b00db94d3634167fd100d7610ce9e9f747200dba5540fe4be3da00d123e758346a2900000000000000000000d7f4e1377146ace00d7f5b5ea8d577180000000000000000000d94325d3346043d00d9460738a1ebe6b0000000000000000000d9621cbf26531a000d9783eefa7b898e00d7419756b6a496800d71bdfcb37160c900d7ad3370693194e00d77af2ccf9ea7ac00d91de74670b861900d7f646d3ba79ecd00d97b27bc727dc7000d947db257b1239b00d9e91c3e13697a600d985cab0f6fd27e00d9da4c5479ef70500d313704d958d829⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨513,65538,0xd71d70ba5c247d9000000000000000000000000000000000000d5f4d09454fa823000000000000000000000000000000000000d3b1813499cce3a00db1f06aafe1085900d707b9409bb791b00db36f850b75358800d71bbe4c823779300db42e6852a05b5500d71e5e7218199dd00db34c47e897cd5a00d5fd2cc9fd1ec0900d9d1d2c1822667d00d5023203f7d101200d5410755b0c373900cd2e43cf0e7cd49000000000000000000000000000000000000d93bbdeba73e3af000000000000000000000000000000000000d914b6d70966fdc000000000000000000000000000000000000d5daf4aa00580b400d96219e0d9ffd6f00d923edd002331d400d98031cf5042b4e00d93a032b3c782fe00d98f9c60d5c07e500d93cc77eeb3a15000d97f27cd730113f00d919625902533ca00d920ae99d42cd9500d71bc7090d1e11c00d3792a824d55af100cf435051b1e5b8b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,69537,0xd9676864081a02d00d917c4c43bd50d200d94a4f093c1085d00d7f8194a6034ef600d918cb484704c2400d793a729b07e00e00d7a3c5c8179c30300d707c62d9f658da00d5c8b4974e425d900d3653620b14631000cf82193ac5e8a4200c9b55283c58a65e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨328,77332,0xd55dbbe75430be900d564e037353d33d00d56990ffaaec76c00d34458fe1bd6e6300d369a59d255065600d37ee649b7e9e924ecb99e3864ea564d00cf2dfe674d431cc00cf9c92332c6570c00db8d0d9b253d79600d74dca1fae7650500db4449e81bb2fca00d70a4be8a3a581400d9df379f8a5812300d56cc3158ac4d4500d92eeebfadada5100d38c62bea20c2d900d70ac120acadf0400cfe03ece8f1ce8400cf0d6299299d64700c58f805ed1bb6a000d55e4856833d16000d5656ca664498b400d56a1d6ed9f8ce300d34508646a65f7000d36a550373df76200d37f95b00678f9e4ecba19ab1d462f2100cf2f29edd8acc7500cf9dbdb9b7cf1b600d9f26e1126d408300d74e3daf005ab2300d998da41b0a5bff00d70aaa89f02b45a00d92f32b6cde98cf00d56d4f84b9d12bb00d7819e50b26bb1f00d38d1224f09b3e600d55624905fc7d0c00cfe16a551a8692d00cd46f94ce0266c600c59424e355adf46⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨530,82832,0xd30ea0e6bc6d64b00d31408d9d5e16170000000000000000000cfd4a748cc6677600d103c4dd1397b1f0000000000000000000c93d8606704cd0400cb78f0c385d41e000d97069227c975e300d52dc8537d8078500d91851ed076905f00d3bf23e622fed5400d77e8b4172562c900d317c70945df93300d5bdcc1bd79304d00d11498e45bfbad900d369b6ef67a6d0000cd1750bf3a5678f00cb2203f204b175000c1c990437a431ab0000000000000000000d30f73559977b7600d314dce86215a280000000000000000000cfd63b5a05f5a3000d10495ed9bd30330000000000000000000c93ea2bcccf2bf900cb7a44140d3190200d7d0b0729e92f3600d52ea1e307e1d4c00d76344c7e0c8a1e00d3c06c6beb9a02200d5e67de1a875d3800d3189c3306040df00d51d0cdf083ec3700d1156e6b0e5512000d1d17ebe79bb31700cd1816a2c9ef81c00c977903ba52717900c1b8091ffe45b6c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨563,86398,0xcf7f79eafaaef08000000000000000000000000000000000000cd41689119bfdb5000000000000000000000000000000000000c7058efc3f3556000d72328bcfef6e4200d1d537a597f77fc00d5a7e888dbf522100d14bac094c7054800d5123f9317cb0cc00cf85e3319d0077300d32b541e632789b00cd5f987e7d3540c00cfb5e5309e6fbaa00c90cd385539040400c74da2ee6111f0a00bdbe0aa45ea28bb000000000000000000000000000000000000cf810a5369919ee000000000000000000000000000000000000cd4299018a15f06000000000000000000000000000000000000c7049ccb98565c900d5705625d03647f00d1d72d5a51ce3ce00d50d8527894e3e100d14d0bee5e6700000d35dffde68d982c00cf87778fe6f193700d1805f9279e8a1100cd60d8426057d3b00cf1b5f6bfb1165200c90cd6f48c77fee00c5b3caf24dd907e00bda1c205040d1eb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨610,89254,0xd3061cee8348a4a00cf4a8ee06cbaac300d1722113ce881b800cdc0c99f4029a3600cfc982eeacd380500cbef16cb2508ef900cdd3130c73f2edd00c98cd4f47cf5c2a00cb2bf87667e881c00c39938cf7f078d500c1b69d22076670400b94b9fe820d0a62⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨496,92219,0xc908c25e914b45700c91184d5546e2cc00c917459e962f65300c5394fa40991e1400c5716cf3490b5c000c591661b94cd0974ebd1ea3a5bcc4ecd00bf6da76c5f886d900bfec54dfc24ae2400d10cff2607dfbdf00cba64339546169600cf6b7fe0d710c0b00cb1277e90e8de7e00cda714be186eef800c91b3104d1c396f00cb8a283bd858e7600c5a5b01d78aaf2400c7aa406a467de4a00c11cedfbe0dde3d00bf248c3e9a76dd000b5af3b4fd5a7ec900c90b0f71feb7ea700c913d1e8c1dad1c00c91992b2039c0a400c53d5cbec3a753200c5757a0e0320cdd00c59573364ee27b54ebd337f234e61e0200bf74a04c7bfd8e300bff34dbfdec002e00cfeedf4e3200fc700cba943240a7ef9100cf508e2b0db017400cb1477c67fdb68700cd89e3ce044215700c91d7e183f303bf00cb73215817ebfdd00c5a9bd3832c064200c79cde5bf7d232b00c1206a6bef1874100bf17a6aa770be8200b5c0042b1863aae⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨523,94613,0xc529600851e7d8c00c532d6e08ce5d650000000000000000000c16b7fcec84128600c1aa0cd575312ff0000000000000000000b9bf2075aaad9e300bbd964eedaf5a3f00cd3e1493b59d97c00c7ee0d26f6776db00cba2f12f859d27d00c738a3c612a137900c9db44d17519d9e00c5396f19b02b34600c7b8233852d2a3100c1d3cc981af8b4700c505273a22710ae00bd56a014fdcf03800bb71fcc9190232600b3077454f3b89dd0000000000000000000c53569c476221c300c53eee3c028fcf70000000000000000000c18058078d12bd100c1bf38336307265000000000000000004ebb17f8cb7cd88a300bd024794233172b00d10132a36fda6dd00c7fea0a4afbb1a300cf52c1056d0a13200c743796e3bb183900cd804ca55dafe7400c5458fbd08c50de00cb63e47a8af851d00c1e92cb8d575d8700c7a6557003b2cf900bd6cdd6d3954bd700bf2b2b669b38c6c00b32e6c1836de539⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1159,95648,0xc154b80ddab8d4c000000000000000000000000000000000000bdc7a0b457433f6000000000000000000000000000000000000b76916204d211c100c968349e1e6a07500c51677afdf58ae200c7d615a02bd268000c35d85a447216ff00c7093ebb8c7143700c15d29e66b4038c00c3edf3a305040dd00bf0383a4fe7b7bc00c12d1bfbcb26a2200b9568de29938c9400b7a0fdf8f73883100af06650817afaff000000000000000000000000000000000000c16f7cb6caee698000000000000000000000000000000000000bdf9437550b4004000000000000000000000000000000000000b7e725145edeac000cd23428bda97bbe00c528369f190e37800cb7c1b7c836f22000c37521c6fc7952400c9acf3734d1f2b100c17824860f3b77700c78f6800d10e46f00bf1cfa9aa0c630b00c3e6f34132887a400b9936dd422bcb4300bb512d5c4fe6b2000af756f446b66ea7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1286,96015,0xc9454a29209769800c155ff84420eca000c7a6cdbf98cc96500bfaeaf2fcae412d00c5da1f85d884c3a00bdb174d80486a4300c3b257a476c807900bb3f8b8ab8650cb00bff68d577790bf900b58fb798208b8be00b75024df5f7dbbb00ab7241dc35dad34⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨733,113141,0xbb8d1d352d4f7cf00bb9bff1fcd919d300bba5c55e50c84de00b79545610cc875f00b7db9210641738e00b901d02a2f761d84eaf8a3abaac6398c00b1c018a1ad0496500b32d376d2811aff00c58dac0ce8abe8900bfe5c658220b43600c3b6ce073f0ca6700bf01128b93740a100c19ee7a7529854d00bbac6e2170d424500bf404e6ca62116d00b90e85a8ce075dc00bb36be690fe710500b35c71b7effce9700b1abbabf823fd4400a7d79f4734ee277⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,110901,0xb7b3005016d289e00b7c1dca946ee7d10000000000000000000b3dd644a456e15400b5166388d25ea980000000000000000000ad107844a85bce000af19874cd600b6e00c1983c1b3b070c800bbee45e8b02a8aa00bfcba6a7ea5ce3300bb0b6362398319000bdbee547d9ce28900b7cc3c582938e2b00bb6955bc18771cd00b530dd5d411549500b7846d4011d54b000af9ad4b5cd9d78400addd09dfcc4eb3b00a3ffa9ab078455f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,109440,0xb3f2ee4a23005cf000000000000000000000000000000000000b12bc82b04bc003000000000000000000000000000000000000a9a13301e25cdb300bdb4ef57c4d8d5a00b9083028719286600bbf3458b052d6e800b722a512bf8082a00b9ef34ac1fb6c9300b3ffb0023a0990400b799601445b4cf900b1546c31a34ba8100b3bfe635cd1c94300ab8e3667ccd8ede00ab0760c1cc89638009ff40fee94bae88⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨354,108876,0xb9e54200c2a72a800b523d510c490f0d00b9165887cdb1dbb00b34225765b2c33900b71412ed80f944a00b11a4205d6b924100b3c08cdc6f2b1d900ad630c28b49495f00afca51014bc74b200a73e04b3ba781e900a703ed54568a37c009ba7ea7716eaa7e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,109775,0xad17549df6daa4b00ad21518b2b1c8ed00ad27e0dc2063dc900a91638c1078dd1600a9486d785bce4e400a96508c5bf96c444e9fb8e04efe5d35000a3182b40c8c73b900a37a9d21a8ccdda00b7103da8b00ed3d00b143925417a95cd00b53494e11b90a5f00af5fc44d09fb6fd00b32b24119588bb000ad2c58f77ec6b1c00afd14e8a599fa5500a9772fe0a37fff400abadc4ba2eb54c600a3b6dce40cb844900a1f969230ffb53400991005a9d30e0b0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,110815,0xa931296543671bd00a93b6e7744e6d650000000000000000000a53fb8e8df0f2e600a57784c288af51500000000000000000009d5043841ab3031009f646d102130e7d00b32a89aaa55be9c00ad5ecc625bc076700b14fa1e5a00c5bb00ab7a8fe785c502d00af4454be04f4ae400a9429874a802c3c00ad00d47291729f900a59cc3d017b1cd900a9067b0c946d6fe00a104281d818128b009f32103e7d48cf000954296985401a1d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,111045,0xa55941526e809db000000000000000000000000000000000000a18d2017eeab3600000000000000000000000000000000000009b08ede436ceabf00af472435320b36f00a97d94d73f9f6c300ad6fb8b7591120e00a79c5f7e009f5a300ab6524bc0ee27cf00a562247eb50942b00a91e9a98eb3ca0b00a1c573163ed8ab300a52ce879714999e009bfd125016cba57009b5f4e9bd50b04200913dfa99e4107ee⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111188,0xab6a7e8987b1fd800a5a3a5c35d54d7e00a996c09d096515e00a3c49e81f6d804a00a78969e685e829600a181c1d103c7d8500a5367fc9d07e8c9009dd509ba094523b00a133b4b1084568900979851de6c398e000974ea05c90516ee008bfa0ffc7cd5331⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111965,0x9d7e82264a033c3009d8b93a7c8a5901009d944c471ebacf600997c8a5f42c06e80099bc830483072fd0099e0ad12e1bd79d0091371fddb5b4f01009386d1d62274e3a0093fcb010c2eae3c00a78e59ebd8b582d00a1cbd538bdff7d700a5ba7d7ee99183b009fe98a87760753c00a3a448d838256a3009d9a12ca50ec84200a1401a389f73bf30099f7674fd9a6a9a009d23bc45bc5375e009523b8f73cd72bf00933a015ebc46d6a008966b1b80f15bb0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112393,0x99a1cc258c8c4cf0099af696c76bff0c000000000000000000095b93b5d296bce5009700ec3fa57bcda00000000000000000008dd6086a511802b008ffe3dea3163ed000a3a98d73c97fca9009dea6f96b1ee6db00a1d7dbe6d6427c8009d04fb1a4864378009fc281ff13269e40099b8c6b84534c7f009d6117111ab014c009718c37d48fc5a50099685501f23813000916700196b5eb6e008f91da8489ba62a0085bb1c57c1e4cc7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111880,0x95ce1ebee5a9b4000000000000000000000000000000000000093091a436d08e370000000000000000000000000000000000008b32936699edeb1009fc0eb368d373b6009b02c77a7a25707009df4506b6d9062e0099154f1bb55f21c009be28914f9ed8720095d9c7ebd252bfb009980f10d6a8ac3c00932e283ff49ecb900959286caaef689b008d4e7fb3fb4f796008b2f25cce8f7fac007d00751e58f5d71⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111567,0x9bd48c11bcc904c00970e16cd4c2d556009b056acee134adf0095219787d61ec350097f66fa2cccf11c0091e9b37cc5e1faf00958854687f1c7c8008f23194668dec99009176bc2fd4b53ce0087728facabe68f400818ff5ddad1b9120073e8d45c34560d0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112595,0x8daad1008807ca3008dc175409f53f5b008dce471bb206f7f00895f6b5ace2f6770089c299c510a51e50089f36df27a9d9de007dd2b83c2fa0226008319108c1823d420083805cc236a74820097e31b83042ac8100931562a075618ad0097099455ee571600091239f0e62dafbb0093ed6ea7f5acd3c008dd7034c51838f7009166cab11131f6b008b09237a811e00f008d190171db37d450083bd6e68275aa480077e97c338a9b92300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114324,0x899815458819c990089abd1267e628f10000000000000000000854f169041d49200085af140aa177dbf0000000000000000000795f8d9419c8b1b007f21d33805b407f0093dbfe766c0c0a9008f0f85616e452a600930161fa2e76a4b008d18488ba891b49008fd510b5515d0b60089b8e774a790570008d52ff6091d603c0085ea408e8d8b9e800892270619b45e7d007fcb7f10e6d6c4c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115432,0x858bac5e8ba71950000000000000000000000000000000000008165902e82e7725000000000000000000000000000000000000756a82b0fbaea57008fc659543a86c3e008b0218f7cd9f3df008de6d5064aff39e008907f0328f8d4ac008bb7dfdf8b09b0300859ac59c13ab32100893d990d06362ae0081bccc1f25b8e26008518f33de194408007b5a7aae47fddee0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116223,0x8ba99649dd70d920085e2163e1b803590089c44d5310f1bbd0083e843b2992e799008792e41c62da6880081734819089a26300851959553776b9e007d66f25729327f7007fc1a1d7950ee290071b15f7caaf2e830000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 555534342794194400651136669058265361211710203369219961919449548

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
