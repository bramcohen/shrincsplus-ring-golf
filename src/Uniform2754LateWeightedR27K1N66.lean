import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,27⟩
def factors := Factors.ofNum 4265 5142 4425

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨48,65538,0xd5d37f0c758599800d5d43d6fe9f1b310000000000000000000d72e93708201f0500d731277c86f8a970000000000000000000d750d334971ed8200d764a30a13e51b200d910473db317e2100d5089733bdc38f200d96b6eed5cf835b00d56150e276e94cd00d9e49db5d90fec200d5d4bf25c727d6400db424b5a7ebad5800d732ca541c967d900dba4f607a8cc53100d770c30b3ffeab400dbc2f07dc84f62100d30660f6af195a00000000000000000000d720b61eda04be600d7212d9fe72858c0000000000000000000d77570777db7d2a00d778ad1214730d40000000000000000000d79e2a7a513c95d00d7b70982f2bffa300d574eac8cc1055d00d54702076a7e6ee00d5f1b88a648b59b00d5b48fb54f7581100d74bb2c8bccfe9000d7217f0abe7243f00d7b89ab3a47bdea00d77abadf77e60f600d91dda3f13fa07300d7c642306b7c91900d91ec20412883f500d31a683a9c7921b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,65538,0xd736dff885aa648000000000000000000000000000000000000d7177d51c8f4f54000000000000000000000000000000000000d51820ebbfa163500db33e1ee4fc832400d71b0e3749662a100db4eec7e89ae12500d731f68fd9a628b00db5e80eac76ac3000d737d51d8b66e7f00db54d8fe24616f800d71bccf1a64cee300db0e99a4dca8e0600d5430d6ffd5b28900d73d211d9026d9500cf7f5a18a3fc715000000000000000000000000000000000000d77fed708a2167d000000000000000000000000000000000000d758b8ddb47d169000000000000000000000000000000000000d555e6f9b6d37d400d7aabd979ddd37800d75dd8273c468bd00d7d0d639fcc192300d77a12c5a23399d00d7e732772e73cb600d781212fe434ef600d7dadef2e6a6fa000d75e225304fb66a00d77848a0f50478200d58bc9a439d093200d3a3dc19a87a61900cfc94bc12732c80⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,68838,0xd7c6a8c68db690000d7626980bcda09700d7a7a5628de8df300d74482e48a0d1af00d7709b42b6f9eea00d70bc2ccc6e83b500d71fa4cd721884d00d574d58d2dd214500d55a94835fb83ce00d336153b34ae6aa00d116e5d5f50823700cb90ef382860b32⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,75796,0xd505821f9dfa65d00d50a3eec8c8a13000d50d5b74eadeac900d30e6a0e06b7d4f00d328c65a12e9ee800d337cb707fdceac00cbf9ef70ee213b700cf2f56cba9e01c600cf8f53d15c0807600db0fd5dec35973900d5cc44d2665b70d00d9c73171fc4e89200d579b4f8cf237dd00d95d58c8f0098b000d50f7a210c6494400d7d5b92add94a5100d3415364e7e298100d5d2bde2be94c8800cfca12b6419eb2400cfb4ed6ba8a043000c7245ead1547bac00d503b521751e12400d50871ee63adbf600d50b8e76c20258e00d30c06ec096858600d3266338159a71e00d335684e828d6e300cbe73da7943868d00cf2aaa595365e7a00cf8aa75f058dd2c00d77ee9fc76a470200d5c97118794429b00d741ccaf4f4f29700d5775a96e9078fa00d5ef61a4850938f00d50dad22e38840a00d54e8680f70857a00d33ef042ea931b700d34d8189d119c2600cfc56643eb247da00cd23ac6a9248fb900c7143c90951cfdb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨503,80754,0xd1c577e94d7876800d1cd52b48f19fb90000000000000000000cfb2534778f15e700cfd996c956b820a0000000000000000000c99a6efb644ee4d00cb9a60f5c3d3f8100d9172a2b107eaf600d3cdb6ca9228d5300d7b5cca860b9ab600d361bde72afa25600d737ad28a0a6e0200d1d2c0f4fd06c8700d581a2d59a84dff00cff3786d9697a0700d35853b5b3a84f500cd1fee605950c7100cb9c3db4a2e9f3a00c36d91ae47bc9130000000000000000000d1be57a719c7abc00d1c627c949d1cb60000000000000000000cfa903e887e7fca00cfd0166bb9fe0f80000000000000000000c9778536afb57da00cb877b8cc84c9ff00d58af59c3d78a2800d3c7b21669c23f700d537000a75ab68f00d35ce43b277feb600d3bc19ca91fc6ad00d1cb8ec66be84c900d31403de67f965f00cfe9d8f8d8d48b400cfeedd0983e078700cd160ae69eccf2600c91e703da78bbdb00c32c682e248851f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,84297,0xcf61ab5d8244bc2000000000000000000000000000000000000cd42d3fc0957e7e000000000000000000000000000000000000c76552c6bedffb500d5e93b9799b66f200d18e163f6c3bc0400d56eb2c087bb0a600d1229dc727da7fc00d3ed9fb1f2ee34f00cf66cd3a21f3cea00d31c2039dae359400cd5bf872fcab33b00cfc508f005d39d900c939be77b54c75d00c9017ec55215bcc00bf7fd0fa7bf0eef000000000000000000000000000000000000cf578d334afb8a6000000000000000000000000000000000000cd3600b1abd760a000000000000000000000000000000000000c73a1deba5d305d00d35b1945f0a786500d18540c7a4fd03a00d30561f18bb40c100d11b982d9ff48d000d161035010ea9c700cf5c9e9306467bb00cf989f6de01ff8500cd4ed6f2215694000cd47ac71680077900c921aeed7fe05be00c5682ba2175503f00bf31072ff97e6b4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,87371,0xd10fab8a7dd402c00cf27e034398db2400cf89fba159e938500cd9c625ca86bf5a00cdf98d0185d243000cbd991c89137fe800cd103622ea358ec00c9951679af6cdd800c981e10b8d2970900c3fcd13aa3938b500c1a58c0641f960800bb06572bc5ed6e0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨288,90444,0xc9136ccf682bd7500c91bcdcd92f639400c9214e92ae1f56800c564d4d9659f65600c59e1d060f82d0200c5bec07860b55a082bda95ae8a61299300bfe792d941cfb4e00c1428a72b97429900d102586e1f2840d00cb98a8ac3ae1f2f00cf65019c2cb7ac500cb106ace7dd0d2100cdad30a70e53b7e00c9250e5bc689fb500cba3dab6c315bd300c5d376897875d2e00c7f84e2d178abac00c172bd299a1620200bfd28970fac032d00b78a3b2d1c5f43100c9141b87ae023af00c91c7c85d8cc9cf00c921fd4af3f5ba300c56616fea46e83600c59f5f2b4e51ee100c5c0029d9f8477e82bdb0efe1abca18100bfea160744d97de00c143cc09baf90e100cf4af3cec2a511100cb99844279d471100cdcc2528ea475f200cb10ff19a4464eb00cd16009e53ce96c00c925bd140c605ee00cb12b4510210c7300c5d4b8aeb744f0d00c7517152ba7357000c173fec09b9b04a00bf35186f6bd8e5800b78e0f6ab0cd03a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨377,92756,0xc5500476945959800c5599543d5041f10000000000000000000c1c6e5516c3659c00c304db73e7ab3410000000000000000000bb75ec3fc1572e500bd5706cff8301ab00cd49d090c0fd90c00c9022f71a65373d00cbbcb1b4fd83e0f00c74fa0d9a1310f000cb05346aafe63b500c5603d8a49ebfa200c7fdc197d2c889700c31b1b75a4e0c5400c54d1a73465a32300bdddd6c2d499b4000bd5345faa18fcb900b51354f66c6d8e10000000000000000000c558b1272c045e600c56245fec3366e00000000000000000000c1d64ac2021868300c30c9b15ff463a20000000000000000000bb8b8766587763200bd67abc03ffad6300cf73ed623ca1f1100c9080cbaee68b6800cdf579a5c9a2a7c00c7574f846bb503b00cd268e8c0f3bf1000c568f105e821c6000cb1f6c1ff2c142400c322e3497a628d300c777a2c3de65d6800bdeeb8527d566c300bf7e97fa1210d7d00b50eab6fadf81de⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨803,93615,0xc1a27f58750d7d6000000000000000000000000000000000000bf342ad8224ab5b000000000000000000000000000000000000b9419be5aede0a800c99498ca002291d00c53b846098c1f8b00c90ec816f585a4b00c397a693d725e8d00c73d343d49b3e8100c1ab975b4bce11200c537b03f0d0b4fb00bf57b97e0a8046500c1a06159fd893af00bb0a7802d4c976400b9a89aedad553d700b1222f54b795d2f000000000000000000000000000000000000c1b9073e4a12e59000000000000000000000000000000000000bf4a3d43f3e3e34000000000000000000000000000000000000b9738bd48a43cc600cbc8420c4b06fbd00c549cb6957fa01800cb315b4363ff25200c3aae99eff45a9c00c965b4d8dd0d10c00c1c243d898588e000c75f7c901a05b1700bf6e39710eb3d8900c3d58bc82b18b0900bb27c03cb6fb28600bbded235e6670fb00b17b1192557efdf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨891,93841,0xc91523a6c353b8e00c19aeca13a357ff00c77204bfd7386b100c10a0eeb6b9cc3a00c5af94a78c7c12600bf1857c19834b7400c3a2a9e40a405a100bbbe06b5c0833bc00c10c11475c8e6e700b74412fd072cff100b903ef312a022e300ad9f699dc83a5c0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨533,99015,0xbb6db01032de9ed00bb78e322feaf9f400bb803e26053d7e100b7d1ffad139ec2100b90b30d704e680d00b91eac2e5447d3f82b15599b3f5da2fd00b354b879ec40d5300b3bd2de18b8503500c3d495a57178fbb00bf4139187ce1d7b00c32868552cbc7bc00bd882fe89e6f25a00c147a0ce05affcb00bb85410827dba2a00bf2d0878f3c804400b92b08f8013e72e00bb6e2355089e96500b3fd1bd7e37af8d00b392ac5c1c5b1ad00ab355798d8901b0⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99935,0xb7d3257399d9a9500b7dfe0128fedf4a0000000000000000000b53b77a81be03c300b564f490007f24a0000000000000000000af0dfd04963da4600afe2488ebde086800c12be6d76f47dc400bb945afe0e08f7700bf78a358699b82e00b9eaebe40e100ae00bda030f576c0a8d00b7e8bc2a412827400bb85a723ff5453f00b58088fe5bd768c00b7fcf285eefea4600b14c2f6d9b1f67300b10d11bea914ab700a7812d5dfb84768⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100046,0xb532d2779099215000000000000000000000000000000000000b1bbf0ad0b2fb7e000000000000000000000000000000000000abce3326d82614300bd80519406f18dd00b900f496cc1a7ec00bbe2e4eb2fc69f400b7388cea1d41d2d00bb0bf1e5023908f00b53907c1f6ab00a00b7f91488b04919400b1e9c6733c9f98e00b549e60a9c13ad000ad784fb1eafa44b00ad52180c91b41e300a3b7261737f62e9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,100352,0xb9f37b7a794210200b54a899b2b848bd00b938814a515139d00b390181d7e2594d00b7580007e465a8600b18be2a0b3672cb00b53d53e7f4224d400af27778a931f35100b1871514004b00b00a980a9abdce36c400a9885c0bbb13cdf009fc467495f7293c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,101568,0xadc8e35879c7ed800add6e59a6e44ddf00ade018f46643b7400ab174e46d88df6e00ab41162d8d9909200ab58e48e78595aa82a377e22ff56c0dd00a5816a6239d51f600a5f87d9b206b5fd00b74513786ef29d900b1a786d312569fe00b590c48c3ee6b4a00aff7d88e853cecc00b3af361ed2c393000ade65da3cd014e600b17fdf9d9803abc00ab67ffd4a4a726700adbd0a8c3e0174000a720aecbbc8b35200a5d5fd6a785e25a009d541f8ade3d7f5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨288,102538,0xab20d5bca35d8e300ab28ca2e06ade760000000000000000000a777339d2a99e1000a7a976f4a6051ee0000000000000000000a13bb76cbced9e400a315d7f054673f800b39b5a0e5c31d7d00af08ea301d851d100b1f7350312fec8700ad39124258380af00b10e32f5d7faee800ab2e539ff924b8400ade9c419b5b47cf00a7cae41951e4e3700ab3387a226750b600a37d58711f8caeb00a345e3acf89d3570099c02baee936b25⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨347,102670,0xa778a010f2b5260000000000000000000000000000000000000a5082c984edb8b00000000000000000000000000000000000009f1289485dffd5000b104f0c102cf1ea00ab4d95c4b43516900af3f5e9f0035ab600a98b0577ac8966c00ad58b6ef72db21200a78055f8c46e2e000ab3b9646ad3404300a523c2def35da7b00a79095fbd0fd90f009fb7aba77a843f2009fa010176dadf21009705835640ad230⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102857,0xad4ffa50d07ab3a00a7a99ce6c4e317d00ab9a305ed04a5ce00a5f68ccb068bc0000a9b86de5a1143a600a3e4f01e00f53ad00a78ca5d36b4561500a161c9e443281dd00a3dfb5865a112f6009bcce03f8c176df009be9c842d839f9f0091fdc9c8b2ef062⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103550,0xa11b33e89be602600a1236abcf3549b700a128e60f8d80dcf009d5cc1b5ec0cc7b009d8d02613405b2b009da849994a77a960095ce580307001b00097f0b5c800a5bdf00993adfeaadb2c9d00a9ac22f6ba01e8600a50e730c48c835200a902f85f2e2594a00a33bba98b35f4e800a711f58463b326e00a12c87628dac52000a3e102b4b139219009db96e36648f08200a11678bea19fd46009965107f8cb8842009913cc027cb2458008f7f9de2cb66ba0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103805,0x9d58f2d4d9e2a37009d6276643f8fbfe000000000000000000099ba62d1bee8d090099f5dd57d699cc800000000000000000009323a9752427647009535178b69a1c6100a70185aec2bcfeb00a1447c32b6389ed00a536bb76e0dc92a009f7a4703e6e9da800a34979edb40d9fd009d68fb62bf8e88e00a126e495b17a3e8009b0e64e71a714be009d6c3c6c618f0a50095af601285be2dd0093fb8559695ad93008791dcf8625aa1e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103646,0x999abcf680fa2910000000000000000000000000000000000009711a8201b971380000000000000000000000000000000000008f4523d67623f0200a32b0eed559ce8d009d789f477107b7a00a1697b32073e343009bb81d462d9785b009f80073172864510099a3abeaddedbcc009d572ea554b0cb9009731f2e9828851e009999af3a602f51500917ab7cd99616e3008d1f1ffc8f7a4f900811f901668848fd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104068,0x9f5931d29869e680099b1f4b2a59189d009d9e0180efa7a1a0097f5d488a37a71b009baf895ce4246d50095d07097caf444500996f6396cd778a20093311c0fe388f0500957bcaee62b0b45008b7edef89c717c500850af9d8f1865e200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106075,0x91a4d35c89bdc660091ba4c9c837a7240091c6752c0f65b25008d6ab385086727d008dd2a80083b9483008f02eae9bbaf4f90081d91763fa9fc7d0087214284cd94f5b00878bfd2fa1ee436009b7f8f0e3ebfb100095de57abc6602100099c00ff9b106b0c00950ba69addc7cfe0097bc03d977887530091cebe02024dc150095574b76ef628d3008f131576b11a25d0091155f8f69ada660087cb162bf8ad87a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108804,0x8d94ed88b4f760e008da80fe55badb5000000000000000000008954effc8ca46df0089b913a4f90993900000000000000000007d645a3be430a6d00832a4694dec0d8a00978b2d4f74cb16e0091e78cc46b74fa60095c0e5e4051f19500910869bd1de21f60093ad9a59611e0a7008db4c25741cf628009143fc9e60721770089f6cd1ae1e6ad2008d1c2277d512baf0083d9655111413b20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110711,0x8986f1f6e3055230000000000000000000000000000000000008568a1817794855000000000000000000000000000000000000796f75a476c81ae009380f4a4bab78e0008dd7689c5cd01370091adbdea22e8fe6008bf611190abb962008f93dd2fe6f8a30008995bfd744fc610008d2d9d1067ccd460085c32df6905386600891115961122201007f6494ee63f82610000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111988,0x8f6a75d316565550089b9a9b4221acfe008d8f7d4036bec2c0087cfa17ad265b81008b7054ca460a1a800856c4642dcae0a10089093462eab5a140081686a3070012d30083b32264b00c0160075b74a1912352810000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 32692871933909894321550729046712055376580135399039279623439611546

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
