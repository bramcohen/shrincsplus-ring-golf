import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,32⟩
def factors := Factors.ofNum 5113 9213 5750

private def p32 : Recipe := ⟨0,65537,0xd169af936e9bbf100d1215942bee2ff400d369af936e9bbf100d3215942bee2ff400d569af936e9bbf100d5215942bee2ff400d769af936e9bbf100d7215942bee2ff400d969af936e9bbf100d9215942bee2ff400db69af936e9bbf100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨416,65538,0xd7a4c5ea9c4f95500d7a60d8fc0b490e00d7a6e4bfdc5323200d7da3b29df4e82000d7e475c4b6a067e00d7ea49d0508bc5f00d725c99599c948700d7784d5b458d1af00d7a5164ec6bf97b00db1362c6a8d2c2800d709c50e224c4c300db627ba63bdb38b00d754e2dfba2440700dbbe1e4ffdbe76000d7a7775b050458000dd0d818b8af92ff00d7edfc9cb82982700dd25a31ae37239600d7c07ef40949ceb00dba176efe5e95ff00cfc46a6823d770400d7a596e541446a800d7a6de8a65a966200d7a7b5ba8147f8500d7db3f054cf035200d7e579a024421af00d7eb4dabbe2d79000d726f4eff886e0800d77978b5a44ab3000d7a641a9257d2fc00d9526d7cd6d3bcf00d70a3e79d92ea1800d9b3f95dab882a600d7558423db4c15100db129776f61a90300d7a84855a9f92d400db4c015e446a45900d7ef007825cb35900db67af62a8514cc00d7c1aa4e680766b00d9d9300198acfb600cfd698877cc2773⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨561,65538,0xd79d3002e411fea00d79fbe0071f63240000000000000000000d73e7e19219c8cf00d749b40984cfe0e0000000000000000000d32c3cad364f21300d3d445f2136244c00dbe1b2c242d946e00d7b4427a880848300dbefbf34d2647e200d7bc75e4818976c00dbe322e3283511800d7a17ceecf1e66f00dbaab1e9fa3328d00d750e9308a112c500db20b1edb5d50a300d526dea454a5ac800d3f9f451efb3dc000cbb2bf790d60e1a0000000000000000000d79eedf35c7ef0400d7a17d263420b730000000000000000000d73feaeb4b8ebe300d74b2610fc86dc40000000000000000000d32e13c64d30ef600d3d6793fda83eeb00db2c0138926e10b00d7b5f1eb46d8c5100db3564049a322fc00d7be3e0face7d9100db2e30867d64ebd00d7a33ce7488c97200db0bbcb4da71d7300d7525e8612e012b00d96a180b1fda32100d52814825a3c32a00d32dd8d733de1ac00cb5e8b632e7582f⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨311,71892,0xd5d25bd1fe47a67000000000000000000000000000000000000d512837e5419469000000000000000000000000000000000000cfa82d3a055694a00db9cb3376acf24000d76478ef45e038d00db6c8108cf2185800d734f3df99cac2600db276c72f16875900d5d61ef5c572f4b00d99f969ba6e6fd100d51ea3aeb25a98d00d79db82c8db3a2e00d14f2ec459d318d00cffbb0a2101f8ea00c72f27fbfe05d64000000000000000000000000000000000000d5d49b615c1592c000000000000000000000000000000000000d51313ec3a89d6e000000000000000000000000000000000000cf9ba375875ae2b00db03765b9917fe600d7667fe2631a96f00d9cbfb415123e4100d736a66625d9f5f00d9761049a674eba00d5d86245dc2a8da00d9086d6213c4f8500d51f3f42da8f05100d707fa9b2cc1be700d1494a4d9b905fd00cf35add622c2cfd00c7115c8f48b24ed⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,79365,0xd9213248c34db7300d57e42badcefed900d7cdcedf0137ad200d527a8d1cb1651600d74ac585f1d314700d3827f7e76c24fb00d5912ca836d0f0100d181583f18389ea00d34314ef518316c00cd2480ae102b3f900c9fefe01c6c291700c1b7ca1ea09add3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨512,85239,0xcfec96e6f27036600cffa441f51f0f2800d1019fcfd3346a900cd59bfe521f4c5000cd903d5ec1d596300cdaf49973b14bf53ec53193f062bd98300c7dd94672a2cc4300c949560bd441a6a00d7846fe7298b3d100d33aa69abb15d1d00d71d4ad04eaef4500d1bf97ad52c3b1000d5701f28978aada00d104af211539c7f00d384eeb1ac5a10900cdc2fd3f1c6f80100cffc76bdba622c900c980c04dd8c6bca00c741f6f2368ca2200bde039d42577d3c00cfed42b1bee79d400cffaefea1e6859700d101f5b539701e000cd5a70377fccc3200cd90edb11fad94400cdaff9e998ecbd63ec5369c84e317ee000c7df2d82cf3911500c94a2299a6c7cd300d5ee35daf2952c400d33b00c48d897be00d56d082c8aa654a00d1c01c61acae34c00d3d94dd4876641900d10505067b757b600d1f8af4c151b7f400cdc3ad917a477e400cf505a633e13e5600c9818cdbab4ce3300c5a1c672c1319d900bde2a634f5fff8d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨611,89487,0xcd33285b7dae2e300cd3b76417430aed0000000000000000000c9ab1c4b198076100c9eb2daec18fac20000000000000000000c1c04c2ec6f9df200c5203818788821400d5115d75373f75f00cfb26217fba024c00d37e168708180d000cf253f907eb754900d1d30a8c49885c200cd413bef1e276c100cfd94141565f64800cb0aea52826def700cd3c2eb28a849b700c5b364f6e748b5500c3718444b8a273400bb0ced61b09603d0000000000000000000cd33f61c6f485e400cd3c45fee69ed520000000000000000000c9ac6c4a6e7f27d00c9ec8bd0da43ee70000000000000000000c1c44be346cbbb400c5212cbd604bbfa00d35cff64a66145800cfb366e750be92d00d1eab46fd02594200cf25f46311deca900d12d34347117b4d00cd420d07012f70800cf33831cf685a3200cb0b9ddfba119b200cb9fc76a79a617800c5b4802b3c5b07700c1e5d9b236014c800bb0c2673f9b78c9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨650,91865,0xc976bfe2bbd5394000000000000000000000000000000000000c70e0310ae09511000000000000000000000000000000000000bf639040e6ee13000d15cdc8852d87b500cd123a8f10e485200cfdb20573b8e2be00cb6882ace818aa000cf1a79a2a26b1a100c97ee33a135cae100cd16a5be30a4c9c00c72fdffe1fdb19000c966dc7a6de7ca300c18da614fd5179400bf9767d4732b65200b5e950f3bb9b1de000000000000000000000000000000000000c9781c9030fccda000000000000000000000000000000000000c70f0526e475268000000000000000000000000000000000000bf6573c3d1250ad00cfbe35baa6b611300cd1332c0f72ea0200cf31ad9c56b71e500cb69cb26838867000cd6cf24db99af8b00c98043ef633dde900cb6a8d2ab6ee97900c730efb3529697d00c7d815506c6000a00c18ebb5a4d3d7cc00bf0d3eac57452bc00b5e754b569ebfb1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨707,93461,0xcd0dd8c3656a7b700c94a70ec2a173fb00cb6ac3add4dbe4c00c7a91bcbc9ad97b00c9a55a4638036d100c5b3060f0731df300c78f822f2ab6cb100c33b051f0c1bf2700c3d32e649dd3d8200bd10884888df53600b9f9d28b94a26f400b1495dc29d044ba⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨510,95430,0xc1a8c670990176f00c1b82b3ee1fcb1700c1c24774447418600bdcbcbdcf4e1bda00bf1271a72288e5d00bf2bd35673592633eb55143c3c0f6f9e00b7d0e55cadec65100b93ccff2791ceaf00c9e67e3a5cfff4700c5786d9850f778800c93cb072dfb617d00c3d5be9cb6235de00c75f425c2f1d88600c1c92ac886f260500c534083df4444e000bf3bee891603b1800c12e1278f56bda800b97071a75e9bb8700b73ef2b0fffecd200adb6511ea80ff7400c1af847fce35fcc00c1bee94e173137300c1c9058379a89e300bdd6f653650545600bf1806e25a9aa9b00bf316891ab6aea13eb585e633f0818b500b7e197763395a1200b94528ff3bf188f00cd245beb62d371100c57d2ad1552384000cb7ca15311412ba00c3dbdc5362d552d00c9a62e122be0ced00c1cfe8d7bc26e6000c77239a7f685d8700bf4183c44e1575600c36b0fd3c17911400b978cab4217056600b97f58511cae8f300add00e3967b670f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨772,97150,0xbdbd2f2404f553800bdcce12cc3980200000000000000000000b9f12b59041dc0c00bb28bb2930b9ffc0000000000000000000b1eb8f1c66ae30200b52011eec237daf00c7069a4d9e5ad1b00c193568030f467500c54fe5a5855598100bfee29241033ad400c36e68b2696852400bdd7d4a1fad4d1e00c1424f85facbc4400bb48ea6737cd5d300bd5f3d1e9c458bd00b5ab132ab9c075200b373e87ac03ab4a00ab017da3ce8dd2d0000000000000000000bdcc72fc4ca1d6400bddc4cef48748bf0000000000000000000bb0558a85fc600a00bb35f0ba16e95dc000000000000000003eb346bc1bb97f9b300b539ae6e526f84300c93b9f952a43c7f00c19e3607824478a00c793b75360b150500bffc4e01916a86100c5b86375ef1092700bde75b961dd9c4400c38362f457dec8600bb5668adcedf7e700bfa627c5ba72d6900b5c64284abcd10e00b5beff7b08ea8ef00ab3886c55c7d567⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨896,97817,0xb9defc3ddd39c96000000000000000000000000000000000000b72763a39b73eba000000000000000000000000000000000000af80d0527053cda00c313ae849f025cd00bda63228fc7893c00c15ecb058cdaa3400bd018dacaf77b8c00bf7e49edab9677800b9ec3bea910508600bd53ba7651ba41800b7569a29abc677000b980ee2e2b6b02c00b191f117cad872600af9c5d9207720d500a5e67a4f59148f7000000000000000000000000000000000000b9fa17d984290f0000000000000000000000000000000000000b73f226e8a3f643000000000000000000000000000000000000affe17bd74fd72300c54b57d105dd27300bdb8f10b866ade900c3a59ea33bbb08400bd0de274f714bd500c1cb797ad82b68b00bb03d27951c611300bf98522c155a8c900b76f516bfecc6cb00bbcea6451dcf2dd00b1c770369c58fd600b1ef9fb67352e4400a73da95045d0ee1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1104,97988,0xc1598f62c3a856c00b9d53361d8f978100bfb6dd98d4d416400b91f48ea804cf8700bddc66e6eec3e9b00b713ee506c515d600bba16e41256e2ae00b3778b78ce20eaf00b7c1676c4f5801600ad86c6dfbc37a1900add0ff3d8be01fe00a312a101bd2279d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨661,116185,0xb3d8a30a60ec53e00b3eba118f6f584500b3f81a5b836f43e00afb5e0110544b5600b1044fe2bca89dd00b11be2fa8cfc7953ea738edfe3fdc5d000a99d49e9641370600ab1a255531a4f2600bf0ab1442105d6600b93d4b0f8b0e01000bd1d6c97ebfea3800b74477d48080afd00bb0299c969d9ca700b5004cf3b96750400b777ba4cbc5901f00b12ad8a1e0d933e00b3470af8867bd6900ab485a75d905ac000a9469c1e7411c3b009f4988114cc3d24⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨305,114147,0xafe410a7f2c7c9900aff63d7a4a7139f0000000000000000000abe07c3514b574600ad1d65101daec600000000000000000000a3aa9ed36116ee000a5f2a02abd9d2d500bb00925855ca95c00b52ed310854e2ed00b917a90c68cbddd00b33bfe30b38971900b7042d1aae78dad00b101786b97be34c00b38c6ee286e18c800ad3b9023efba52f00af8351ae13b96bf00a775742502abca500a561d4607c63235009b6d2d9677ee0da⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,112731,0xad04a97b83dc096000000000000000000000000000000000000a91e661e90809f6000000000000000000000000000000000000a14109955f5f9e300b70100c84432ed300b12ec25e5df441600b51c29c08a993aa00af4134dd4e4766100b30de52c7b03c0000ad0c15cf802526500afa60119e90f5b300a94b09ac104969900aba974ca008d1eb00a35594dfd5e652b00a17ff805dcda1c800974d46d5d44239e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨365,112085,0xb30b33355bc503100ad390e18d16063a00b128e637dd9339600ab4db3dd7136e4a00af1a901ce228f8e00a915eb8acbf3f6e00abb3663915d7af600a543b3089aff31e00a79aae2e35a7b91009dde68720d54174009d6496e5c9ce8400091e13158859bec8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,112914,0xa50112bf6e3209400a50ae860fa7824b00a5115de30ac495f009fd3d6cf601eb5e00a117b1518cfbfce00a131c6069c2c8f13e971dcb495a5088a0099934a7ab32312b009b13b1589512a6200af195c3dc117ecb00a945c348fe8d22b00ad351d847064fa200a7562eea878978500ab1f8ba045c1f8900a515c4692d8560800a7a6c397ab6937800a14252d3284c41f00a35fd25a081729e009b4102a41173e750099331973e97ef72008f36e1e34b2a9a5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,113977,0xa107c84e49abf2100a1117a9f5e846f500000000000000000009bf500957645204009d2bc9e6f3d49f1000000000000000000093a3a0bedc9dd490095ec88a90fd1bcf00ab22306a00c086100a54c0471a5a06b400a93c34c8ad1892c00a35a2790e18be0300a725227878079c800a1183ff8d3b7f5e00a3b6e6922def42a009d4cbe07b1fabc0009f9840524f34d2300976fd3210e0a25600956a6f649b214ca008b66b57d5c6f809⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨297,114255,0x9d18fe53273ddd8000000000000000000000000000000000000992772252f01734000000000000000000000000000000000000914238bd9cf216400a72adfef0a9d42800a1535b80da6e3fb00a5457fc83b73dad009f62353cb8867c500a32f437ea297db9009d21004ee6e610d009fccf037b5eb8f9009957935b926a96d009bbdde2637c02e0009354613d8acab32009190c28b2c9d75c00874f5703917ccae⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,114395,0xa33756e5523d37e009d5ed739112207500a152970769c5a2b009b6da70cb5db7f3009f3a72de4c463370099286ce9d5f3bae009bd6dce95d5bd4900954da21c008af770097af23915433350008de60892578c67e008d7b2fcaf96bd720081f1473cb45df29⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨271,115428,0x9510aa204680b2f00951b2764de35aba0095220b004e376d6008fe65269917d73700912256b9f78183400913d38552ba9df03e8730a5356548d060089a123c1a2c1745008b1bcc21bdfeffa009f4576f4f84fd8d00996a991fd7bf812009d5da7ba3a42364009774386a1ad257a009b3d9b0a3599e24009526bc88f29e5090097c7c9213d6555300914e47273cae879009374a0d330fa802008b49d657e2190b9008950c216175bc67007f51251a37b916c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨221,116352,0x9118293dfe1021400912277cf911728300000000000000000008d06b55ef34f804008d39ac8883aa891000000000000000000083c8adf4199144c008702d738879ae26009b4cf5a4116e37d00956f4c45b01f0f000996378765a758e300937725b70036bf9009742e24ffe9c081009129aa6bce6fd920093da74137c04803008d5bbe6b29de08c008fb3ba960ebe5ac00877f09156b828f30085966db3418ddf9007b8ad6f53a2dc25⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨246,116366,0x8d2bd84530ac668000000000000000000000000000000000000893888847f830550000000000000000000000000000000000008161b0761683339009755567c7f4b14f0091768843990dae300956d292f1899238008f80126f33216d300934e7978c7556e8008d345a620393cdb008ff4ef3ed83f5b200896a7d1c034a876008be065cc90f00b6008369986d46851c30081c5121f92eefbf00777683eaaae4d03⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116251,0x936338fb8601c63008d83a4dfad1417000917c5b854acb6aa008b8dee74f49aa18008f5c44b49c6edc500893e7d5f4a9afa3008d01d68a5b5181300856459efbb2dfc30087d6b21d0ed9ee6007f0bbdfe46f9755007da15676b5181d10073132a6262db291⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116828,0x85235f4f9a6e2c100852e296f9228ea80085355cbd35e88340081041f2fb22b826008134b95509df4bd00815033226568cf60075dd675966c4ae30079abe01cf85a7ed007b2339ce5c78d74008f6b653a894dcd400898b1a300bc15f7008d814d0ae3c9b3600879051f7264bdc9008b5a0ef61c4e50b00853a216ea9290810087ebd116dcb76bb00816177897c0e0f200839000da90705c2007b543ed3a8c99ec007797383d35839d4006935df5f6f97583⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117413,0x811de2cfd50b82900812894738f7946c00000000000000000007d032aabfa550d8007d381fb19266e410000000000000000000717238adcc538950075ad52b2eb07390008b628445a4622090085801e556210e4d008976405b7645939008383d36b2befeb40087500324075ee1700812ff313e7780430083e611202460288007d5af5d19d9d86f007fae3bba37322590077573a1c38ad78a006f03ee16db9f8c9005fcf54841429940⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117429,0x7d1f4197a61b4f5000000000000000000000000000000000000791630771edbd970000000000000000000000000000000000006d6d5cc42e4043200875815bb2e3203f008174c77c6c6443e00856b763ea252188007f78e0920a0e5a900834725c58eeb37a007d27ca17477a2b9007fdb1b5368116290079493c545a80da7007ba4da685d3d1cb0071f37cb1eccc7a70063e6d7d3da6597000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117707,0x834d2214679e246007d688c09d62ed8d00815e56912c7a0dd007b6a3b4d53075c2007f376cbd5957dd60079160801ca42344007bb340078653ede007514cd74d3c3cbf0077515507164aa080069a89e19b51c3760000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119482,0x73a8e1701ee06010073c297298ac88ed0073d125c1844ce8f006f07a6e36da279c006f65f65a72c3e55006f9464a23ed470f006106566d456bcdb006540ccaae942d000065b72a7b08e01c8007f3a7b1c89d8eb500795228ec0fbc034007d438fd65acc65300774a2dcfedd24cb007b125958685f2fc0073db10fb3281c0400775a3f2f1063361006fb1b9d029fa8ca007174eb9e76d2d6f0065fd24b7d7013b10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122191,0x6f5f0d84ae3e150006f73e69890bbdf60000000000000000000698158bf9f6697b006b160dad5b906db00000000000000000005b8b35260d48a0700614acc643ec0a6f007b170556df3f33000752919780b1614f007917e349b2bc1ec007319bd26ba68f0e0075ca76eebfc10fb006f81b2c541dc6820073181d541ea812a006b4a98b377ca720006d425b55fea6b0e00630681a3658860e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124531,0x6b209af5803822b000000000000000000000000000000000000655074dcf652daa000000000000000000000000000000000000579786971198eca0075d56aebd6a6f24006fefa666cbdb85a0073cd57fb9a565fa006dcb612e508db1600717014d117a3cc7006b2f21dfefa2201006db70d1ee1cc2920065e081c8c52354200690c1cb2e2288bd005d8b763ef9c216b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126548,0x717a614e57ffe0b006b8ca9e929814a5006f6d2777fd054f3006967eb5c754fb1c006d1b820574fdc590065c79ddad80637e006943efcb8eb52d300612e3b04e64909e006382d29c4edeffe0053e7300b1ca55060000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 708625331176449397227301562204248540924091512004073565079650

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
