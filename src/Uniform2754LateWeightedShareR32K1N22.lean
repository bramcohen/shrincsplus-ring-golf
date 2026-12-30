import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K1N22

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,22,32⟩
def factors := Factors.ofNum 5745 11402 6482

private def p32 : Recipe := ⟨0,65537,0xd1bf9f3ef35e31100d16618ff291827300d3bf9f3ef35e31100d36618ff291827300d5bf9f3ef35e31100d56618ff291827300d7bf9f3ef35e31100d76618ff291827300d9bf9f3ef35e31100d96618ff291827300dbbf9f3ef35e31100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨925,65538,0xd7f21b2598f1ca900d7f3b0a3de53d7800d7f4baf4dbb115700d9117ca895eb85d00d917d10ccaa237600d91b6c53af8178600d722a3f3282793e00d788c2b5c72860500d7c02fb903a89a700db4ca84b13b72a400d740b330525811400dba99762fc2bd7700d798866726daedf00dd090e7292a8c4400d7f570656277ffc00dd3a523a61e8bb200d91db634907418c00dd4892e8bb06c6700d7e21b843bdc65500db994375028765e00cf46f87fdd29f7f00d7f41fc340161b400d7f5b541857828400d7f6bf9282d566300d912bcb74250ec900d919111b77079e200d91cac625be6df100d72571b1a174e0600d78b90744075acb00d7c2fd777cf5e6d00d9fa1388df8b7e100d741d90c228dd9400db440945dbe6cd600d79a12256a4587e00db941a507b2e04400d7f77503099c50700dbdfcac2bae231b00d91ef6433cd97f700dbf2f12d7c81fff00d7e4e942b529b1d00db1e92bcc71061a00cf6e444f57afa14⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1046,65538,0xd7c8644cbec312700d7cb6c2acaa8ef00000000000000000000d753ab26a42ae8b00d760be1629a14b10000000000000000000d30a553f48132c700d3c3d30cc8f020e00dd13c6b436940fb00d7f1fc19cead23400dd1877814a6af0d00d7f4d5228a73d9100dd0cee068c6c4eb00d7cd7e75483205000dbd00bb6da3a74c00d769279fdaaa69600db2d673b0bab6d800d5263311ab8c03b00d35efe394db38b500cb0250b4781e0bb0000000000000000000d7ccc2ffc5b199600d7cfcdda685f4740000000000000000000d757abb1475b53e00d764cb752bcd3750000000000000000000d314bc0ef16419000d3cf16f0404c27d00dba9688945381db00d7f6003739b9edb00dbb19f5046c73d900d7f92529aebc2bc00dba0cbaf6a881fa00d7d1e22dceb3e5f00db68d661a22593e00d76d3d2301b8c7c00d9d4a5eb8b0c2d800d52c18a9f47caf200d302ee919cca51a00c9de54c1a5ee696⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨450,72645,0xd5e583d28a12729000000000000000000000000000000000000d512bb9397b80fa000000000000000000000000000000000000cf5526433e925bd00dbbe8a0fa3f45f100d780531033f0d8000db8596fc0cf11f300d748a4ff475cd5600db366ddf131226600d5e9b64bd59298a00d9a9b0f1432d04b00d52010e36f6f48e00d7928d2284d8d5100d12c5214c01c8ca00cf3329bcd1f57c200c5602d4f49db713000000000000000000000000000000000000d5eda280aa3696d000000000000000000000000000000000000d5183e13cacab51000000000000000000000000000000000000cf60cccb156e0fb00db5bb0773b1a9f800d785a7e7d45b24600db3081b5b864de300d74d8ce5775f29700d9e6ffc1af4f0ce00d5f1de61d13727600d94fb7df3e4035a00d525b20e3b860a700d73ea96a516028000d1339d0be59391000cdd275621d2225300c56035be192f06d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨695,80221,0xd970f9f624b2b4f00d58de7f867c4a0800d922a475464c6be00d52fd1eb498645300d7980cb3367dcb200d384c814ee54c7100d5df2a4a762e21400d174a3f74f22fe100d367dc2bac5ddf500cbe25f90c3429d400c974228ea5e766c00c1014231a3f1b9d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨745,86212,0xcfd3f5a5c0e413700cfe1b78dcee48d600cfeac0a430bb5f500cd3274122fc253200cd6725a74a2d54500cd852bd56100d422ac3a0f6b49c3c2ee00c77734971cf7a0400c906438532c708e00d78407ad56d331f00d338ff89684b94c00d71927f552433ba00d1b6664365c601200d56353e90bebca600cff0e88847a374900d36a9913bb7e1b300cd9839352ef9ee800cfb4557317c436200c933f4f9222b7a000c58a86e6338c0b600bd25607f6820db500cfd575ccf6dddf000cfe337b504de58e00cfec40cb66b52ad00cd33f4e5097b75100cd68a67a23e676300cd86aca83ab9f622ac3b4c4dd78c588800c77a5676bf9b6ad00c907d4750418ee200d731be826d7a54100d339c8e72bddfb500d5bdb587a36844200d1b7903dc1ed41500d51b20cccc3e13300cff268af7d9d40100d323e7ad004850200cd99ba0808b310600cf67ee05f6080d600c93585e8f37d5f600c53efd5cb185d8000bd28d1d88700023⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨802,90712,0xcd13108ab62ce6400cd1b197b4d521820000000000000000000c962d601539dfa200c99e8e1c4f435c90000000000000000000c123d8762a1ea4400c3b0aca85eac8fe00d503f22b1f6b85900cf9ae35fd47493600d36579d0116204400cf10404fffc6ea700d1aa4d97249ccbb00cd20b05a2f93b7a00cf9fd76215a5ab900c9c661c4a29312400cd03110acbe12d800c54ff0b8d26ac6100c1c2744e760e7c000b93e90d7794357c0000000000000000000cd14ecb5473977c00cd1cfa16f557dfe0000000000000000000c9662b7984fd6c400c9a2026e7c3b34a0000000000000000000c131e618bc1771a00c3b78447e76612c00d39b1e27136a71700cf9d21b7cf6af9700d31c78850d920db00cf11d51ec5a485800d154da7245fbc0100cd2293fc88a7cac00cf4f4d3fe29c20900c9c9e9aa965ee7900cba7faa6100485200c553a81d1d62f9100c16c9d761b1d8fe00b9434956b5a5ec6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨852,93276,0xc93d684d714c758000000000000000000000000000000000000c5ac12bb4ef178a000000000000000000000000000000000000bdc03d03e15ad0f00d13a55e62a9ddbb00cbeb33838e5c9e100cfa48e16dd6a5b300cb3c6558b49826400cde7489554c5dbe00c944eecfb5be00800cbcf5206e46276f00c5e90008994016f00c918fb99280fcf200c11f94c0e456fca00bddc9632865b2fc00b50fcf030420260000000000000000000000000000000000000c940d07596662c0000000000000000000000000000000000000c5b212f1a4ad3a6000000000000000000000000000000000000bdd6762c501cfe400cff21f3f50010cb00cbef8df0772453c00cf4f5871a65d57b00cb3f62045456abf00cd86433e1aca95a00c948603c0d121ae00cb75efc703b329700c5ef41d07efbc6500c7cb817bdc2d1fc00c125b1f72792ca500bd83d6f5a4a1e5300b516cf340ba9abf⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨925,94919,0xcd1d268f59086a400c91a61bc38d2d0500cb78b2d5772dbd800c7645a051c4ee4c00c9aa9dd5936fd0800c5615c244dd8bf200c7863ca192c4ac200c1e4c5a1eb4a96400c3acf46bd07179400bb5e38b4eeb16f100b9553dac86f137c00af4a35df3e95a68⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨727,96836,0xc145cf7f4433e7c00c152508663206db00c15a86de538bf4300bd485e078f4764e00bd8ceac586ec8ed00bdb3f9ce2ed90172ab374b369d2d073700b71e1a7d235cbbe00b78a845b762bf0800c98d3210a6ba72300c5318444e5f9f1100c7fc6d92925d4df00c375ebe4d5f230d00c712f65552c8ddb00c1601f2e571f1ce00c3d00cd80523ae500bdccc2d56e0a7a900bfa12e623b03b5a00b7ccddf4abebb5800b546e41e81e449f00aba7fa2936ad1cc00c14a2fa72f0deff00c156b0ae4dfa75e00c15ee7063e65fc600bd4f67c8e8544f800bd93f486dff979600bdbb038f87e5ec02ab3aefd1d36c8d9a00b72745496f6c7ea00b793af27c23bb3700cd0070fad02510100c5349d3c9bd57a500cb48419e498f4d800c379ecd5e5abaff00c9630c348cb57ed00c1647f5641f925300c72b9acad81171700bdd3cc96c71765300c30d583a5ba9fd100b7d608c0f7fb78600b7a619efa49957e00abb9d2ff648de18⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨860,98619,0xbd42f1701e61ff100bd4f3f62ed09a8c0000000000000000000b94b00949db871300b9930e3419e95510000000000000000000b101f93922d777000b352fe7ad9d39ed00c59751a917c930100c136e249abed80700c3ffe501e8f5b5900bf7531da6f5b77c00c30fd221f15038600bd57d708b46c02e00bfcaf53d4f084a700b9c34a455aa4e9300bbcc7b5153dfeaf00b5019fb1a1ef76e00b16a00a084daefc00a7de758a043332d0000000000000000000bd4c4c8c980967000bd58b466b3f9b730000000000000000000b959dd8a260b66e00b9a27b9c370ff43000000000000000002ab162398b0c0253800b36d558ea07dee300c906fa30f3e35c900c13dbe0460f8b1a00c74a7e92a3afe3100bf7e0e42d363d5000c55efdc5f42925b00bd615db257eb91800c32851257d2e92300b9d31356bfeb54200bf294cfe19eee9700b50fa86dc1b219e00b3d3706f458cf4400a91a379fc8613c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1022,99415,0xb9483948c241082000000000000000000000000000000000000b574a48f7154c57000000000000000000000000000000000000ad8580515cc115600c1953b67d41702a00bd3439dfe2a7bc300bff9e38088a07a400bb6fd453c0efce300bf0bcff59a5aea600b9523316e7fb25a00bbc8132743993d800b5b93665c008fc400b7df9f27ab8e8d300afc8031a033f30200ad7ea9dc30f929400a3a83efed42ef36000000000000000000000000000000000000b957d9153587e99000000000000000000000000000000000000b58e87adf14b986000000000000000000000000000000000000af06fbdb4f562bc00c505a142a0e67b500bd3f8292c3b427900c3469de9d435dc000bb7e796bd487a3300c159d0b7932005700b96202e9aa718c800bf26749db19cc7b00b5d442cb1bbecec00bb35a87954bb21200affcbcc4877cddb00afee1e3562fcbb400a50bf1a03b152a5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1336,99703,0xc101bd64996696100b93feb1ab19f90100bf40c2c2e1ec34900b77e763565998bb00bd51d42c3f169d500b5604b20e8278b700bb1b3dbd5b4caf400b1bc9829a3b28ff00b71af61a98e13cd00ab846ba12622ebb00abb1e1103998c25009f9d9864212b97c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨767,128669,0xb37d90feea9a91d00b38ec3e09896b5900b39a0f90629cd3d00af28162988d2a4300af65ecf3fa4e17700af89291f24e4f182aa51a4854a7a8b6600a7b4dc2107d8c2500a92ec0988027b3a00bf37c700583de3400b94b01b0a82abf700bd2c63564b6cef700b72f16876ab368700b9e22f9309596ae00b3a1c1a698e336600b730ff031e33c2e00af9f84ff495f5eb00b1b8b7cca88428700a9625bbb81eeb7e00a7177608bdf57b7009be29bbd70c03cd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨252,124587,0xaf64165288e258a00af7378d694ff4620000000000000000000ab28afef4d82eeb00ab69ad097644f8a0000000000000000000a16e7bdc07c342200a3f53bce88759a500bb085178e8e74b100b5179e3ccc8cd3300b906ed14f6ccfae00b308e2dd6c8e84200b5b7995d9203bb500af7e3ddbfc4071f00b32813491d2e19f00ab952e857c5c8d300ade9cbae4f173bb00a582ee8a0c4a26a00a31fa9c86f0de040099022bf8d5301bb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨292,122088,0xab60f36d961aae6000000000000000000000000000000000000a74a83d0da7075f0000000000000000000000000000000000009f09897fe000b8c00b5da10930b257bf00aff6fd60f11dc9000b3e21c14113803c00ade88433956abfb00b19f485dee3a42d00ab6cac2a33dca1c00af221644ecc9f2100a7884453000607a00a9f931dbbecf12600a1496e6585a81c2009f283615f9ad4bf0093b6c47d0dc3a93⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨332,120764,0xb1bebf38543ae8300abd8f86b74df32300afcb0d3d18db1b300a9d0404a476928400ad8ed63e53d791a00a75c3b488e4a88100ab14550a27903b000a3605179daed67e00a5c4e209e6774ac009b7f2006b121c000099fc1f5b76455d1008df45f6de7d733c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨266,121242,0xa32712dd9f6110500a333656fc803d4300a33b7d44c35cb34009dccce4334daf75009f18390c9d2117f009f349c0ec9170ca2a9375fe3d975341c0097324bfe9f878ec0097a8e55c79a99d500adae40ef5d326d100a7c327ba0a1330c00abb687106f3e5bc00a5b5b46e2f4d58f00a9754ce9816ed8e00a34100cb3964a0f00a5ec7a6ed221a93009f469f70d564df500a158cbc21bd09800097f17ac5313487000957555dee1b8ad9008b47270b67a31d2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨212,122125,0x9f1750696f28a04009f22d6ad0f7f60f000000000000000000099c082ef933817e009b13f5fee1826c2000000000000000002a9103c6c8ff89e2c0093635d7fce7b08500a99744dcda6515800a3a706f843e5d6b00a79c87cb63e482f00a1982ad4258177000a55e98bdf41ab2a009f2ae580820d39200a1d7d14247aed1a009b3698d59ed84aa009d74b812bd7261800951175713b5b0450091a75cebfd4461500876b0d8d206bf05⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨252,122314,0x9b12b63721e9ce900000000000000000000000000000000000095ebe117fd1b4360000000000000000000000000000000000008d7edf9b9bfbcbf00a58125768178dbe009f8dc4d0da0ecb600a38631755c85072009d8077fd9cd348e00a14d6fdb71ca1be009b1bb0bb1ba3973009dc82ea502c3c37009726784d23c232100997c834913e5637008fd6527ed5fe3ed008db8c08061b89d2008339e9ca9429ab2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨287,122402,0xa170219c5a37fdf009b79cff6c25d2a2009f74a02b72e2ab200996cdad34d28e0d009d3da6f45ca469500970b9a1d73e38650099acb0cab597296009304d708929fad10095541f9e3c99fd5008b16656013ec2aa00897dd859853bce1007d6f0a5e25df016⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨211,123450,0x91c050816998d8d0091d340d4068545e0091dfb11162363d9008d560620e27061b008d9fcaf01813181008dc9d33ea005cec2a831852498da661d0085c156e84653b26008736d964b977b47009d60f1f2da73a510097667350a56bbe8009b60fa5d532b399009554e5dcbb9d33b009926091fded26c90091e82a781526d3600957a8ca282e36c9008de47f5975c1272009103a6c2a59b56700876b977bf5ed68c00851e06d9ba00fa30079eaf45f05b51c5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨164,124372,0x8da6a284913619c008db83a1ca2c40b70000000000000000000894dca5d2b53ea300899a6b87377aa76000000000000000002a7f89d438092d2a8008306b3cbcb6171300994aa988eff8f8500934d0eeae2a88cd009748cbd777bad3200913b52156b765eb00951207670ff508e008dc48793b1a382f009169b933542a8e80089cdbffa876c334008d193f08d62b03700839249f2509f3f20081471bda6d8072500771239b905b6d43⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨207,124365,0x899f6152604f217000000000000000000000000000000000000856f290c940b2ee0000000000000000000000000000000000007d2323344499f36009535f650f472cc0008f36ff342c7aa2f009334de0372c50fe008d279ff318bc4c900910392caa148bb20089ad06ef64652a8008d5d9e30527e22d0085b7284e17717b300892009a3b3e2307007f5d7156813f63f007d5584652fb23360071dda2588860d2f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,124225,0x91268ad678b0c3c008b26374f1dc5e10008f25d2ed12ed9eb008918081c520a11b008bede1e79cf899a00859520b2440065a0089490bb57a04f81008186ef7edd9621c008502e35cf02a56a0079a7e406419de9d007920d76740080d2006d1c9cfce44a9df⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124851,0x8159375329538aa008166f0d2e4fce60008170198e6ea39a1007d0d8292ebd39d6007d42d43dc0876ec007d60f8ae22e224600730156a04a72688007574e5e101a0dfd0075ef42c6a225c08008d17d968b2981af008716f235d3b3e02008b14d5317ad56d6008506702d35c7c930087c96400e0ddc360081762a4fccf0b87008524e02e889d45e007d73ea164330f7e007f96b001e33477f00771e6f39533efc10073b4966e603a23d00698376f75d4b9ac⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,125155,0x7d42d6612cea6b6007d4fdf39d39517b000000000000000000079025ec4872a83e00793b41ed8a3c02e00000000000000000006dee87f1354df1200718ffb30814d5a30089011f9c8ec0dfa0081ff3b431a5c07b0085fbd893dc3f4f2007fe0dcb2b1f95cd0083a5967644b38a1007d58deb51f25448008115ba0cf5f25ce007960b701e3eff53007bb1a91b16ea824007330dbf4a6e5ceb006f22c34ef3791c0005ddb791e6b7c298⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124770,0x79356cd5c40b631000000000000000000000000000000000000750e45ce56b7ec500000000000000000000000000000000000069f62f385720c9b0083d50895b8aa887007dd24b2c19940c00081d12481cecf5c0007bb92d98d8792fd007f8595d07cc184c00793f72558fb9804007d05034d2f0c77f00754425bc95291bb0077a693b15e9047b006dd51a3458299b10063bec49e8a880d3005524e24037cf89e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124530,0x7fae9bddb5b8d520079ac7177693128f007dab683d7366872007795667787908ec007b64b0e317c338d0075227f5f8086f4e0077d3443a521e43600710d3c4898cadab007359239a5b307d20067242aa43db4db300594c1e332152ac400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125677,0x6fb688583cd3c89006fd1652d9a95ea2006fe09add11e573f006b0ed72d68c02a5006b6a929f00ffda5006b97bbf5f44282b005d690361c16c59f0061b977055d7c33e00632e2d4681017c2007b873124098c039007583aad325464d300797e90f8b52d3460073677951abb2d45007734086274384e0006feaf7f11a3b27300737444508bc2c43006bb443dbb1a168f006d9df910a901dc100635e5385d18b5ec0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127569,0x6b7094f31cb3a6d006b863941cf14bf2000000000000000000065aa292840b72050067295487b18f33c0000000000000000000590fee3253ecc78005dc7398f13925a900775483a9af2eee100714f3c3b277eeca0075479af246c69f1006f312d7a332f7080073027c10e6124e0006b948b3a24e5bbe006f356e0ab5326a300675d32866d73f300069796dbf1d602b8005f693ed8c9498c30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,128993,0x6739b77d217306e000000000000000000000000000000000000618d3c2a58271b2000000000000000000000000000000000000551867fc153ff2200731ef1792fb3374006d191ba86b028b7007110ef851a948800069f98c4d70c38f3006da9342da03bede006748def655a3d910069f9ead6e900f8c00630ee6ebd4f4aa500654a24f603be0b4005b101afcf5bfe2b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130162,0x6dd83f4e474074b0067ccc9bafdf4a5d006bbc8cd1418124800659954bdfcd785c006954a905c15d19c00630335cf9125ec90065893cd7628791e005d73647c0cd13a4005fee7aca76bf83000514f381b1120b660000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling20 : ℕ := 10393689928071320938698084882683852711492889373982742361348
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 11695732290260870447538695402749040227932434530759538086382
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 13097063928909039607421429436188864444638006030678098724117
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

#print axioms bound20
end Fast.ShareR32K1N22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
