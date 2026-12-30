import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N22

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,22,32⟩
def factors := Factors.ofNum 5745 11402 6482

private def p32 : Recipe := ⟨0,65537,0xd1bf9f3ef35e31100d16618ff291827300d3bf9f3ef35e31100d36618ff291827300d5bf9f3ef35e31100d56618ff291827300d7bf9f3ef35e31100d76618ff291827300d9bf9f3ef35e31100d96618ff291827300dbbf9f3ef35e31100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨925,65538,0xd7f21b259989c8600d7f3b0a3deebd5600d7f4baf4dc4913600d9117ca8964ce9c00d917d10ccb039b400d91b6c53afe2dc400d722a3f3291155f00d788c2b5c81222600d7c02fb904925c700db4ca84b140428d00d740b33052ac08100dba99762fc95a4f00d7988667274d2e500dd090e7292efff000d7f57065630ffda00dd3a523a624577c00d91db63490d57cb00dd4892e8bb78c8000d7e21b843cc627600db9943750381e3300cf46f87fec7905000d7f41fc340ae19200d7f5b541861026300d7f6bf92836d64200d912bcb742b250800d919111b776902000d91cac625c4843000d72571b1a25ea2700d78b9074415f6ed00d7c2fd777ddfa8e00d9fa1388e00099700d741d90c22e1d0100db440945dc374eb00d79a12256ab7c8300db941a507b9a8b200d7f775030a344e700dbdfcac2bb6fcba00d91ef6433d3ae3700dbf2f12d7d30c6800d7e4e942b61373e00db1e92bcc7d211c00cf6e444f66feae4⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨1046,65538,0xd7c8644cc0418a900d7cb6c2acc284800000000000000000000d753ab26a5a5c5c00d760be162b200f90000000000000000000d30a553f4cd36b400d3c3d30ccdf860000dd13c6b4373e09600d7f1fc19cff60b900dd1877814b277eb00d7f4d5228bddbb900dd0cee068d382ff00d7cd7e7549b1f7500dbd00bb6dbe225100d769279fdc2ba8100db2d673b0d4205400d5263311ae262b900d35efe395fe7eac00cb0250b48c958920000000000000000000d7ccc2ffc731cb000d7cfcdda69e059d0000000000000000000d757abb148d81bb00d764cb752d4de680000000000000000000d314bc0ef62c81100d3cf16f0455c90600dba96889463d85f00d7f600373b0421100dbb19f5047e97bc00d7f92529b02790700dba0cbaf6bc241b00d7d1e22dd03591d00db68d661a36c4cc00d76d3d23033bf1300d9d4a5eb8d7de9300d52c18a9f71aebb00d302ee91aa35db500c9de54c1cfe0912⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨450,72645,0xd5e583d28d74715000000000000000000000000000000000000d512bb939a67578000000000000000000000000000000000000cf552643496a98300dbbe8a0fa6197a300d780531035e5ae900db8596fc0f092d200d748a4ff493febd00db366ddf150520b00d5e9b64bd8f7c7500d9a9b0f1468878300d52010e372299a800d7928d2289a3d7d00d12c5214c623ec300cf3329bceab20fc00c5602d4f556f6eb000000000000000000000000000000000000d5eda280ada1949000000000000000000000000000000000000d5183e13cd82460000000000000000000000000000000000000cf60cccb2078a4400db5bb0773cc3d9200d785a7e7d6546a300db3081b5ba04c4c00d74d8ce57946d0200d9e6ffc1b256a9a00d5f1de61d4a558900d94fb7df40ddda100d525b20e3e48b1d00d73ea96a551bd9f00d1339d0bebb4e1800cdd27562421d1f500c56035be47fd918⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨695,80221,0xd970f9f647628c000d58de7f8961ccdf00d922a475640fc1f00d52fd1eb6fdf50400d7980cb36590eb200d384c81527ba7c000d5df2a4ab7a304d00d174a3f797a5c2500d367dc2bf3e2b7400cbe25f91c06e52b00c97422915df735c00c1014235a3a7fd4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨745,86212,0xcfd3f5a6ab24c6100cfe1b78ebb2d33c00cfeac0a51e5983200cd3274132f2929500cd6725a853d50e800cd852bd670802ed2ac3a0f6b601085cf00c7773499e35578700c9064386bd256b200d78407add594d5200d338ff89d7df02100d71927f5b78021400d1b6664412f48f400d56353e99fd6de300cff0e889362a40000d36a991478b32e900cd983936422e5b600cfb455748bb60b700c933f4fac48532e00c58a86f082c715a00bd25608a770fd9d00cfd575cdeea7d1d00cfe337b5feb03f800cfec40cc61dc8ee00cd33f4e6168e8e500cd68a67b3b3a73800cd86aca957e593c2ac3b4c4dee915dfb00c77a5679a3665b100c907d4769d2ddc800d731be82d10219800d339c8e7a27eec600d5bdb5884313df000d1b7903e799176100d51b20cd417c94600cff268b079ad4bb00d323e7ad977ebc600cd99ba092993c0500cf67ee0723358cc00c93585eaa48da4400c53efd5ec84e24700bd28d1e3c1f963d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨802,90712,0xcd13108c1632c8a00cd1b197cb0708ae0000000000000000000c962d60432e152f00c99e8e1f49d77b30000000000000000000c123d881057accb00c3b0acb02f94f4500d503f22bf6b699a00cf9ae36145249c800d36579d15a7ecc400cf104051117ceb100d1aa4d98ef3270800cd20b05b94d27cf00cf9fd764458ff2b00c9c661c7aedcc0900cd03110cd86069000c54ff0bd2a09c6200c1c27467df6f1bb00b93e90f04620eef0000000000000000000cd14ecb6c07923b00cd1cfa1871d82d40000000000000000000c9662b7c92ef7c300c9a20271a696a890000000000000000000c131e6243149b2000c3b784501f0f3ea00d39b1e28666576800cf9d21b95e0b36800d31c788611cf0a700cf11d51fec7812b00d154da73b243ecf00cd2293fe0763b6c00cf4f4d41a28ba0900c9c9e9add321fd000cba7faa95f9656400c553a821ab2864100c16c9d7c034381700b943496fef85fe9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨852,93276,0xc93d68510735aa0000000000000000000000000000000000000c5ac12c2b583863000000000000000000000000000000000000bdc03d25154aad400d13a55e881611fa00cbeb33877fe7a8c00cfa48e1a598e33e00cb3c655b8f3e56400cde7489a0e5372700c944eed3526dd7a00cbcf520c80575fb00c5e9001038d657700c918fb9e380e3e200c11f94cb0d1fe7500bddc966914a43c900b50fcf2f665b759000000000000000000000000000000000000c940d07973ad0bc000000000000000000000000000000000000c5b212f98eaf1db000000000000000000000000000000000000bdd6764f75c930a00cff21f4300446bd00cbef8df4c17efad00cf4f587468ed68f00cb3f62076c1dab100cd864341dcd54e700c948603ff19545b00cb75efcb8170f0400c5ef41d8a52b4da00c7cb81840ada35200c125b201e29dd2200bd83d7032b04b3a00b516cf61af2ef9c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨925,94919,0xcd1d2693f31ef2e00c91a61c18a077d500cb78b2dc3d6077a00c7645a0ca575ebc00c9aa9dde9c7f87e00c5615c2d8e1b1ba00c7863cac138980900c1e4c5b48be87d500c3acf47df1e119c00bb5e38e00ba548d00b9553dc5cb4bac000af4a35fbeec22d5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨727,96836,0xc145cf92337f02c00c1525099a63931900c15a86f1cdaede700bd485e281059e0a00bd8ceae8aa4eed100bdb3f9f2d2721bb2ab374b38817b057b00b71e1aba77301ae00b78a84a622906a500c98d321efc0f9fd00c5318450bf5d69600c7fc6da729223e400c375ebf5532120500c712f662998d0de00c1601f41f6c18da00c3d00cf54ba05f900bdccc2fb057281f00bfa12e900bf879d00b7ccde478347d1e00b546e4387c28fbd00aba7fb4550297bc00c14a2fbcb0137ae00c156b0c422cda9a00c15ee71c4a4356900bd4f67eda6752ac00bd93f4ae406a37400bdbb03b8688d6602ab3aefd42a0b553a00b727458cef891bf00b793af789ae96b800cd007104112cf6600c5349d4a3e3e21600cb4841ab9486a3d00c379ece8b59ce6100c9630c45b16633300c1647f6c735605a00c72b9addbebba2b00bdd3ccc09b8dcc200c30d5857f03a84700b7d60919fba0d3000b7a61a112fd2aba00abb9d426df808fa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨860,98619,0xbd42f196a1cfcd600bd4f3f8a0087ae70000000000000000000b94b00d7632112f00b9930e7b3c3dc800000000000000000000b101f9e04d7ddab00b352ff0349805cb00c59751c7522a11300c136e2627c09aad00c3ffe52c9d2f55100bf7531fc5b9a62e00c30fd23cf415f0000bd57d7302b7791d00bfcaf577cea469100b9c34a8f5a71dba00bbcc7bacd54d3ee00b501a00328f7d1c00b16a0208b456cec00a7de7805d05f23c0000000000000000000bd4c4cbb82c322800bd58b4963df96710000000000000000000b959dddb2d21ff400b9a27bf1f20fabe000000000000000002ab16239c22409bf700b36d56335be46c300c906fa44780439000c13dbe2319a2d1c00c74a7eae35dbb7000bf7e0e6c7215feb00c55efde8d4ed93e00bd615de24fd591f00c328514b41e216000b9d313af8f96d8e00bf294d392e16c7500b50fa8ce038a49a00b3d372405d5d57300a91a37e39699fe5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1022,99415,0xb94839a275f14a5000000000000000000000000000000000000b574a5320ead56b000000000000000000000000000000000000ad8582af42464ae00c1953bae6b4b08600bd343a1a132a67300bff9e3e31deb68500bb6fd4a2424e96b00bf0bd03345f98a900b9523371703b50900bbc813abaa73fd200b5b9370ee4df07100b7df9ff8490a51b00afc80494599290200ad7ead9b8815eb200a3a845480058e5d000000000000000000000000000000000000b957d9896138f08000000000000000000000000000000000000b58e887e66cd0fb000000000000000000000000000000000000af06fd0b04cf31f00c505a170343589a00bd3f82df672ce7d00c3469e297a2924700bb7e79d25ab069a00c159d107350b08e00b962035ed2a1f3700bf2674f32d24b2c00b5d443a310ddcfb00bb35a90004e831800affcbe9436b643900afee230c24e8cd600a50bf259d14381f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1336,99703,0xc101bdcdb6e498300b93febd1dbad0b700bf40c35536023be00b77e7729e7dcec600bd51d4e2df485ff00b5604c379f6677b00bb1b3e81151543900b1bc9a292bb15b400b71af74dc20377500ab846f6ec80732200abb1eba0dc94bbd009f9d9b7ba61958c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨766,128669,0xb37d936a78b76a800b38ec659c206c5000b39a12127bcc71900af281928000edd000af65f03997c4eac00af892c8d4c93dee2aa51a60a32a2c7bf00a7b4e4f0cd1cc5e00a92ec5d3c092be400bf37c83a59f45f900b94b03169e8b3ee00bd2c64a858b092f00b72f17fb90012a800b9e232192d5123b00b3a1c42ec8b37cb00b731010f56e522200af9f88872ab39a300b1b8bc704c5030200a96261781dfd53900a7178d3022ba18a009be2bfcb7f63006⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨251,124586,0xaf6419ccbb55c4300af737c644c0d59a0000000000000000000ab28b56fff86e8600ab69b2f71136c5e0000000000000000000a16eb7896befa2d00a3f54fd1bd3b4a900bb08504a2f1cfc600b5179f0d949531200b906eca0432759f00b308e463b2d950500b5b799fd342907000af7e417739cbd1800b32814f040fe0d500ab9534bacf11c9300ade9d22c97cf1c500a582fa4ebf4dfd700a31fd674f3467b6009902542404de32f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨292,122085,0xab60f8099dc69b9000000000000000000000000000000000000a74a8cbadbb834a0000000000000000000000000000000000009f09b47413379fa00b5da094169bbbf000aff6fd17d33824300b3e2178811a035700ade886ed13abac300b19f472fd65222c00ab6cb0dc02c8c4b00af2217d6b3a90ba00a7884dd2dc9d12700a9f93b749ff5db600a149812484f5c7a009f2857d33d90be00093b718e91d1c346⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨332,120760,0xb1beb9d138651d900abd8fa55107c68100afcb0b8ec2454c400a9d0463f357394d00ad8ed8bb2f733be00a75c43d69de965100ab145a6af68d68d00a360618a38608d700a5c4f6acc2bd7ae009b7f688200ffafe0099fc7a019a75c47008df53ad5e196953⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨264,121238,0xa3272374f76ce4700a33376549f7412c00a33b8e5c80bef60009dcd02ed668ad0f009f1855a7398cb93009f34b9f4bc399052a9376b8cec6b4387009732a07126c42000097a9503eee85c1a00adae41fc7691ae300a7c330e42f6ad2600abb68d51b8dbf4200a5b5c2f2e4aec5500a975582b0df712a00a3411205a3fdce500a5ec95df6edf441009f46be2909fb57400a158f7a00c8192c0097f1f362fb064770095762acba3ac281008b481da915e670c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨209,122116,0x9f176fe5ef56713009f22f6a95860cff000000000000000000099c0e4ce6256ab8009b142a8ea2cc51c000000000000000002a9104a8b7dfcf6fd009363faf02ab57e700a99749cdd546e9200a3a71ad2564cae500a79c95a7dd99bec00a1984797772545f00a55eaeb2f6c8463009f2b05d5262262f00a1d803a76844f98009b36cfc7c8fdd99009d7503fccf2d78e009511d8c76cde6710091a9014db8525b100876d0634bc88f8a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨245,122299,0x9b12f0c146c3ddc00000000000000000000000000000000000095ec992795fb8b40000000000000000000000000000000000008d80e93d39b380900a581346ce350978009f8decea4852d4800a3864f98e114b0c009d80aed361f344200a14d9a9c9f225a0009b1bebf7015da2d009dc88afce39ffd8009726d96cc1b30cc00997d0827ff79479008fd79ec88f327b0008dbc12f35d79b1d00833d42f6f52d7bb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨274,122374,0xa1703d79534a5ba009b7a1ab73549db9009f74d730a8d78f000996d3f82498022c009d3df409722838000970c052b8f1675a0099ad554587a5b5d00930582a8bdfea0e0095550821ce4e7be008b189f813fd7fb60089835a3d5c23591007d778b9c87e61e8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨188,123396,0x91c1c772bd71e1a0091d4bf58f0eda680091e134902a51058008d58153263add4e008da20a8b4b2e591008dcc2e81d0eb8a22a831fa012465afe90085c7941b1a9eed900873aa87afa15987009d6128953fcd8ba009766ffba6415ba4009b61630671234e7009555a05c3bb648200992699366d300bf0091e9b15abd9bd1500957bba973b5443a008de6ec295c10c2f009105481485247c800876fd295430574f008526bcd1d780b770079fff0e16eccadc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨142,124268,0x8da8e3a7f634d31008dba86cf9d74ebf00000000000000000008951107fc47c3ac00899dfc4c0ce1ebd000000000000000002a7f97635e8d6484300830bd48ccc2753700994ae83a7523e7b00934dda95ca5fa830097495dd9c91511200913c6a94fa4f8fb009512dd81cc370a8008dc6dc47805d1c500916b8a45a9f6aa00089d181e2e0e5111008d1bd65d178c858008398c85ed7a47300081543b47878cdc900771fb8d663d64f5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨184,124201,0x89a2a850bcc89790000000000000000000000000000000000008574179187895390000000000000000000000000000000000007d2e814559fc0f7009536594734b385c008f382085b643edd009335b916f3cef65008d2930862d89b1d009104ce4127cd0b40089b05b9d2b35042008d6043c7fb959940085bc770bd84c3a5008923b95e6e6da14007f65ba008ad0d5f007d64e640766a65a0071f92746560d03f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123992,0x912732a0c085604008b27ce66df8f380008f271a14d9d958200891a313d30a758f008bf16180f83e3bd008599a206b65b00800894ca80155d1fd900818dc8128a3120b0085079618fe336390079b9cb646ddc7240079307d05bd6f5cc006d32c130adf869f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124560,0x8157d0dec1f571f008165b170d374e9600816ef43f6b5fd59007d093a7e828a073007d3f7b313fb21c0007d5e26c2aee2ea700715504d48d613ef007553cc8689293ce0075d3547c43f91d2008d1665412237d3e008715faa73fd1900008b13b4711043c92008505cc5d861abc30087c7d8c828cc1bb00817516453800e90008523d5976e0424f007d716d16dc065a0007f91eb0aca8553b0077121ba6e6c73c20071de00dc054dedc0061d3702cdb55408⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,125079,0x7d3b1bcf1d74e3c007d482bc52095d3b000000000000000000077ea658010e095e00792e6533d27da0900000000000000000006bfbfc759d7a97c007151923728a18d60087f90965c97fbfc0081f6adb02ff94830085f28372c0a88ab007fd86648edf60ec00839cdd744331ccf007d51310161f73d400810e44ff2f44fab00795413c3576837a007b9ba50f3c94f84007311a90e3ded0ad0067b624b6352c0440059010fe9503f516⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124952,0x7929f369f9ac43200000000000000000000000000000000000073f630c0c4ee6c500000000000000000000000000000000000067f39ccf1acefd70083c91d17a1e6d7b007dc72b6a8e843c10081c431b05b1c1a9007bad27c762fd3e6007f78899d141c106007933de793254aeb007bf21a43a9b5ef000753090864cc515600778542167d44214006d887926b55ac22005d22a813ab02dfa00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124991,0x7f9ea60fae1d79900799cd4306707d4b007d9977ff8c03f97007784108a25492e7007b52524eb489c57007511e5215897f110077b25f9ed45c111006fe6c0a39cfcd9e007330376bfb3f8140065225202d3a19ea0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,126477,0x6f8ecfd6f9942bd006fa823a606e33a7006fb67acd5782f0e0069c4ea74d2a3654006b356128eb6221e006b5e341190cb93b005b66bb613dbfb34005fb6acdfcd697b600612c447394c50b0007b71c308b05c79b00756e3c50f43edd100796697587ba9d4900735004688b4c4c900771c2e0a716d2a3006fc040406e918d600734c4eca7b0757c006b77fe7305a0991006d4653b4498fc2100615c1ccf08ea3a70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128809,0x6b403c80b5374b0006b54423b682ea110000000000000000000653fb5b9e43c0620065d4f41e7971b130000000000000000000570e364d3074d6f005bc45927314544f0077397517e9137b5007133f8344dab876007529d56ac1a31bb006f14001c21b5a400071cb485a79ac602006b617ff38916c7d006f067c5c9fbe8150067186453a89cb1e006912ce1a461c2ed005d66f67813b2bb80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130829,0x6700fe7cc9e37fe000000000000000000000000000000000000610dcb28c30a8c90000000000000000000000000000000000005316a260eec561f0071fd42edb8992b0006bf0e1921067a3a006fdbc3ce1b5870d0069b4e07cfd34237006d66bb49c1e3e1700670ea51ff6e1be900699118cce1714bd00618aca70399a9f80063bd11557ea580600590e62cf5cff8060000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132739,0x6d8ec43cb0f2c270067828affa7d12dc006b6e4ee0990facb00654d20cc0fb0bad00690cf3c7e17bb5a00618b8fa46d458f700651f99ff4e7b3b8005bd9dc241efc6f5005f3a517543edd4d004f4d19d481b0dd50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling22 : ℕ := 56881803437485832093182769068066481695864216111286805586152
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

#print axioms bound22
end Fast.ShareR32K0N22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
