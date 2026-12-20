import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,32⟩
def factors := Factors.ofNum 5113 9213 5750

private def p32 : Recipe := ⟨0,65537,0xd169af936e9bbf100d1215942bee2ff400d369af936e9bbf100d3215942bee2ff400d569af936e9bbf100d5215942bee2ff400d769af936e9bbf100d7215942bee2ff400d969af936e9bbf100d9215942bee2ff400db69af936e9bbf100d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨416,65538,0xd7a4c5ea9b538f400d7a60d8fbfb88ae00d7a6e4bfdb571d200d7da3b29de0c7c200d7e475c4b55e62100d7ea49d04f49c0200d725c995984281400d7784d5b440653d00d7a5164ec538d0900db1362c6a8495ad00d709c50e21bd60700db627ba63b2246300d754e2dfb964cb100dbbe1e4ffcc93f200d7a7775b040852100dd0d818b8a5adab00d7edfc9cb6e77c900dd25a31ae2aec5200d7c07ef407c307800dba176efe42e2ca00cfc46a68090d3ef00d7a596e5404864700d7a6de8a64ad60200d7a7b5ba804bf2600d7db3f054bae2f300d7e579a0230015100d7eb4dabbceb73200d726f4eff70019600d77978b5a2c3ebe00d7a641a923f668a00d9526d7cd62ae7a00d70a3e79d89fb5d00d9b3f95daaa4d1f00d7558423da8c9ff00db129776f583b2d00d7a84855a8fd27400db4c015e43a71a100d7ef007824892fa00db67af62a75f9af00d7c1aa4e66809f800d9d93001968561800cfd6988761f845e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨561,65538,0xd79d3002e17ce4d00d79fbe006f5fa380000000000000000000d73e7e191f098b600d749b40982366b00000000000000000000d32c3cad2dddb4f00d3d445f20a787ad00dbe1b2c2407fbcf00d7b4427a85cd6e500dbefbf34cfcda8a00d7bc75e47f17fbc00dbe322e3256aa0600d7a17ceecc86da100dbaab1e9f74bcca00d750e93087739e000db20b1edb30589c00d526dea4500bf2500d3f9f451ce9befb00cbb2bf78e5aa7f70000000000000000000d79eedf359e87c800d7a17d263188ce80000000000000000000d73feaeb48fa5a500d74b2610f9ec0430000000000000000000d32e13c644babc500d3d6793fd1955dd00db2c013890f85d900d7b5f1eb449cd4400db356404989615f00d7be3e0faa7522900db2e30867ba85ff00d7a33ce745f3b0300db0bbcb4d8a2eaa00d7525e86104122100d96a180b1c5bfbe00d528148255a015100d32dd8d72020de200cb5e8b63069c43c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨311,71892,0xd5d25bd1f82ed14000000000000000000000000000000000000d512837e4f35b5e000000000000000000000000000000000000cfa82d39f0cb9bd00db9cb33766ea99f00d76478ef425c41000db6c8108cb56c3600d734f3df966722800db276c72ede01be00d5d61ef5bf54a0400d99f969ba0c919600d51ea3aead63f3a00d79db82c84d360e00d14f2ec44e7dfc000cffbb0a1de2724100c72f27fbeec7b89000000000000000000000000000000000000d5d49b6155f6f3c000000000000000000000000000000000000d51313ec35a2280000000000000000000000000000000000000cf9ba37572c833200db03765b96a887600d7667fe25f932e200d9cbfb414c630da00d736a666227308100d9761049a20577700d5d86245d6066cb00d9086d620feb9d500d51f3f42d59438c00d707fa9b272c95200d1494a4d9036f4600cf35add6048d27b00c7115c8f1777285⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,79365,0xd92132489a163c200d57e42baa03e17200d7cdcedebb3ef4300d527a8d1991642500d74ac585babbf2300d3827f7e2bbe44100d5912ca7e9d97e000d181583eb81531100d34314eefbc5f4700cd2480ad61ad66600c9fefdfe661f55000c1b7ca182cdc467⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨512,85239,0xcfec96e558b754600cffa441db59082600d1019fcf04250a500cd59bfe357fd47300cd903d5cea45e2e00cdaf49955bc61243ec53193ef3dc3a7000c7dd9461d18adb000c9495608f1ecd3f00d7846fe6479ab2000d33aa699f7da1e400d71d4acf9bda7cf00d1bf97ac25beeb400d5701f27938771800d104af2045925ed00d384eeb05fcc72c00cdc2fd3d38367fd00cffc76bb21d6c4300c980c04ad56324c00c741f6e7932b37100bde039ba1a4524800cfed42b01c45cbb00cffaefe8791ef9a00d101f5b465ec46000cd5a7035aca0a5e00cd90edaf3ee941800cdaff9e7b06970f3ec5369c83babfd8e00c7df2d7d60bb24800c94a2296b984f8c00d5ee35d9d3e3fbb00d33b00c3c5a688b00d56d082ba6c36a800d1c01c6078ccf7a00d3d94dd33a439c200d1050505a7599a800d1f8af4a674b55600cdc3ad8f8cd9de800cf505a618a5c09a00c9818cd89cfb49700c5a1c66ff07a5e500bde2a61ac22c7aa⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨611,89487,0xcd332858c7425ea00cd3b763eb8867a10000000000000000000c9ab1c45415e54a00c9eb2da8bba4d5a0000000000000000000c1c04c15a4f6da100c520380fdb33d8600d5115d738b5ac7200cfb262152aad37d00d37e16847cdca5900cf253f8e684df7f00d1d30a88bc8b40b00cd413bec5ee4f5e00cfd9413cf45423a00cb0aea4f70b1f9600cd3c2eae4b74a4200c5b364ed8c02d4000c371843b1c31bd000bb0ced427ad4c420000000000000000000cd33f619a91b61100cd3c45fc1b191340000000000000000000c9ac6c447d09a9900c9ec8bcaba48ccb0000000000000000000c1c44bca084ad2600c5212cb4b21aade00d35cff62861cd7c00cfb366e46b98f5100d1eab46c904310c00cf25f460ed91ddc00d12d343229e2fcc00cd420d0431ff75700cf33831a21a004100cb0b9ddc9b118d700cb9fc764ef5c6cb00c5b48021ce28ea600c1e5d9a6e904f4700bb0c2654f61a880⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨650,91865,0xc976bfdb00b4f7f000000000000000000000000000000000000c70e0308738b19a000000000000000000000000000000000000bf6390188ae4e6c00d15cdc834c0e2ac00cd123a8ae2e156b00cfdb204fbe56ac200cb6882a6d69881e00cf1a799d85f639400c97ee3324b3665b00cd16a5b805a071700c72fdff5aedef3c00c966dc6ee1d325100c18da5fcfeb2ac400bf9767bd42d5e5700b5e9507c0f5a41b000000000000000000000000000000000000c9781c884c25297000000000000000000000000000000000000c70f051e8b9bf51000000000000000000000000000000000000bf65739b5f1321b00cfbe35b43fb8dbe00cd1332bcab4387b00cf31ad978c9babf00cb69cb204ac65d000cd6cf247292dd1600c98043e771162e900cb6a8d22be2721600c730efaac256bc200c7d815415e22c9d00c18ebb4237456e600bf0d3e9e93f6fa300b5e7543deec6c95⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨707,93461,0xcd0dd8bad6ad6fe00c94a70e0ca0757800cb6ac3a13665af600c7a91bbb929d3ff00c9a55a353fe883500c5b305fad0c93af00c78f821b1b842cc00c33b050a1ce4b0e00c3d32e40c3863bf00bd108814ba648b600b9f9d253e5ed92900b1495d98142301d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨510,95430,0xc1a8c643bdbecc800c1b82b114f9fef100c1c2474639d5c5b00bdcbcb8d53784a700bf12717c5c009ba00bf2bd329fd044673eb5514397e8d852f00b7d0e4bd1686b1200b93ccf92a3eb7ae00c9e67e18c366cd100c5786d7cd3bf1de00c93cb05ab1af86c00c3d5be7648d793300c75f423cc16868400c1c92a9a2a660df00c534081ac0ca99f00bf3bee5b8dadba600c12e123ff82e59100b970713db8d181200b73ef2888033b6500adb64f6a662719700c1af844d09109b900c1bee91a9af1be000c1c9054f852794a00bdd6f5f9b27305b00bf1806b28b7df9400bf3168602c81a413eb585e5fe263542900b7e196c5e15a96900b945289709556db00cd245bd731ad4f200c57d2ab1c5e370800cb7ca136016fa7900c3dbdc27aa56a4c00c9a62dec65b52cd00c1cfe8a375b7dcf00c772397da79782000bf418391bd2b18000c36b0f8f429a34c00b978ca421e3b73e00b97f58206f9627500add00dec91a89c2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨772,97150,0xbdbd2ec27d9c6b700bdcce0c9ecd879b0000000000000000000b9f12aaa195da4500bb28bacc90ab87c0000000000000000000b1eb8d2d9cb838400b520112eff25e5300c7069a27b7fca4400c1935642a07b9ee00c54fe56fe06e35600bfee28cf82d449c00c36e686e020bcc300bdd7d43e3c82a3400c1424f3ab023e6d00bb48ea0734a573c00bd5f3ca49e14c8b00b5ab1249d3be62800b373e65194d5b1d00ab017ba20bdeb4d0000000000000000000bdcc728641ae27100bddc4c77cb181010000000000000000000bb05583f33cc50b00bb35f04b58f2eac000000000000000003eb346bbda1e8d18000b539ad9172fdb5000c93b9f679cf276b00c19e35bbd23b0a900c793b712e70e75c00bffc4d9a85a723f00c5b86323b8158e100bde75b1da110c3700c3836299d99426900bb56683b6c41b2600bfa627331abf9ad00b5c6418515be06a00b5befce22d9297200ab388662758308f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨896,97817,0xb9defb4a096c05d000000000000000000000000000000000000b72762bf649aee7000000000000000000000000000000000000af80ccb19fb2bfd00c313ae25342cae300bda6318dec671aa00c15eca8025ddba800bd018d439e64c0c00bf7e49456f94fe800b9ec3af4ae9f7ec00bd53b9be90dd85700b756993d4c49fa000b980ed01b977f9400b191eee3455de0a00af9c578819f556800a5e66f817b73485000000000000000000000000000000000000b9fa16a1f8a24d3000000000000000000000000000000000000b73f214ef016d9e000000000000000000000000000000000000affe1427c82a2ce00c54b575e572573700bdb8f041f3706c300c3a59e02e582ef200bd0de1ed81b623300c1cb78b0a48c63b00bb03d1dc546437e00bf98514f3abd3f700b76f50430b2499200bbcea4dc029a62600b1c76d9164f5e2900b1ef987464b30f800a73da7f2c2a3389⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1105,97988,0xc1598e4869e802000b9d5316160ec53b00bfb6dc0ee6626e600b91f47924d4ddfd00bddc64f6af3ef8200b713ecc16e634ca00bba16c231b3577800b3778884ed49ccb00b7c163f851b2e6500ad86c0c35e5313f00add0ee3bfd5defd00a3127eb2f58ebf0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨662,116186,0xb3d89ea82280a9800b3eb9c9b4213f1500b3f815cbc525e7500afb5d88e2ab967400b1044bce089f5e600b11bdeb665cf27b3ea738c1f17a287ca00a99d39f31397d6b00ab1a1c2bc99af1a00bf0ab272d6d4e8400b93d4a2dcc9f6e400bd1d6d1de3a0b9c00b744760dbb7214f00bb02997a08e2b0f00b5004aa5b55b49800b777b84ad14e79400b12ad43f9d8808a00b3470677abaf66700ab4850937659d7700a94668bf43da8fc009f496003cc746d9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,114150,0xafe408782df503600aff6352617ea2cb0000000000000000000abe06c0f96ddda500ad1d5c78bd901250000000000000000000a3aa3d4632f433d00a5f27bca09afaf100bb00959bfeda6ff00b52ed26507fd9f400b917aae541e0c4b00b33bfb81e837e3400b7042d06864931f00b1017434dad6a5c00b38c6b44a63585700ad3b873558d2b0500af83483b8f68cef00a7755f1e7c1e1f100a5618946c356eff009b6cd5b9e6dfcd6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨333,112735,0xad04a1da7ce6d6a000000000000000000000000000000000000a91e563fcf18401000000000000000000000000000000000000a140b844d95a64b00b70105add20969900b12ec12a3aa052000b51c2c2519f0f9200af413011a877ccd00b30de42d1bcfdea00ad0c0e16ba86a1800afa5f90780ba5f700a94af904f1d412000aba9619736e557700a3556e9d2b0cd8400a17f836fd612f3400974ccc7d05f7e73⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,112091,0xb30b38425d71dae00ad390a1fe480a8900b128e6fec8d238400ab4da9f04a4c54c00af1a8b6221cfe0200a915dcecf8b978800abb353a1bb800d600a5439513b92783a00a79a88087f1c4a8009dddd6fbe9672dc009d6403dfca7e6f10091dff1078b8634b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,112924,0xa500f5b7df1ff5300a50acad502d689d00a51140001cd85aa009fd3719b589e83300a1177a7b1bc4a6900a1318cc64697af43e971cf78c644ea81009992929bc6b6803009b133ee5749dfc200af195c5fa51989400a945b5e1d4d08ac00ad3515f618d37b300a75617aa0a93fc000ab1f7b45464489d00a515a64b0072b7e00a7a6969f61c7b3600a142180abb20e9a00a35f8244778b487009b40826987cabb90099321a84463e85b008f357d86e4d1152⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,113992,0xa1078cb26e6956e00a1113e25256939400000000000000000009bf4381d4de1788009d2b5ec8f305b89000000000000000000093a15a1a1173d440095eb16c76b8835e00ab222388e5acab800a54be16d36eb0c900a93c1a0c87a8d1c00a359f3edc700bc200a724f9f09a7a0d900a11802e4e3bc8dc00a3b6874c985f842009d4c4e63e537a74009f97a736ca3947b00976eef749466e6200956838b873d9d03008b63c28064a0084⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,114279,0x9d18865f2356b320000000000000000000000000000000000009926a7114e95636000000000000000000000000000000000000913f86afb90848b00a72ab7b3c00690300a1530c6dfa1ecb900a5453e76aecd6be009f61c9368c162b500a32eebc93d2967a009d20871222d91b0009fcc30795596a19009956be3d4fb01a8009bbcb83b95fc717009352c06fb981f1900918c2dc159b3b47008749ef1e8be2ccf⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨336,114436,0xa336f7bffca4df3009d5e2fcb9959b3800a15208a0a3b9cce009b6cca9a95b0899009f39bd2bdec49890099277c80c6456d8009bd55d9bb37369100954c06d34d734120097ace921fd41198008ddfdaf1c25751e008d72eb5fee8b13f0081e12fd09e58908⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,115504,0x950edb65e45ea950095195028a5c76490095202e2dbe75bd4008fe0dbf1f3b596300911f6155aea60a000913a21cda29d22c3e8724dd7ce023c35008997a8f335f6608008b1619ed3a3e3f2009f44a1cf10e040d0099693a44961c5d3009d5c7644734b8a000977275ea6b39f22009b3c21ad4e002a9009524dbe7e783dfc0097c4c2ceba2795900914b1b9888f2e4c0093704005a4d159c008b438e513be99b7008941fdabf7e8518007f3c54bd5c032e5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨247,116496,0x91152084db8ccb400911f61244526ce400000000000000000008d0200afe501e7c008d3498fee796f14000000000000000000083b166968fd23eb0085f4d7d3a4c93e7009b4ba0b7edbaf3400956d0dd4a6ca0e8009961831fe852af60093743a99add5f050097406d388e5b4e70091268a1bb59a81d0093d553e3ec3a0e9008d566c8f130ea5e008fac2927c2e6090008774a4d5a1eda3700857e70ad22939b4007b6e183a4d1efb1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨274,116594,0x8d27149e4d5df2b0000000000000000000000000000000000008930ec0f43fe839000000000000000000000000000000000000814ce6993a0e0b400975334ac64eb4820091730f88c0f2dbc00956a0bdabb63acd008f7b8c79d8313d000934a97658010387008d2f84f4302f728008fece43530c50820089625f43e07f941008bd4c61f8077e8200835b2bd131528380081a64071a498c890077564aeff704a57⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116573,0x935fe1ea6d331d7008d7e71c776d72b9009177961e8294e5b008b873a2bf4e3e13008f5671d2349d68100893773c9fdb06ce008bf7f268540461b0085590900b1657f00087c6b9251d5063a007df50017b6fe632007d7ec34704f378c0071e969e8681bab8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117234,0x8522327882d020600852cbf901ec85bc008533ca22d93ac80008105c19ef9340b5008134d0a8bd0b79400814f6b1947bac5600775bd44309f97750079ce92212ec7a84007b2f98a851c21eb008f6ba39a602d76e00898a4ab60d40dac008d80b67d39fb39300878e9a8dafd0196008b58d3cac0c73c000853873db4580ca90087e93c61c4643b3008160232101896f900838fe86d7c3f1f3007b5d758cd215e4a00794aa87da650935006f54edc5599c32c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117580,0x812bc6b237a6aac00813659f937c043000000000000000000007d1dc8b0a90a181007d51d0623d50772000000000000000000073f42c9456394430077237883dde0582008b6e666f7681ea900858cc820192e2fd0089834c91991f01f0083916b6196be95c00875d6259b14a30400813da2dd75e6ead0083ff35e4a38a5aa007d7404b6f95c554007fd83b206f1fc970077a164b5b29819c007599010ec08351e006b99add8dfe6712⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116992,0x7d3bf4743afd0a30000000000000000000000000000000000007949fa7f77be48b000000000000000000000000000000000000713c5f2107c579c00876e869f9957ac700818d263c8584c7e008585ac5530f3837007f94e295811b1cf0083638fc06cc6776007d44a56752832af0081098e3ad56899100797d9fd9359ccce007bfcb25c85b67060073763fc22365f310071239804cf9275900617444468bdcaba⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116560,0x836d0b80db19316007d8badd1c8d8f95008185081c3925dfd007b94317ca3ef229007f627769522da0e007941b2038f30d60007d040b651c4480f007560ae344c3a20c0077ca6a724faeb08006d7ad3f5e957c06006735bcb4b2b646400592ced60139289d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117466,0x750cfbfa52fd85700751bdba94cccc0600752447958618856006f98773f4e1dbb8007108507e921da13007125e4c915571ab0063d9b005f6a145600691ee7820a7444e00698881a7d499ee5007f688ad79d52b6d0079857cafc6363c1007d7b3c2df8f1406007786d750bf51bdc007b4ebeb7c2384cb00752a04960ad35eb0077ca47de9b5f58d00713894981c3063a00734850ad5fca0970069c6f011ff07f4f005d3e41e11a3621600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119068,0x6ff21a7e1809713007105b7c2684a37800000000000000000006b7701259adbe04006be9dae1780e8e000000000000000000005f64cd3412aef17006527d8c69017089007b560a52949beb800756f57b9428d2e30079628fa62b36c4d00736ab750a04e6f1007733c2da442bcba00710e1cbe3c4d7930073a41eaa7c99539006d18511336647d5006f4b85453236ee30065d53b833009eb60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120081,0x6bd54391ed3b1080000000000000000000000000000000000006786ed2fd4a80640000000000000000000000000000000000005b6fec32029aeee00773ba7ff0430ce6007151c2a302b1c6b00754497c5d86bac7006f4ad26b4bdd7a9007317ca09525fbc2006be8301ab4d2d47006f7e7a5904be0510067edee64dd65401006b3b45f6aaf30d0006161ad9398b92050000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120796,0x731ea2616576f8a006d31e99d8e08187007124aaf41b4d712006b292072c5203ab006df24b4590ccb550067ad63ac5560b38006b4a95d25202f42006384043ce47a20f0065f3410abbe06e90057b7d7d341c04770000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 47015396713096798532427013828685405729831393870527844536412

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
