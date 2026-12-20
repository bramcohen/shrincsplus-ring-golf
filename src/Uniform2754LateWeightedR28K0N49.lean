import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,28⟩
def factors := Factors.ofNum 4932 8418 5500

private def p28 : Recipe := ⟨0,65537,0xd14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨239,65538,0xd78f660494d5f2a00d7909163df2fb7300d79156025d9f42700d7c8379f6b00a1e00d7d19043e7b7ff900d7d6e38f71704bb00d73148491c5dc4300d77cad4394a17cf00d7a598e44d88d8800db02cb76d4d2b3a00d5f3c3020191ff600db4e1eb73d9e25b00d7419428379d7a400dba69e1a4b2c20400d791dbf6eb5643e00dd01a5fd60691e800d7da44a892d7fdc00dd1e73b8309d34900d7bea4102f22e4700dbb2844ab5f8fbc00d1616e720ff155800d78faa0f287fce900d790d56e72d993300d7919a0cf1491e600d7c88c0049a682300d7d1e4a4c65ddff00d7d737f050162c000d731aa32e73478f00d77d0f2d5f7831b00d7a5face185f8d400d9228eb7cf322cc00d5f4138642300e200d9776485190953700d741c91079d815000d9db34268bc9cc100d79220017f001fe00db21db79a3d1a7400d7da9909717dde100db40703c3a12e2900d7bf05f9f9f999300d9c3a950372dcc400d1648330c6ff069⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨349,65538,0xd79f4f826c8353500d7a1bb2b4de8ba80000000000000000000d7490a802414b2e00d753be54286ff1f0000000000000000000d37a6dd3b1ebc8e00d50fa83f63a3da300dbd9550a0fc4a8800d7ad686fe0bbf6900dbea8c1b561b1ff00d7b8d913a3b8c4700dbe317e1fa90fc500d7a36297b32bc3100dbb22590092d01a00d75a9ed8e26028700db31ccd48fc9dd200d54a9f5b981a7d100d5ab64aff65514600cdc8a0dcec49f2e0000000000000000000d79f92490acfcb500d7a1fe569f9e7b30000000000000000000d748b1fef4f628200d7536783e97381a0000000000000000000d37359a52aa290f00d50c2d3c785335300db0d421b2655ab900d7adee9a80a930a00db1796cb5742b1800d7b9532e9eb08af00db13e8e103761fd00d7a3a607a0389da00d9f15d61e79c75700d75a491b5d7cac400d95e0146a503bde00d5472d933cfd6f100d3d34b1af3c4b2d00cd4fec7bd8d55cd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨244,71311,0xd5f85bfaa6ea740000000000000000000000000000000000000d53861246c86db7000000000000000000000000000000000000d13db71ca538b2800dbacd6f4252f5fc00d77390b5f20691700db7f2ad8c44b26800d7464162c3fdba900db3c41918d1db4500d5fc1c94d67922200d9cb376bff0f7b000d544975061cf7b600d7ec2c0c9cf660900d1be66eff58fda600d30ca924bdd919000c981c8f60a4bf6b000000000000000000000000000000000000d5f5575fe46e7da000000000000000000000000000000000000d533315e278180c000000000000000000000000000000000000d121bca9fd08b2a00d9ec627bf94717a00d77360434eb07eb00d9b96c2b90d872500d7458a2b71490c500d96d73c73cdc9c300d5f91894bdb8b8f00d90a7c22ef46f8300d53f65e533fbdab00d71dfd82396cd4700d1a1d2b2704804100d129b7b58f0e2db00c9360bf457e8411⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨355,78406,0xd924631ec3b9b6a00d5a3b6c0e4a65bf00d7db7921b8a882f00d54a57c67dcbddf00d75e7d884d4011500d3bd6e7d0d07d6600d5be4ec8dedd70000d1d7de03ace49d900d3901ebc2bc436d00cdc2c31a4da44fd00cd22b3cbe9fe45f00c52b57a158e2870⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨440,83781,0xd138d8729f9ce8900d140b9fe134839c00d145e70ee353d7000cde9e74611d7e9600cf16506e8b945ae00cf2952dc3a71bd100c7394fcab0bbca700c997f257f24bbca00cb11bddb7c18fd800d7c75f90d2cd32000d3735ceff09828200d755aa16a2bf2ae00d30eb05bd767fdf00d5c7ca5ea03b5c100d1496dd107d45cb00d3fd5428812196000cf3562ebd7992a600d17a066d161994a00cb3c70bedf1c5ec00c99482ba7f85b9b00c1463ef84491a8500d138fc4ad3e4fc100d140ddd647904d600d1460ae7179bea800cdea34e73d11fdd00cf16773f213165200cf2979acd00ec7500c73a84e0616799e00c9985c6538d1f8000cb11f2e21f5c1b200d7085d1b77e33c700d373814e5ccf50d00d58ebe11f26566300d30ecb65fcf4b8300d50b15c5bfefe4700d14991a93c1c70400d32cb8ad3278e6000cf3589bc6d3634a00cfc42aed0ac7b0d00cb3ca5c5825f7c800c7ca2e0542bdce400c14706dc5363845⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨468,87516,0xcdafd5b7c2a4a8400cdba136d8f3d6730000000000000000000cb50e320ce0341c00cb7ac7c813dc0220000000000000000000c50269ddccc7a4300c70dc3962eb267000d55c77b1650324000d11759e2bd8e9eb00d3f45b4c7393bff00cf84fc64707063d00d33e6f40b7c5c1400cdc12f5ebe6b92800d1570dc7ddc043000cb96964521a3fa600cdfee11e2fce16f00c782eec9523dd8300c5e50de4725212b00bd89f5b15ec11000000000000000000000cdaff702507855700cdba358c5005a5c0000000000000000000cb50a9e0005631000cb7a91a3e51797f0000000000000000000c3f8b663dcbcd6100c70c62cae746f5d00d395d77a912dad700d1178b2db016ad900d324ed97350dfc400cf85360dd8860b900d17639c21beb17b00cdc1520e11116c600cf95a96e039273000cb96621a74a754800cd307ce7b1056ed00c78197fcfbb216800c522033d9d5ec7e00bd646d61468c8c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨543,89597,0xcb21fe11c45fed8000000000000000000000000000000000000c7cf49d5caec39e000000000000000000000000000000000000c1b3eb79407a3b200d1e818ffcbc62a400cd83a3c01ac6f0100d15657a7576bf9900cd07752bbea320b00cfa8ab9d39826b100cb276da551ce72400cdbca931a29b54b00c7fe810e9d209b600cb3bfc4bddaa42f00c390e76c66d445300c31f8a31e8dd25900b997a1d76d82638000000000000000000000000000000000000cb21b56f8200600000000000000000000000000000000000000c7cd8b41a44dd4b000000000000000000000000000000000000c1a4a0d95e218f300d11cb2fc92b5f3c00cd83d1494a0ccb600cf9187dff65661800cd077610da7727000cdf3df8d91084c600cb27257057ecee600cd074e0648eb3e200c7fcc1ccc16414e00c9793eb7180ce8400c38a8cb281f791500c152aa3c08c679200b969cec68970a74⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨533,91144,0xcd7aad2bcacfce300c9ff118bc39d69800cd0619ae1b5cd8300c953a718782c3fe00cb3d8d5fee4536400c76e8a1508d75c400c93fe778d57b46200c522d11be80028300c5a145ef27c84c500bf50e12e98c598b00bd743f1e196287600b544eaa20aed924⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨435,93041,0xc38dc3ef721aca900c39abc5a85793e400c3a3411bfdeb79900bfe89230c6d690e00c11d68a9750983400c134d72034fa1dc60b9060619fa1658b00bb390b4c59858eb00bba153dde7f055c00cb9846a8bd358ae00c73f45666ba337600cb11d05b50563ba00c59c3c8b1a31a9900c93d738e67011bb00c3a90ed7f7e2fb300c72a1525cea6b0400c143b5892f9a7e200c353e6371edc36200bbe1266393eab7000bb17a850ce7d95300b1baffb424edc9400c396afb99abb87d00c3a3a824ae19fb800c3ac2ce6268c36d00bff8676040b7fca00c125534131fa39200c13cc1b7f1ead3960b9319db283735f500bb47f4b7b84989b00bbb03d4946b450b00cdde3fc4e8a318000c74534dca1b301b00cd40bdf0f6bb03000c5a40c67005e4f100cb73dbbc6ee86c500c3b1faa22083b8800c95d2b85a97181d00c14ba020ec8b34000c58e274bd14633f00bbf00fcef2aeb2000bd479649a7e15b200b1e465f8d0ecab8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨787,94557,0xbfcef66e072455200bfdd1be54981f8b0000000000000000000bd2a92bfa22a3f900bd59970e3d115720000000000000000000b5a57a084b5e30a00b7a629056d869a900c7e48483cb8a1c800c3785e8e5caebe800c73fffc4e8a7d0900c1de828aadbfc8e00c56e5cb1d3f3cf800bfe6f6c8caa5a1500c35abce998977de00bd78eeaf51aae8300bfb1b88fbc3986b00b92b6a8e6d2350400b76a983dc59146700af0ff44ef1838a10000000000000000000bfe5946b776160200bff3eeb2b79ee6d0000000000000000000bd3f7e25a95afb200bd6f24ed54ebef90000000000000000000b7061056c2e9f4500b7d9baca44fcf5000cb1bc75cf10634100c3873119a46386000c976d7bac80793600c1f25b2940fe34600c7ad26d4ce2738b00bffded914d2fef000c5962a0a219e74c00bd8ee3a7e13d34200c1fc0e115e9be2b00b9469b3fec6563f00b9a8bd155bcd8c500af5c802b85d48cb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨877,94970,0xbd149e3fb9ab5ac000000000000000000000000000000000000b985e590ae4311c000000000000000000000000000000000000b36050d218f9eb900c519467f5737a5000bfb42f344e4099b00c372995473afb7d00bf14f00acd0c4a200c1a92ca34c7f9f500bd1b132bebfc9d800bf96cc98236087900b9b6d78088969ac00bd04804d02265c600b53b4ac5d91e56d00b3b0cb6041138bf00ab202229ac45251000000000000000000000000000000000000bd2b367e49da89a000000000000000000000000000000000000b9b1b924880c6d8000000000000000000000000000000000000b3ca4c56c113fc400c7497b746a4a4e900bfd075276ac3b8900c5b21d5bcd0375900bf283bbb9f4e10600c3f20b29c93bfec00bd31e38411f53b300c1dc84e8b670b2c00b9e4302c7509bd200bf3125ca34e4af700b575423346c2ead00b5faf83b603ac5900ab923e6b986b914⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨998,95000,0xc37df3118133b8500bd1564ebcb8644c00c1f6eac6435dedd00bb62c8258ede35700c11fa3b08e0df1000b96e8d58bf7ea0e00bf0f8337a91f9a100b71a9221e47db0e00bb4b0723c0608c500b17be3adc25435100b30be2f30c63de300a799a881a91bce5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨545,109243,0xb7426975a81119300b74dbbeb575792600b7552b8b73a532a00b3610923accec9400b39af7da2e36c6d00b3bbfa30addcf1760ab92553b52b354f00adac0c4515f896900af1cd2d750cc27900c11ccf3b114e74f00bb662c27a74cfea00bf461ddeb975ded00b98a65a209d9a2200bd4285f6f10a9b100b75a3c78d460e2000bb0689c9528461300b3d0ec78b81dbff00b711ade06870b3800af48274fe48b07e00adc863a4477d33b00a51b9d66c02d370⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,107587,0xb3734fe0e9874c400b37f1647f825ecb0000000000000000000afb489a11a02d5800aff77c6870853e70000000000000000000a92aa0d7a0e70f400ab1a5bc2447ebcb00bd3670d5d7040f200b783da5bfbbc48600bb690b35b357f7f00b5b269d37f4514e00b96d12ba5cb355c00b3874c83d536ba800b7352b8532199d500b1120bcb1fb5a2c00b3626ec34a8e53500ab9295df9ba835600ab1629e45c6d86c00a1495fb07dbe906⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,106464,0xafbe0cdfcd829a8000000000000000000000000000000000000ad1dd2bba7915e7000000000000000000000000000000000000a5db4d2964ed78b00b95f5c9ca8f15ae00b3b607ae33d804500b79d8786a6aca3300b1f155de52bbe9400b5a924f6af7905600afc893eb178e8a100b36ef08945c41f500ad40f5c063fcbfa00afaae64de3a932200a79fe895349046400a745940e4344844009d5e9b28a197da9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨393,106063,0xb59ab72e4a6024d00affd32b89f41a0100b3e4afd5dd8943200af21ae95d1c9ecd00b1f1cb3dffe536500ad089772011855300afa6a1e52ee8be000a962381acec31aa00abcf367938da68600a37769696b097e400a34e4e20665283d0099427820de1e1ab⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,106961,0xa916705859aff3600a91fcd3c4a4b9a300a925f371ceb12a100a52dc944afc816000a55fdfffa70794c00a57c6a3727b867c609d335af21fcb282009f5e4075db5e05b009fd2769235ccbe500b1e65c447dc965900ad29a3a3bc76e6800b11ba7dcd2dc6e700ab4dd05cae1790600af1d61d1a32bb3d00a92a23f15118a6000abd33721a43588500a58e867a8895c1600a7db44efa4a948b00a10ccaf17947bd4009f720fe190296370095bcb20532666fe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,107802,0xa543baed4a0f67d00a54dbdaa9d3b36c0000000000000000000a1745d138705ebd00a1adf88da59553c000000000000000000099ef4f98b4e8319009bd7618cd81dcc400af19828f866bc3800a95521109bede2900ad46594a61aeb7e00a77caed2747ba5700ab4849235b1dbb700a554b7c90cc641f00a912748839ec31500a1d45cb550fa5fb00a532ac4cf6de115009d4e433af205c8c009bde1524b0b55470093144ade7ed171b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,107820,0xa185c575723244e0000000000000000000000000000000000009de96281346087a0000000000000000000000000000000000009795a024388e55d00ab47230a7d3465b00a58a0c14e62777200a97bea75e3b413b00a3b9442469148fe00a780dcd1b36094400a18ed92c672ba6e00a5463b1c5aeca6b009f12d7f7bdac79300a173f9bd9c941c20099605e1ad320167009921d55eb98bfd2008f312a90f7fd75f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107834,0xa78182b076b941b00a1cd6b2ce28b2e400a5bf69cf26bbfdf00a1021da935a074f00a3c3cd3d803dd71009dcfa4dacd1caa300a17930f04793d2d009b319cf2e02e367009d984b5085d61a90095449ded77834e300952fc3a2a0a4186008b0a8a58e6073a4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108490,0x99dc85a23f59de50099ec3a9e78050d40099f6b605bd501f20095fc3ca022e6c78009727cce9cfb79f400973f5d396dbfcab008d65eb94c1a636400911482e1a1a086500917237971c03e6c00a3b8de866b3ac6e009f06c10d7c5feaf00a1fa0dc0cdffd15009d21e1a1b48bf0c009ff4fcfc52df9300099fda70e62f281b009d9300923b6362400974e2c3d0efd793009990cf8317c6f390091ada651924cabe008f75e5320ae2fd20081dbcff47c3c63d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109150,0x97006bb736c307d009708ca3de9fa6d9000000000000000000093165ce555385c90093462584b4e726800000000000000000008929f52aa01d9b4008d1b88504a05adb009fda3bcc0086067009b19911fb0a94f0009f0ea85f506458f0099351896213d265009d0b3aeb04228a200970e8ab77df4c880099b32788f36674500936582a0754c0990095ca709c0afc593008dba8293c676528008761f9c7efcd0750079f2bd615a7e753⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109345,0x9316ecaf4542f030000000000000000000000000000000000008f3bc58d48b16640000000000000000000000000000000000008528c2d48f7b69b009bf9601787f64d100972bcf928c5605a009b1fe42906338d80095488969a8970ca00991b8e4a2ac350200931e16357f0b49d0095ca7330223745e008f6bf6fadd52a880091d2f30d7b0768f00894aa038db0f44d007de547c7821f2f000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110007,0x990a4920cece84b00933b235bc3efa4c00972c9d6e98ef20a0091553bc9f730d8200952220067167685008f1fb616efb53f50091bdb8ef56d4cb9008b44758d89fc42d008d82faefa60942d008158e3ef167c8020000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112222,0x89d1eab10a0a0620089ec859120ee8490089fb95e8189faf80085415d8c3c8dc9a0085afe9c0866d0b10085e6567924c7c670077aa293328499d4007d0490be571f9db007d64b503fd70e8800950dd05bc948938008f3c9c1611f4e600093284c91fbff05c008d4b12012767dfa00910eaeb7708b714008b02ecc4e645e5a008d73eac2fc19dc10087045c3f63fd76e0087c21ab940c23a4007d9d8ba20c811e70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115360,0x858fac50a3586e00085a5ee8f787fc5700000000000000000007fefa349addb43d00815cedd4b14c0a10000000000000000000734100a2db5274a00790cafd8fb1dd85008ff9e5e144054af008b254cb7b42a97c008f0d41985c917d1008927f2fc7c1d246008bd7a104bb3a4c60085b4ad3148adf910089373a9a9e2438300819b2b51982bbcd0083949a55f2a50750079aa6f654e537e20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117961,0x81544a140be48ef0000000000000000000000000000000000007bc645e5c547b6b0000000000000000000000000000000000006f4b01fadbafa6a008bbc6403a9d9aa00085fe4411d73de7f0089cdfb7549e60230083f59bd3ecaac5c00878914be123f6b20081643ddbe897cfd0083fa84ab8a5e58c007d3978237bab76b007f5d62218ca4b500075413582bc082640000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119981,0x877448f46dd4c970081a843c39e1bf8e00857bd4010bc4a75007f983f3d4e05d9500833ab4590f6994b007d16df08a631de9007f859505936fbc70077a48756e23907d007b033cb3dfbae0b006b8bb64f4335e1b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5397709427493652230265894247976600882554522865965363947976330697

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
