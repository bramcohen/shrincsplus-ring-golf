import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,26⟩
def factors := Factors.ofNum 4272 5185 4438

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨51,65538,0xd5d26cd546fa918000000000000000000000000000000000000d72fdffb793cd02000000000000000000000000000000000000d762a60eff8d87800d90f4017fa4927000d50798498cfce5a00d96a0e5047a8d5900d55ffaf57b2642900d9e2bee6efbd82100d5d2ee8b2430b4a00db40fa685be6d6400d73182d30edaa4400dba2ec8850fa06900d76ec6102ba717b00dbbf136831b6ebe00d1ee5d9d852acc4000000000000000000000000000000000000d722acc48845915000000000000000000000000000000000000d77a8264ceac197000000000000000000000000000000000000d7b89872f0f566500d5769da9fad71bc00d548bcccc30f8a200d5f3fb1d60f249e00d5b6dcaac4927ad00d74d2e479d4402000d722feddabf0bd400d7ba78a4aaab31d00d77c9497d58133c00d91ed61e8fbcc4b00d7c7f1b66cd882500d91e7cf86e58e3400d30baf92fa3ec3a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨147,65538,0xd79fa4008acf7f800d7570568d878eb800d7c45227c30bd6600d7725b74ad78dc200d7d956a35a2e24c00d778891df0dc2ec00d7cc056e566cda800d754d237e610b9200d7693d86aab9c2a00d5786e8c61a1e5000d372dc13628023200cf86a139bc53846⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,68980,0xd5efe202c9a628700d5f68b7f41d3ca400d5faeb9c95b1a2900d52da7472b1987c00d545c023b943ef100d5537b129c060ef00cf720b2d6f4390900d18fb8114998fec00d3021f81ea36efc00db875516e5254cf00d756894bf457efa00db69ee32f5a453700d738073c8631b1600db376d51a8c0ec000d5fde6bcfb2c65d00d9dc138c4037f2f00d55c3185f252db500d914c4a227fa8fb00d325c7e6caa269100d3781f66951a05000c987f37038c111600d5ecb94fc64306d00d5f362cc3e70a8900d5f7c2e9924e80f00d52b41d575f9bbb00d5435ab2042423100d55115a0e6e642f00cf66df21fe42a8d00d18a220b91188ae00d1fea8fe1bed6b700d91425d70e021f400d7548d5ceeb86f600d90027b3b1e27fe00d736315e37ef19a00d7ba08447e76fd000d5fabe09f7c944300d75326e31d4d21200d559cc143d330f400d58ab8ab1dc98bb00d322fce3ee622f400cfefb60fcc3dbf700c96ff333c137a62⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨620,76157,0xd3ed594231537fe00d3f45a610a8ee0a0000000000000000000d304fa8a45e9fd300d3191b99d25d87f0000000000000000000cd0d1de4abd62a700cf07efa182ac2a600db009ab60486df400d5b1c4ca07c753200d9ab9f85044bc7200d5622149e25416c00d9464a77bef13d100d3f92e4d1f1cb9600d7b3838ce89e8ff00d3265296a3cdac800d5a786fb6539cf800cf6f594a76df78300cf06c2faf215bd500c5d3654e6ae7f930000000000000000000d3e625057acbb6200d3ed1cca96071100000000000000000000d1ffc778042d43c00d313ec3480970b10000000000000000000cbf063a8f23711300cdf93aba32dd62000d76c987257cb92900d5ac6f9d1cd693600d730f304758d67100d55d8fc6251625900d5d2b752c6f8c5700d3f1ea57d3688e100d538d1f95d0709f00d3211396b45edef00d3310de513235b500cf63803cd5440de00cb6d2e18b52ffee00c5791668782607a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨490,81353,0xd19bfe562fded69000000000000000000000000000000000000cf8ca67d45a279f000000000000000000000000000000000000c9c391a2c4b3b6300d9020cccd29de2f00d3a9b96f541e8a500d791299485d3f6400d342d306c5489cb00d719472ebac385600d1a145631e513aa00d551e3c829c256300cfa860feab2fa6300d3193b2b91de6d000cb8d1fabdb64c9200cb3ea5e5353f76300c1d484034969e81000000000000000000000000000000000000d190e7772e07419000000000000000000000000000000000000cf7de75826bfaaa000000000000000000000000000000000000c98efe853ef5e5c00d5704f1b88e6d0800d3a0ca0bb41da6d00d51f90d3a3d352600d33b745cfb253d500d3949c447aa8b9600d1961e21887600300d1e8b3aa9c1076600cf994dead84344e00cf98e0e20aa63be00cb6fe4cb43b617900c7bf48b9d2d33f800c176480d69e0426⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨429,85575,0xd33759a607ec82d00d15420e21989ec500d1cd0503efb585c00cfe49a12786c10c00d12eba89b77469b00cf1da906c0520eb00cf4da1abd0fcd6200cbf62ecf613a5e700cbe2324f0566ec400c73dae6e5bef3be00c3fcd506483a4fc00bd3b2ee70075323⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨295,89388,0xcb516e2d4618d7a00cb5b89ecc07b5f600cb622d7bd0f538500c7b8964b2667d3700c7ff994ee7bf47000c91407bb3c0b1227cbffc98f87ee99f800c32b7d56d1d6e5600c38dd48303278e200d332a999c03691b00cde7648a641f9ff00d1acc801f5ce48000cd48e731a7a118d00d1050991b65c92f00cb66b361b81e41b00cf024ca391bb6f500c920de3027ea36500cb37e5bf0605d0e00c3ca03ed4bcb97200c315648c515457a00b9ce19c6023700b00cb5243111ff2a7800cb5c5ed09a552f600cb63025faacf08400c7ba23d30d5134f00c900936b675454400c914ce7f2f7fc2f7cc103082a07040c100c32d0c41ba8d98b00c38f636debde41600d18a5a0459e823a00cde86900b037b5e00d1155f12ceb203e00cd49996efaf967a00cf53763547fa47100cb67884591f811b00cd5351e18ec30aa00c921a4f41b5ee7300c9a33197b8c3fb000c3cb92d834824a700c170f4b0950104800b9d2b56c852fc1e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨406,92199,0xc79c6141d21d26900c7a80a0911fe71e0000000000000000000c5170ee9efffb0e00c540678635f7eca0000000000000000000bdb125044c7492500bf9f2ac25ae27e500cf8f195a91eed2600cb39313475bdd2d00cf0e9aba08dddd500c99983483040ba500cd3fad874170c9200c7b026e203a074c00cb391b5c1d69b6e00c55bf1418b9eac300c798c910d392c4600c1234a169fe53b800bf85671fbd0006a00b73637f54837c2f0000000000000000000c79e224cab6abe600c7a9d000396224a0000000000000000000c5183f80035820800c541a80bad585aa0000000000000000000bdae18694ab0ef400bfa02415f5480f900cf012bf3ee3d88000cb3a815aae224eb00cd5ee5f191f694400c99b374661c67ff00cba060838bc85ca00c7b1f033ce2f00700c99b04c3ce949fe00c55d3be3a59434600c70fb762c6f13ad00c123ec59f7d546400bf04ddd442566f400b7244b214582fa8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨464,93392,0xc3ff9c317c038f5000000000000000000000000000000000000c176dda6938208e000000000000000000000000000000000000bb73c651ae082ec00cbece5e894029d100c780c28dfa7346a00cb4a8d9f1ca473800c5f20dad074d53f00c983b7d78ae140500c5055e8d95b0d3200c77caa1a76dd68800c1a2bf308a0dd1600c3f94a3c3b12cb600bd3e55cc7aaa52d00bbe40588178782900b36470a4afff1b2000000000000000000000000000000000000c506515b462c1ff000000000000000000000000000000000000c1821c41aa29b6d000000000000000000000000000000000000bb87166bfa8fede00cf1735ec5377caf00c789df5a054049800cd767ec2ab6b30000c5fdd4ed6ed089e00cbb7425fea0f81d00c50be653fd44d1e00c9af44974b7a87500c1ae18bb383287000c71e3af1466691800bd4941e6d8e844a00bf122eb22b741f200b35b85b275a6c4f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨966,93828,0xcb52e6949d32e9800c3e70128f2a3e2400c9c44edd610a81f00c33a0a1fd8bde7f00c907573865d5ab600c147d980a71a9db00c5fcba8c652e2b700bdfe372bb0e01d200c3421014624df5000b956da0e90f7ff200bb341137726744900afa41bdda559328⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨592,99499,0xbda14a0f87b88b900bdae73861dbe27e00bdb7187dafcfd1a00bb00fbf1d94baa300bb2839848a99c0500bb3e9559236053b00b3627351372d7c000b5673ea591d792b00b5d5eff18cf0e6100c711d65d6dfd55700c17799e359c214d00c5583beb843385500bfc70ca7c7d8c0900c3785c07bcec3e000bdbcfc2bad0bbdf00c153629a8723b2f00bb4cc57c5a8431f00bd8cc9ffa1ad8b800b70cd74d71e73dc00b59b0bc3ef35ef900ad3986c3fa4ad60⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100621,0xbb032d4b2806b1c00bb0a832c153bdb20000000000000000000b753196a498725800b781e0d182d844a0000000000000000000b11589afe9d1c1200b1f6cc1f8af499d00c356c52886ec90200bdcd5285954183800c1aaeac61e2c9a000bd155a49bba8e4400bfd1d3716bf7b0900bb0f9ec5ec868ca00bdac21d7381b85600b7a10022c7311cc00bb0f7953ed1a7ee00b35bb47c53db1ef00b3128873640055f00a97d57c9a1894d9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨375,100778,0xb74c3be4b7be0ee000000000000000000000000000000000000b3d519997c3b7cb000000000000000000000000000000000000add522970414f5400bfab9a6a372603f00bb1d5ae7fc7e1ce00bf0a6228e68e35600b957cc716f19a3a00bd24237ab13a35000b7533b31445689500bb0f184421b7dde00b503f7cd5a072f100b75a773ac7243ee00af83cde4bb8821900af4f03ed97de60c00a5abf2cdcef2471⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,101010,0xbd0ec74cbf496d000b765cfeec05519500bb505470a258a1c00b5ad8b924ef8caa00b96e83cc7045a4500b3a3ae5bca94e7600b74db71dd4c255c00b133738c5e9f10c00b393721f8c896bf00ab8202732a3fc8300ab7d4a802cc10d500a1abb9fedffc5f5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,102139,0xafd9af4b05b30d700afe8891cefac92100aff24a0a269a63f00ad1bb7d9bf4001500ad47319647b960500ad5ff728b5db4607ca56c9b325bdf78800a77b530e7cb648300a7f2d101eb078e800b9584fe1a62ce6c00b3c0003a905220f00b7a5bf5fc763a8000b3088cb27cf520b00b5c1add58840fcc00aff8ef2dd53097200b38b517ccad0d5f00ad6faf4b10031a700afc054d1941894f00a91df927f0ae4d500a7c0e242f67c149009f3bb7aa177344d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨287,103055,0xad2592aede81fbe00ad2de1f6178e1920000000000000000000a9758ca0714dbd400a9a94bed7a9887f0000000000000000000a32e25179d3aaf800a50c7a9473c927d00b5aa6f2b33b3e5f00b1125688749f88d00b5034bfdfb2a01e00af420daf9e0920f00b3141ee4debd4dd00ad33ab18d065f8900afeeada7c9445a200a9cbba142dfc95000ad30a61078c33c000a573a451b2dbd6500a5318a75d964328009b992279771d7fc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨349,103159,0xa9779be1a606525000000000000000000000000000000000000a70291c6254074f000000000000000000000000000000000000a10193e1b906e2500b30903107c352a700ad527b64eb74f2a00b1428b65339720700ab8e4a15c1b807600af595add950775200a97f88fb037981800ad38af864985ae600a71ea5afa67f28d00a985c827350343600a1a285e6e2bdcf900a17a89948a9c03d0097d25f540d7d733⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103330,0xaf4e7f7e909b19700a9a75cbdc523a7700ad962aef560b11100a7f0d02dab7480f00abb0aafe56622f700a5da79729dfad4300a9813cdd01c694b00a3542ad4272dbbd00a5c8b8b82d8d21a009daa14bb159370e009db366fe87860f60093b751df1e9d761⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104032,0xa30f182f559913e00a31721a4333c99500a31c7eaf37c2615009f46fbb62141a1c009f7560c93dda4da009f8f9b244fd7d50009799e5e57aa6f220099c270920c6c97c009b1eb7a985dc6f600aba1dcc0a3702e100a707b7399b46d3200a9f6b0d04df2f4a00a531e523e83449300a907ae6d85962af00a3200bf4e05ae8d00a5c9409fc651554009fa016c9b9094b700a302a8b5bf2f87e009b45b8d3a0c119f0099dcf49a061d07c009146a0970d910fa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104304,0x9f52b64e32aae60009f5be2faa0cf9d500000000000000000009bb46fe5f1b49c4009becfd3d473ae640000000000000000000955b61c55e7cbf50097435fc730c1bc900a7fca1a37be9a7700a340a649256ed6500a731d04cfa28e4a00a17461001c9d6df00a542fb020511ce5009f622d395013e6b00a31fd6b074995bf009d0901d3f920b3d009f63f34b44838950097b3a19abd6647e00974b827e54b3de7008db2cd4d3aa4114⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103746,0x9ba470040d98d6e00000000000000000000000000000000000099201e54b6b62df00000000000000000000000000000000000091e9702d23220aa00a52f60626d373f5009f7ebfdd949a1ed00a36eb5d990edb88009dbf6e20f2ae53900a1868e8d1e16b70009bad2464f0f0a62009f5fe472e2293cf00993f3368cc593aa009bb3103bc4ce5450093c221e6c4e4a5100931e997b8d627c70085ab1365ba3dc31⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103637,0xa160abfc42e691d009bbc9ffaef8eef2009fa9c0666dbddc8009b0334779c81af3009dc1977bc5a05e30097e8ea62af7ef3d009b899404603d73f0095525b5276728250097b7cc3601e06a5008f30fecd21b3e46008b2e7ab88c2368a007f1e9a3760e0233⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104923,0x93d53a009383ffe0093ebd4f45d47e3b0093f8a18bb3c4be1008fc62e3ed96152900911cbb50acc058c0091391c10b89a58f00858cd74f17419b80089d1d7deed11681008b3df1317320a65009d914e46dc2d6870097f74ee980427cb009bdb85e166b209d00971e8b9904a53c90099e34cd5104294d009500ad1300bdbc3009788d5eb994032b00914b0995a1d1922009370579147994c9008b7034ac89d293900830a86596e78b4800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106891,0x8fe49363e9b7486008ff9671cb5a6b2800000000000000000008bd7b8bd42857d6008d258f0864c1b440000000000000000000812aeae184791ac0085e05ceda3fbe1c0099af7ca181d0d1500950c790646ccb160097f5114f05171b600932af85f93f55a60095f146ae70d2f3d0091039e1f476221800938f3db74183091008d492801fa8fd27008f90658e142c91c00877c17b19fdb2b60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108177,0x8bf675255ec90b200000000000000000000000000000000000089080b35b9d36310000000000000000000000000000000000007d343c010ff5b290095bdb4befab7888009113ea511e32d2e0093ff80a0522ae60008f2f87f1e2b41220091f584669e5731d008d03aceac6d253a008f8f494399c767200893e4c5a4864a66008b90f5d90c2472100831f21a803d526e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109199,0x91c0997f69b2dd5008d1497cf51b99b4008ffcf853c395062008b2c30ab9396cfa008de93a83524bfbf0087f25a39597c233008b74cdf9db54bbb00850f141a61c8c79008747b5beae0f1a50079707cb51a6221a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16385793503411376337023481732816741990658318790206588499733443876

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
