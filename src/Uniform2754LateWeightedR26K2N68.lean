import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,26⟩
def factors := Factors.ofNum 4261 5115 4417

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨45,65538,0xd5d573b23d974d7000000000000000000000000000000000000d73202a5663e85f000000000000000000000000000000000000d765f958f174dff00d910f6c86e94af200d5094141afced5700d96c5a3652f87f200d562350be6b4a6000d9e5dd718df65ec00d5d5f5681acd70900db432cd35a2d42a00d733a57cfbdc5a000dba654c3f1f62c400d772195a1d8e70100dbc58fc14b5f70a00d310b0830e1d19d000000000000000000000000000000000000d7204464e55c129000000000000000000000000000000000000d77791704c5916c000000000000000000000000000000000000d7b622d85a41a7f00d573e4b0143f2ed00d545f3ce44024d500d5f05c06b3ab85700d5b32872588cdd100d74aceb1b9b494e00d72095624b3358100d7b77d97b00120700d7799c7ae3ff9e800d91d48e69f1c43100d7c5470fd103d4200d91f09c82ce455900d32462521b49da2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨135,65538,0xd79ef5f4c72f27c00d7565076b268c7500d7c3fab871e6baa00d771fa2b6f5daff00d7d9c4fad795ec300d778eefcd46f91200d7ce108541d3d8800d756d8db9f9b56200d76ea3b707b9a3900d5833a1ba2a3de300d39ad325b714ddc00cfc1a68fb9d3fc4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68833,0xd5f940e8081a9fa00d5ffec31ea6761f00d70226bf24c02ac00d537c5ddc1640a400d5500365af2bbc200d55dd3395e0cca700cf9f97b0590cfb200d1aca683a31acef00d31242787538c0800db8abc45ab204c300d759c406014749c00db6e1946d60f98200d73bf92832accc200db3c6e64f1ea8da00d703a4b692987b600d9e78be31bd8c0400d56696eedc077b000d9205e5f08f29dc00d336f0a5154c78700d3b0107b65e910100c9c82a608f8eca700d5f5b6dfe1296bf00d5fc6229c3762e500d70061bb114790f00d535115b96a658200d54d4ee3846e0a000d55b1eb7334f18700cf92be6380c0dae00d1a639dd36f4bee00d30f0c253f25b8600d912bfb682d9aaf00d7578e0feba8cd100d7ff1a73a2151b000d739ecab24a90fd00d7baee17a0b955d00d701dfb27f1fe1a00d75674eeeb722f800d563e26cb149c8e00d5954bed0e17e9800d333ba51df3970600d11894c3dbf658900c9ab10b412faf7e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,75890,0xd500951ba3ba75200d50423b56c86be20000000000000000000d313d84736fa28300d3286d69f5776a10000000000000000000cd323c591b74e5800cf20e564d846c7d00db070f1adf977fe00d5bd418ae2e30a900d9b845f8a9a0ab400d56d4423d645ba700d9520f33699d3c000d506973e359b25e00d7c77db8db2fab100d335eebafdce04400d5c24cba62ab6c100cf8cebc0e1b822f00cf316e040a0d30800c71438aaa6e78250000000000000000000d3f8ec3a70da54b00d3fffef429f413b0000000000000000000d30df2c441f0e1900d3226c249a8056f0000000000000000000cd1958957785d1100cf137638c2facb400d770a138abd6c4200d5b73993f5bfde700d735a0c7ee3e0f300d56813d9ec8374400d5dcd164d92b04d00d5026f714e3f78f00d54290a7808719f00d32fdbd82baf54c00d33faaea30f98be00cf7ee190cb3d97400cba23dd76884c2100c5b86d23e7ab108⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨495,81030,0xd1b4f22489301d3000000000000000000000000000000000000cfab3634dc99d3e000000000000000000000000000000000000cb042b90d37869500d90d71cff8ec7a600d3bd382c1412c4d00d7a4e3ff123b3ff00d35368449ce39ba00d729184a2c25c5200d1ba66bb8a45d7000d568558b63969a600cfc805a8864f84900d3311b800ead96300cbba3aca22a886f00cb788b5bf54560b00c31c25b8cb7e614000000000000000000000000000000000000d1a7f9303ba7d38000000000000000000000000000000000000cf99ba6747b459a000000000000000000000000000000000000c9c86a68bb69a1300d57b4550026396800d3b2ea89ca2434000d52985f7f3b439300d34adc71b02172700d3a567d302db38600d1ad5b1384694f700d300e9ef4261b3000cfb62921b07fa3500cfb530e6a34c72300cb96ce146c9bf5e00c9046d245b2944400c1bf0345a10bca6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨412,85233,0xd346977640cdea900d1691342fceef2c00d1e5fec62c673a400d102924417f181600d141707ebc3aafe00cf3375e5c19b87d00cf66243e9597ef500cd12684e574f8c400cd088416697da6000c76f22186c5027f00c530d06a7fec9a800bd89b793e9c5568⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨281,88999,0xcb733f03fef072600cb7e203fa42428200cb8545828cd765c00c7f10735289b51c00c91f51269e3eae500c9356d26825f3c486c135838eefb9f7100c360c18051b19e600c3d2679006fee3000d34ae051a29b64800cf0767ef26908db00d1d111a5bab249400cd65a405162dcdb00d11d6405e01d81200cb8a23c6029581100cf1e12454fba29300c94374c87fb130600cb63caf0f74be6900c50bfaaf65e7dc000c35838e6956eeda00bb2894b6dd95d7e00cb7429fd3d5b49200cb7f0b38e28efed00cb86307bcb423c800c7f2c42f384420100c9202fa3a61315800c9364ba38a33a3686c13b00143500efe00c362939a394842b00c3d439a9ee9587200d1a625c99fa6a2d00cf07f5f89f1316a00d12a72db353879f00cd66674cc656f5200cf701fe12a81ec400cb8b0ebf410057c00cd749e48f18867500c9445345878597800c9d95752e009f1400c50ce3bc59b32e200c1c5be46d3cbad400bb2b75381b6d82a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨390,91727,0xc7d04212201fae100c7dcfe604ee70ff0000000000000000000c542f465d8b012100c570c33bffc67d80000000000000000000bf0d93b8693fcd300bff366114d06ff100cfb71120d9f3f7900cb594ac2e6c6ab500cf2b8fbb28b8cf200c9c6b968edb450e00cd653dba89ffd8100c7e5da3ee98934b00cb62fc51de4d6d500c58f40b6f80dc1000c7dbda4a414fd5700c15b0fceaccc33300bfefc6a4226016200b799dde7f82fcba0000000000000000000c7d22dc41d97bf400c7deef81566fc1e0000000000000000000c5443560289ccc500c572160c95726ea0000000000000000000bf0a4a8726e2a8500bff40288dada14b00cf18b0398fbdc8a00cb5abdc903ccc0600cd815251c286ed400c9c89a2dd3ce72f00cbcd7d453b647e500c7e7cf13a5bf39a00c9ce055599086b300c5909ed925789ce00c7394866c85100600c15b89f9138d3b300bf49419d03749a300b7788baad751c40⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨470,92847,0xc526ad000141c6f000000000000000000000000000000000000c1bae4af078e421000000000000000000000000000000000000bbd5bd2bfadeba000cd150b802076bb500c7b197a897d678b00cb763382bfa70bf00c71ae16e86e252e00c9bb6ea2a557d6700c52cdccd009720300c7b9cae433d0ea100c1ec35f859bab0900c52c70176d71ed000bd85edf5dbda49300bd3c1a92796b74900b3db7ca1b2bdfdc000000000000000000000000000000000000c52e6d16430417e000000000000000000000000000000000000c1c84e53d105659000000000000000000000000000000000000bbeb1ee0b1c076a00cf3781a6588080500c7bc59246079ced00cda4bf7b0b2dfb400c721db0fe81881d00cbf2972db098fba00c534a1d71d02bff00c9f0bf3906a2ee900c1f9bcbfc2fbc0f00c751cf28d77710b00bd92825859455ec00bf636c80a1b5ea600b3ccc551aab3481⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨951,93241,0xcb82de22f05cd6b00c51963a13671b6500cb0411f3e7c9a9800c36de719f6590b000c9320f873e24ab400c183379fe4f3ac600c72c25ab7b2b5f300bf343a6c9567b1e00c386232f70cf02a00b9b5d61495023c700bb972b3f6576d3e00b12350b373de6df⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨597,98680,0xbdf786dcd3c636c00bf0379e80580fdc00bf088aaf600f3cf00bb3feaa8e763ce600bb6f1592c7cd47a00bb89f5b1c32847100b3d22d79317f2ed00b5d52ea3502734700b73116b15fa5b5d00c73f70b5ef098de00c1b83f07d96750b00c59566a399cf15700c10d88cb462816500c3c12b17216c7ec00bf0bfe2bf5d8cbd00c19cd13fba9909400bb9b03928dbb30100bdf3a6b6c81470d00b75c3bd5fce9f9e00b71692d3dedbd8400adb9fc46c631e67⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨328,99784,0xbb4175510018a8e00bb4a38fdb8e17180000000000000000000b7b1f1990a6e3a600b7eb0e53d3a9bd20000000000000000000b178f197c4172aa00b34f4e5494b5a3100c39af6922b91a6500bf15d947339fd5700c3026584e5ffba500bd51b4a9b10b2ef00c11dbf49dc020d400bb5052a8ad90cf400bf0b83177539e3a00b9088352c4deecd00bb5d73f5dfe1d1d00b3cb11ba2ba13cd00b37d2fac1aab83200ab123b67a100ec0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99945,0xb7a6e6414ca78ff000000000000000000000000000000000000b532d17f137a24d000000000000000000000000000000000000af4536b907e089800c1079cf123621b400bb6166b650ce37800bf4b90fdd0b441000b9ae48c0faca79a00bd70584c3e8663200b7af720f60cae3300bb5bb4f99d4f74f00b5525bb59d7b3cc00b7c82084a14db0f00b10734b94599d7e00afe0d1764539dbc00a73c67b3e9fa515⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,100214,0xbd572ed8cb0117900b7c75a83173573d00bbae1c4d3f6447c00b7140fa62a4f5df00b9da7d84c077c2f00b511e7a3ac57b4d00b7b74354cbee2eb00b19b267d8af48b200b510cbe0e8eb9bb00ad100fcbf624f2000ad1971bd0d577ad00a34870e95a9f3fc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨324,101362,0xb13dfdc12e61da700b147af03219e5c200b14e0ca19a9847900ad87fde7bcfa2c500adc2218b554b3f400ade34209eb0c39386a70b82abc1e8d2500a911e7428a90a0200a9661f3a84c56cb00b9c02e64c03089d00b524b74fc3a376100b914ea2862e6bc700b35d2196f5fcdff00b72aebe5d874da600b15262e13a772ac00b50b6bf0606d6be00adf84774d921d1a00b138fd96232dfa100a999aa1bdd3893c00a94fcf25c14b461009fec9b81ea8ea8b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,102285,0xad949c560ace3fb00ad9fa968ffaaf230000000000000000000ab08fac2256ee0600ab2c158fb00463c0000000000000000000a3c2d9cb8eb0def00a58c65b58031c3400b71d1c410c104f600b1702454556094a00b55dbef976e5f9e00afb46613cb1b86300b3790039e24f5cb00ada75a64d548de100b1576e1bbf91b3500ab436cff0b0d41f00adb2c0a70ce8a2000a70f86b6bc4178900a5d43dfd7750079009d459a16ab6fbc4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨357,102403,0xab096299bc4fa06000000000000000000000000000000000000a776ec844694397000000000000000000000000000000000000a189f8a2cc26cc700b36c08164ca179a00add278613b73fcc00b1bed395861eb6b00ad150e8957ab61800afe414448e059ba00ab0ec4768d6f82600adbd46c317e54d100a79d9b8e8c1352400ab1c838c7baffc400a33aaf4df3a109900a32d0fe2f6fbcfa00997d5d84213f122⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102603,0xafd7de0161829a900ab2b7dab37048de00af20d28dd752b7600a962a96f52e676a00ad372df78c22c2900a757a55d07e19aa00ab1977aca65612300a3f8653115e112200a756938d16c4381009f4bd813769e719009f6415d33d19c2e0095753880a1e2973⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103311,0xa393b650794fbb600a39f5a9bb90dab700a3a71f81b327876009ff4208a426e22400a11c75d97b147df00a12fe7d359f7d3200994fe899a1eead6009b67264468e2df1009bc6f10d1e570a500ad2e7479997497000a77ee01f0c49c8900ab6ed25b121b44300a5c034bffa34ecc00a9854ecd3d747f200a3ac449e0f264fc00a75730125fe951600a13c203dd4105f700a38fe8b0a8dd96d009d01d941d4a49bb009b92c423bf7e70100931962ed0602db6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103580,0xa102b26495dac0900a10977027b1134d00000000000000000009d567069bb500d6009d80f2fb4e08d560000000000000000000972337868a15ab00099076033a2a3de600a979c2f48006be800a3ddaf3a0cf93e100a7c9f39f5ea1f2c00a317eaad5b3af7a00a5e9399cac4169300a10e1a267a044cd00a3baf5f64e0e2a1009d9cc3f583bd47800a1190557aa53e1400995f8f3a27faad900991d023db6bcfa9008f7d6940a1946ca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103034,0x9d480eb8ad62dc800000000000000000000000000000000000099cc5a4406e7a2700000000000000000000000000000000000093a0e0cc61a65d600a5cd456effbd3af00a123cfce95203d200a518fdaa60a4fb4009f5826697ac69d000a32e8a651720290009d4e9c113276f8500a1149c2690854c30099fbc535762559d009d5dd4457efec25009573acc1e213c080093facb502dc0d4500879d727f0524828⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102967,0xa31168bca82cfbd009d59a0c1377978000a14c8327d1539dd009b9652e967d7e6f009f62b2e7a4249280099841574faf4558009d3ad2a5767afd700971210b862d0f94009967cf34db8574e009105ca9b783b9fb008d23da3d76e9de400812737c906b448b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104292,0x957b5916d76e57200958d4a91035e8dc00959773687db2d480091782e78a8a50d20091d58f2f96ecaa9009301c3f6690ed9a0087580e99293c40a008b90b64d6bd5077008d11554489781a9009f3cc11a7b81eac00998e44d9bb57cfb009d79e9d85ade0c40097c901a88073eb7009b83cfb6ed488ca00959e5f91a68bf1f00993fa258eacbc19009310496c7c150ad0095341bedd2c1912008d3c7a03e43722b008512896425672f200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106290,0x918dd2043266aac00919e8833caacba300000000000000000008d8d1b267f27a79008deb44fb9438770000000000000000000083032888cce1de100879d33aa5c74a71009b5a35ce57835670095afdab64bb1d58009994a1e57480c700093e46fa303541e5009795434cb344c1c0091a9a2686aaaf07009549a0ffb5b84ca008f12b006cc64c5e0091520be3dad6bdc008946c36f66408d50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107602,0x8da1ed544099f2600000000000000000000000000000000000089c0551ea9046610000000000000000000000000000000000007f0b3c69426357300976b1f2632558510091c29a4647477df0095a34054b455b04008ff31bd622d230600939e8eda083c278008dafa46c9d00a0100914dcd99dd1cc9c008b0cc281c8041d2008d5494cc26fef2b0083edf929614e0bd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108679,0x9372928030186dd008dc9e6cdf65121f0091a6ae5153bd07a008bf3f13639c3c9f008f9936f03bc2b850089a2cd656d5bbf6008d3aa6b458b06840085ce112376871b9008917664ac978127007b3f79778bda9380000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 32527029517177415220825248360559841102523137123255763823541465092

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
