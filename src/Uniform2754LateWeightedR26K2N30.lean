import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,26⟩
def factors := Factors.ofNum 5432 10352 6137

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨649,65538,0xd5bf80ded167de3000000000000000000000000000000000000d722bd5242b9e79000000000000000000000000000000000000d74eef280c0180f00d90461ad3b6ffb400d3fa3603a1af88a00d95b8ae3015a15000d551f5e77a7bfd600d9cf2c10755815a00d5c00294ae9e01600db336abe038a22e00d7246029d857bba00db8eac567d6e40100d75b0f29381b11100db9b1a8ae0fbc7400cfa6bfdbb86bf3a000000000000000000000000000000000000d918b560a681a5e000000000000000000000000000000000000d96c940d1151e6f000000000000000000000000000000000000d9a359e819eeeb400d766fadb4fe16a400d73db7917d025b700d7df1afb55569b200d7a81fd00a9e84a00d93f1c613fdee7d00d91907554f069a900d9a70228b1eeb9000d96ea5547ee2d8700db1061528a144e400d9b2ac59952938e00db053238ba9d71200d1c03de0647f997⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨927,65538,0xd982139a1a8644400d93f8490b503c5b00d9a22f743a0f25d00d9570cb08d2bc3a00d9b1a3f115004d400d958bf4d5c4ec8500d99d2b3089525b200d92f70b030b11e800d9311e7bae5e06f00d722f2055e54f3600d31cbd68c9c3d2b00cdadd9cf396698c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69813,0xd79abffa823b5be00d7a0d97b6f3e9d100d7a4db0877da76300d5ca1f5827714da00d5f507e05c9d0d700d706bd5b410941b00cf26edc074955fc00d1df583c5b2197600d349bc8e0d5ef7700dd574a894900dfd00d92b637c420b78a00dd388db1fb4d7c100d90bdcfa439c35600dd061c91eeebd4500d7a795bbea80f1f00db7e9cd393ee5c100d70e7f2c4e4914700d99049a9c15b31c00d380db494664de500d1c2acbd81d1f1200c90573fb978d32c00d79bdbe80def43a00d7a1f568faf284d00d7a5f6f6038e5df00d5cbc03be5cc21e00d5f6a8c41af7e1c00d7078dcd2036abd3acf2f2d055232ebb00d1e2c2ca17893ee00d34b71d4eb92cb300dbe40d2d713a61000d92c167f26dac8300dbba336219e39bb00d90c834346d8ef400db74150b224b1a200d7a8b1a97634d9b00db10f0abb87914800d70f4f9e2d767e900d91ed938750319700d38290902498b2100d12dd2a2e18d23c00c90d968a3ddbe2a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨638,77701,0xd56b0f462d5bf9e00d570f8f0250c6f60000000000000000000d35bf1e173c4ab600d37c9ece356ce030000000000000000000cb9cd08633432a700cf19dc0ebc63aaa00db9b0f37c3e0db600d758ffd6986ffed00db4e272cd79fd4e00d711ee739d1cab200d9eb9bf177e44ff00d5750d434075d8e00d936357c0eae8e800d392242bac481f600d710dea24df8bfa00cfaca8469256e8d00cd68c72bb80bf7500c516d2de928976b0000000000000000000d56d2e513c76a7900d5731b43a0ae2730000000000000000000d35e7f4ad96531600d37f3ceda70b6640000000000000000000cbaac8be022a08500cf1da79a0e54a5000db23ef32e384bb600d75abbf4577018600d9dcb0f4b75a0dc00d7135fda55a8e5d00d95fde8a7705a3900d57731d34f57c7700d7be6fbc5815f8900d394cce5cfda44a00d58ab93c18dfffd00cfb0c640203c50400cd04b16180118f400c5130e6c90a83e4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,83230,0xd30f48b0dda97f6000000000000000000000000000000000000cfdb4079b9d1d9b000000000000000000000000000000000000c946611555d824500d974714a308694d00d5308e00370440c00d9198bec50598e400d3bfc3af9db95bd00d77b8f641551a0700d313517dd8d0deb00d5aeac77a54ef9c00d10234c597d4af700d3433980546803f00cb8037c075c4fab00c98860ede7ae36b00bfe05b9a801c67e000000000000000000000000000000000000d311d0bf3b29911000000000000000000000000000000000000cfe08fc9f1472c2000000000000000000000000000000000000c95042a47b0374c00d909c70981ec6b300d533053ef50f6df00d793d4f2147084a00d3c39209ba3058a00d7113e18c2693ce00d315de7a405d7e300d5380287c037a8800d104f30c492a08400d1d7f107006a6ae00cb86287f9e30f3300c91fa5f8c5775f400bfe6b4d11dd5fa4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨750,87531,0xd594746106eff5f00d1c9fbd5a5f0f8f00d522ee883ee11e700d13d0f8ae47105b00d36e378a94af15800cf64b275031111900d17a2309103110300cd20214ffa10fe900cddd1b96e0a3c3300c700dec013587ef00c509037880080fc00bb465458bd052eb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨632,91513,0xcb76726084ce6b100cb8311a2bcadcf900cb8b5bd57e781c500c7a777ef106d03c00c7f8f48cbd932e000c913b15272a90393abf34e9587567e4b00c1b5893d952a20c00c32a48b50323d4300d37a399f668447800cf29d39b3446af500d3011f61652339100cd8542bc09f48c800d12be95ad609a1d00cb9101ac65d2a3700cf146fd4f51f9d100c9226c9112cf33b00cb1820387373e5100c35af2cd36bf68100c127a2dbbe4d2bf00b79eb29e854391300cb799d733b6dfc900cb863cb5734d61000cb8e86e83517adc00c7ad022d902838800c7fe7ecb3d4e62c00c9167671b2869df3abf4ec7b0ef6da3100c1be0d88468a4c400c32e8ada5bd3ea000d37b38f878fd6d300cf2bd5e0c8bc72800d3038742e03589500cd87fbe71016d4000d130820b875732d00cb942cbf1c7234e00cf1c272b356495b00c92531b052acce200cb2a0613bf0074400c35f34f28f6f7df00c1358e3f26d5b9300b7a9ac37b762681⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨663,94779,0xc79370d566f6f1b00c7a0ea3d8fd054d0000000000000000000c3cd0a4325f0ef100c512ac7d0a088580000000000000000000bbc5b948765ed7500bf0e3bbadf193f400cfbba7dc73a97e000cb585329e590c5400cf22ed029533fe000c9b11a9909d387500cd46464c7e9affc00c7aa4e69d0e5bbc00cb264f4a4e96d8100c5302f731a72ef100c746f27b621e4d100bf91306692bb7ce00bd5e8fe9b0e910500b3e2fb45c46d3300000000000000000000c79a944ccbe26a700c7a820767e4e9f70000000000000000000c3d8ac9c96e7ede00c518b683871e9fa0000000000000000000bbf686b3719b99300bf18f17f231590a00cfbdef02025902500cb5d469b52a291600cf2674ea0725be500c9b7a97e9771d9300cd4c007b2b4613400c7b1916a00bd69000cb2e787f317312800c5365d8ce4272bf00c756d1a5dc1dde600bf9cb3ab6ba6e6e00bd6dbdd2135318f00b3f85b7d70695de⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨693,96480,0xc3b7daeb32afe2e000000000000000000000000000000000000c112ee9262a5cd1000000000000000000000000000000000000b964115d44cabcb00cbe783ec223ddbe00c7778bdf51343f200cb3a7a73272911000c5d0d408fd1f81a00c95be568a94ef5c00c3c390593997feb00c73951d044084b300c13e5bfe4360e7000c366ea59c6bbfb400bb785547fd2232400b983e3505f97e4500afc6b4379c1bb18000000000000000000000000000000000000c3cc874067be429000000000000000000000000000000000000c1248b35dc5e908000000000000000000000000000000000000b9aaa1d0172c81700cfade8957b320ca00c7861711b81cc3f00cf15517b0bc876b00c5e3bf506030a8800cd32c98d0b4d61200c3d860ec6de914200cb144be567fe50300c1506d34f62389e00c73c8128ab0044e00bb9c3bbfc93bd6e00bd560db4204c31900b110340b2fc9f9b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1656,97252,0xcbcb8dcd10fd05400c3ab056b51d940000cb2607fddcd88ff00c30733c6741000d00c941cc733a0a1a000bffd78863b6522c00c71c00cf5b34d6400bd5c62d17f5753700c3334f69592500000b75b3f5690a2a3700b93cecc1492505400abfb0690eea7480⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨975,119810,0xbdf790323b458cb00bf064b3464bba7100bf0d32a57f58d5700b9bc3b4015fe68c00bb096fcf737342900bb221ed8b91986c3ab139875d1b968aa00b38bdd8e5a0a08f00b50d35b2780c94200c937a54ec24a3a000c36b9e2e676d32c00c74380325255dec00c16839219bdf42a00c51b3b8f323b75700bf11e6caf141d9d00c18c5555b4a89c000bb31c8ae2ca13e400bd46ed40d582de100b538d4f6a82cad000b33f006492977a900a92e18f738b0910⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,116777,0xb9f5d502e33bb9f00bb04bfacd6e1e900000000000000000000b5db7cbe99b79e900b71c72fba5244ca0000000000000000000ad984c15ab0d9a600afda153ea1dae7100c5210181884236c00bf4d44611e3e0ae00c333a32da1918c900bd53235451a006800c1165204d1d7f7700bb0b9facc18a25900bd9a9b52b8a57b900b73baca8b0b0d0400b97ff33e098ccfa00b162c6175dd277600af480b118403e4a00a545c2741beb123⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,114928,0xb70813321ac2892000000000000000000000000000000000000b31718a4e9bbba3000000000000000000000000000000000000ab2dc41a45d8cc100c117cdd6f8efd4200bb42a284a14e45800bf2f286b181f65500b94efc38d00034700bd191742ba40cd100b70fef217ce727e00b9ab8cce2b7126e00b344b92518cfc1200b5a092f89f8e23800ad4267bf944b52300ab5d5cef1080be900a127216c694f63e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,114011,0xbd1ae67fe9124c700b744ce66d9529a100bb34c81700b9cd700b553bffd5cf120d00b91fcfa021d9aae00b31443ac0750f9a00b5b1326c04393e400af38406d38dcb7900b18dadf568f940100a7bd740690676a400a741bb1e744715b009b9d6083a286c16⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨317,114639,0xadf63d54907951000af04e54c0fd1f4500af0b50f4468446500a9bdda4c4f418b800ab0b14a8128030c00ab243d3daae6ba03aa10005bacb6172b00a373bf147ba0ed900a3fda3bd3fb16cc00b9232aa73077d2600b34ab377063933c00b73ade77601b87900b1559fb81b8a5a100b51f9841c17a1f200af0fb0c44aac2ca00b19e3edc42211f000ab3434346bfc9f400ad502fd545c866500a5290404ac1b99300a3103f2170cfd1f00990ff2c29eafbba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,115523,0xa9fcd43a636e15600ab07f376e8248b80000000000000000000a5d7aee5f7566c100a71b2affc9a64a200000000000000000009d7568ab3420553009fc20bb3183cc7d00b526bc3ccd1070300af4b23119e8be0900b33cb386e3c09e600ad54388bd5654da00b120f709a2df88200ab0e9ca715a0dfa00ada90b8881c623000a73ad159aaffbad00a982620b13da6ff00a151da3a8ba6d21009f4144ca0d6c978009536ffc3e191bfb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨291,115665,0xa70be0fc8f3fe6d000000000000000000000000000000000000a3134ab8e29c7870000000000000000000000000000000000009b1c8eb7f00ee1c00b12ad3d7bb9659a00ab4d725232eb05200af41528b87a42ee00a9576df4879297400ad270e75a0cfd3e00a713ace9c6b5ad000a9b923c5590b06f00a341448fcf638a200a5a1b37ab0bba3d009d346ff83d124bb009b5e5ffc26891d900911cbcbca2719be⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115729,0xad32ea83790ea3600a75404c4c60cad800ab49c0441703c9400a55de5ad9a21dbd00a92dfe6812ee36900a3172d4eb7b8fd800a5bce313d133f92009f337ad9e2f151800a18e41f54a95bce0097a9086eb1b19fe0097378dd319e7fef008b83dc48e34ab7f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116473,0x9dff73cc6edf5f0009f092f14de02145009f0f7edb5802e6b0099c77ff5a4875ca009b0dafc2b6b9c59009b2564eb5b25e1600911daa41d5dbf80009383b82b0b9e2df0093fe6979301eb4c00a93941280bff95600a35a1bdb9d7c0c300a74d4863b4bcfb600a15f948cb01ac3600a52b9833696626c009f13acdfb2c33fb00a1a8381bbd24306009b344b172ef6e1e009d547b2f38e30bf0095261d57273f55f009304085d51d7cb400890c64b8a3fb21b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116915,0x9b037b3f2c3fc2a009b0cdccb5ab6f81000000000000000000095e67914fae69590097212ec5590f5cc00000000000000000008d936da94a3a3a7008fe2c09598b8a9c00a5370d38be84e1b009f571da3a76734b00a34a57390e50917009d5c6ca53d3632700a12a7a2344289ce009b1353c18343945009db344f538e9a0400973f6658ae28a3d00998b89f45af5c2400915bc743079cac4008f3d8ea4c32fc6b00853f7cf86a06d6e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116417,0x970cf705d0184220000000000000000000000000000000000009314c3e78d95b9500000000000000000000000000000000000089f8c85d23605cd00a1325e9bf95d519009b520ce91a50993009f47041ca7eb7eb009959a983767d06d009d2aa6fecffd795009714944ab1d5d560099bc925d6f82b6f009341ef41e2829bc0095a4856cf415661008d33c4d72d933a10089bb5dce0da7905007b090b0c8d93621⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116019,0x9d2c7ea5e6d5e8f00974ba577a6ef9ec009b4175546e8ead0009553c0b1ec3e063009925311c33cfe1e00930ded95e9362380095ad09ee5015dc1008f24f0c553b23f300917696a0839de3200872d52f2f0d945d007fb22ed10c9bccf00719226832c51673⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116898,0x8dbc9404863560e008dd589eafd5352e008de3abe6724216200894e642362f5b4d0089b23332c6dca420089e35676dd17468007d7806e7bb6505e0081c839faaebc4be0083381c4106ea8b90099245c8f1accc080093419cac1c57d61009734c9128a6777b009143c5a27c1472d009510f8238d349cf008ded4d1eb13f059009174f3f9f223c3f008b0130b8220a422008d07e6bb36e205d008369c4d895769c70075a0b322468708000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118432,0x8996e30127c1eb10089abf6e31e179c30000000000000000000852ebebdb0be88d00858dbb96122a51e0000000000000000000791b3d4d23ab686007dd6724d775b1e30095119a195b75e3d008f2b4786983428a00931cf62af9db009008d28ad96dab5139008fefe3ad82dc6df0089b9ee2c4e619de008d52354757088350085c8439870842c3008908286b0067876007f751eeb5b75cb90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119391,0x857b56cdb19f36a0000000000000000000000000000000000008138c917180717d00000000000000000000000000000000000075241153854fdad008ff2d9c23a6afde008b0fe080962c688008f01d082d8935df00890b785d23d2833008bbdc2f11e7f82000858af348db16246008930af0f1659e7300818d95bd21333d00083f321fd08203d8007b193438d1938110000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120065,0x8bbfe179e7db2360085e6fe4202c51cd0089cbd625c2dd53f0083db4a551dfa0b3008788d3eb9bdfeb5008157de6981fb3bd008504e97fbdfdc79007d3514fa524de6c007f89927abed39bb00715d290355636750000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 267264270093684953926549792568234763785915902698267974987025963

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
