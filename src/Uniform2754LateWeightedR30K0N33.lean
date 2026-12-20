import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,33,30⟩
def factors := Factors.ofNum 5314 9934 5998

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨550,65538,0xd5c14db64658ee0000000000000000000000000000000000000d723f85c70107c0000000000000000000000000000000000000d750b55e798536400d9056c673aa876700d3fc38bb837353500d95cee62a459a0500d5534d367b86b3900d9d108efa7b844600d5c1cf6c238f11200db34b02144a30cb00d7259b3405ae50200db907f1550c7dc600d75cd55fa59ec6700db9e13901db8c0200cfd5924bfc10d5e000000000000000000000000000000000000d90e3f709bd1a31000000000000000000000000000000000000d95f0f34ab2a147000000000000000000000000000000000000d9942ee4d7e955000d759dd01f6aef9f00d731dcc7e7541ae00d7cd98c9f43028a00d7984c716a14a4d00d933752c89e460a00d90e8e161889ce400d9979bff5b2ace400d9610b1cf8a8a8600db069678867468600d9a2e2f443d394b00d9f93b3fc010e6f00d1deaba807d57b2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨812,65538,0xd97537587b5d0dc00d934c2dcad326f300d99468832c21d4100d94ba72fc7d677100d9a3ab958313c0600d94d9ee13c82d4200d99085aba36df3400d9265acc299c8ee00d9295db3957f66800d71e01df55f0d0300d332da5bb4ad94900cde2085d6a9af9e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69742,0xd79148a552ac9b800d7972fc08f8640900d79b103422700ea00d5c33af85a8772400d5ecda9b568402a00d7024905870cd5200cf39d76d3f0544000d1e32b10524a52300d34a1ea48b08ee700dd4daf8630234d300d92319b1c70848f00dd30381ff605ec400d904da65820306300dbff6519ea51ea900d79db45aabc6a0500db76c97b1a7a5a800d709cf61272e86b00d98beb997080f1f00d3804de11544c3200d1f3e59fb65339d00c91db678f8eb42100d7923af396e21d400d798220ed3bbc2500d79c028266a590500d5c49f1e36122e800d5ee3ec1320ebee00d702fb1874d233400cf3fb99cbfb2c6800d1e61c2812a113700d34b97306b344f100dbc37a157f27c6c00d923b310443c67300db9cfc3956c959a00d905687e9d967dd00db5c4398871148600d79ea6a8effc22000db007e2b5232f0a00d70a817414f3e4d00d9101985fba21cc00d381c66cf57023b00d14094d86fc61ec00c925789c145432c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨597,77561,0xd566c194177569a00d56c859c17a62b50000000000000000000d35b32a1efab7fb00d37b2b220fd2e480000000000000000000cbbb814ccac8c0000cf2057810af71d000db930a0d6306d9a00d7527a4fdc538d300db485b85d25aa9100d70d6d0fe1ccb9500d9e4b2fe50ff2d600d5707fdf9b9680700d93374cbae59cf800d39037fb05da14e00d71122339d677e900cfb1c674fb11ae900cd89aa38739a39200c53b3b8d0d69ee80000000000000000000d568904069a56c500d56e5715a2d69c30000000000000000000d35d58ff7f6c15a00d37d5fc6596a7e30000000000000000000cbc606e28c6c08b00cf236ce20ccc84500db12a54b288575000d753f7a1df06d8a00d9c16e0cb8b091f00d70ea9522188ca000d94cd6c20ee107d00d5725341ca5c39600d7a8784d480ab1900d39275ae77e625200d57aefb5161ae0e00cfb522d17983c2500cd11a713f9742e400c52bf8f9494cb37⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨623,83045,0xd30f21e889744d8000000000000000000000000000000000000cfdfd714500fd77000000000000000000000000000000000000c962671a5934ff700d970e749a784fa600d52de864b87f8cf00d9179c18bb714d000d3bd31db0a5b0e800d77a67f6a83cb1200d3131a8e4c6bbc600d5afdd807cc3dc000d1043a70fdeca8900d347d0f40edeefb00cb8e5530ba81ba000c9b6daee79aeea700c11371609e9f4fc000000000000000000000000000000000000d311411637f5ba1000000000000000000000000000000000000cfe41ff14ef968a000000000000000000000000000000000000c9681034af8f4c700d7f929fa099a19b00d530049462454f100d780c739386271f00d3c06df6406144d00d7055826bc06c2b00d3153def7912d2d00d52c21cf3403cd400d10671ff4da009d00d1cb04320617fce00cb922b8b27c2c3400c934f7327fa3f5900c10e97ae00418fc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨696,87310,0xd58489b77fee3d300d1ca2a98ee3cac100d51850166889b4600d13e32391bb750500d36273351878b1f00cf67f60bb0aaa1600d170aac24b089af00cd25f19142cb52b00cdd8ec6fdaa9a4700c71507cbc6d895c00c521a809a74214000bb7fa2b7547570d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨581,91256,0xcb7f9b4a57ca1ee00cb8c581e044e67200cb94b5bc2cff96d00c7bae26d4efac7100c90701f84f7b81500c91eb0ed86409a140bf5d26bbb7010d700c1de91ef391c90500c3450ab1392159400d37e4273a5e398500cf2d56d7d05343000d304c2aaf4bb11b00cd8b6def9c5f35e00d131d4c5a68043700cb9a68ce0ff6d3c00cf1c9eeff2594aa00c92db84373b3d4800cb282431977c02400c379868e01fcea000c1563cd45060ff400b7e6bfedc8edfd100cb82e175a2e117200cb8f9e494f655f500cb97fbe778168f100c7c0a8437e3091400c909e4e3671666600c92193d89ddb7f240bf793151bd3343200c1e7d68bff62de500c349acff9c4480400d3741a6cf8a637000cf2f692f9585c3c00d1ff061b19e9e8300cd8e3cbe9a5132b00d12d69e7bf5e48a00cb9daef95b0dcbe00cf1be43150ad3c800c9309b2e8b4eb9900cb311c38a3c096200c37e28dc652011000c15b41cc2e411d500b7f3b47806873be⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,94437,0xc7a46613e81b27a00c7b220fd92537b00000000000000000000c3ecf42f473e36200c523f513f82aead0000000000000000000bd03ed6a33aecb600bf2bb1201a8638200cfc63792c6148ea00cb610ab8ba4b18a00cf2b2df17c635d000c9be64ef5f8b7cf00cd51f009829718c00c7bbb2498bc2ab600cb34770f5841ecd00c5425744901608800c75f53fa27f69b600bfb98e7d11bb20800bd9a87149fd5f3200b51e99200ed26550000000000000000000c7abdf7ae88248200c7b9adc684b975f0000000000000000000c3f946393c4600100c52a59563e67e5b0000000000000000000bd1db815faa660400bf375b5f2d730d200cfbb3974e9a764500cb66315b1c84b9500cf25f077afcfd6e00c9c53a66412c21900cd4dbf723ec725b00c7c34c47086c73500cb339410c472b1800c548e11e30ab21400c764ee1e80482fa00bfc6185d420283600bd9fd3c0966fbe600b52af4274d02f14⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨666,96044,0xc3d29e04748ea86000000000000000000000000000000000000c12ae4160153525000000000000000000000000000000000000b99c408e228374700cbfad1d1fe9839700c787264188bc06d00cb48b83b2dbc9bc00c5e73a4986aab2700c96eb8dc969f79600c3deb1dd5b44be000c74e8400f10d0c100c1581528958c1b800c387d000a367df200bba62032656110700b9c9e278bbb311800b1130cd64b2f817000000000000000000000000000000000000c3e9003c2436fd4000000000000000000000000000000000000c13e3036454e464000000000000000000000000000000000000b9eaa7283c857dd00cfb2005c8abbea700c796c2cdcec58ce00cf197d82ed125ab00c5fb9597b8371b600cd3a085d251b5fe00c3f539ed5c8a4f100cb1e7419ae6ae4200c16bdc0b2b8d54800c74f84a60bed9a900bbce5e524c57e6c00bd8818e6d2fb3f100b149a31540ab2c3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1569,96754,0xcbd7fa326656aac00c3c5822e467361f00cb2fd04e9e0cb6500c31977c8cd2382f00c94f83f1c26751800c113b1680b50c7c00c72c0972a3c65c500bd8124ad23c77de00c34bfadce4aa5c400b79402aa065f7c000b9745b70fde57cd00ad3e67dde743f81⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨921,117287,0xbf06980cdfdbbae00bf113ed8b765b6000bf183dba745462b00b9e3539b052405e00bb1f7f34a03d9f300bb399cbd084410640b17a4599f59838800b3ca452f7a448d400b5364314820953f00c92c631acfc22ac00c3668953414c16b00c73ed29078e29aa00c16ba9f4b33d14900c51e991a164c27c00bf1d01d81756c5700c19dcd0614d1dfd00bb4a2f2347be29c00bd652f29510260f00b567e9913632e6700b385f3c43d64b8700a98044373833d23⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,114584,0xbb0c185bd84245900bb163b26f637cfb0000000000000000000b70922c90599ce100b73b15a863591ed0000000000000000000adf2c254713279c00b1165cf5787428400c51eb0f9bccdfa500bf523cf595188a800c3375aa931beafe00bd5fa20f3f9c74c00c1208b0c1d34af700bb1d50a25ccee8700bdb618282d61c7a00b75c75c2d7a76fd00b9aab5f6a8523b700b19d173aa82b27100af979e43ae480f400a5a1f776a25c3ed⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,112908,0xb72079d28cce0c8000000000000000000000000000000000000b33d068593e480d000000000000000000000000000000000000ab7435f74c59f6a00c11d2c77cbb19f300bb502ebf22e990f00bf3ad7097880b8d00b9641be74458fd500bd2a9064089ed2c00b728b9e17607f0e00b9d2662ad4bad9700b36e5fda345281f00b5d7051b7afbe4100ad7eff20aaadcf000abb7f1d3de7208b00a181b00bf06a3dc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,112106,0xbd279a9065ada7500b75acf1479780c600bb4874a174623cf00b571b4422e6449e00b938b8503a0ad9200b33425fe1e368d600b5e2c4f2fa5a20500af686d58c10fe2500b1cad6673d2133b00a914fc3e42c28ff00a79d0baec817dfa009d203eda6df787a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,112794,0xaf1eb94be91968e00af29a0c2c5abf0a00af30ca1d5fa272c00ab084a95ce69d2500ab3b420b51390cb00ab584c4ef09247b40a14f3f0ffce274300a3d4a36f36dda6900a5400fddb2e2a0700b9375b7bf6e754800b3693771130d2e700b7568fe7014183400b17c139dbdc421300b53f7b12e71829900af35ab2a9e8d33800b1d854c47cfd37300ab6ab9d3681b33700ad8ffa7c14f041200a574898a2d710ce00a36ba0d3ba77991009974c0dcf3052e3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,113709,0xab28d28299cf98400ab339cd274078fb0000000000000000000a71e840cb7a717e00a755b3e8173a0cb00000000000000000009def392f065c9ab00a11f6cd3e173ef500b5425af0ea9dd5d00af71c811ea9ba2e00b360471a396000c00ad82d6761b05f2b00b14814eb3d92d4c00ab3b2584309fc9c00adef12ee6677c4300a77a971bddc897200a9d3fcdbe694d1a00a1ac5683872c632009fafb1505b836b90095af65d03d83006⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨297,113868,0xa73f3d1ff8f46dd000000000000000000000000000000000000a354bf70ce1f9930000000000000000000000000000000000009b7dd274137f1b300b14e574df9f3e2500ab7cc8ea97dc47800af6d930853cd3db00a98f41419b6e27900ad569228b7e467f00a7483397a7d795d00ab0688ad2c7b98e00a38af1f8d4bf0ae00a70166385220873009d8edb7b5e777d7009bdfdefe96be358009195cdd96fd3b7f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨320,113950,0xad5f66398ed5ef900a78d465602f3da900ab7fd8510ca460d00a5a018ab95d93c200a966a1ee3262e4b00a353e824ea3dc2a00a70eb3251e488b2009f834b04bc10ce200a1f59e4ff58aaab009920fd11ee817e60097c98fbb496f984008d3350156b9f529⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨271,114969,0x9f3bccf474b2a2f009f47d41cfc2364b009f4fba6a94d403d009b1d13ddf30afac009b53d7df1ded97c009b730c47648150c40917185aa8c27d470093f2fb357c0ddcc009552f2f7f3dab6600a972cde53fd2d2b00a39e7c189e2980e00a79024900cc54ef00a1ab9994ed8907200a56da76c11b6b6e009f551c32a97e02300a3087ed58180b51009b86d96f8b0dd49009db65d465dedb78009589b2cb4336a2300939c42af420e27500899f9bc5de14ccc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨222,115903,0x9b473c2a9da063c009b53205d4ee2eff00000000000000000009736cc5d8d69de40097722f97d17141e00000000000000000008f166cc4fb084c7009137508bc7ab7d000a57ed5dece9a731009fa7b3906a8d99800a39a78bc0bd808d009db2cf60246b1f600a176f765e48220b009b5b6dec8ad30ec009f158fe1200067b009799e0d451881ba009b020825948a0d60091cb479d1dd87d6008ff324c87ca1c260085e8bb0d5471521⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨247,115934,0x976104d6700a1ba00000000000000000000000000000000000093744caac3bfc670000000000000000000000000000000000008bb0e4813a53c5200a18bf34f72dbd4a009bb3d7855ef87e5009fa955812a25d0c0099c0fac2c03e20f009d87b733e30a02900976ae5f1cc757d0009b27699f3f5dcaa0093aebf80f1e703300971e57721dc9bb2008db4de33e047b1c008d17b25edd789fd0081d328d12021700⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115834,0x9d9f99cfb5946570097c6f1631dca18d009bbec7a469433920095d510930f3987000999b3b3a8f23173009379dffcbed6cc90097328a5c78c7649008fab201d726a07d00931abcc700191a2008948d6263cb0744008903abe61d09ef7007d5d2fc4f6c8413⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116418,0x8f5c7e96150660f008f694bbbcf4e4b9008f71d6bcae6b0db008b3a918aeb826bf008b74d2cb92721d1008b95c190a73db8600812967f7e975f7e008507d05bc70bed1008566bce40b8ae990099ac714c988aa290093d341d4299e0b50097c80a4134247fc0091db79b26f4341600959bba035140419008f777f0a0843246009326aa6b10fcac8008baa73e4dd566ad008de585532570fac0085a2f164480f54b0083025994f370bb90073970a9b129b48f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117010,0x8b58243a549b99c008b64e4509485cfc0000000000000000000873b94f15ea82eb00877b44db99ef11700000000000000000007bcf4c0b03a0fb800810905536db81f40095a4d2ac9a73252008fc959cd2a2e7380093bdf0fb7f9468f008dcfb6abc084e1700919265e83f4044a008b6dad4efa99fcf008f2506a663ea0430087a5285b49573f8008b0646960895cfa0081a71d5675ab62b007953aa8346e4c49006b389b4637f990d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117038,0x875bc17167892900000000000000000000000000000000000008354278c4f8150800000000000000000000000000000000000077c96c67acd915000919b1df0e56c2e1008bbebd3670e5daa008fb3dc62a0aab6d0089c579654db692d008d8a2e2d2fc1bee008765fa7423cc8b5008b1ffa76b512801008391bb160f31f960087015411932628f007d345d07c6a3349006f47d15bb8b234b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117340,0x8d9071eab752f420087b2a8fca547aaa008ba68cfc032e6710085b64dd65ce971000897937f34202a370083522a73a5e0361008708fcbe07be0bb007f5340cdd252e1a00819d7c85ff3ab81007509cdfe48ab99c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119148,0x7f0380f1fc6d1e7007f132393fe4e4d8007f1bfde1bd86eaf007943ed3ea6247240079b783d12d1629d0079f06bcf88aecff006b4870786525335006f91a1c8e6a197f007112e9673575cbf00897bfcac76530bf008399bbe27043e2600878821d699ce8a70081915e8ea0fa3f300854dba931c7dddb007f2206185ca1ab90081a7149d5befbfc007b0a2f9567291e9007bca90e8a6262fa00713eb77710378960000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121895,0x79adf57322fa0130079c75fc5b1dc61a000000000000000000073db1bc630478fe0075564371be68564000000000000000000065eec9f32216cd0006b9e267ccd5519f00855284f2b446cb2007f6965cf685edaa008354707de882656007d57a871cc0fdd2008117b13a53a17030079d83210d533728007d570f31312f639007596b3e8e7ad6ac00778d6cd12d9bccd006d48a691ddd03e60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124265,0x75624e865c521ac0000000000000000000000000000000000006fa03638c0196f500000000000000000000000000000000000061fe35f85dc57c800811da83a5891fb6007b2e600bc6833ec007f1961d5b0918be007918f034cdc9369007bc24553010d6960075740d45f2d2f1400790d879f3ab43bd00712880e6a0383e700734b67eb61b93ab0067ef1b7326b08710000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126291,0x7bcdc2e513ca16c0075e5439f5299a720079be98e86ee7e780073b95ecbf69aabd00775bb8c4dfb99c50071185eea47ee6c800738ed77fb42172d006b76ac5f3625536006ddf19becb43a21005f30f9005b4df560000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 30344409959824196975238428830985031396923705590885069335680963

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
