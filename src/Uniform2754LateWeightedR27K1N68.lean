import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,68,27⟩
def factors := Factors.ofNum 4261 5115 4417

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3414a05c20924700d3414a05c20924700d3414a05c20924700d5414a05c20924700d5414a05c20924700d5414a05c20924700d7414a05c20924700d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨45,65538,0xd5d4b54ecb9405c00d5d573b240001f50000000000000000000d72f6e9962e956f00d73202a567e01010000000000000000000d752298376e3c4800d765f958f3aa07800d910f6c86fe533d00d5094141b11f6c500d96c5a3654bfa9700d562350be87c25700d9e5dd71905ee4b00d5d5f5681d3642700db432cd35bceccc00d733a57cfd7de4200dba654c3f42b97700d772195a1fc397a00dbc58fc14e5cedf00d310b0831a103ef0000000000000000000d71fcd847da3d6400d7204464e6dd3560000000000000000000d774592f8befa6a00d77791704e6280f0000000000000000000d79d653e73c292e00d7b622d85d0368c00d573e4b01609c1100d545f3ce45a6a0d00d5f05c06b617a1100d5b328725ac5ae100d74aceb1bb5887300d72095624cb47ae00d7b77d97b239f1700d7799c7ae60908d00d91d48e6a09d65d00d7c5470fd3c594f00d91f09c82eedbfb00d32462522a360c9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,65538,0xd739124c018bea8000000000000000000000000000000000000d71a0c659629dd8000000000000000000000000000000000000d51de3f20cc49f900db35a479f0295b100d71cb11d6d2e83e00db50f5e64ee233600d733dbed81ce21b00db60e0899b00dd800d73a080d728073100db57a759fa09ceb00d71e5ecf02edba300db11fcff0f6582d00d548f0b9e4c8a8d00d74bf26db53b25900cf97b36087eb052000000000000000000000000000000000000d7806d5ea36547d000000000000000000000000000000000000d759e1c8e29118f000000000000000000000000000000000000d55ae9c3f0fb64400d7aaeb8beb41e1200d75dda8762148ba00d7d13247303ee2400d77a3d931aa072100d7e7e6b2a9057f500d781a043a423a6000d7dc3b408999bf800d75f4772e993efa00d77af1f8d3745ac00d590ac49c08cee900d3b541e4ca1813900cfe39d3aa7817e4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨164,68778,0xd7c8debc11269fe00d7642cdb169fb5e00d7aa36f660e56c000d74694895611e2400d773947148c40ec00d70e27651fa53a700d72303c7242e60c00d57a21fa5ce379d00d5618db2db9fcfc00d33f761ee5d9e5300d1285978a3f99f900cbb360c65fc5b19⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨348,75666,0xd50a9df433eb81f00d50f6597d517f8600d512893e8affc0c00d31620aab5ebc2800d330dcde125d6e700d34018998033a5800cd0d924719fb6fb00cf3cfd6ab985e2f00cf9fe1a6c663f9400db13173dc56e0b700d5d21276e15d9ef00d9cd9fab0295ce600d57f6383d85e68900d9636b3604be99600d514acc4392f1b300d7e05399e1629c000d349c33ad3bcf1a00d5e1eeef0df77d700cfdc6765d0edc5100cfd81fab2a1a53800c73bc0fec0980ed00d508b6825d11f2900d50d7e25fe3e69000d510a1ccb42631600d31397107d2c5fd00d32e5343d99e0bc00d33d8eff477442e00cd0386b83042bca00cf37f7a344a989700cf9adbdf51879fb00d7816b46225555800d5cf18f2e04c12700d74493e8290097c00d57ce87dd537f7100d5f53b4938c104100d512c55262558bd00d5542a1c7f882b300d34739a09afd8f100d3565589d1b814900cfd7619e5c116b900cd392c83099a0be00c729c76f8ad4fac⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,80579,0xd1d2fa67919266700d1daf793ac228c90000000000000000000cfc300ec46cf03500cfeb22b5f2409bf0000000000000000000c9b743f17b2fc2500cbb060ed3a34e1c00d91d0f76c4f758b00d3d7daee33ffe2700d7c030da22e43e300d36a8a94608601300d74037afa02b07300d1e07d6e877030b00d58e32b6bd2877500d102ca758a347fb00d3666c6a50dfa8200cd2ddb0499daf0500cbbc8bcdb760eb400c38cf0b4a2414090000000000000000000d1cb5ceafee0dad00d1d34ed16fa27ae0000000000000000000cfb8fc8b5d86abf00cfe0ea40d3ae4db0000000000000000000c9913200c99edbd00cb9bcbea2c6ba6f00d5911f2391086d700d3d177c5f1c593600d53ca59c9b1b6e300d3656148bf84e2300d3c5c3f63e12dd900d1d8ccfe4f44ac900d31b6b9e495d01700cffb3b69d1af42d00d100158d074b5cb00cd23175251df6c000c9331460d9b0c9900c3447e858be223a⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,84116,0xcf6f6560846e5bf000000000000000000000000000000000000cd51d3fbde135c3000000000000000000000000000000000000c780352f0e8c97800d5f829eb3ca0ae500d19a969ba289ea300d57ad701f64740a00d12c92cd68e928800d3ffb4e583a7aed00cf74a94fa770df700d327e6b7ed38cd800cd6bb4d8d0817ef00cfdb71cd4e0332f00c94cd2c848f92df00c9177abe7b34abc00bfa4f265544cc27000000000000000000000000000000000000cf64788bfab65ea000000000000000000000000000000000000cd43e34bff2bdde000000000000000000000000000000000000c750b59d704f92e00d363c22763c14a400d1911ef77d1e1ea00d30c9118321608500d125067faa73ab500d16bf10a2337bb700cf69aae2955424200cfa7340d00ab97a00cd5d703c587bdc900cd55ec544f0fc4f00c9326846bbcdcd200c584ae3e1f74f1e00bf4c7eb8f7ea6a3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨417,87200,0xd118daaa6e731b300cf335876dd4f12900cf984492a4eec8100cdad713c764947b00cf06d1423d9584b00cbef1bfb79ed9c500cd1c65ca4419d5300c9aa5ba9bfc113500c996d492f8ad4a300c511ccfe3e6e40100c1cbcd32b2a5f9000bb2319634890034⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨283,90266,0xc9229469139625800c92b56f75749dd800c93117d0088d32e00c57c4e261a3bf4d00c5b8984e835999600c5daf27ab19593c86bdd2f06b97b757200c10859c254e5cfa00c15d1b8a9df02c100d10e4304d84b9cf00cbabda8f6625b4900cf7657bd982d61b00cb1df7927f4b37900cdc395b0e89ff8900c9350340c8443c900cbbc280e2edaada00c5f0bef2230599e00c90defc4b21e72000c190fac3cdf656000c10205d9ee9817f00b7b9fa0f1ee002600c9234cebf83639400c92c0f7a3be9f1400c931d052ed2d46a00c57da45b404d0b200c5b9ee83a96aafb00c5dc48afd7a6aa086bddb1aa19433ac800c109b5501e9caa300c15e771867a706b00cf592834f1ed1a900cbacc13891f444a00cde0fd3e3e87bbd00cb1e93ab44bd1af00cd2395265cfe3c400c935bbc3ace450500cb21a46a07a1f2300c5f215274916b0300c767cf023cc900700c192565197ad30a00bf54b2e2f4c72b300b7be38f7583eb74⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨380,92555,0xc565cd54fdfcadf00c56fdd11819e74a0000000000000000000c1e9ca4fe0e14f900c3183fa700294920000000000000000000bb9acd1b940bf3500bd771030d2f161f00cd5bdb2f57773b900c9108e331579f3f00cbd63e8baa9e42600c7635e4614ba7f500cb154af5843d0f100c576dd750d066be00c9102bd2ca9157500c32fc997bf944c900c5677f1bac0864700bf044333855fe9900bd781e6110edc4100b535b5c8fdafce20000000000000000000c56f35845f1737a00c579498530654860000000000000000000c1fa923feac2f8300c320b156b17d21e0000000000000000000bbb57195b91cab700bd89639905acd0b00cf87203b030078800c916e1c4e4d4a5300cf085e71ad0fb0f00c76bac2ffafecb200cd37c9007e6807500c5804cd0e9a00a800cb3206c64af3db900c33843fbd2b367600c79436d345368f900bf0d8da9cc65af500bfa6e76873e0d7800b52f6be2e99edbb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨799,93388,0xc1c1bf0f95cd02f000000000000000000000000000000000000bf4e8a41505c2ac000000000000000000000000000000000000b964764dfa23dcd00c9ae826567c176300c550107fc0e40c200c920f2fe82edc1d00c3b39cfd86a932400c753e58d1c766b000c1cb615bd48776a00c54ff61c8f279d000bf7461741a09eae00c1c5257a3a2aea200bb254ddf86527b600b9dd630befa100900b149ab473cd6b37000000000000000000000000000000000000c1da71a5c7640ed000000000000000000000000000000000000bf66e62f209b59f000000000000000000000000000000000000b99da0dc46b0ead00cbe40f6db4e16ee00c55f9ae30ed7b2900cb44e4385b8705000c3c8a2a9cd5621500c97e2d22e1f8c5e00c1e43b94bb3028300c779c061ac9632500bf8d3481554b34100c3fd835ba65730b00bb45f7566ba80b200bd0c626af9dbd7c00b1aeac4532dfe08⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨883,93603,0xc928c2527e1299500c1ba6fa050e334a00c78d63a295ce73500c11f719cd77f91800c5d17970e458c0b00bf309587dc355f100c3c6421d882fa3b00bbe91d9333eff6e00c125c61e09298ea00b76b0b01bf7ca5300b9265bf64913a5400ade039a68585484⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨534,98686,0xbb90eb75bed2d1000bb9d0db199b65cb00bba505c77e57e6800b90297590707e9300b92803f4c5fb24000b93d56db291ed0400b1838b0a2e35bef00b3810c8569af28f00b3f5f564c703d8800c3fad948e0b425e00bf5c15ca690a2e800c341d7e4311ab1b00bdaacebf5cd9f2f00c165a6c6892637a00bbaa73ad0601ab500bf4b1e69e7cda7e00b94adee0d5776c700bb98285a052610e00b51ec10e6de4cc100b3cc26c131166bd00ab68100730b90ab⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨326,99603,0xb902e4310c3158700b909d76831b49d20000000000000000000b561df34e93520600b58f916d097ac560000000000000000000af3630644d4afb600b112d0aba9382d200c14804e304824c600bbbb0f04ac1263f00bf9d86b12201db800bb0e1ad276973ec00bdcb5f721ea091a00b90ead95cdbd77200bbb12d15ebc542c00b5adefcfe3cccad00b91e1b42f232ef900b1790f98c402db600b13811ccc9a79b300a7c3ad97f7b16c2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨378,99722,0xb5578ce55256e75000000000000000000000000000000000000b1f643f41d3bfa3000000000000000000000000000000000000ad0b8e3b97a828b00bda9136c3856d7600b91caef23c6e91000bd0c09c2a53fc6700b75bb1f59c3b4df00bb2af10250d27ab00b55e63d98a3045900b91b9b7a3478a0b00b31489ac632a92f00b5763009321b3a300adafdec9d3741ad00ad8c697f1b61f2c00a5049a40f004ba4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨451,100048,0xbb173dd68946b0000b5722515e78bcc600b95ea0666ab5bab00b3c1c0a69f9dd3e00b783c779b9f87a400b1bfa63995b377300b567fed72e5644400af513591bd904bd00b1c05486652951f00a9c03eacee894a400a9d177f9b9e73f300a11097b842acaad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨316,101271,0xaf05328077ce20c00af0d1e176f20da200af1251c124cfc7000ab42f6ce388be8d00ab72a5c70b4dd7b00ab8dd124c35410f86a3bd552161e7b6500a5c57f3c9bfcb5500a728208f7a7fa7e00b76f495b3087feb00b1df37e9fc670dc00b5c6570496ba14000b11e21da37ddf4700b3eb2fa374b71f700af15dd01ebad3c000b1b83f98879227000ab9f0ec4ff187a800af0263324a02a6e00a7529667a35b4e900a7188e8b1903464009d9cd0aabb23c8b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨292,102240,0xab4db46cb7e376d00ab56c435da0fe150000000000000000000a7b67542358f64700a7f028a033d24850000000000000000000a17825666efb86400a349db9f29de73000b3d5afb37c7fa5b00af2ee4b5e2c27a200b320413c3305adb00ad67503ae86759900b137094088cf60c00ab5d129f206f9e800af1bc37e9e857ef00a90b42afdbfe42c00ab683b59357044000a3c2e15feafa8cf00a38860bf8417842009b11e087f3bedb3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,102375,0xa7b780b2bffdf0e000000000000000000000000000000000000a5376c974de4c070000000000000000000000000000000000009f4a656d353048900b12d24b6e71f59800ab8175bcd5859b000af71cd1be41d43e00a9ca267fcaaca0a00ad90ff77644bd9700a7c05c218ae29c400ab716a2a43c8c6900a5574a46745759300a7d98ade26ca86a00a106e93d8d360f7009ffc860aeb19b2a0097431b0b9f21765⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102571,0xad87df0ff24440200a7f0fa9535cb31600abdff6cc4206f2c00a72676745875bb500ab02d504386b77200a51dc4dd9da2fa400a7d51e6ca6c34a500a1a4d38feaba54500a51ea28c0f03308009d17620c73fded4009d2ea8b6348a80500933fbf8dc66af79⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103266,0xa1517b6decb6ad600a15b29c80b3495f00a1619fb57f078fb009da3fa1fdea7049009ddd5f719b50d7b009dfdd1e17c8bc1600971e0510362e80e00992ffaa855f7ea2009980a0a5e4f30b600a9f88c11a8b86cc00a53f13170dfb7b100a9322b44fa94b3c00a375d86e4ff468700a7455f589f4135900a165e6fdd91862a00a51f81f80d60895009f091b094bcea1d00a150c2009627f510099b3c745c847e5b00995939ce8bdfeff008fe401adf2cc6a2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103521,0x9d9ec67fce00313009daa123623ce8b300000000000000000009b0cbb037c9af4d009b304d03c7ac5a10000000000000000000936c60e8e13f84700957cf2861d9caae00a7325310ebd0cdc00a182687a51a2dbf00a572c9b9273db5f009fc412349666c0c00a38ae76771cb74c009db1cf4ce3f78c100a163a005ee4354d009b4792d09a66139009dbb9986166c3a7009708dcac59c0e3e0095411f494063d1d00890773722c30b75⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103373,0x99f15207a536149000000000000000000000000000000000000974e40d407da69c0000000000000000000000000000000000008f982f6c7e5407800a36690f9c176e64009dc40c9464e9d3400a1b2b7d0628a2f2009d090502ac1cb7d009fcfbcd2119ea250099fc0119e7266c2009da0afb86d5156c00977513a19fd05a20099f58a814fa678e0091d414342929849008d77dc794b1fb12008182494106216fe⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103820,0x9fa0e8b832206a7009b064f1b68d975a009df559373201aab0099303ca873ada3f009d0639860bc133600971ad46e651939d0099c09d08326c9ce00937639581466e3b0095d3415dde70cf9008be119de1176fc3008566a4913631b6400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105856,0x9301cc9c6b4977200930ee045214b18f00931647b9b671d0d008dc01279d7ab1d1008f1fc9a682805d1008f3f2c7ed7b79770083293bf90750c3200876b790d644a7c00087f195ac08dc2a6009bd227b19800992009722ebbcb2f4a72009b10e857e23dfb30095466a6303d945800990f5169847083a00931b5340138ad9d0095a57dc6074923e008f530086043593b009157f59e2898c320089206f72c436a5c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108603,0x8df29a581771023008f04fe5808ea12d000000000000000000089a7e4c5e851917008b117e1d71fb16d00000000000000000007dbfc766538279b008376cd4699ccbc60097e2deb3e033da800932a193a4225a75009712d591396c0170091441d5e212d72d009507d2bc8ddb348008f0cc0ba841158500918fba682a9b4b0008b376e40e4e043e008d61b86c2435e5f0085296ceea8e0af50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110515,0x89e3a53664c205800000000000000000000000000000000000085c22015ec01e9c00000000000000000000000000000000000079cdbc5173541050093d8b95210e26b5008f21a8b2183d73300930866d8678ee23008d353a04447e281008ff27521e7ff77e0089f5cddf6059c4b008d75e193186a7bc008718d75650b2f49008954ed1a62788e2007fc011280d042680000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111795,0x8fbf3d1a728a4e5008b10ae66f1fb9d4008dede7049ff940200891ee4f913f8d02008bc8ac66e88a8760085c486a44fddea200894a15837860c120081c2b0da11642cf008510153e15d725b007713ff463bb1f2a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 43524851914977129320367081860802473227100527921674429284781116390

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
