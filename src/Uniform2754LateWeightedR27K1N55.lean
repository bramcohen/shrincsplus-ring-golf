import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,27⟩
def factors := Factors.ofNum 4294 5322 4478

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34e4a9da399cda00d34e4a9da399cda00d34e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d54e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨64,65538,0xd5ccda56966a6cf00d5cd98ba0ad68680000000000000000000d729e8a5c02b94100d72c7cb1c5224d30000000000000000000d749a1a032481a200d75d7175af0e5d300d90c825cc2f5f1e00d504f08629d2ede00d96662895863f9700d55c6bb59e04bc700d9ddc4f2ba6a1b600d5ce1a6fe80ca9b00db3d7e17978ceeb00d72e1f895ac021500db9d97467b79d3200d7699176db27ed600dbb52c28643fd3e00d1a06c52bf603bb0000000000000000000d7275b50bf544df00d727d700bbe6c850000000000000000000d77d9659121224e00d780eff530053730000000000000000000d7a4d6303926b2f00d7be941afc65cde00d57ca0c560cd34100d54eac345ff499000d5fbfcf55e584ed00d5bec3dd2abc0f900d7527515334428a00d7282b45322d04100d7c138c665f64db00d783102a8ccb68e00d922a2bc257751000d7ce5530825284b00d91f0a0936a84d900d1cc08377c6a34c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨82,65538,0xd72b1ee2f1948a5000000000000000000000000000000000000d709eeef38fed76000000000000000000000000000000000000d3f44ac040aa50c00db2a5cb30ca7a8800d71235cb8a5f09e00db43f22d1f30bab00d727c12099b46f000db51c878c8ef90400d72c10ae8b2e59000db45f1e49a1107a00d70e2f5cf93b4ea00d9f9bf8a44eabb900d52464509eb8ad400d5e36ad4c9d1b7a00cf0921e87ef4a79000000000000000000000000000000000000d77f5c99faef3a2000000000000000000000000000000000000d7546c321dde8ce000000000000000000000000000000000000d53d0655bfafef900d7ac0e015a4b99a00d75fb430835fdd700d7d166a8ebb275300d77b3f82475c6bd00d7e60e47402ac0b00d78096c52562b2500d7d630922bb215700d759f268b7c51d500d76c33bb1c4802e00d573ea5cf9e7fe100d34ad1b2b4e658c00cf4818b0e7915a9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨200,69159,0xd7bd44330b55e7200d75ae5de3567bba00d79c3f0b042c3b200d73b432f30b559400d762dd8c984d28800d70092ed217b25c00d70f8996cea861d00d55b2ce92b3603300d5388dd02f9779500d3080614296bb5100cf86ed3d0b07b4c00c9f079f7cdb55ac⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨326,76500,0xd3d96000bc7ce8600d3e2744340e17c000d3e86ac52473cea00d1d1e900a7b532e00d3018060025069d00d30f7cd72fb87ea00cb61ef3c3f1412600cdde235d777a89200cf40ccab882130c00db0044e9e2aa48200d5b071dafcdafdf00d9a837895c975b600d55e463ebc0a99a00d93fed49e054ee700d3ec7ac4f385e8400d7a23d7c1f7c46a00d3185ce0281682300d58981dbd32703000cf72d1b6681669600cf17b8760515d9b00c57b62d94c70be600d3d6c99fa7abb5600d3dfdde22c1049000d3e5d4640fa29bb00d1ce938aeb06ef600d1ffab4a47f290300d30dd21c51615ce00cb55a97a6344deb00cdd8007c8992ef400cf3dbb3b112d63d00d775dd381e50be900d5ae5c9f4c9b41400d736ae853e6742100d55c8e9125308b500d5d620b484fb51800d3e9e463deb4b5300d534df3fbe9d4fb00d316b22549bf60700d3241633a013d7600cf6fc045f1229c700cb8531b8828fe1000c56a6f7ff5bd024⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨455,81716,0xd1846e3f06b5cad00d18ba2c573be5460000000000000000000cf62e0fb698e16c00cf85ede290aecd40000000000000000000c917f1a703da20c00cb34bde4f82dceb00d7f5381b807cf0700d39c9b2e188352a00d7838905fc64faa00d3373469517516500d70e7c9daf562e900d1909ee5819a11c00d5456f6f848281600cf9d1210017176c00d315aea5b82b80000cbbe05e0f76c2c600cb0d91b02e4e7aa00c1c9d34fc506c300000000000000000000d17f99d108cbd2400d186c6aed2f414c0000000000000000000cf5ccdea6f6044b00cf7fb89b88e62c30000000000000000000c902d819dc591f400cb293f30a7dd3d000d56f4764df4400800d3985f368a3db8800d51d3e9ed49d5d100d333d71ac36db6600d38f6fc5fba077300d18bbd971c1e30c00d1e30386bebfd5900cf96c7136dc30ab00cf9e3431ec85aa800cbb1f31cb0c6bb700c78aa4d37e4435500c185203f98d5b0f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨469,85304,0xcf20ab81311581c000000000000000000000000000000000000cbf9680593f071d000000000000000000000000000000000000c5da95e9005eb2b00d5a1a26b6b1899400d15235aff530bec00d534b2be8ab5cda00cfe6425b11d205600d397b94db12911600cf25292f6f3dbf500d1c953e49308ad800cd124ff2349a36900cf5d24eef0808b700c7c61908c62f94000c743a8d1464f3a800bdc69f909effe42000000000000000000000000000000000000cf1a327ad93f1e4000000000000000000000000000000000000cbe99b4584c105c000000000000000000000000000000000000c5a8e4751273abb00d332f0288d0024600d14c513a8719e7900d1c7fb52621d77100cfdd0b8150f2ecd00d12e2b19dcb42cf00cf1ea4e6415f14a00cf54e9eebfb892000cd0a35bc013187400cd060b38ee7e1d400c7aa323996ebc0d00c3de3c0f73e42e000bd76b41eaa7fd3d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨468,88338,0xcfca21d7c6d9db200cde3427be0d07cf00cf47d3efff2e6ee00cd4c145dc056f4c00cd9cd5828fad6c500cb74ea8cbd3590200cbb0968f6c10eb600c932f43e44c1a9100c9230f34ad65e5a00c35083012fcab3f00c1019ff26495eb900b920ec8bfac7713⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨322,91453,0xc79c1123dedebd700c7a9435331ab4a500c7b1ee0529a4d8c00c3f6f1cea40730000c526e0a369208ec00c53f9bf40354d1c6cbbf4a9b9865dfc400bf3524e54af66c000bf9d504f9c4b8a300cf95ac05e384cb000cb3f63884e6af3b00cf14a2e1b4a5cce00c9a37c13c28eff700cd461ab6624419400c7b7d59a32f500700cb3537c8b7e8b4100c54f4d941be6d4400c759fc9f4f08acb00bfdd10fdb7da2ed00bf0630f38327ff700b59975afa58f77500c79d1464b76bf3a00c7aa46940a3880700c7b2f14602320ee00c3f8bff43fe62d200c527c7b637100d500c5408306d1445046cbbfea37a22864f300bf36c3bb9db2bd000bf9eef25ef07db400cf091df2239598c00cb400b43b02ed0400cd6be49ac1dd6d600c9a45c1c24fa25200cbaf4a46eaf752e00c7b8d8db0b8236a00c99d75934a42d5600c55034a6e9d652c00c5db1b8fcfdf51700bfdeafd40a967fd00bd63711a9c5d71200b59daff13c29892⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨386,93914,0xc3dccab9a25bcb400c3eb5ae4b5176b50000000000000000000c12de4d171e858800c15f024eb890f320000000000000000000b9aab14cafb516200bb9f342fffff16200cbeeaae3bd3cac700c7813aded0c573e00cb488b6dc35490000c5ec42f25ce933200c9795910d2ebfb800c3f57f71f504e0f00c763baa78da426900c17fc438e79eac100c3b4221a137ab5500bd278196cf8373600bb6f1c61b1d5c3000b312233156b598b0000000000000000000c3e7cfcfb76c86500c3f665f99077f050000000000000000000c13761568af737400c168915a49b25190000000000000000000b9c8d63040f421000bbb26d1e6a7b77600cf1c596b793f68600c788e6fccd637d100cd79b6cba0a027f00c5f63391ed6709100cbb1d235277ceca00c500474e390e06d00c998f786c106c7900c1895f05df5a40100c5f567749a8502700bd314527afc3d4c00bda60d5110c310c00b312a5581baa994⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94936,0xc1198d5e668fb5d000000000000000000000000000000000000bd85fcc6ddaa013000000000000000000000000000000000000b7606b00fc09b8a00c9209672bedc44f00c3bf74df1d4f7b400c77bea574b19c1800c31b9ef874cffdb00c5b250ecfb4430b00c120335f8cf43e600c39c143ac37d0be00bdb89ba0f9d5e0a00c103bedd938783700b93631848372af900b7ad752e7a2142800af1610e2ada3e49000000000000000000000000000000000000c126fe022768bf7000000000000000000000000000000000000bd9f44e0e41245a000000000000000000000000000000000000b797bce0602a24500cb4bc6f6cb0c9c000c3d1340628a87e200c9b4c5d97b870c300c32768eda36551f00c7f350a9729ed4f00c12dbb6d351f60a00c5d9c001cedeb2f00bdd26c93d7c7d1700c32a9e5e1cabbb500b9559d84e94685100b9edbac7fec85cc00af684903386ed50⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨929,95249,0xc77e32c2f44dff500c111dd819b39a7b00c5f5790a0ab117d00bf5b89e2eccd14d00c51d31d9710a68800bd621f579e1cffc00c30aeebb4de3ee000bb0a49a958f9e0500bf41cea0f5d145600b555e109dc4b3cc00b5fda480bce26e500ab690f133f37781⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨519,101053,0xb9b7f619c4753cc00b9c666198c6247b00b9cfe186bd098e800b704cf3ea3dc07e00b72e3156ada3ddd00b745c5b5712a5b96caf4d3334ad155d200b1563d2962782f800b1c52f941a9d3b400c33205ed558ad5600bd9ec0ad9201d1f00c17a3b1c01ff7e800bbed5d15920272d00bf94c4d492d462500b9d65750d550f3f00bd637638789455500b754bc2c3d898b100b98f8bf87b6e4e300b3048b0c097793c00b177f7e1e9a401200a902ed8f6818558⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101948,0xb707f67120fe93700b70fcdb6e48acfb0000000000000000000b34bf6cacb085f300b37c7a9c68fc8e10000000000000000000abf483a53a30c0300adcda798297ad0000bf6efcb3e5cf40800b9e961e7d3dfa1700bdc284156fcc83700b9219ebf78f78e200bbe273c1f00cf0600b7154434724530f00b9b0ec82083850100b39cc80a88266b200b7085f2350d520700af45ac9f5b03f1100add66cab2f5749300a5346baa393d923⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,101987,0xb3471bd8c8369a8000000000000000000000000000000000000afbcac5b9ca1834000000000000000000000000000000000000a9967f73353edde00bbb8d5eaa92293800b723bed207bd86100bb0efb8c8abb78f00b55a614c7013b7100b923f619b68e87100b34e61d948c68e600b708ad41e310d9700aff06480f5cd29d00b345d7f9de2fed400ab5a18201b4330300ab1316a9402320800a149eb10326bd21⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,102176,0xb90d0e8917ec14e00b360d25dfcbdeaf00b749de19df7e20300b1a17d27c8c4b9200b56122e1651675100af8edafd3bee8c100b339ac41748ff1500ad19939a36579b300af6b6a82fb1c60500a74530b22c56d3700a72821e8ccdbcf5009d3826d13689379⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,103338,0xabafefee91e0a3f00abbe0d1882bbdf800abc7521e4fbd3e200a7eedc61ff4cc0300a91f3f42bfdae9a00a935ef21f143c766ca1198c2d56c1e8700a334331b94473d800a398dd54c1011cb00b549adf6799b4c500afa9cc64143e6a400b38e6fa6881342700adef5c20eda1b8400b1a0e0435f9ddf700abcda2d7c4f105400af64b1c87072e5b00a94454998c92fdf00ab80f4d6fea8a9900a3d678ec172bcc000a35066da46b90a10099bad9ce014739b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,104300,0xa9018559c0c7c5400a90935124d3714e0000000000000000000a538e661bbc9f8700a5674c1951cee9c00000000000000000009dcbcbfe7b93950009fa5a80b4eb01d400b1890cd8c0fe74900abf6039a9ddb4e900afd772df65758c400ab2225fcd04fee700adec784bee2186500a90e8fec0afc91c00abad895b8d8a25a00a58632d573bf7a700a7fa4bccb5b38fe00a128aa9663f6876009fbdbcf111eb6ef009718c255fb752fa⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨322,104411,0xa53d551b5502956000000000000000000000000000000000000a1a30ba2ea48f5d0000000000000000000000000000000000009b7bc887e3f7caa00add57c8a8b37daa00a929c328bbac26000ad19cbbac788cd300a759083793835ad00ab280f074599b2500a544716a785008d00a9054c8b51d9eaa00a1d4464c6f20d3000a538e6dc45b7dbe009d3fbd1882b8894009d0b6962c7ec184009335c38e2afcfbc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104545,0xab1c832d811730400a565e9f653240da00a954e406940f57500a39dcc96416269f00a7647d0e3b6cf5b00a1820c085ad208000a5356d21b6183c3009f0a7d5314b0d0100a15f97045daf2c800993287579bb0365009922f71d7e46169008f1425de5336b43⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105249,0x9da6b5ffc41f923009db3ca04e7e268b009dbc8451c744c8a0099e7cf9ad7b131c009b184063b7e17cb009b2ccc770317c44009311e154797bd6d0095398cb1b46423600959208b5c66368c00a755b77970ae15500a1acb50f976937f00a595989b5f37797009fe9cc676fab40500a3a17af6d67428a009dc24bf16d47d4800a1603af80f4d1bb009b39b62aa0d7b08009d7b3f1f52a32fa0095ca27a5a40daf900952fd261b159899008b92e622e0bf55f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105540,0x99e7f6b9d41a3a30099f67b1f66d6cd50000000000000000000972540bc46fbb130097509f1de21afb200000000000000000008f465bdba0d9f660091778c83cc83d5500a38556a6cde0685009de71b7b3e98a1500a1cce00e311d5ab009d15d978488f8bd009fdb97d3838ac6c009b0038c532045d0009d99d8fa6c198ab00976d0a34afcb8470099dbe33c7dd20c300930b9531c85eb4c00910635ae91f19d800834e84e0f873364⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105341,0x9716925e20dfbe0000000000000000000000000000000000000935f730c908559d0000000000000000000000000000000000008b6261c487035ab009faf2c890d7accd009b0d9ee394ccb4a009dff9c64abf2d8b0099349983e1cfec1009d08f123946aeb600971d1a6b59a5efa0099c9c49fd7b400b00938d22d129ef890009703c6f18c1ba47008dc58db964b7b9d0087e38b87fe2009e007b9cb0eabc21786⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105617,0x9bdc4097475f0b100972976a78e7654b009b18ee54d069ab0009551bc1a5117bf100991e6e1db91a9550093300e4b32946e40095d9ba83fd86940008f7ea0e2a43d5270091d44a9a7aad45d00879f71a126bdc08007f7f3a0224d3a9100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107439,0x8f09f73ef7d5c9b008f180624843b145008f1ffbd9804becd0089b4d0380d1d956008b1b970d3995665008b3bae589e7c576007f00ab7e13210d8008339de64921da330083adad8bb62b0a90097fd844ad5ed39100933bf33b55d408500972561f9d5cb1ca00915bf06ea35687500951d0eff1f63db5008f25684d432c1360091acbacdc03f69d008b4ff45f9b6d89e008d46d07fd50bff70083f224c09ec23730000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110034,0x89f14b790decae2008b04ecd588567c80000000000000000000858b636420663ac008703bb0f5595b3a00000000000000000007982ab568d32b6f007f43a6d09b836400093fc59aa18f7235008f3807b734cc9d600931d14817c0d63a008d4d947a252ee4a00910be80fa08fb14008b0d1163d73d438008d896fe49634d68008729f524ccad7910089470bfaf44497b008100d5c534f0f660000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111898,0x85d3390a24a6d9d00000000000000000000000000000000000081986a1979ea4a8000000000000000000000000000000000000758eb8a68b3ecdd008fe0fbfdbaa97ae008b25191c4f9271b008f093555542b2b9008933cb6fe2729ec008be9a21c911b5bb0085e5d2e3600137e0089644aa181da2c0008303969a963de8e008534eb8c57bca03007b82eb076f780ae0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113158,0x8bb85dcc02a7d2900870b0a7b005af2b0089dfa23686736e0008514863bc70a1890087b2bb33a3f71780081a8bda33a89b05008531bd5b825e577007d937a2fa05a770007fe6ffb5f6cf7290071dca982aac93eb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6236486593534173780144420379703108097780350994679990894187731713

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
