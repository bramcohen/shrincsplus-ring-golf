import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,35,27⟩
def factors := Factors.ofNum 5247 9686 5916

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53034380049d1d00d53034380049d1d00d53034380049d1d00d73034380049d1d00d73034380049d1d00d73034380049d1d00d93034380049d1d00d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨497,65538,0xd5c1c2bce9962ec00d5c281205e024860000000000000000000d722370095b13a000d724cb0c9aa7f320000000000000000000d73e1732c07798c00d751e7083d3ddbd00d9061deb18f32ae00d3fd8f82e016dbd00d95ddb1dce9efcf00d55431f965db19b00d9d246d6b82aae500d5c302d63b386b800db358999e15c5d100d7266de43045c7300db91b902516f82400d75e070969576bf00dba01a7cba1d32000cff580a3ae135960000000000000000000d907a146a12a20b00d90811d4bd05e8f0000000000000000000d95408041c5b13a00d957147012798ba0000000000000000000d973d405330219300d98b40d1eef9c4900d7521f9bc67bac100d72adbf1113f02600d7c34416414414100d78ef3324a2c83400d92c953e2f8c68700d9085e839904e2500d98e877b4d2868a00d95903aa593098600db00d2bce38205f00d99996e951ce3e300d9ef3baa4912b7100d1f31cb31cc47f2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,65538,0xd718917b549d5b2000000000000000000000000000000000000d5ea05256c44df1000000000000000000000000000000000000d39b5855734d8c700db1ae727f0a323800d703e874ded6ce800db32489e30c55c800d7176843bd0917c00db3d972651c8ad700d7197daf54a343c00db2ec4b8445168600d5f253e70564b2c00d9c468bb249dde400d3eda946cd88b7400d50e3a3a8a47e8b00cbdd4796be2e674000000000000000000000000000000000000d948e20d284493b000000000000000000000000000000000000d91eefd8deaa38a000000000000000000000000000000000000d5ddeabfec262cc00d97163cd5e6dbb000d930e0ceb41789900d990813325ff27a00d947ab46074db1f00d9a001f4d83835d00d949f954e40b90400d98db22a9db041c00d923d9282288a1800d928d0c0ffde98300d71f9f6a254301000d34fc287324dff400cf0eba4d013ae18⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨495,69665,0xd9731abe262ac7900d920db49440745f00d9543280ba1028d00d90375de08e8e8300d91ff585cc887a200d79d2f6a70a5b6d00d7ab0804117012700d70ab8dfd5bf46400d5c78087f08033400d359eea64df72ff00cf4327a8204657700c95f0169fb724d7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,77620,0xd55d6cafe436fda00d564bc2cb0968f200d5698950640615c00d33cc4ff4ca88e300d3627c565475fb100d377f9d1764eab844cb687527416417000cf1b63a0f3e8bb400cf867995f79effe00db938b8fcb0b52800d752cc099ffa8d500db480e5898c132f00d70cda5fdb1f40600d9e143b46cb154d00d56cceb7f00240600d92c8e1e102c68d00d3859cdc5b7337100d702186ceda41f200cfc80327dc2408500cdbc124f74dbeb200c5481b7e9c3788900d55e300922334be00d5657f85ee92dd500d56a4ca9a20263f00d33db69d3e0c04100d3636df445d971100d378eb6f67b221744cb72ebe4c7fec8600cf1cf54206cf0f200cf880b370a8553e00db0c238b00bae5800d7536d7d9efe31300d9b5e6555493bbe00d70d5e7f4d1177a00d9426da18dbe6cb00d56d92112dfe8e900d795408c354972300d3868e7a4cd6acf00d55ef9f3bc88c4100cfc994c8ef0a5c400cd20cfb17f2a61900c54d604bc43c87f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨583,83246,0xd307f38de91b8c000d30d62d2cfecc3c0000000000000000000cfbedf2be013dd300cff16d45f2813f00000000000000000000c90f7c39de28c7300cb58ef98102ab4a00d96eca05660bf8700d52be3db365f28700d9156ea2ddcdbf800d3b95eb8666cfd900d77759e8643249f00d311265b698653400d5aff1318d9372b00d10971dc595a0df00d3570c4c683f68800cd0397000eacda100c9e0470fa04639b00c16f06766e1831a0000000000000000000d30920f3ea7f1e900d30e927b0c3281d0000000000000000000cfc14afcc77c90f00cff3ec75b623e060000000000000000000c915055ef9dfa9800cb5bb8edb79205b00d7e9cfbef11b41800d52d11f0001446000d7744d1731c1ee400d3bb2ad5c2d7eee00d5f97e8b2389ebb00d312578d97857d900d5248ab7194226000d10ab79996ad54200d1d3dff724e29e200cd052185dab88d000c9495db2b45ab0500c16eec383231567⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨621,86861,0xcf6de4cb19117c7000000000000000000000000000000000000cd2c56062f6f33c000000000000000000000000000000000000c5b8b81b1661c5100d71b95d511bccce00d1c8101acdd25d200d59a542855d85da00d140261e73ab1f300d50729a8e68a70900cf74360be0220f800d31bbc5cf2b2d8200cd49d9d66aca31800cf9659c5f5e529a00c7e1f9e7512c57000c70de54f5e77e2300bd56eb832ecfc07000000000000000000000000000000000000cf70566e3c08dcc000000000000000000000000000000000000cd2e975fb11ab54000000000000000000000000000000000000c5bff7ed2c5755d00d57bd539e550a9400d1cada61c6f4f3b00d5143ea5020fcc000d142299bb5cd5d500d363a7999ceecff00cf76ad5452dc49a00d181e70efb9b8f700cd4c31e8227f43c00cf16abfe7aa633c00c7e624c2576c76e00c5759cfac62d39500bd52611f32c1daf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨676,89726,0xd30884fe65c8eb300cf3b6482f4d2ae600d1733c30ebaa8f800cda95d403b9b02500cfc6c7bf20d2c6700cbd024a1694f1c300cdca13dd819813100c96cc2c112c154700cb1e458bb42835800c35b8da21be604800c16a3731c80397800b7effdfa3799b03⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨556,92717,0xc7e3f4e9f5fe7ff00c7f46181f36c38200c7ff2af6ea05fd300c5154b03cf3a50300c548df59dc9afe000c566430069a7cbb44bbc5641095a0a1200bf2f88efc0984e000bf9b1f5acff66e300cff7cbbd403715900cb8a8efb70d6e2800cf52369bb48096600c9fd25a4cbbd0c500cd85cc27ef8cfea00c9034229cdbec4100cb655797904d02200c578e93d90c780f00c77370139590f2600bfdcf78b3d12f8000bdbf49c7c8a464300b54161fc1e2e2e400c7e8205afa07eb100c7f88cf2f775a3300c901ab33f707b4200c518e84f57ebdb500c54c7ca5654c89100c569e04bf25956f44bbe896daf1718cc00bf3561a9e1bea4b00bfa0f814f11cc4c00cfe24879758aec300cb8d4d1c023f7ed00cf45f0483edcdf700cb0065994b03ead00cd79cc004abb53e00c90557e24fc379900cb5e7390495975300c57c868919790c000c777bbcf2dd3d3a00bfe2d0455e394ea00bdbe315a97571ea00b549c8d2586d7b6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨545,95205,0xc5088c9a4ec162000c511471cda5883c0000000000000000000c137429a7bcdde400c16fe5f37549ec20000000000000000000b95c7fb07c4860a00bb8042cd5e843a700cd23469f0058c7700c7c340d0ada18a400cb7cc1458f71f2a00c71b10bbdb779b300c9aaea76214703e00c5175cad635ad6b00c78417c3155065900c195baa3206370a00c3bbf2ca49049ef00bd196f2c6e272d600bb181123486fb2700b17ee39c7dc29fe0000000000000000000c512d9cb16ef60d00c51ba0a54062dfe0000000000000000000c148c1c12e1469d00c181af4894655450000000000000000044b9bb5248837662100bba2aaff705701700cfea08df9fe55c000c7d19fce77662ec00cf404933db6202100c7246c4969bff2b00cd671da9ce8e14c00c521be9e699051d00cb46755d01f5d8f00c1a7b30ae40e7f500c775718358dbfb200bd2b3058369e5ba00bdd72d550bed6a800b1ba6dc1b156a96⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1216,96349,0xc126d3c7cb2fda6000000000000000000000000000000000000bd7c675ea307bb6000000000000000000000000000000000000b713ff0a9d79c5400c941ae2fae4acf300c3efdbdf1a5c8b300c7a02addb8c82ca00c33413cc28f182300c5cf85f08419dab00c12e766ab31b2f700c3a753fbf29dc9200bdb4e6df338a57700bff36c0ed445a5500b910e5c1563c04b00b73130219930c9200ad75bd727b2956e000000000000000000000000000000000000c13cf7186de9597000000000000000000000000000000000000bda474f5f69adc1000000000000000000000000000000000000b777dd5fd0d7fb700cd0e97ddebc4bd900c506eab580a721400cb5e130ef267a2400c347e038f1b461700c985e8d3099f1f900c144c82ee78d1f700c764190d775dea100bdde0d9733ec9c900c3a41b6d995f75e00b93ff6d7b42285a00bb00b854c334a1a00af0808a8f6c4ede⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1367,96785,0xc926152d7bd051a00c126cd73ba9f89300c77aaead0cae17200bf6f38092bcb44700c5a2d9fd553956000bd6ac93ffd2df8200c3782c63abc0ea800bb03025f7f6e2e300bfa4e6bafaad63600b52e844707c57f300b5f2841d06a886a00a9f46fac0c2bf27⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨793,116327,0xbb58d320447463200bb665150d22736100bb6f2dedbde38cc00b74c2724008188200b78841267a83fa400b7aa7fe3829895444af189e5bb7f117c00b152f3414514b1600b1cae95a292f45300c57ef7c35d4590b00bfc6b36205c98e100c39a638e213a9c700bdd27ab6782f9e300c17699713153bf200bb753784fe1fdf600bf152e9f612e7e000b7c03af2509131a00b9f9de11ecfd24300b30a2a17f8eb33600b12a85276cf4c1200a72e72af7de5177⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,113701,0xb76c67c6d4391b000b77986ddfae0dfe0000000000000000000b379d1d9307ae4d00b3bc8a75e02150b0000000000000000000ab7a78ae934daee00ad9f89f87895c4b00c178d4b4c66a1f600bbbb70f09b762e000bf9d2e589dcb0f800b9d25da419198b400bd8505cbb9b2cf900b782b13dd2db95400bb2eaebd625c9be00b3e915146cabf8600b73453af755267e00af33644edc95c7300ad400960effce1e00a34dc73741aa2b7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨310,112018,0xb394c149492f3f6000000000000000000000000000000000000afce40054cc80ac000000000000000000000000000000000000a91e9fa21861ff500bd83d3dedcf6a4500b7c82ea4afd808b00bbb052267502ad400b5e8ce06ae22cf100b9a03ff3b60a9d700b39fb566351710900b74c34bfc67600800b108afca513966900b35aad1cfcebc5800ab20d07e7a2abad00a9605e19e89c968009f3a313ca633f56⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨333,111288,0xb99f9d52930bde000b3e6a07dcc55bd200b7d1d8f1c7e120600b3060a7ba46decb00b5c167b184b5b4200afbc995a87e623f00b36120fa9c512ee00ad0b6340c70f20a00af584a8250f6bb000a5b08d423f9931400a553d872cddc6b60099f1653e72eb438⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,112088,0xaba9e946707aa3200abb9a4d2972ddde00abc3fa00272370d00a793528472bb8d000a7def161ec309f200a90503e65e61b99449f1a5bccdc556f500a1775f16967c0b500a1fd455a4476eb200b5c3416d468287000b1055049b6eac3900b3f4409c5e0efbc00af156a91d51bd8a00b1d7fb06489708300abcb042483e55a900af62a58447a0e9d00a912afa74bf8dfd00ab35326653851e700a3279bf7c4a015200a13c061df37477e00974c8ea07967832⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,113082,0xa7c385ea408af1f00a7d35fc4068cd640000000000000000000a3c0e6ad26e02b900a509d711a21364100000000000000000009babfb395c67956009dd769df11f8a4d00b1df62e716cb71b00ad12ad6db1d914d00b107b3e692b1d8a00ab219dcb8ab210800adf045a32a005d400a7de6fcd92c709d00ab7c09fee07313a00a5257d7a227a87500a77133d0c6811f5009f5aa002e9f7baa009d8048fb59cb19400938878ad9a85507⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,113264,0xa3f09f26d40dfea000000000000000000000000000000000000a110a7f6b170273000000000000000000000000000000000000994ed20ef945a2000adfccf4fb9bc33300a921aa3dad1789c00ad17fb3f02a06c100a73209a7dc7d72000ab0903a8c90ecc800a3fe0835b0d2a6b00a79c33a564f65b300a139ca4c8cd717600a39ebc8a72744d4009b4ccd4dd9e0e420099b2b857e910fe0008f7a8c361c0d84a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113318,0xab1132f5537aa7000a5350e2aebf5f9500a92c710fdd1717e00a346425c84839b700a71ba3ad2aa4e1b00a10e4fd80d2fb8d00a3b2ec24dfaad69009d3c2c1aa565c8e009f9eace6c26e9fb0095ff8c8103520c80095976ff8bcf5eb8008b2126839c6579c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114014,0x9bfa727dd34d150009d06618b7abe0c8009d0c7e031f6a96e0097d8040e22ffe3b009917214e8a6b2b200992f820a1991e4c008dd8f01ac31583800919cf7e4a4cd79a009318514c400c96300a71ed6860391dff00a14322aade11ef800a537f514898e440009f503ee5e2fef5700a32073c37064c60009d108a0d2de084f009fa80d0a8e59a0f00993ed4095855dee009b6961d98293bd700934725649dceec1008fa0771fc5236b1008162ec69360b531⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114702,0x97f9a509527afb800990607f77247f21000000000000000000093de6fcf49b39d700951e9a2cca7a74500000000000000000008972e3db1db2bfa008d9fa43de9b0b0900a31dd44fdf742f4009d40c20d6cf543900a135284ece37ee5009b4c2c72aea26e0009f1d4cbbfda09b900990c5fac6c070ef009ba9ec8ba2951ee00953dc2c24ab39890097890a45825df86008f4b05811f41f0d00871e2338ad46fb000791b6e3d974a677⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114816,0x9501c6876da655a00000000000000000000000000000000000091036ff9ced262b000000000000000000000000000000000000856e74a15330516009f1aa6ec75b43ab00993d0b3944c0878009d319a2ae674201009748630787589d8009b1a505368fa57100950938d29a3c0450097a61e2c10904b7009131767662721c000938359122e062f70089e3b22ef08eca2007d20760ce8ebff200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115193,0x9b16239e56303ce0095378b2ce2ad2f000992b11ed34b03cf0093404592564a9be00971068a3aad2c3c008ff8ed0e1ca31a90093870522162f5a8008d03a81200bfb5c008f384d6ae1653f80081a9e35a68259280000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117047,0x8b85fd9a5488dd5008b9d560f35b31bc008baa8df2d13ce030085f1bb7aeb9ee6d00875155ae6974e3b00877ce3aff912f270079071f5ff0cce94007d41c265917c0c0007db87ae0923c8c700970a1cd881708e500912806236a47cb20095179fe5e58bc8a008f2761acff8a2d90091e525b15790365008bb38fa97152627008f39cd0006baae000879867b95e2ce5900895c103367a0b10007dfeaab77fe014c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119824,0x87445fc7a4e001200875769ff939c3550000000000000000000816efd853cb3f9c008307b73d65a12b50000000000000000000738c63dfa6aa74300794bc9c79feacb00091dd2228cc9ed50008d06ad5613e77de008fe83ae7dc26e350089fc741548b3311008d98763f759b69100876404641c3dcbc0089feae3c1adf6a500833915f7b694d1300852edcbb97d5893007b074ab72a632120000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122207,0x830c42f18c402620000000000000000000000000000000000007d4320ece3254540000000000000000000000000000000000006f98bec02bff8a9008d948fd93cd69e00087b9961eabcf984008b954c56907194b0085a163fcb6f5f7d00894a15fee2e9c68008319987bc2245b7008592c3d257a237e007dcabc11191b74a007ffb18ea8d4ddee00758ca52a704d40c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124220,0x894854f0e87f129008363c663429cb50008742ec05e2b2b3a0081492c8edfcb25a0083ffdbdced4c2b2007daa315374f5e5f00812b4782ef8404b007923d2884024f09007b6fa87f2ba2c88006be8a539645fb970000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3389447697176742395005727919785372310412208696588392087094873708

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
