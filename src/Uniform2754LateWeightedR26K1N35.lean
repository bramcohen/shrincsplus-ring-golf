import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,26⟩
def factors := Factors.ofNum 5247 9686 5916

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨497,65538,0xd5c2812057e00a4000000000000000000000000000000000000d724cb0c9670689000000000000000000000000000000000000d751e7083772da100d9061deb15d46bb00d3fd8f82d99d3e800d95ddb1dca5217100d55431f9616638800d9d246d6b23c93500d5c302d635162d700db358999dd468ed00d7266de42c0e3ca00db91b9024bd01ec00d75e0709638c6a400dba01a7cb26209200cff580a32edb5bd000000000000000000000000000000000000d90811d4b9659aa000000000000000000000000000000000000d95714700d7d1fd000000000000000000000000000000000000d98b40d1e8204d000d7521f9bc2751b700d72adbf10d6b0cd00d7c344163bb7fe600d78ef33244e791600d92c953e2bb955c00d9085e83956494000d98e877b47e376d00d95903aa54342c900db00d2bcdfe1b7900d99996e94af4c6b00d9ef3baa3f19df700d1f31cb28658fb7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨747,65538,0xd96dada93db1c5200d92e742fc06d6c100d98c58128418dd600d944fb19db6778400d99b83b128f377d00d947209cc14e51600d9892f0b66b3e4400d92119353482ea100d924fa6384d758300d71b68ddbb9d15d00d341e35d00b334e00cf03524aec5bb82⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69693,0xd78bffb9b0ff16000d791c96bd43b97a00d795968e815e8f900d5bfbcbdd38336500d5e89e1a79f967d00d5ffe91fb5b3b6c00cf47416cc6e403200d1e6e97e223d6ee00d34b2ffff4a1c9b00dd4828bf72be7a000d91e5720ec073c700dd2b74f5c91f2f300d900dc187d26cb500dbf8290f5e742c600d7982d8c1dc178500db72840adc67ab000d70758857af50e000d989fa43338856600d380e13ff78384d00d30b336312ebb4c00c92f365c7d2ab2400d78cd7356303fc500d792a0e786407e000d7966e0a336375e00d5c0f9d184da10000d5e9db2e2b5041900d7009319b38548400cf4c86141fa2f6f00d1e98bd1ce9ce8b00d34c8129cad186a00dbb0e4f339e1f7f00d91edfc0a63dd3600db8c57a40f71e2800d9015a855894b5800db4ebaa87dc2fcc00d7990507cfc65ea00d9ee6364fa55fe800d707f70f53a07ac00d907e5fbe7cf57c00d3823269cdb341c00d14db725d600a4e00c9369cfec65990f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨574,77467,0xd564c2de2c65bd300d56a71a568a7d610000000000000000000d35b89d39e66d3500d37b1f049a6c0d40000000000000000000cbd13f839ef82f500cf256b0cdae7f6c00db8eb096b05c0ef00d74ef7c85cc4fd900db454d51704b11600d70b15e204ac26500d9e14723029652a00d56e5d2f1ef38a500d9325ec7921973000d38fe95c5e449c000d711fc000c54d4b00cfb64c1341fd64400cda12b6fa64419f00c5562eca5343ad70000000000000000000d5665cfa54b2a3000d56c0e3f64f8eab0000000000000000000d35d6c1c2dd612300d37d0e02f3447bc0000000000000000000cbda027cd0bc13000cf2803a5484b2f800db08e063583659600d7504bfed98b02c00d9b2149019d6f1400d70c2f7031d91b100d9423059db6661c00d56ffb7ba79325900d79c51fb0493f3a00d391e06b73a1f4e00d5727c4f0bb22a400cfb9243a9df9fef00cd1b23998eb780800c53dceee22d8a09⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨593,82919,0xd30fb1aa1ca374c000000000000000000000000000000000000cfe41ca1a92ad59000000000000000000000000000000000000c9766d73e3a9a0600d96f6e0b6aa860100d52cdec0e94f87900d916fe07d46d99200d3bc8efc80e1dea00d77a8e411acfd6900d313a2114efdf1800d5b1bac7337635f00d1063bc933cb1a000d34bbf3002ab91f00cb98f6e030c46c700c9d91aaabfacd4f00c12e81a19622816000000000000000000000000000000000000d3118a58b1e27bb000000000000000000000000000000000000cfe7b0b5f4fdd46000000000000000000000000000000000000c979497e972b31400d7ea8844151384300d52ebe83ff341a300d7764a4fcff045b00d3bf69c1354794600d5fdc084273231a00d3157e799d6857e00d525d4e3915e69f00d10816a7e6caae400d1c4b922a0319a300cb9b43c69162aff00c944a95398d173000c12257f70f3662e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨664,87161,0xd57c07c3a01666500d1cb63d7620b2cd00d512b9899aae29700d13fba67a2435fe00d35c7175510ac3d00cf6b08837a7e0bc00d16c324bd2c1a7b00cd2a96758d3ae1500cdd85b48aa6cb0400c723998e237379900c53437019eefa0100bbab004ad1ba24a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨551,91084,0xcb86c65020a857500cb939ef8480506a00cb9c0edd9849f1200c7c94f69540054e00c90ee09430f33a000c926ef53cbfe98044bf7adcb2baa252200c1fc75a2200780c00c3587f1d759173d00d381e82a9628e2900cf307167d9ed8ae00d307dab8e8fba9a00cd9091e01261c3500d136981864268dd00cba1ce635bafe0c00cf22e6e11467de800c9363372c13c92d00cb33ebb6531581200c38fbd96063430f00c17917281437e9c00b90e7475a84c2b300cb8a207830b53e100cb96f9205811ed700cb9f6905a856d7e00c7cf4150edfe84e00c911d987fdf252000c929e84798fdb0044bf987c0d73971a100c30322faef056e500c35d6747549321d00d370f68b8020e5600cf328f2e35c5adf00d1fbd97a8116e5b00cd93706965b347700d12c9ded635ce6500cba5288b6bbcc7800cf1ce3809704b6000c9392c668e3baad00cb3717e670ac36400c394a5bfe535ded00c177520a2bfcd6000b915ffe0891be09⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨601,94210,0xc7b11c1f726a61c00c7bf0c1651f6ea70000000000000000000c5022fa613df46100c530aed0a6207a10000000000000000000bd1c836b7adf50300bf415644e96554400cfce86a344d097e00cb67dadc736e27d00cf318e29a8fad6000c9c896f7bd39c2000cd5ac679023e59700c7c8c1fe65a578a00cb3f00bbe9dcbf600c54fbc44738e80800c77136063091afd00bfd71b84777a2e100bdc788646c08ae700b540e672c5609e10000000000000000000c7b8d49c9fc28d100c7c6d86bc47b7980000000000000000000c5089923a118a9100c537554fb6f61660000000000000000000bd373e5565cfdca00bf4db64e9748a6f00cfbb46e6696e8c500cb6d268bda21e6800cf26d2d3861e54300c9cf9ffbdca571a00cd504ea0bf8d2c800c7d09bd8ff9b0b300cb38492db83a91100c5568979d4e2a1300c76ff34dce8c3ca00bfe4685a75290ad00bdc52c23243be6500b54e80879c0a075⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨648,95757,0xc3e66dccc134d69000000000000000000000000000000000000c13c8154bd9181c000000000000000000000000000000000000b9c66bc81b5778b00cd04b11016e3fdf00c792e3e033a65a400cb5362b28e8555000c5f7f4c801d12d800c97cb6d0f34d2b800c3f2c9fd0f91b5300c75e2b68fa318d300c16b05b20bf6f2a00c3a00bf30276efa00bbc8144d509c2e500b9ff46e41c83db800b1392b1de9b3e65000000000000000000000000000000000000c3fe1420f2c8ec5000000000000000000000000000000000000c1510e8127776ed000000000000000000000000000000000000bb0d4d62e3ae53100cfb694a2c182b1700c7a3486961210e800cf1d7c8de312f8400c706af80cba4a3200cd404068542972000c5054bab82aa3d500cb268ed416359ea00c180122d17b085000c75df90d329abc200bbf392d88fe4ef500bdae1449f25c8ab00b17663d0a5cb849⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1516,96428,0xcbe26df78d8577900c3d9318ee7c120d00cb37c6699307cce00c3270491082195100c95a557813cce1200c12338a1ee82aaa00c7385dcfe85ab5e00bd9c6f69fd84f2000c35ea8b372d86ea00b7bf1498731e13000b99fe061849820b00ad728b430df413e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨886,115806,0xbf10022ce84942d00bf1ad6f9aa9a71c00bf21f4122590cda00bb010218f80f4fd00bb30dc1b75a840600bb4c1ffee51daef44b1ad859b92eb2d600b3faa86dcf9049600b555f8fbffa18d400c928c1f87e4511600c366f66fc6a90b400c73f337e9a38d9b00c1714caf8fe029800c5238ec8bb6f02100bf26ccc5696042000c1ad1d09e053ba100bb5d6d2ebe049ba00bd7d0bfae67c5c400b58c3925fe11ef900b3beb98e4d97a6900a9c7d33f8837991⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,113281,0xbb1a1d454caf62100bb24895912de2530000000000000000000b71e96bc5cf206500b7531d2840dfe380000000000000000000af1e6f149227c8100b1370fae426590e00c52065ac1225c8400bf58e41f3c5f92c00c33d09cad56eede00bd6b3d31b7ff5d000c12a2a8cb7bfe2f00bb2bd187378198600bdccd04b749130f00b77632b8369d90b00b9cc75164f117a100b1cad4a092edf9d00afdb077f61a877500a5ef8064f730cec⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,111693,0xb73410cf159661e000000000000000000000000000000000000b35b04f7a974605000000000000000000000000000000000000abaecd7572ed4a000c123d930d33bcbe00bb5ca930f27ad5f00bf45f2bc5cce8f300b975e6e306a150800bd396deca466ec000b73ca68580c3d4000b9f1d8dbaff0c2700b38f4f36becca3a00b7012facb99941100adafc615ec4a10f00ad024e8069fdae900a1d12f9830e0075⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨353,110944,0xbd337ec0fafb5fc00b76d8ec2985c54a00bb597c6798e39d000b58a5412aa357cc00b94d5be17f0054100b34dde01271d76b00b70583f8fd39b1800af8f4997d3769ac00b1fcaad48b9280100a9433a5ada29c3f00a7eee7fadd79eb7009d6e55c3854d518⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,111642,0xaf3c26a0428332500af47f71292296ba00af4fb97148b843200ab2b548d27caab800ab63cac1183bf7b00ab83f68fd7c2d8944a19c15802ec9f6e00a515e68228a263500a579f53a80c43ad00b94904630ae7b5000b382d82787394d400b76e051bcdfe92d00b19be5a27b74ec400b55a098b6ecd9ef00af5502be3a285c300b30450f9264888800ab9860b5c74f01c00adc66a40c3bf3b100a5b731a68108a0300a3c63396789fbfa0099df60befa1afb5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨267,112522,0xab4ccd839c19d0700ab589ee9f02ce5c0000000000000000000a74b060b8b5599b00a788af6eb0f991000000000000000000009f34b0e7bad4e8f00a159e910aed87fc00b559de7af5c96b100af92446dfc13c3600b37e49dd76dc80300ada9fbb2c8a7dc300b16912c10833a5600ab60debff94516b00af1564058eac94a00a7b1e1ffc7510fb00ab0dde46682200400a1ff308e864083d00a110d8d2b37fd730097181d4b0625237⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,112636,0xa76bdc411a51914000000000000000000000000000000000000a38fa8a1821a46d0000000000000000000000000000000000009bdfb7d4ded16bd00b16c6836afeca7700aba4f15f1aab43400af93291affae73200a9bef7acff3845600ad7f506a3cbc12900a775cc598e879c000ab2b2abbd8e7cd800a3ccc4d57a756e500a72d3c52a422df9009de517befc79076009d3224c3bf7e93800930ac90d9992c81⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112685,0xad8524164e9a33400a7be527a066b2da00abae333fa9a7f4400a5d983898e440f500a997e42efd15f5100a3899a871b6be2800a7399a2be46ee13009fcc3909b17deb700a32a7d9c4267dfc00996c8fa149b606000991afa1277e56fd008d8e0a901b0ce57⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113402,0x9f7871e6eedf766009f85c7751e8b67a009f8ead7e263a20e009b666e96bb755f2009ba53372cec0417009bc8af81c45ff2b009306cc3af84709e00955571bd4d8bbe50095beae430efe9c700a99cfecfc420a5000a3d86f681b4fa7a00a7c4384e0e6a3e700a1eef427086ddfe00a5a52a23b7d562f009f9492143e714ed00a33814521a4b52c009bdefc655e1f6d7009f0e5cd8d3ecd6b009700b6950ecdd7d0093f93da053d3235008b172a594275c8d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113807,0x9b82d4eaf15f002009b9069d5e7948d50000000000000000000977d43a966cc1780097c35f6baad992c00000000000000000008f162cc5f1419f100917eadaa1a729b800a5a37372392fd96009fde561c88d96d100a3c9c3bc758ed27009df40947010287300a1ab385fd543432009b99c3693d23e54009f4409e2c0411280097f170faa896ed8009b367940a87cca900931b686106ca076008f7cc44eea51131008115873886502d3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113591,0x979185f076f6a4300000000000000000000000000000000000093a94ad0e3934ff0000000000000000000000000000000000008b2199a416ba39c00a1a25c3813fdc56009bdce3d25d058a7009fc9dbb5e73b3a60099f4999afddff3a009dadf6a90fd078100979cb65c7477639009b49ab404a2d9b40093eeb3368af293a00973ebcdeb70a506008dc515b96f9b4cf0085bfd5b0f8daccb0077e55fa448cf3bb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113597,0x9da23d340b9fd990097dcb92cb53c4d3009bc8ddb68deea0e0095f2c7fa29b2cd40099a95a530cec0f10093946017ad61ced00973bf41fbc0b9e1008fb938bd91a8298009310087a0a14433008751aa157c18a58007be6d25b537d94100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115029,0x8f47310dcc1601c008f59e35cded18c1008f647962ea6645b0089d3f3d1d97bcbc008b35242e00a41c6008b5a25828a090d8007da13b72ab4463f0081fe365b167b61800835d3bc917fdfb600999a2a38f0f37cf0093d1020fb9f7c230097b7ae9cf975b950091daa550f1beb98009588bdf5b20cb25008f6baff1065871c00930b208a8317485008b71864db6fa3f6008d5c44fddb15ab6008394e18ba0c80ac0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117264,0x8b209644ce2e102008b303926e0657d2000000000000000000085882cff415e97400870a212bf117b020000000000000000000793a46e931d054b007f070eb8b9cf3bf00957cbcc7fa0a35e008fac0eca86c00a300938f8394591918a008daa80093b71bc400915b448fae9722a008b3a94b6805598b008dd001e1049e03c0087354416287d92d00894b8f419faf43e007fa1802c50d2b710000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118943,0x8700bce44dbf053000000000000000000000000000000000000818010ff91afd1b0000000000000000000000000000000000007544129733b9844009152931e423f589008b7a4ae56ad6cb0008f5e282615c6df40089731cccb660fd3008d2b937e7a1e96800870c1548231391f00898d3e6e9a233300081fa41968c72b5200852d0bde52e11c1007b3a7aad79a51a60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120168,0x8d248bf390d4aef00874564351740c7f008b2b1b114be9b1b00853b0f0ac181d750087f720681729dc50081bb4860a41ea0c00854369239d25e78007d71200f6e0a696007fcea0bea8a3daf0071836bdf5b9ad010000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2273223104042430276081139286487117207278624640908062347984573481

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
