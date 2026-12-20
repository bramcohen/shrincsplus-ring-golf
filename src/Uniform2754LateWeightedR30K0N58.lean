import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,30⟩
def factors := Factors.ofNum 4285 5267 4462

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨58,65538,0xd5cf67bc34f36c9000000000000000000000000000000000000d72dc0dcb70dd79000000000000000000000000000000000000d75f60ee84009ce00d90d897d04a3a1100d505ef68968333100d967c2d47a6227100d55dc14c989bf3500d9dfa22561c4aa900d5cfe97212298fc00db3ecb9eea22e8a00d72f63b44cababb00db9f92df7d2cb1900d76b80efb01a2d000dbb8d1607fd230400d1bd1eef38808ca000000000000000000000000000000000000d725b6f5317c329000000000000000000000000000000000000d77e47aa3b71047000000000000000000000000000000000000d7bc0ac3fc2bd6b00d57a22f339ef7f900d54c3c1af3301d800d5f8ab3692ec0f900d5bb848f0dc7d5d00d750445b32b581a00d7260a5ab72e39300d7be682c7e6e29300d780623fd324e7a00d92105d9433aad500d7cba22b7e10f5b00d91ea131643085c00d1e7ce3e65c6aa4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨162,65538,0xd7a131f3d1d020600d75874673f6cf5a00d7c5a009372e38500d773880b05b804500d7d9ef92e76a6d500d778f69c59ca6a300d7cb05b5621c01e00d7539507a9c122100d764c580f68874300d56eb6421d7703200d34d1a3ea874a9d00cf509eaea42853e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69123,0xd5e7d94effee15700d5ee84bb697a90d00d5f2e61e75f12de00d5248b0f7cdd6e400d53c8d7eef22c3300d54a3ba69d451a700cf48404cac4636400d175476fde1af7e00d1e6cc1dd901ca900db84d4dd537aeaa00d7541b16f6e223d00db66a268513fde500d734d94405c460800db333ac45fd31ab00d5f5e21cc4c9f8900d9d202fa878f48500d552e9fe2964d5a00d90a4357fa96ae700d31622bf47a633300d345173dd76f97800c94f49c0370714d00d5e50dc0c82cb7900d5ebb92d31b932f00d5f01a903e2fcff00d5227035d6384d000d53a72a5487da2000d54820ccf69ff9300cf3e9e3223f4c1e00d170766299f23db00d1e1fb1094d910700d916c30bdea63cc00d7525779e6ef13200d901e435e5a360d00d733381da8b9aa500d7bb1c4b984987d00d5f3168e8d089ab00d75167c90e5cff200d550cf2482bfb4500d5822599cf28ddd00d313ba38a591d6300cfb3c22c619a16400c93ba01df81d816⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨600,76421,0xd3db78a4133a2bb00d3e26259b3e12e50000000000000000000d1eeebe6bb9f12800d30b320b3d7879a0000000000000000000cbd73a2e7ed352c00cde2b907e5e756500d9f5d5a3b25da4e00d5a79ca3cd1c49900d9a05d65cad29bb00d5582fcf0f87f5600d93bb860e3f1a2800d3e72656cb62b0f00d7a17183437871900d318288cd94be0400d58f3e2d562f5b200cf5495a9fdc67c900cdc24436f4f5d4c00c58983f591e655d0000000000000000000d3d53a4d1d5093100d3dc1bbcb455fcf0000000000000000000d1e635e2e0f040f00d306c16fba802b60000000000000000000cbb45a4ae2b9c0800cdcfcd490ee2b7c00d76a3dd16eb0d7e00d5a2f03bac5c5eb00d72db77ebcf4b4400d55432fadab5cea00d5caeee8ef2c03700d3e0da16ca99e2300d530c2b37e21cf800d313aa3c760fdec00d324621123d615000cf4aab9215002d200cb3e3a57dc475de00c541ad53d2e1bfe⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,81676,0xd1856623156c80a000000000000000000000000000000000000cf71065fb504ef8000000000000000000000000000000000000c9866822b4c80d700d7ef850888c8e3800d3981b843ea0f1d00d77f51e2faf1ec200d333d1adee690fe00d70af603a76b68900d18a847c52f27b700d53d96e859e775600cf8bc85695729e400d303bdb499a5be200cb64d094bd2fe2700cb0c6b13627ceb700c180520a96fecd9000000000000000000000000000000000000d17bffcb808356b000000000000000000000000000000000000cf64b194c8d8143000000000000000000000000000000000000c95b974ad51ef5100d56751805a8647700d3906cdd02072fc00d51739cb85d9d9200d32d8478c660fcf00d3864383da214e800d1810fe8cea9a1100d1d2e1c66a61ea900cf7f2b505416bc200cf7ffaa642059a600cb4ced26fff8fc100c77f2af2de6736c00c137e149fd2f4a8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨449,85921,0xd32a2dc3c93668800d1412daff32273e00d1b74ef411f1b2a00cfc72ea1ece507c00d11e5e1f232ac7900cf09fbc6210505900cf38194a225436d00cbcc43c5668e79800cbb8fcebfc4b66400c711ee8e7ee59d600c3a724cef172bde00bbf40c14ab867af⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨310,89787,0xcb33318aecb5a7b00cb3c9b0ac8feae900cb42c9884ee915400c7869bef2de3efb00c7c7b1836bc70bd00c7ecc70dc649abf72bf9fcb4dc14abd300c1fa9c6e49d96eb00c3521a6338d16c800d31cdc700b01e7300cdc3ebaddce8da000d18c2afb2ba6d8700cd2f18dbf963e8f00cfde6d45eb7954500cb46ffac29d9c6b00cdd312d5f58052c00c90227a8360b0a800cb11328ee477f1200c385fff83980c7200c1bc2172cabea9500b9651fafaab86c100cb33f2afe1f7dd900cb3d5c2fbe40e4700cb438aad442b4b200c787ff5f1020ea300c7c914f34e0406500c7ee2a7da886a6872bfa7f178c737a7b00c1fd44e54a0bccd00c3536e9eb8ea9ba00d171abc9b37bb6000cdc4dace288de6200d102a6e85c5cca700cd2fbbc686eec4e00cf3a0358be382d000cb47c0d11f1bfca00cd35ce8a48548b700c902d960272987c00c9737f27d00975800c3875433b999f6400c12a70cf0c5b89e00b968c9417e1b6db⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨424,92689,0xc76e9501a8b9d8a00c77946c88cbc6530000000000000000000c3e197a4580e9b800c5162971d65ebce0000000000000000000bd59b914f34061300bf57c11ded3a6ea00cf6b718d4f8dff500cb1c951df4297f200cde9b1413f2956300c9715986622e3e800cd1e695278b4fd300c780b85d806e43800cb144686507191c00c52f10c210ef88400c75e9637165652500bfe72e08b02724300bf2f82238eed4b800b5d19448e447b5e0000000000000000000c7702e786b1644400c77ae4b6b85010e0000000000000000000c3e3d3c751df72e00c51755c2c1bc1ba0000000000000000000bd5933e6019319600bf58f12cbdb38ba00cdd8b60ffbdfc0f00cb1dc5e414c630000cd4078c5d66505e00c972e4ff738f96100cb789aba60c967700c7825956ab8fa1900c96e4302acbd27900c530461d83c7efb00c5d7399d634b66d00bfe89e3a8a0446500bd9aace5176357400b5c1ae8436e9a77⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨457,93966,0xc3bc060304022f8000000000000000000000000000000000000c13c93666cb6d5c000000000000000000000000000000000000bb242f81330eb6a00cbb6fcfc318330600c755cb17b4c195d00cb243f01e82b67900c5b6bc93bb9610b00c953195fb8cd79800c3c60c174a3fa2700c747c806407c6b700c163a70cdc2e06000c3a7f3457de551000bd02cb00593418500bb7148758b10f4300b30884b2f3418a1000000000000000000000000000000000000c3c6ee0657c31ea000000000000000000000000000000000000c145f33640371ec000000000000000000000000000000000000bb3540253b7885700cdf5bd35de3709000c75d7e32cd231c600cd4e056395f35c000c5c0a715cfc7ab000cb8392483fa018800c3d0fc544c2dae700c976a2c5e54434800c16d1fa4fbeefc500c5e48d33b4dc50900bd0c1e248e3730800bda611e91869e8a00b3053c9d550106e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨987,94451,0xcb2955573ee04a800c3a57432220785e00c989c349e0a1ff200c30d687b93cc58f00c7c564d2b58c40a00c115369bef41c9500c5aef4a8b6babaa00bda505256c46f0f00c3095ff8c84618200b90a942af94a5a500b9ce1c8c7c680cf00af2ae6e3bf51367⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨586,100391,0xbd5959507f3a8d500bd64947420a5ed500bd6bf4c346fd25000b99b6eb8d650ef800b9dc969b617bdb900bb00db49f66dd8872b30a9e6a4298eb400b5110a00d12e1a300b5675e4085a332a00c5d61277d8d714400c140b32595893ca00c524732b1bc65df00bf801e993cc791400c33b37334ebbb9900bd70fb4154b1c4300c11688af852713200bb0ca2ba7d791a700bd39cb466c8fbf500b59c33c9cbbfff000b52eecd26389c2200abb63c4634ced17⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨310,101522,0xb9a0d85fd8a389100b9ad1daaaa041560000000000000000000b707a45b0ddff1300b72dddc55e66d5f0000000000000000000af98b08c406115700b175d4f328ca8a200c31dd84a782953200bd7ec24dd50bd4300c16063e042163b000bbc6fd0bb39d05c00bf7b0e3fa16fbec00b9b5a9f5837e1f500bd5596f380c27ab00b74750e444c393f00b9a3930dcd13c5600b3055a45c68735700b187ed48235705a00a905738c0a45085⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101674,0xb703faf54be635a000000000000000000000000000000000000b3645688beda339000000000000000000000000000000000000ad505efd0261aa900bf5a46a50e8c1c500b9cbeffd584de8200bdab1b2d324adfc00b911f8574170d5300bbcdf9849ee2f8f00b709b381aaf871f00b9a4e478f8abe6200b38d318485e3e3800b7057d5370b201600af1b0f602ef739700adcc0342fafa0d200a51c52941cc813a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,101870,0xbba9f94094a31eb00b7182d818a06f7a00bb0601be8e2ebe000b54cc199e9d9f7c00b919c6f600df76800b33fbf1f9585dcd00b5f8013fdc07e9500afc84573ca0433100b327f273750957500ab0f4db1d859a6200a9fb1fc0bca044d00a110e7963f4af9d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102981,0xaf5e1efad9433d500af696f82903026200af70ddde3f93e2700ab96d99c29cda7100abd75ea07955ed700abfc21cc369a0d672a3e2f3be237ea6e00a703205e9886f3500a7571c40a55263d00b90729f4b73d72a00b354f1caa21dc9900b73f50322fc6fa000b18e695e9c056e700b54ff9a7ecb4a0900af75edee98eac0d00b321e8ca8b3841900ad09bae5069d5ad00af3e0fe821cbf0400a78a825c1fabd7f00a722ecaa1ecc55e009d866da041ca65d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,103892,0xaba6378b9464e3500abb2a13fb2d274a0000000000000000000a9044bdd816f75400a92a1feef5fe1220000000000000000000a18c9e778953c5200a36572d730bbdaa00b53ce992e29e9b300af960e987596b1f00b37dd1fcd6b3d8a00add7b71c7062b8f00b1914fe51b23d8900abbb46b4cc4645600af610ec8994c0bf00a9434fc22a8c47300aba617dfc1abd3400a3f50da83fb785e00a38511dbf44adc60099f36a962672581⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨337,103982,0xa9071eb340311a5000000000000000000000000000000000000a56011df8d3b44c0000000000000000000000000000000000009f49e39f881913800b17ef6682980aa900abe74c1961072d300afcddba6090327900ab1bc7233605f9400ade8446d8fc519d00a90ce9503c4000a00abb282cdbf5d60f00a5887885b23f8ba00a90776e71c7b2aa00a111699ff9ac86b009fd3cb81619b4e60097160311c8c2323⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104128,0xadd669b0d57979600a928b507b72a54f00ad1b17ebcce822b00a758c198c72ffb000ab29dd299d59f9200a5441e99869966200a904af5dffe99df00a1c4fa077c9087e00a52c4fbaaf49b1f009d0cf0947a46c0f009d05fbb1171e2c2009315acfe9b9fc5a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨270,105145,0xa165af86fc462f200a17127abd8c2ea000a178b00bf26b33b009d9b4d565e3c1f7009ddb5b16c5944cc009dffda4dd8d89d97295f4b49dd5aa3fc009906eaa2aa2ae9400995a2b336c4dab700ab22e315737e4bf00a569f2391fc9b3b00a959d58cb3323c000a39e7cde64c7bb400a764d636e355fd300a17dd1d5fdfc99500a52e9f5f68ea6cd009f0b8196317096900a1492156a9790cc00998d1eab166081f0099381dccb1cc496008f9ab248629c747⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨239,105884,0x9db462432078f16009dc107dc4db9a3a00000000000000000009b0b874ada05723009b3161447282466000000000000000000093a44fb1ffb974a0095727e9e0720a7100a75fafa207db48f00a1b17ea34c6bab000a5a009425fb6c7a009feeaa99e5d17a300a3ae08100b3da48009dc9d6c98cd8b6c00a1752495db181ee009b4a92a7ba24d0e009dbb49026adde3e009700fe7ef130d660095aa9020e2108da008d0cbe0360418c8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨303,105783,0x9b139c2ab4064d7000000000000000000000000000000000000976f4e68a9b98370000000000000000000000000000000000009162f900e5b846000a3ac29098ccb86d009f06769cbd9ce4e00a1fbfbe81a59487009d2ce5415ab2a9800a108ab60f31ae76009b198f3ee253e83009dd1bf7e056373b009798177ca212be7009b194b06338e1a300931fbf6f48e0365009304e6e0c499ae1008931539f98d4d34⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105771,0xa1098491c8f16b3009b432c6b4d92aea009f3ae03eb53129200997239e882350f8009d47284d99a7d230097586ddcfed144d009b1bc49e5c5e7a10093dfed1b6d1c241009746f95415d70e3008f23eb281b4bc07008f29f92cbd7daee0085216c3d7e3c09b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106362,0x93751b9e397b891009380c6b452a598c0093889022b86c820008fa994457862ead008feb091533b80700091080506fda1faf0087655e53bbc68e9008b0188aaa35d44c008b55cd0487dc902009d3e1a3c21403eb009781a9d9b796f48009b7556382ce33410095b412bb20d3ee900997cd917a639aee00938db83f8bf03bb00973f93800606ffb009113a5adac3371c00935748321b4a49c008b8b3f2ea8dfb320089964513be87ee9007d39f2e4a1e1cd6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106952,0x8fa33d0e61aea3e008fb019b8840649c00000000000000000008be68c9b05a8bc1008d19ce0ec0241660000000000000000000833586d48f7e74300870be6f3a0f9529009964fbefd2fae490093af45c498489790097a0dc6e6904d400091e58057adf0dd50095a83b04f24138f008fb8ede70f9adfc009367c303818fe40008d331116c04ffb0008f93e12d9c917ff00879c792daedfe300081c7c7d0f4ace3900757ba3f03a03e39⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107175,0x8bd8e25cbc4ae4c000000000000000000000000000000000000891ab49a14642cc0000000000000000000000000000000000007f36648af51719900958cd5aa0e92bf9008fdef65daa684390093ce284b1be62df008f0ccf7b282d6d00091d42acb51255f3008be4438f3bad6ee008f880764a7d80e600894277bf2a092f5008ba2ed708f1d02700833907ece4d7a1300796d5d0136e827500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108016,0x91b273c86f51730008d0552d045cf591008ff42ec01bde09d008b210a3376b6930008dee95ce30a67d30087f5bfd55e75724008b873ba1342c380008526d80bdb7e0dc008760e88772a1528007b68bb9d765218a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110449,0x83a0cf5e2d99bc60083b80239854945e0083c524d31e30a53007f2a822f1423fb4007f8ef743f36c018007fc06c44506b9c20071bdbc919c3caa400771088d1b96371800777517a74f9db2d008dc62557e3ead4b00890e99fa6970c8a008bfb4299a09f33d008720341a4aa7b130089d935f6febd1990083ce18083780b2800874d99e9f3b17c2007fdfaae0aa90a360081a62e761e567b90077b08aa6f20ce130000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113778,0x7f6c17fbb466490007f7fc7213739959000000000000000000079d97f2883b7835007b492bcb89a9eed00000000000000000006d4fbf696650ae3007319076d3ea39b80089b4303b915a6c40085009a3210e79930087d72ed853930ae00830713129d9a53d0085a449441bd7588007f8cd27f5c4a6c300831c014a6046a9f007b821285284fb9d007d83168cd51c2560073be05fd3742fe70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116468,0x7b3b9c4365c586100000000000000000000000000000000000075bc497dcf516e5000000000000000000000000000000000000695a3669194986c008586d36f745f5dc007fc72a5f6df808000839bee52da8a49d007dc63fcf158b22e008164cf375d668e4007b49e82ba453206007dd73d9070987ce00772d993d13e50e10079544d74400aab1006f4ff6b70bf011c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118467,0x814d959eb3e061a007b81971a373f443007f591ba270b59fc007978ccb835a28e5007d2348cccad4bf1007707a08618195b40079720a36d2053d30071a0f91ae0cc3c60073ff8336c944fd500659de39efeb68640000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1023525815733963380413557453896508740158366884116535552746432976

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
