import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N20

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,20,33⟩
def factors := Factors.ofNum 5913 11902 6650

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d575cd0973a43c8000000000000000000000000000000000000d775cd0973a43c8000000000000000000000000000000000000d975cd0973a43c800d1d3404bd08d4bb00d175cd0973a43c800d3d3404bd08d4bb00d375cd0973a43c800d5d3404bd08d4bb00d575cd0973a43c800d7d3404bd08d4bb00d775cd0973a43c800d9d3404bd08d4bb00d975cd0973a43c800dbd3404bd08d4bb00d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨1165,65538,0xd7971dede54822d00d7694d9687b024600d90faf89718495d00d7e251b8137d14a00d969ecee0db71c400d93fa1e678f736100d9dfac0d62f5bec00d9a0f513f1233db00db3475af5d9e42400d9ed2838583c88e00db24d344edaa8db00d14c24efa70a675⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨679,65538,0xd97df65273de98c00d980ca323311e4e00d982a59da78c2c100d9364a339547e5900d94507aa186822c00d94d6dbb6d4f39200d1b28b0a0ff2a4600d585e83191d474f00d70f489cb0b80af00dd894b19a18665800d969367bae0fbf600dda8d1137affd5b00d98345d1e7f308400ddb67f83342672300d983e98420e140d00dd9de75a473b7d200d952c2168750a9c00dd2c1a72e82afff00d73dff91ede052b00d54d219cbbf77cb00cb7ff14a0dd733300d97f99309679f4500d9826d1055ad40800d984487bca2787b00d937e58c34d60a100d946a302b7f647500d94f09140cdd5db00d1c6215a4fe6f1000d58acdc5a1d188100d711bb66b8b694800dd3b89df5b1f86700d96a88a843880df00dd555ab8e06bc7300d984c7eb2c3789d00dd60ffb2b523d4700d9858c62437c9c700dd4e3a23d6095fd00d9545d6f26dece500dbe4b5df1782b4d00d740725bf5dedc400d3fca234c85ceaa00cb8f58380f9bd33⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨476,69995,0xd7c82df8ebfaa3400d7cd22a6d90be420000000000000000000d7067a579b49b4700d717d512a9d0cf80000000000000000000cf27aab1e1d6bc000d1bd9fea388b36d00dd7c640e0a0224e00d94bb36ce4e1b0500dd594d4458f9ee400d927c33df5c394700dd20260394637a700d7d0890e572e46400dba09e63821c2e300d7231d6aa1084ce00d9a53856554125300d359af3041abeb800cff7d72152ea33200c75f4d3d5a716b00000000000000000000d7cc9fc339f51fd00d7d19948ff35d960000000000000000000d709a8c4bfff4f700d71b13fcf7c21470000000000000000000cf3a0942bcb203300d1c851523ff9b1700dd346484c9b4e8d00d94e6ad466aab5c00dd18ea468961a9400d92a58a4aaa389900dbd675f7b56920f00d7d502fd2ff718900db55de27b7f103000d72666cb87ebf9f00d95aeea570073c400d35f7e0c0c67ee800cf94c9b9ce1192900c762cb9a60390c0⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨536,78286,0xd57ebe6c5e3a124000000000000000000000000000000000000d36defe586beb1f000000000000000000000000000000000000cbc88367d988b6700dbbc15a0749c71000d773f6d65be656e00db655bbfead3aeb00d723c55bc83891600db01ffe7674da1700d583525a360ae4900d939835009c12b800d387bff26c01f9a00d5f3316d424827900cf280ec96ad5c0000cbf717da6c9203200c3226b09f647f77000000000000000000000000000000000000d584e0b137e29b2000000000000000000000000000000000000d375052aa5467a1000000000000000000000000000000000000cbe59096a89c05d00db6acdc0058234a00d779011b802097400db2552b5c89630300d727fb40b1f4c0100d9a9423de3de21000d5897e8bd065d5000d90413b75d6326d00d38f0a7cda9872300d5a109a10c2414500cf3109874b06de700cb9c744f5860b9c00c32a44b9255139f⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨823,84679,0xd938638ff92337e00d53ab5b4fed0e1d00d7d07035106b01a00d3c31e0c5b97dd900d72ec396aa1116e00d307db15003d9b400d5428f6490cef2100cfb930db8e8d71400d19aa01424eb96300c9657908209659d00c75b1a8510a8b4600bd5bc3b87d51698⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨853,90007,0xcf159656af74b2800cf1eec9046270ef00cf250e651bc8f7600cb327a4755bc88200cb70dd6227738b300cb94698042b75e600c152ee5c470812e00c51d06564b508d200c58baed815a4b8600d70e75c73e896bb00d1ace500082aeb000d5758aac802294700d11cc03529ca1c200d3ba00fa796f18700cf293be91ab534200d19979a30bc060300cbaaf81bfd499b700cd8e5a34a858cfa00c5cf682049de10f00c32e4388520b78300b995391fd3206f300cf179ed481e2ed300cf20f50e189549a00cf2716e2ee3732100cb361e06cab2dd800cb7481219c69e0900cb980d3fb7adb3c26c173d964c7f637a00c52246138d712ab00c590ee9557c555f00d72beaf539d12a100d1af477398b597c00d5a1044ea453f3d00d11e6f82f8b198600d3f07ef8ccd00d500cf2b4466ed236ee00d1d1f9fb7adda8a00cbae9bdb723ff0e00cdd78bd628c316000c5d4a7dd8bfeae700c35d2e70ee5e3cd00b99fd0038e5a9f5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨863,94312,0xcb22c35c04b13ad00cb2cbe83cb82a150000000000000000000c73b4fe1a60090300c77d7fd8ad3a4170000000000000000000bdd3b9bdbcd349000c14b422a278760b00d3410f33cede74300cdf3738cd950ef700d1a65afa2d79b8800cd3ab8f81f26d6b00cfd8c8df4db967000cb33b35ae3d4fe500cda4674a9a3995700c7a9c93280ddfa700c9bb9ee1605d71500c1fdd75de0f0c2600bf4ded04bda7f5c00b5be031fd748cf50000000000000000000cb274d2f3739b9100cb3154604ac9b240000000000000000000c742ae235bf74bd00c78528cd3f7fb040000000000000000000bf087ac2aa1c1d100c1581b550815b5e00d36535cb04f8d5f00cdf985fbad8cd1400d1d947767406fb300cd3ed49b8f8e74f00d10a69b07bb363100cb38516aa7f308300cddef2aa7246d0200c7b1a18dc1a12ac00cb02bbc53fcad8a00c305d6eba958d6b00bf8056a336df13900b5d16b80795144b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨914,96804,0xc7303d95d4f3fd3000000000000000000000000000000000000c365cc909636f0c000000000000000000000000000000000000bb60797e13d8cda00cf5b8135ed4df4f00cb0b5991557262400cdbdbf77129cd3800c9485ea2bbf3c1900cbe6dc55184090b00c738c952b0d7b2000c9ab5a3d04a827f00c3a55bf2317d50900c5ce4ce5e9be75800bdb819a2615976100bb5c6a2457547a500b180dcad53e498a000000000000000000000000000000000000c737e051a5084d6000000000000000000000000000000000000c3725613280058f000000000000000000000000000000000000bb9014fa7266d1400cf835a2352630f500cb10af40870461a00cdf46a70aba786500c94f6e2bf9fbb7f00cd12b17b5766c4c00c7408324741452d00c9e6ad3550b902900c3b27b0bc8683e700c70bf9c27898f6a00bdd00391fe3dbbe00bb91252841abd9100b19dd2e3cc7a683⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1173,98137,0xcf5ef4bedb4fe7200c71e1c76240bf8e00cdbbd4853df7cda00c55b2b9cd05f49d00cbdbf9f1868549500c34520a9de198a700c995a9bb97b2bab00bf9cf75efb470ee00c598331ae6cf35600b93461117f6fb3f00bb247754b221e8200ad25248bf20d97f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1861,99258,0xbf1e01585876f4700bf29829ef6a5c9500bf3110fe6f74d4f00bb1ae8202bd5acd00bb554d8070c073200bb769373c63ea4700b16f511294e0c2b00b3fdfd6ad3b19cd00b55e74b6acdae3100c7799ecffef2d5900c31f748fa7da12400c5d6e669f31065e00c155e73a9fc4b6c00c3ed4182fe87a4b00bf3636de84ddd3600c19360866164e3600bb8bb0a3617404b00bd69d8b4c20756400b598e0f9d9c548200b336582fbb6101500a97333ae2a3a8f500bf1e01585876f4700bf29829ef6a5c9500bf3110fe6f74d4f00bb1ae8202bd5acd00bb554d8070c073200bb769373c63ea4700b16f511294e0c2b00b3fdfd6ad3b19cd00b55e74b6acdae3100c7799ecffef2d5900c31f748fa7da12400c5d6e669f31065e00c155e73a9fc4b6c00c3ed4182fe87a4b00bf3636de84ddd3600c19360866164e3600bb8bb0a3617404b00bd69d8b4c20756400b598e0f9d9c548200b336582fbb6101500a97333ae2a3a8f5⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨745,100144,0xbb179242b78423a00bb2292fefd8713c0000000000000000000b71ed263cb3cc5300b75c750624ee69f0000000000000000000adce6d123a7820e00b1293ab983e752c00c36fb9392279a0200bf16d5f5717a27700c1c7128590c42a800bd495bb8db956fa00bfdb69f4e25f20600bb2a43583b7b99d00bd8cf9b0bd4c7f200b785b573ee8d12c00b990b4e67a353b200b1c5012d5970d2e00af38ee145e682e900a58d36484551d7f0000000000000000000bb179242b78423a00bb2292fefd8713c0000000000000000000b71ed263cb3cc5300b75c750624ee69f0000000000000000000adce6d123a7820e00b1293ab983e752c00c36fb9392279a0200bf16d5f5717a27700c1c7128590c42a800bd495bb8db956fa00bfdb69f4e25f20600bb2a43583b7b99d00bd8cf9b0bd4c7f200b785b573ee8d12c00b990b4e67a353b200b1c5012d5970d2e00af38ee145e682e900a58d36484551d7f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨796,100164,0xb71b545d0364a96000000000000000000000000000000000000b3430d988c995eb000000000000000000000000000000000000ab50c0f7bb37c6400bf63a3bf3631ef200bb0da6030505aac00bdb8de20bff853600b93f8f9e9e95c9200bbcfd708e2013f400b7241adf73e582500b98a2284885b27300b37de5492127d4000b5a05c8487e6bb300ad8b1732339c87800ab42788ed371c9200a1596f0ac2423c6000000000000000000000000000000000000b71b545d0364a96000000000000000000000000000000000000b3430d988c995eb000000000000000000000000000000000000ab50c0f7bb37c6400bf63a3bf3631ef200bb0da6030505aac00bdb8de20bff853600b93f8f9e9e95c9200bbcfd708e2013f400b7241adf73e582500b98a2284885b27300b37de5492127d4000b5a05c8487e6bb300ad8b1732339c87800ab42788ed371c9200a1596f0ac2423c6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨865,99980,0xbb59e14490c053c00b70674db9e4939400b9ad6bb9d0a8ed900b53774499cca0c900b7c3780e6011a5200b31b52a811a943000b57a78165d8d87b00af5c6e06d3cddad00b1799e5adf0e70b00a7e89073d4a296700a7191a5abb71e40009bbc6eae85250b9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨339,132715,0xb143e0bca4d8f7f00b152f57355d0de400b15cdd0e8bbfd8000abcbd29d93bb9a700ad194028d5ff35600ad3680c6f265a4726a153a7d80bf41f800a51895316a07da900a585bf3cc51570100bd2ce83f324333300b731291781dce9600bb18a0af2b4a33200b50df0871307b1700b7b144b5b81b97e00b1639c8c6439dca00b50405e92a267b700ad4910c90c9ac1300af4f4e9b28ebade00a5c88e72f91498700a34a11ce829cc3300991167b2ffc4429⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨213,128278,0xad2062544d8d9fc00ad2da07fcdbab590000000000000000000a7b0a6a5548be3300a90d0136192875500000000000000000269dc9966b4b0da9b00a141e8e8aa0120d00b7e4ede98dc1c4b00b1ef7198ecc15ff00b5d35774fd8863500afc55bde890d18f00b376e30a1f5523000ad36e6db27d67e600afdc97c9b0934a400a930508a149d9b000ab628685b74329e00a1f1f839b231d88009f64169a28eda8800952b150dad43bcb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨260,125844,0xa9103ddc8c33a30000000000000000000000000000000000000a3ce9543913053a0000000000000000000000000000000000009b4bc7b1e34af5700b39f5efa93af65800ada9db6b2155ca900b1989b4f4fe402f00ab8eb963ecd649800af50f2f01ccff1600a91a0bb552c7ca100abbc2f9aaee1d1700a5181e2266621aa00a7626c3d8ddb5fc009da5963b12ac59f009b6b6d54a36ad9d008ffb41cecd0fb85⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨304,124545,0xaf7442298c42ffb00a97d0c6bd352fb800ad71eb704f6fc2700a7689418009ac7200ab33fbeef3d68e600a500c1be410c72800a794a3df458621f009fe1637ad9221d800a3361cb5d4ea4c80097dc8a380b8f1710097331ddcd9491d7008b18e82c9838382⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨226,124876,0x9fa072af8b82f9b009fb29e84cab4ced009fbe8db5a6c5d68009b330c44206e4b9009b771e8760868bc009b9de7c68b03cd9268fc093ab93466c80093799e4f534fbb5009506913df9fa89100ab55310bddb31d000a55a56d6c469aa600a950e9d57eddbf200a344a76cb489d9700a713bff8c538b9a009fc6af30ce24cd900a35b0e9a622e254009bb68484fd958d7009dca8d09367d9e5009533b53c90ffcdc0091b72e07ecd31a100876fbec2bc86332⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨176,125406,0x9b7eb3ccca5b37d009b8f43c94ffac820000000000000000000972353191ec88fd0097695977776613b00000000000000000268d33e42a0e28a38008fb20cc9ae91a3600a734ece4f3db42000a13754ee22b6b8100a53049a1becce15009f2388db3589d0300a1f437df7454722009b9ada5dddea3f7009f43f127bc37247009798478b8c672370099e66b9460c618800914fd638e5745f4008decba69fe9dedb0083966db766524d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨219,125200,0x976f68f2aea0e6d00000000000000000000000000000000000093397d300f520d700000000000000000000000000000000000089c209cb75d195f00a31982efa27deb4009d1aba6316639cd00a1164e8ca815d82009b0a414fe02dfe7009dce1833678f88600977c04c993c5d39009b31c273ad13b3500937a957b6fa28ab0095e8537908c6779008d1d0986e398b9c0089fbe1403987101007f5c2a00451297b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨250,124981,0x9f04ce5c5ac16d9009904c893d2017d6009d0247608ad83ed0095ec1e20d58bf700099ad207c080744a00935e413f75c015a009718ffb6d781ec4008f47d809476fe0c0091ad2486e0443280087457b15f7d3c9d0085b322e3ea50b3700798aae1b62e6938⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨148,125820,0x8f1ed4b7313e6bf008f2b399d80eb5bf008f335d7c282f3b20089a5b208711f618008b0134f65e99468008b1b9f27f22d055267f3f06e37fe7ae10083051cf631efa72008369de3682e68010099e6b0a29ead9da0093e2674eccefe470097dd1bd063de7bd0091c11f62c3426e400958419a18d1da7b008f38e93623e57400091e5a95c10922ac008b2c62339f89691008d3fddb4423ce3c0083a787e5b93eb8800814089ada7370b100770ba98766d9c1f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨108,126535,0x8b096fae55b609b008b14cc23ea7ecd700000000000000000008593a0d11be15020085f3492ac2dc92d00000000000000000267bbd6d5a7ece84d007f2f6aa249bf3d50095bc8487632589f008fb5f804fa489010093b215e27db7385008d96be7ea99f7fe00916218e251ac9f4008b1cbecab6867c3008dc7a57924eb8c1008719b13dc8c453b0089555c55e121f7e007fd2516e9380f77007d6d26f2d2413c100732a2c376db7716⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨157,126339,0x870070943b8fa7900000000000000000000000000000000000081b599c7735fe360000000000000000000000000000000000007947848ef2bf23000919713ffcd2d5d1008b9051c5796e3a1008f8ef9a78909fde008975e17fe0aca36008d48bd2c0da5d1f0087092283dc3093d0089b07aadf95b21400830767ea71928b200855901af4127043007b91514ac54a5a000797996d569861e1006f0151d78d8f2cb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,126043,0x8d7a6ed9f2f071f008773244c6e9ceb4008b73c6db133945b00855b8909ff92c20008932ca09258ba730081ec1a852f0088100858ffc3b222adeb007dccdf09da53060008131efd80ec71af0075da472eb3371d400753c8bbff917dae00692a679fdd82325⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,126581,0x7d94a1936d4a4ba007da54d6119cf836007db06d7f2a7e72f00792d33262a8900100796c0ea637e675b00798f9781c368853006d62bfdb03ee642007169f281639903b0071f2daf3b4075bb00895dd43b7368c87008355ea0b93113c200875492cc660777000813c295002051ec008513c409d791235007db7cb9bfc288950081580c4a62ae5dc0079a5ec7089df4a0007bc7013bd094f2c007324d8225127700006dd6e87c567338b005d9bacb12dc9ed6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,127062,0x796cf780eadfd4200797c7895ba6bec3000000000000000000075118560bd42c76007553532f4075cc90000000000000000000690624a11381d10006d66f356be7a81a008537bd38c6085be007f2fc262cad462100832ea0dd50f2b4b007d186d9cc30a73c007feb5c6178aec240079872edf4eae4cd007d39dca1e0a209900757eb0f1c1c27c70077cc80b50d4e7fd006f23cdea6d11f3e00638cea9180615770053a296d62e100c3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,126885,0x75542bd1d4876b10000000000000000000000000000000000007114ca74614bd730000000000000000000000000000000000006501b13573567790081157d1b186cb13007b0e8b970b8e564007f0e178e49b5e8a0077f572792c91238007bb93d9911044e900755fcf3a8a48ae600791d2b09f3e867e007151e52812b07c40073afbf27af3be160069a14ae1cfcd2930057e212c93f2467500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,126866,0x7befa4178cba0860075e34548971e5c80079e1dd8a32044990073bed441bda2ffd007786f1a1c209404007134cdc918a1a900073eb551a143a08c006d0a84ae4933399006f4f5b49868e3bf00612b7c3aa7288fc0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,128289,0x6bbc3e882952ac3006bd8ccb91d2ef58006be8f7c6ef086f20065ed91c0f1135a10067519751b7eb2eb00677e4bfa88db74e0057720e7700ac555005bc486050abdd5f005d35bf0e6a0e92b0077b3e5e6a3607590071a6f06d8608f400075a08474a9fb1da006f7e07cdba803ec00734484d8f9702cc006bf3fc0b6480a14006f743ccbab4f74d00679a8a29c33b31200696584857468919005d671a12b805b270000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,130526,0x6762421e43dc427006778b112efd5c5e00000000000000000006159ce83d9c04080061fd0a338f5133c00000000000000000005316be03e7c67140057d2a0cbdd61da600736d5e634df913f006d5fcca0f1e07c900715676cf2bba9b0006b36d60d33f65d7006f041541259cc2f00678786401ad3e3c006b24649e7f24092006330bcbc149ac6400652b58d6c365bb00059724b6b5dd6cb70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,132453,0x631abbef55c7acb0000000000000000000000000000000000005d21953151582a60000000000000000000000000000000000004f1f6e27f13f042006f263f1527595a30069197767156d4a2006d0f70167b2ffb70065e87eb8700fa95006993a39b36e587c006329f2b79abc2d80065bc40cff4540de005daa1795a9bd20b005fe1e1e3a272829005516ebedc61a6130000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,134320,0x69c99c1adce0c8b0063b2faff761a5f800679f4488bc1d3150061722499bef625300652cc1a6b4e3ded005db0b9843a99b5200613c82eedf359490057f9f0a77a49b68005b52a1da6b4e0be004b579dc73c99cb10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling19 : ℕ := 10421300920869851243317951048722325053314591874902330373415
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 12029244240428144529557835323686314118980428411129825464286
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

#print axioms bound19
end Fast.ShareR33K0N20
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
