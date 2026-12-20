import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,35,30⟩
def factors := Factors.ofNum 5247 9686 5916

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨497,65538,0xd5c2811fb67fb1a000000000000000000000000000000000000d724cb0c277e2b8000000000000000000000000000000000000d751e7079f09a2c00d9061deac3bdc3d00d3fd8f822f422da00d95ddb1d592df8700d55431f8ec2638100d9d246d61637ed900d5c302d593b5d4d00db35899971cbe3a00d7266de3bd1bffa00db91b901b7e278100d75e0708cb2332e00dba01a7be6fb44000cff580961bcab15000000000000000000000000000000000000d90811d459fe4d3000000000000000000000000000000000000d957146f8a4f155000000000000000000000000000000000000d98b40d133eb65600d7521f9b588b6be00d72adbf0a8b4c6900d7c34415a9c63dc00d78ef331ba4574e00d92c953dc71a62000d9085e8335fd46900d98e877abd415a600d95903a9d10622100db00d2bc807a6a100d99996e896bfdf000d9ef3ba938bdca900d1f31ca310de36e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨747,65538,0xd96dada5f9b2e2400d92e742d4006ca500d98c580ed1fb77500d944fb170b0110d00d99b83ad1645ce500d9472099b149d4900d9892f07221fb5100d9211932129cc7e00d924fa5f83114a000d71b68d83f3182f00d341e34884d2fd700cf03522e742e953⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69693,0xd78bffac450c39000d791c95e5a6996900d7959680fe7044c00d5bfbca90ff2e0100d5e89e05450455700d5ffe90a402277000cf47411c9c5cf5700d1e6e94fcaf599200d34b2fe7163e53900dd4828b6d5734a600d91e5719020e93100dd2b74ed6d5e94d00d900dc10ea6026a00dbf828fff9801e600d7982d7e949e34a00db7283fdd62891600d707587aabac87400d989fa30b1fdb7100d380e1260f0e42000d30b3327b2b48e900c92f364cafb465400d78cd727885c8e700d792a0d99db9ebf00d7966dfc41c09a300d5c0f9bc1d6651e00d5e9db185277c7300d700930ea6caf4600cf4c85c13168db000d1e98ba2157b8be00d34c81103b814cf00dbb0e4e7e2ed7d900d91edfb8767211400db8c5799083ef3a00d9015a7d85104a200db4eba9e4dd293000d79904f9d7ee8a000d9ee6353a79cf5c00d707f704326640200d907e5ef844bc0300d382324f34513b600d14db6d65e8cc5c00c9369cee28e2f7b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨574,77467,0xd564c2be91b453200d56a7185a396afb0000000000000000000d35b89aa0e15f3300d37b1eda0f35a2d0000000000000000000cbd13e8b520942000cf256ac5aa96d0e00db8eb07bc076dc300d74ef7b09d44ae300db454d39e78170000d70b15cda5e851600d9e146fc8efe69a00d56e5d0f3ce62a000d9325eab4e9b3f100d38fe93131c47ff00d711fbdf4bb14ec00cfb64bc5c8fd3b100cda12a995ec5dd600c5562ea38c60dd60000000000000000000d5665cd981a8b5a00d56c0e1e66479110000000000000000000d35d6bf134cd47d00d37d0dd6f8c45c30000000000000000000cbda017e7a2652e00cf28035c5f1164000db08e051800f64800d7504be6148801c00d9b21470d263ddd00d70c2f5afbcf17c00d9423040363df1400d56ffb5a8b0651f00d79c51d5182500400d391e03ed3acef100d5727c22ab64d0200cfb923eb4ab718900cd1b238746996d700c53dcd97027b84d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨593,82919,0xd30fb16651b539a000000000000000000000000000000000000cfe41bffd4c2374000000000000000000000000000000000000c9766b9a409f4d600d96f6dc5c512b2000d52cde84dde038400d916fdcf3e5058100d3bc8e9d1bc2f3b00d77a8dec20a37ab00d313a1cd3be93f800d5b1ba5639268fa00d1063b76e0de9ad00d34bbebc5a488f400cb98f5dd633e4a600c9d91a62e5947f800c12e814b549e9f8000000000000000000000000000000000000d3118a11c9f9ccc000000000000000000000000000000000000cfe7b00bf2daff0000000000000000000000000000000000000c9794772767231c00d7ea87e75cc68e300d52ebe4516646bb00d7764a0431449e100d3bf695d61202b100d5fdc01216005b300d3157e326aa239f00d525d4972dc88c600d108165171786fb00d1c4b88421b9dea00cb9b42a9feb111500c944a92235ee64400c12254347a60e16⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨664,87161,0xd57c070ad87240a00d1cb62e10652c9400d512b8f9e5b281a00d13fb9ad73b706d00d35c70a85ce8c2300cf6b07898a45d6700d16c314b059756500cd2a955ba8e9b6100cdd859629e333b100c723965ddee5cb100c534367d43d2aaf00bbaafe54348bcd7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨552,91084,0xcb86c399563508800cb939c38a56b7f700cb9c0c1826a91e400c7c94a2e3bd27b200c90eddcec860ae100c926ec77ad0c03244bf7aa98d6efc57800c1fc6a1d767125b00c358785e725139b00d381e65a813c58b00cf306fe5e69285a00d307d95e2959c9500cd908faefa8826100d136964144ab24800cba1cb99f4f4ccc00cf22e4b5ab3097e00c936308838b1efc00cb33e7f25654c2f00c38fb63c5e4d84700c178e5f0a244f8c00b90e61b8a7cee2e00cb8a1d8b22afe5400cb96f62a71e65c400cb9f6609f323fb100c7cf3bb37f8dcc300c911d6916a3e56a00c929e53a4ee9aba44bf9844cc000196800c3031ce04c32e7d00c35d6030034b8ea00d370f4d19ca2f5700cf328d8a8abd4fe00d1fbd6e32edc93500cd936e0a52e707f00d12c9c288eb48d600cba5258bc16fa9700cf1ce16658a62cb00c939294ada8f98300cb371432b693cc600c3949e0def47d9400c17721074c17a2400b915d91b54a162d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨602,94210,0xc7b115480d2c0bf00c7bf052b7bd32cd0000000000000000000c5022924cf8e7cc00c530a7ff1d1b34e0000000000000000000bd1c5ef3f26823c00bf4146b38a7c8a000cfce81b72b1c4ad00cb67d6d2360902a00cf318a976897d2c00c9c89145bbfad9a00cd5ac1c7647c68a00c7c8bb062adcbb700cb3efb610d5363700c54fb53e8515bba00c7712ce348846b100bfd709c013a2f0e00bdc73eda2b2faa100b540b59d9f3b5660000000000000000000c7b8ccfc4eca3ba00c7c6d0b6c15feab0000000000000000000c50891e30a2453b00c5374dbaea2f7f70000000000000000000bd37035931a36d800bf4da412c2f3d2b00cfbb42343b7d83400cb6d21feb66bcf800cf26cf672b5103a00c9cf999a87b822a00cd504a1b6aee77800c7d09415bcfe66e00cb3843fb481b5e400c55681ae224f31900c76fea5585af95400bfe453daf6755c300bdc4e47fcb82f1200b54e4b5f69bcded⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,95757,0xc3e65d92b149d3b000000000000000000000000000000000000c13c71888933544000000000000000000000000000000000000b9c61a71e21173300cd04ab0f7a1cd6600c792da198e5d30900cb535a1ea4a038200c5f7e7343d06f8a00c97cabb43ea47f500c3f2b99faece6e600c75e1ed9f4f300900c16af5577ef847e00c39ff67e4ae4b5600bbc7eb3437eb2c800b9fe8f26ae1bed000b138a37e929548b000000000000000000000000000000000000c3fdfee368a6dde000000000000000000000000000000000000c150f9f0b22ad79000000000000000000000000000000000000bb0d116f64ed72300cfb68a8999c063d00c7a33b59523affd00cf1d7556b6cb26300c706a68ab17842500cd40370f6691af900c50540f9403072300cb268443a7a449100c17ffd01b9907be00c75de700cc4fd2f00bbf35e09ce4b82100bdad79bab1854da00b175c1a227449c4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1519,96429,0xcbe258d7bee128c00c3d9145195a3eff00cb37b75ca17e42800c326f06fc29a5d200c95a4206764c81a00c1232092407836900c73847ddb2cdfa500bd9c3f9352bb1a800c35e832744c174c00b7be8e22f5d95cf00b99f22747742bb200ad71736f548b2c9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨888,115814,0xbf0fdf5049b2e7d00bf1ab337f3f507500bf21cfb9f88d4a800bb00c81bb98a5b400bb309c9154d083900bb4bdd4b2a94a7644b1ac8ba357e213000b3f9c97b3a8e8da00b5556ed9e1ec85f00c928bf50de0a78300c366e084a6900b800c73f293277fb6d300c1712cd0d7e0e2500c5237c647b38eb300bf26a806ba0e72f00c1aced0eafb8e9600bb5d2879452ed6e00bd7cb5c78bfcb2500b58b9eb306d65c500b3bd8feef5c26ea00a9c62633e38cd65⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,113297,0xbb19e0c3fcd684800bb244bb1fbdd5680000000000000000000b71e2e998fd100f00b752acab771f7bb0000000000000000000af1d391f67f438c00b13649ede5fd74500c5205e7c14a7fbb00bf58c28ae1790c200c33cf4bd248590b00bd6b09901e8d1a200c12a06c529eed4700bb2b9314242bc2e00bdcc75fbd2957a900b775bcbaa97f96500b9cbdaf3ba2053700b1c9dbc8631159900afd8c92d49d4de000a5ec7a46c59c27b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,111717,0xb733a24f57e985c000000000000000000000000000000000000b35a42eca43a6a0000000000000000000000000000000000000abac3c36805f31c00c123c0b7e8ef46d00bb5c68a883b6bf600bf45c2b4240546700b975882c1b6ec7500bd39265b1b658f200b73c369d075bad000b9f1309bea452ae00b38e81e089ff2fe00b700a7ccb73a1c200adae2ffd0e2121b00ad005f4b274c00700a1cc10566b8246e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,110979,0xbd333ac2651fc5200b76d0a6c0b3e18400bb590f5209eb88200b5899cfea4a256200b94cc933ff20fc200b34d0e00afaf3a900b704e28a21dd82f00af8dda8425a87a300b1fabbb4dc871a500a94071b92a8c9df00a7e805dc0329ea3009d66d345310f679⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,111697,0xaf3aa5fb15c96a000af466f11249618600af4e2c9a5514a5a00ab29011c99d8bf400ab6143685c5df3d00ab8151a3af85c9844a191d3178521cc600a511be36a71702300a574f0555b8d4d400b94862e35cdc5da00b381c565348b29a00b76d17e5b6ce7e800b19a79b9fdebe3800b558dcdad4dca2200af53729c28ab4f000b30314436e7e5c900ab95a905114fd6900adc2bf27088949f00a5b1a5bf0579a0600a3b979603e247cb0099cc3b99ae81271⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,112617,0xab4a4ef8e6d226300ab5614ab50ee5680000000000000000000a7470e6a8d1a98700a7846570e4993e600000000000000000009f2a8941829ea4c00a15297ce2bef22b00b558d5cb0b8de4800af9081dfa6ff14f00b37cc20586e20b400ada7a48c27fceb000b1671f7bb40e5f200ab5e4c68b304e3500af13503178468bf00a7ad61d753739ff00ab0ab8d6315f35e00a1f61dc5106c6c600a1067a3589474ed00970b1fe437aec47⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,112781,0xa767fa9450902e3000000000000000000000000000000000000a3894bee492837d0000000000000000000000000000000000009bcde7a4d5bb14400b16ac69ef17919400aba23d91415ef0900af90c1f047fcfcc00a9bb5ef4b2469ee00ad7c44c77528b8c00a771dbf7442538400ab27f1704b93ccb00a3c5f95557433ab00a72874dcff23b3c009dd8b3a14edc988009d25495ba27ac060091f949bfb763e30⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨335,112882,0xad829e5d9bfcc7800a7ba528f3528f9b00abaa901fcc906a000a5d44004a41a08e00a993616532ed22400a383f3718bf670600a734f7cf9082473009fc2eb8a6ca155b00a3240bb32ba601b00995e22e4b972ad50099189d6b7710ec4008d8975065ee50d3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,113932,0x9f6cd6ec9cd509b009f7a914e69e5bad009f839573b0027fb009b4fda7ffd7d675009b8f9dcd839b748009bb3f29919836f14491c4475cd1f266000952e600187c05e300959ac31f38fe22700a99d4dc261535d000a3d340351bed52c00a7c24b9fe6941a800a1e6fe63827d3c300a5a047a8ec69889009f89b9f9de00d0a00a3317a57ba733cd009bcb008c989a193009f02d4df19c60640095dd18967ef68f40093fca3c82b9c61c008b0045118ced290⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,114926,0x9b7df00a1f16dc7009b8b9c94842c61700000000000000000009771b6b65a11f000097b72c8503f4f7c00000000000000000008f532bc80916cd500917919d8f64f55b00a5b04406d8557d9009fe36653814623b00a3d39eee26a9300009df4d06bd4792df00a1afc7a0010a535009b952854e6f5519009f43cfe1045877c0097e5967156e99f3009b32ae2b96c87e7009316322fe110fe70091305f60d59c66600872bd2f558ba9d1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨277,115035,0x979fbe9f46957db00000000000000000000000000000000000093bd6f51636ff380000000000000000000000000000000000008d073d14b413b6300a1c4aef5bb6879a009bf6f7de7a145a4009fea4362ba0d1c9009b0552f63a2f44a009dc7ec0b5dd2f7f0097ab31a32418466009b5bc502302b5320095010e5d8b528cc009755ec5e6bbf96a008f08abc12e5d1a9008d557146a0d9d7600831e5521aa78111⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115033,0x9de0b265eb5c92400990948b9a9960a1009d04400e437a29e0097139ca5dd2f72a0099e32100add68ee0093c056dbaa9617000976b8c3e1d202350091005f3e84a5ed6009352ded02fff5a600898ff72dbf4c67900893be6119123512007dada6f96c9e912⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115702,0x8fac148b7b2d37b008fbb44cc99278ff008fc5679fec49358008b8fe70d5517023008bd5d5b6961221b008bfd5e7520f67170083208d691d0042d008576b861ad780ae0085ea2d3e4497d340099fc3511e276e4c009517caef13a2918009910b26101e5d5800931f43b1a8dc5de0095f1bc34104e09b008fcc1dffd92f473009369817dd77e47f008d0b1b6d37d27ba008f33902c68140d9008719b3c6013ac4300851af34fd81275b007b2d80ebca616fd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116047,0x8bc44cec985ad72008bd3c14384ffd36000000000000000000087bfb8aee19b0e6008906efdb2c8e6dd00000000000000000007fa79c75c185f7c0081df1610a88899e009705df3786cf9fb00911ffa73b6f90b2009518c8856edd95e008f27e0b56fba4f4009301e2d7d3eb757008bde64fd40668c6008f822ff708152710089209d0e2d8277e008b720cd44d44e0d008354903e872c1dc0081630a1b623b36200776e69828519db5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115460,0x87e64591decf8880000000000000000000000000000000000008506d4102a335a00000000000000000000000000000000000007d0f5ed242163a200930b8ce3486dc49008d2665c214ba383009120866f2a1d43b008b30c8a98c45b44008f0bfa8a1564b380087f32ef14ab1e8b008b994da982032ab00852e0ef106464de008794b0801a84d34007f362d85dc06edb007d032e989a59ae4006d70e84919b624f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115057,0x8f0f9b56f846d2700892aefd033a88bf008d2582722798731008735f89cbe4566d008b1004db616c9a70083f76c1e5d332c8008797908b1556a5600811c13be9a82b02008371a0a64e38ca70079462517ac5680e00732dcdbca949cc400653ffb22a49086b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116011,0x7fac50c38c209b1007fc3976c33bcd13007fd0c53c0f76148007b4eaba6814b518007baf759f50b0cfd007bdf1c48500f5fb006f98e853523e0bf0073ee489c5fb59ba0075520eda0cc7540008b11141d48f796600852b7c5c30f921000892313fbe952e5f008330d86180dd6460087051f965eb2eac007fd9c014e59b56e00836cc06d32c33eb007bfd36ceeb691ad007f0dd47a61018ab007587ce9d42e642b00694e3dcae5de12000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117674,0x7b91ea07950d1fe007ba5ed9177dd771000000000000000000077382fee92b9d0e0077952b97b6bf86600000000000000000006b3401a8bd13fbe006ffdb09995f239100870730144d3cf6100811edfe8b5f93c600851440a99e6e848007f1f1375a7f79000081e6e279d4b96c3007bb3321ffc02fcd007f529a2b0eee75e0077ce7ad6f892007007b132b0ddb2560400719423fe12a79810000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118733,0x777f3940ff81c770000000000000000000000000000000000007348b4f8589a3a4000000000000000000000000000000000000673d9b4e1e0df9b0081eca9fb12dde41007d0b75ecc71b21e0081005c3caf42d2d007b095971618d946007dc068ad5bcff2600778e52e1cff864b007b37fe9c9306ecf00739c8d92d4dd39a00770799b48039ec7006d30a947e6c80a90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119483,0x7dc538500839dbc0077eabf49572ff34007bd42358bedfe4c0075e29173b1a14830079941062efb630e00736268423ffc6220077107f8c13f6703006f47dbd3552c65f0071a3556b6b85ff400637bb10445ff5440000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3049309286462282507791186891288410163278172839526364006015338

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
