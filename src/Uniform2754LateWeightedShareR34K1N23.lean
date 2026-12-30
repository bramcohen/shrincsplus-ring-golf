import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K1N23

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,23,34⟩
def factors := Factors.ofNum 5673 11177 6406

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d55f07fa878c50d00d55f07fa878c50d0000000000000000000d75f07fa878c50d00d75f07fa878c50d0000000000000000000d95f07fa878c50d00d95f07fa878c50d00d1b6c9f9296f65100d15f07fa878c50d00d3b6c9f9296f65100d35f07fa878c50d00d5b6c9f9296f65100d55f07fa878c50d00d7b6c9f9296f65100d75f07fa878c50d00d9b6c9f9296f65100d95f07fa878c50d00dbb6c9f9296f65100d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨945,65538,0xd5bb6669924d1ba000000000000000000000000000000000000d7202217b3fcc67000000000000000000000000000000000000d74af9da06dfd7600d901e58db2e606400d3f56a3d925c44c00d9583b74d533b2500d54ec368dfe313200d9cac555d06a3e400d5bbd6d958df36600db307543eebf71f00d721a4e652d0cc200db8a7c13dd3b78600d7572b71b06d38400db945eed0733b0e00cf3ca666a7b0b05000000000000000000000000000000000000d92cd8762e38e7c000000000000000000000000000000000000d986d4a2a573b4c000000000000000000000000000000000000d9c05fefb34c8ea00d77fe3c0241263e00d75466fd497d55000d9002e23301c34900d7c66930cbf52f700d95545ac037353100d92d252a2ecb6b900d9c4553f31a911700d988e4631e176c200db22fb76087613000d9d102f96819fb700db1500615306c3200d1689c94ea1da80⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨1235,65538,0xd99994daf5ccd1100d9534ec8435b55700d9bb4e60be015e100d96bf35151692c900d9cb0fdafe36be300d96d3d0f2b4318200d9b3e99041c91e700d94011887641fb400d93dfe9e628d3f200d729a85492c578100d1bf98384df40b200cd302b3796914c7⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨441,69955,0xd7a9dc0450c43aa00d7b05255744750000d7b490d7841cfcf00d5d213bfd25bb5600d5ff5639c5da29f00d70c90055b04b2a2ccdf59cdb156ebee00d1cd486c8b1695f00d342c890585598a00dd67cae31f4d61c00d9399718382553d00dd46ab7fe3ae38600d917aabf38f0b9600dd10a29e476818000d7b7751290acca600db8a5aa25b6fe8600d714bea8a8afb3600d993733542e8d4e00d37b2cd4dcec24200d147fc01062edf700c78ec6ab0d9918800d7ab1995be6d6ce00d7b18fe6e1f082400d7b5ce68f1c62f300d5d3e70df85b34c00d70094c3f5ecd4b00d70d79ac6e047272ccf07d868c6b3c6a00d1d10eb733fc0a500d344abb5acc852d00dd11e9e71d67c7200d93a5b5fc511fb500dbf31e19a58470c00d9186336c4055f700dba2026c05385aa00d7b8b2a3fe55fca00db2fea7e54721e600d715a84fbbaf73200d938940c33fc69b00d37d0ffa315ede500cfdce0bb26b82bd00c79b209b3c8e030⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨768,78010,0xd56e558efbc145b00d5747da66f6f8b10000000000000000000d356ec790e1f0f100d378b3cc6c5dde00000000000000000000cb4db30c89449b400cf048ffdd1656f900dba640d5d83679f00d761e6d800c944600db558cbed71011200d71769f6088cf9900d9f2a84d648baf800d578bd4894c2b2c00d936d41a1d3c44f00d38ef76530016de00d70b02409c6c0ac00cf98008aace22d200cd1276dbf632beb00c39b4ce32ddce1a0000000000000000000d570b0da2588d7000d576dc9d98d57bf0000000000000000000d359c8ec8f30a4400d37ba2fb54a60f40000000000000000000cb600d8e8085d7900cf08dd785fb52fa00db43e001c909a9900d763cd17f812db900db0724610838d9500d719016758a8ea900d9818f64d0e776100d57b1ec02851bac00d7e3578a5e5ca8900d391f27715f549f00d5a1958ffaf328800cf9ca91906574bb00cba90f4e963b6b500c3a083b1433dabb⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨818,83662,0xd30a3672a01771b000000000000000000000000000000000000cfc6c332d065338000000000000000000000000000000000000c7fffbd8e6c769b00d9756b819802abf00d530c3e392d9f2000d91888bd323ba6300d3bcefa66fb5b3400d776bb15fb3166f00d30e5240616f7c200d5a343f7e59296300cff0759f7bf316300d33207f23de9bda00cb57951f9b8521200c92080e8390cdee00bf5503129916e14000000000000000000000000000000000000d30d06d36726b06000000000000000000000000000000000000cfcccbd3d157227000000000000000000000000000000000000c90dbd4af4930fa00d91fd1988f4421200d5337495c25cdd400d7b2aa2af6bad3b00d3c11f122e985db00d72371d9f48816300d311281c7a3702f00d5483bc5765215800cff6b0f677c69af00d1e3353bfdaa93a00cb5effb450f42a500c7c5a62ac4f1fe500bf5d8213a5470b1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨896,88065,0xd5aa9edff03a5ba00d1becacf7dbc98700d530addb01e9c3100d132d418ee228f500d37b4bfe83243fd00cf543d77306ae8f00d180a0fc3e3797100cd0adc4096797ae00cdd177e920c2fe600c592c86e4a71a0300c38ea6ee7e2b2bd00b990e466ea2cd58⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨780,92187,0xcb570e21c2db41900cb63184f33c353e00cb6b00986cd4e5200c76e18a7b39b99600c7b991571ff420400c7e49200d18a98a00bda648bc69f0fc600c14a268fc7895bb00c1c6d5bea820ba400d3675cbdce42cd900cf1a23db25130be00d1e430d379ccf7700cd6cdecc964d35600d11642d11e42b2900cb7063ba592e50400cdf3a6d921217f100c7ffdbb4b5ceb2200c9d558dc9a9421d00c309924675c98d400bf793b4271c6e0b00b5fa04faf62ce6400cb59a24e74744bf00cb65ac7be55c5e300cb6d94c51e6def700c77283d9175222800c7bdfc8883aaa9600c7e8fd32354121c2cbdcb2540dd8b42200c1501cd664e445100c1cccc05457ba3a00d37d1653a98643000cf1bc5ccdd88f1d00d30282c86de6a5700cd6f17eb2939bbb00d12afb12234e25600cb72f7e70ac75aa00cf1004815880c3c00c90223730cc29d900cb0a198a909afe300c30c8d69c47702100bfa37a9a70f761100b7031e54e19a3a7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨783,95704,0xc760da2b17adf1700c76d60dd65d77770000000000000000000c376017d300eb5800c3c5b377c951e1a0000000000000000000bb2a25f72a636bd00bd88a4fc7569af800cf975f4d968e1a900cb3ae5a8a4efd5000cf07efacbfc1bba00c9867fcb7427b7f00cd2241f2770b62800c7761d2f1d2516a00c9fa82659af0f2400c3fb09e866fa61500c7056931c8608d800bf29c794c26cf6000bbaf545d0e2f0fb00b31dc0013caff350000000000000000000c76672f91ff3beb00c77308efa6b3e650000000000000000000c37ed1658b1ebf800c3cede10577530f0000000000000000000bb4c933bc316e6b00bd976bda7d335fb00cfb1266ecee18b200cb3ed658a28b08f00cf1aaea8f67cbd400c98bb4b5867b42300cd38aa8eee9b3b900c77bcfa80314c8700cb13d377efc127e00c5023706900689500c723c06b8c0108400bf31badf8273cb700bbdbf9cd6c05a9200b329cd63a6dc6c5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨754,97691,0xc36df75597c5a79000000000000000000000000000000000000bfa926989c005ef000000000000000000000000000000000000b7c6326f68fa1a100cbad88adbc0b85800c749274ed394f4900cb10e91e9567f0800c5903c5e2f9b04100c926d5b7af687db00c37880502783a9700c5ffe04d6efb8d500bff5650e3d2428200c31269177e9a80300bb0901eca9607d200b7d3c7310db025600adfdba18a240116000000000000000000000000000000000000c37cfcc588cb0c6000000000000000000000000000000000000bfc1d88b0b2363b000000000000000000000000000000000000b9115f4764838fe00cf90683d141f2d900c753f6928fd53e200cdfccf1f8cfcb0400c59e387d41b494100cd12d791aebf83c00c387a2637666b9100c9dd2a73aec8f6900c1076570563b0f000c5ff9afe55817c500bb206468cf7413100bbb40edb362687700af2cb5431826ca9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1892,98675,0xcb98315fe6a209200c36134dd4ad8c4100cb00b513917072200c1aabd87d313f4600c911bcb0ffa644900bf8e910adaba78000c5d0df3aca59c9a00bbfe8aa9a51404f00c1d708c113ce18400b5ae749b4b0b97000b7776c7595d4e9800a9ef5a56623c7f0⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1112,126020,0xbda257eb846bcff00bdb5142ab93444700bdc16234651b45100b9499c6be874dc600b98eda9baa1635a00b9b64ebf50b08de2caf5864c951bd93300b1ea6266766260000b351780608292aa00c93bc12f893d48e00c35b1e3a61496e700c736b1cfa2c214f00c144bc438a7461000c3fdc50cd3c51b300bdc9c44de73ab8200c1491445b71ca1f00b9cf57eefb8196a00bbdf7fbd204f1a500b389f1635b384bb00b15067c37a9c9fc00a71e4d962f4f2fe⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨268,122553,0xb987dac1b31761700b998ad0e6cb594b0000000000000000000b5498f712e7beda00b5922cf5a52a30c0000000000000000000abb31051360028000af1b36c2392253e00c51286d2ca1e4ba00bf29b3ee724c4b800c31591eded1d9ec00bd1eafe028b231800bfd7b3df96de6b700b9a4733be6e669700bd4228d9d36c69200b5c2cad71d4429800b90c9befe6e4cdf00afb18c6563f112400ad4ce839e3b8b2f00a32e8286160fc90⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨310,120457,0xb584c1697f9316c000000000000000000000000000000000000b16f9c47eb37829000000000000000000000000000000000000a93906e7ab381e900bff13056264e07600bb0de9ae0de93c000bf002eddc12198900b9099eb81174a3900bbbf1393ada3ea700b5919c81cc1098e00b93bea9fc494ae800b1b482a5c778da100b516075edb6aa1800ab75d7a8253a6ee00a9558bdc0eac6e5009f03eb372ebda83⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨349,119351,0xbbd6f72a6bb20af00b5fda403ddf6d7d00b9e9a000f38dcd800b3fa1bca6efbaca00b7ae65b0201cd2800b18021b322f1ce600b52dbf9b435aa1200ad89a408efc943e00aff677f63bc18d100a5c3121fd041e1900a52814bf14b0679009933e68fd6e5881⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨291,119883,0xad46ff0e390ec4200ad5496d6ceef31c00ad5d8442ea9673800a904dec9b205f8800a93c8894713cd0a00a95c3feabb0a8d92c9dbd64cc0dc6af700a16986691fa944b00a1f5283e55b929200b7c73f3828bd93e00b1e79f250718a7100b5d557aa7a95afe00afde9ca21e37f6c00b3946fbc7ca257700ad63994de65eb8b00b10ea88b5e598f500a970602835c99f900ab853501b5158a100a3254e7ecf50d15009fbd8e63cc9f9bb009592f20c8b5473f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨237,120716,0xa937fd2b59ea1ad00a944bc7ad1710610000000000000000000a5011a0b66223c500a53b25bc1bf6db200000000000000000009b3679a49b436f9009da4cc41bac25df00b3b12ada77b74fd00adcb631029cf70e00b1bc121c88f4e8000abc0cda38d3741900af7e8c41301b0c400a94da6074b6553500ad05bab8c8e99bb00a5620565633b33000a7a88744d40db38009f433f0392daefa009bfbe1f776866680091bf5faa7219b64⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨275,120834,0xa535b0468c2f83d000000000000000000000000000000000000a11c68af7ec278700000000000000000000000000000000000097cb0743bce984200af9cc63f7fbd5e000a9b31be8fc45dc100ada7881a2226aa300a7aa2ef581f731400ab6f3b7e114c6a500a53faaeeab7d41100a7ff4478adf42fe00a153298f28536fc00a3b4b3d5261fb0b009b1733a0e384cd20099095b00b3e48e3008d834430621d14e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨316,120885,0xab8e4db5d49a54f00a5a109ecd13b3b200a9986e941a35d9b00a3983c84e5b0e1200a7615b1dc1c969d00a1306e62ed9389e00a3e51e88f317bf1009d2f608f1c6f3fb009f89095128247d600954e332ac13870f0093cc413f9d9dcb60087c743ee9c8f881⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨256,121943,0x9d0161e48a10056009d0c27aef6141da009d133aebe78a04d00979059bed2f4e5e0097e6263f7c0b66800990b84a934047a02c8d51bb3e426c24c00910dab1e76231da0091751f53a6f0cd800a781daf36d494b300a18f7854c970a6100a586d3039973f67009f80fb8d4dfed8300a34a44646fef5a6009d180ce7e6807ac009fb03208af7a31800991b0778324c33c009b2e863c1bd04720091b46fe1e130f2d008f586ac59024a8400852bdc9eb5da17d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨202,122944,0x97e8c078c1a5caf0097fce00085b4e110000000000000000000938937ccd1aa8be0093e28c6d0e5b906000000000000000002c89da25ecb1c6a8b008d3b6da7754b8e000a36d78a061c6167009d76bcba8d136a900a16fbe22e89bddb009b672cffdb77a43009f368d60350b7780099057909ce57c10009b9ff36ea0cd4f100950f30807ccf0a400974955a6ac6d562008de2fce81437fa7008b894b9275af19e00814f0a00e4e0fe9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨240,123045,0x93e3690250abcc60000000000000000000000000000000000008fb28bf0db8384a000000000000000000000000000000000000875f33422e33824009f5a142e03f310f00996106ce71f061b009d5ca61051c3ce3009753664d70b80a2009b2890e5e38de070093f31aad4daf4b8009794c2d382335d600910357c4adba8f2009352ba8154642f10089a417e06ae689f00879c9469f51412b007d25204945d4d06⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨276,123007,0x9b4bf4070ca5a6e009550bd5a1a1466600994e810b66a2d5c009343de31a684a9400971c44640917307008fda4718859a69500937f5fd6c9ca69b008bd051be1a919ec008f31c063b45037000850077fcaf03bcc00836957bc715b1c1007762097db3be36f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨205,123948,0x8b9140b82ee4432008ba2091efec0cf1008bad0edff08e1f1008734bf2f0765da30087766789d4528e800879bd0b5a7654bd2c7d08f832c28cf20007fa0dbf3bb3b83600811fd24072793ad009740102a77ce439009141814284e026c00953efbe89fc86d4008f30dd662b14a2c00930943ad58594b1008bb491511044914008f560341e34a15f0087b38e09fbeda180089daee80d14071d00815068e0ac732f2007f1495cd10cb5b70073db46e1963f2fa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨158,124781,0x877e2ee1def326700878ddd5208cec150000000000000000000833183d8218c6be00837610e3a786e11000000000000000002c79782954e49f60f007beadea7f2e546a00932e266abf1ac58008d2d27bc19abbc800912ba4086f5b65f008b1c86e0b779f56008df31987317ee67008798d4489e8c754008b4a39f2ab704da0083a3f8e2e3e3066008703cb45dacccd1007d764d30dbe7e4b007b3eec43aafb03a00710ae496fc88e4d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨199,124698,0x837bad88c3addf10000000000000000000000000000000000007f5399b78d8c2ec0000000000000000000000000000000000007717ad91be62dd7008f1dd2d762a241b00891be46a23b17b8008d1c3c31d9c776800870d7d2dd4de1c60089ddc36f2d9b3e5008387edae943b404008742bbef486df59007f945bec23cfe5a00830c8e3b1f7bf7300794861a01901ac400774fa0869f90b32006bd59cb972c1116⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,124501,0x8b125e958dd4dc900850f698e1c2cc850089114472576fe5c00830217572ff698e0085cb8cfd5d43dc0007f765f9ca15bf4500833332a7455ad5c007b6cb9e097cc49d007de7dce91da888b0073991f8014a6c5600731ec426e86cc5800671fc931396390a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,125098,0x7b431a2980712fc007b4fc8f1597d2b1007b583fae53140710075fdbf0f807ea260077309e15a12c57500774cbd30ef1304f006bfa60efcc08d52006f6a509d3bcc67f006fe06a33b8e1bb9008707974a24eb8c600810439b2899fe1600850467e11ab60c4007de95aad99497c10081ae9dc0f511d13007b5dda90167f44a007f14db932d6168900775e697acb5d26e00798596fc93f8c40007115a8dbabba5da006dba370b1f859fa006389012772a4bdc⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,125392,0x77315d8a4cf5a0b00773d80815c91d2b000000000000000000071eeae0c681ace800732cacd486819af000000000000000000067ebfb6f041f405006b86676e8fc43190081e997cdd83b2a4007be213534434cd1007fe2de9723361950079c528106e10dfd007d9126a18ce0028007745e0a35916eff007b093be637b987d00734fc9233b871700075a314094956ace006d28a29cc25c0ef00692b1f5b746ef8f0057ff813d130c778⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,125008,0x7327635fc734c450000000000000000000000000000000000006f04c4f17d1b82900000000000000000000000000000000000063f4cfb4294b2a3007dc306f7547b6a70077bc1a9258eb700007bbeaee0305e1600075a3e41c198edee007976578ba772c30007330ca35dc474980075f73183c94c8ac006f378649bdd940400719aee43f440b2a0067ca40fa9fa6b54005de3f00a1becefd004f49517361d69e7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124784,0x79a223825e2f0b500739c0821d85629c00779e62ca8078c0e0071857f1d7828a8e007559e049c0d757e006f17a4237222a590071c620390a68096006b0508ba6dceb0e006d515a3102b0de00061236a260a47e0b005379a646867603d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125973,0x69a9b3cbf16eea00069c38fa196f08ad0069d233cd920e000006508196b5499da900656109840e162da00658cd2ad3a9a21400576815878d9ae3a005bb85429cb5f933005d2d662feb9666f00757f4d55b62ffe6006f7824f5696fe810073761f8d0f493bb006d5c4c80124fe0300712d1a990f0afbf0069dc2dbb3262340006d6c62fac9825800065a87c15a1008cf0067978a00a7aea08005d5d6cb620b7ff40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127932,0x6567d31c5c409f600657cc024dbdb6e000000000000000000005fa28fc5b93f7ce006123172495e69b70000000000000000000530f3b093ef2ee60057c60da2b17bf7b00715039cf6dbcbc6006b47b7d9c85b188006f42a90c6a58156006929b523319e7e9006bfc7e0d34ed38d00658a994fb30daa0006930685dd35e2c200615575130b010a5006375712b1abb0ba00596850d767d36f20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129413,0x6133d24f0c3bf190000000000000000000000000000000000005b887837e6b38f60000000000000000000000000000000000004f17af3d7182139006d1d26e3728affb00671486429c26c63006b0e6e9285cd3c10063f009e4a4404f50067a48f8e885958600614289170ae070b0063f45a43000ef22005d0a8d0d59ed870005f482228c9c55c600550f67b65e056930000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130609,0x67d7febc40e822c0061c7d830da001240065baeeb9166c07c005f93d9f7e3bd5f0006352c9aabee7c83005bff463dbb8f7b3005f8709ddf5d0e3300577031eb92115780059ed09d9202480b004b4e5b3f6937e790000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 256762879256866176852927745991086579179647008285096738816
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 318291259599719116689453105057780394492323130154657926956
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 387893946678969939763915631027369909374620797496248622344
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 465972439150574686688997355670104969902863795045061943634
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 552931845867575958542562118254644689585194513245363841485
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 649180870396955876193705431830919269408722903353938347991
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 755131824321917575550739859258258284622231994781676561924
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 871200668691787158154408841113755732993523946819665255247
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 997807082991959259940141615857534180208817427639525669723
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 1135374561019058782919203437897696160890309430950485851582
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 1284330533061531425920224341041757767162095756987868238867
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 1445106513802995485185627442593440945535935436259161493918
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 1618138275384691520956647351131350788992345783757336046306
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 1803866045084074064889860397842988946840704046157593303136
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

#print axioms bound10
end Fast.ShareR34K1N23
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
