import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,30⟩
def factors := Factors.ofNum 4285 5267 4462

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨58,65538,0xd5cf67bc33e00aa000000000000000000000000000000000000d72dc0dcb652ea6000000000000000000000000000000000000d75f60ee8302ed400d90d897d040f2e000d505ef6895edcb600d967c2d47998bac00d55dc14c97d12b300d9dfa22560b301400d5cfe97211162dc00db3ecb9ee96906800d72f63b44bf0be800db9f92df7c3042700d76b80efaf1c7d700dbb8d1607e7b7d800d1bd1eef2dbf181000000000000000000000000000000000000d725b6f530cb245000000000000000000000000000000000000d77e47aa3a80a6a000000000000000000000000000000000000d7bc0ac3fae5a0700d57a22f3391f32300d54c3c1af26fff400d5f8ab3691d17dc00d5bb848f0cc314700d750445b31f58fc00d7260a5ab67d2b000d7be682c7d6967e00d780623fd23489d00d92105d942899f100d7cba22b7ccabf800d91ea131634027e00d1e7ce3e57f2072⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨162,65538,0xd7a131f37ec2db900d758746702ddaad00d7c5a008dad060400d773880ac2c6cb100d7d9ef9283950fe00d778f69c125096200d7cb05b4fc1a6ab00d7539507627748700d764c5809a2b4f000d56eb641a3c9ce600d34d1a3dc00f2a700cf509eacd8a2ac1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69123,0xd5e7d94d935d6e300d5ee84b9fba62b100d5f2e61d074827e00d5248b0e5d3127700d53c8d7dca6c2a300d54a3ba575af4c600cf484047b2b5b7900d175476d1becd4700d1e6cc1af12932400db84d4dc644694a00d7541b161ed366600db66a2676b03f8b00d734d943384b44f00db333ac38c9c8a600d5f5e21b559016600d9d202f9204f61700d552e9fcfffc7e400d90a4356f2a268700d31622bdc83345300d3451739e28823000c94f49bf1d88e7500d5e50dbf74f2d5f00d5ebb92bdd3b92d00d5f01a8ee8dd8fb00d5227034c9bd16800d53a72a436f819400d54820cbe23b3b600cf3e9e2d838250b00d1707660045321000d1e1fb0dd98f7ec00d916c30b336ac7200d75257791ecad4200d901e4354076d9100d733381ce9fada900d7bb1c4a6855ad600d5f3168d37257e200d75167c80aafae700d550cf236c886d400d58225984f542e200d313ba373c666b700cfb3c226a82c7a400c93ba0123d877e2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨600,76421,0xd3db78a0563aa2900d3e26255f26cc8a0000000000000000000d1eeebe1a77c1c500d30b3208a6309340000000000000000000cbd73a1dd20d04300cde2b8fe8a2899300d9f5d5a0890dfe900d5a79ca10bc40d200d9a05d630608da200d5582fccafab4b200d93bb85e9bbf64100d3e7265306e252600d7a1717fd819f5200d318288a3989f8400d58f3e29368b94a00cf5495a4f817e9300cdc244276537bd200c58983f24dc706f0000000000000000000d3d53a49acc652200d3dc1bb93fa1e030000000000000000000d1e635de1cff7ce00d306c16d4c164f00000000000000000000cbb45a397ba03f000cdcfcd3f63b3eff00d76a3dcf27e756300d5a2f0392a68dde00d72db77cbd1045400d55432f8af61aa100d5caeee5a086d8b00d3e0da13530ce6100d530c2b100533a800d313aa39ffa8f9b00d324620e1b8aa1800cf4aab8cebccbe200cb3e3a4bbcaba8d00c541ad3a9e608e8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,81676,0xd185661beedc732000000000000000000000000000000000000cf710656f0f9bf0000000000000000000000000000000000000c98668086c78a7f00d7ef85014dd980f00d3981b7e1897dd900d77f51dd0d20f9f00d333d1a8fc8616700d70af5ff22160c500d18a847523f5ed200d53d96e23088d8900cf8bc84da6d8d1600d303bdae109a66000cb64d0863c6a1b300cb0c6affc7c73bd00c180520202d07e3000000000000000000000000000000000000d17bffc4e1ffb30000000000000000000000000000000000000cf64b18c75b418b000000000000000000000000000000000000c95b972ffab736800d567517b200ec6400d3906cd76c98dfc00d51739c7387629c00d32d847440c6f9600d386437d442453700d1810fe2286292200d1d2e1bd61facd300cf7f2b47d8fbc1300cf7ffa9c92e9ea800cb4ced18351d3bd00c77f2ad3ee3bee200c137e1166873d00⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨449,85921,0xd32a2dba4dfcb9200d1412da60afb2a600d1b74ee53034fe400cfc72e92adbab3800d11e5e1460aa4c000cf09fbbba6d445800cf38193c5c7c1b700cbcc43acfd60a3900cbb8fcd11bc500800c711ee69f1977b300c3a724c13765df700bbf40b5f8d8077a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨310,89787,0xcb33316dfed212600cb3c9aed7c3196d00cb42c96ac3c614b00c7869bb5c91bf4f00c7c7b1469352d7900c7ecc6cef65445372bf9fcb1740325ab00c1fa9be25925e0200c3521a11efd8e7300d31cdc5d15c9e0500cdc3eb8e9e3cb2900d18c2ade99e11e500cd2f18c5027e29400cfde6d1e91e91de00cb46ff8e743ec1e00cdd312a681ff2d500c90227882e4f92000cb113263a196f5100c385ffa003c6d2b00c1bc211e47f954300b9651f79b8699ec00cb33f2927f4337300cb3d5c11fca2bba00cb438a8f443739900c787ff24cdd508a00c7c914b5980beb600c7ee2a3dfb0d58f72bfa7f141228541a00c1fd4457836ec5e00c3536e4c84fd5a000d171abb132d541300cdc4daae5c93aaf00d102a6d5d1d123100cd2fbbaf2eee35600cf3a033f17863ed00cb47c0b2f4afe6d00cd35ce6b202577500c902d93fb0ac1bf00c9737eee5df784600c38753da98eb45800c12a709a8935cca00b968c90a3836148⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨424,92689,0xc76e94b7769984100c779467d8b241d50000000000000000000c3e19712b81e22900c516292592b2dc30000000000000000000bd59b8dc49ac4c000bf57c06e0ba1cfb00cf6b71593285f9400cb1c94f386f15a800cde9b0f4f010b7200c9715949db732e500cd1e691f8b06c9800c780b811efe63f500cb14464acdb428f00c52f10738c4e61700c75e95cea17a9d500bfe72d3ed9baab900bf2f81ee6c7cb4400b5d193e6c4ac4e10000000000000000000c7702e2cc887f7600c77ae46a43964340000000000000000000c3e3d333b4694f200c5175575766c3f50000000000000000000bd5932f85742c9f00bf58f07c1410f0200cdd8b5cc7e2b45100cb1dc5b8951c89400cd407894348cd2c00c972e4c18a6a66c00cb789a77d71936900c7825909a60ef1500c96e42b4605608a00c53045cdf1e057b00c5d73912620dd5600bfe89d6fbf433d900bd9aac9cea0fbe600b5c1ac2f59e89d3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨457,93966,0xc3bc052d10ac84b000000000000000000000000000000000000c13c9291526cfca000000000000000000000000000000000000bb242dfba9f79ff00cbb6fc603e796c400c755ca99722a6fc00cb243e921aa726000c5b6bbe38f678fe00c95318cdb5cea9a00c3c60b3fd93fa5600c747c75f7e6bafb00c163a63193297af00c3a7f225cc3b01000bd02c9e7abf653300bb7148082511d9100b30884593913a4b000000000000000000000000000000000000c3c6ed0d1ba3cab000000000000000000000000000000000000c145f23f6958818000000000000000000000000000000000000bb353de2bddd3f100cdf5bc83a06797c00c75d7d9cfe8514d00cd4e04e3cd267aa00c5c0a646e2c74a100cb8391a15d83ac400c3d0fb598b835a000c976a2074ce5e4a00c16d1ea7e2ffc6200c5e48beae36490200bd0c1cd77c4ee6a00bda6116c0f1e5e300b3053c24f26993b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨987,94451,0xcb29545b24ab76900c3a5726d533276600c989c1e2e5c6a7500c30d67435aefb0e00c7c563013f9a0af00c11535217a2fd8e00c5aef2992f5d7f600bda50225297439900c3095e3a944e6b300b90a905c1248ec900b9ce1474763e45200af2ae61270ae8d6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨587,100391,0xbd595526523c09500bd64903a9e7479900bd6bf07fb2d656a00b99b675aa36a40b00b9dc8ec649c7d4700bb00d73d8b5714f72b30a65c3b9485bf00b51101d65459a5c00b56754da523a37400c5d60e75fdf64f600c140b04ee868e0200c524707750d165800bf801adea44c9f900c33b33e05af593600bd70f6f6e4326f600c1168519b66013500bb0c9e9893ed89b00bd39c576723934000b59c29a2603f88400b52ead86bf5bf3700abb5db2cfaa3cdf⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨310,101523,0xb9a0cf31a5e1f1600b9ad145df61997d0000000000000000000b7079b190fb3f0100b72dd4101c93be50000000000000000000af987b01706d5e600b175b94b5549b7d00c31dd6ea5b3596900bd7ebd8b9a8afbc00c16060f9f6c98e500bbc6f5bd585b41a00bf7b097a538102000b9b5a093c582ff200bd559085becc2c600b74746e3b0b553f00b9a385a223e988e00b3054afab7fa14000b187b66e655dbd500a90540563796fcf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101676,0xb703f121430e451000000000000000000000000000000000000b36441c507b8129000000000000000000000000000000000000ad5029ab2d154b700bf5a42048189b2c00b9cbe5f83e3af4d00bdab131285635c100b911f0b3e038a0400bbcded44e5e078000b709a9950f98b3a00b9a4d49a78a511500b38d1bf57c053b400b7056da07a9bd2700af1af1b192054e800adcba8e43d9f93a00a51c1bb7b379689⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨449,101873,0xbba9ea4a798053f00b71820f6894cc4000bb05f654b26039d00b54caf9a1d997af00b919b75190ac8ed00b33fa8d1a55b38300b5f7dc1483c818e00afc8180b58f441200b327d1854819dbb00ab0f15cc13e516c00a9fa92b67f8854b00a1105a5035c87dd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,102986,0xaf5defc2f618e8000af693f809fa8b4c00af70ad579b4f26c00ab9685ac413290600abd70444cc0c41d00abfbc3c7f08c12272a3e1e8754dda03b00a702c3b70d6f11400a756ae4b69a1dcf00b9071851605e88400b354d49a20bcc5500b73f35fe43c45e700b18e409ceb3387c00b54fd6cbaef869200af75bd0d8bee12d00b321c0cc3a5404500ad098ab9b941aa200af3dcb983d92c6e00a78a09cfe22dcff00a722359e90dcd0f009d8535c8d3a0faa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,103900,0xaba5cd15080b6d600abb2356489c2e280000000000000000000a903eb1f8b1dba100a929b9af646b7870000000000000000000a18b54a4e12fba500a36491bd74edfaa00b53cbd7cfda277100af95ca29bd129b100b37d9324e6fe9b100add75a44d7134cd00b190ff18919c85f00abbad9e34bd65a100af60b452581fe1f00a942e5e5fdaf98e00aba57e4fac434b100a3f4079140c83fa00a383a0cf096f6280099f0d3d9925111a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨341,103995,0xa906a2ca6140249000000000000000000000000000000000000a55f2a4812108270000000000000000000000000000000000009f47ff2d1ef5a6900b17e867cd86da7300abe6a8ad5438e9c00afcd4163ce2c3df00ab1b5ac2086916300ade7835df4045cd00a90c6c49d67823d00abb1af01e9df60c00a587880e438c73100a906c5bd331eb2000a11045e7201fdb0009fcfea16ac6b055009712f35d2573bb2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104151,0xadd55ec15ff85d300a927f3d6e534e9200ad1a6167ae356c400a757c34d7d6e99400ab28fa6faac67e100a542fb7c174752b00a903b8b42218ee200a1c2d03b03f299c00a52ab84f1475985009d0a63d8866382e009d01d78378d352000930f625d3e437b0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,105193,0xa1631a4ee67cebc00a16e882699ab44200a17609c2b0377b7009d96dca3e242fc9009dd69c14c7709cc009dfaeead0eb8aaf7295e6fd3b793cf2f00990202e11009ef30099547962d8ee18300ab21a33eff5368000a5682542cb9a9fd00a958224e0cba46e00a39c228f3bff28900a762bd84e02121400a17b26f0b9aa85400a52c5e1b1568467009f08fd9d8cba7ae00a14575b2a3d41ca009986f1312c629fb00992e7edb8a6ef87008f89c9917ee8838⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,105976,0x9daf492d6a24410009dbbdb8e23b05fb00000000000000000009b0702437830c2c009b2c948de25530a00000000000000000009395dacee5647420095682e09581688f00a75d42e09385ca800a1ae034898b827100a59cb5640eac9ef009fea1465de9d79e00a3a9e47627811d0009dc49d36f31262e00a1709f626c0aa2a009b459704ce5ef76009db3c297a6e6e3d0095f5dbb635120df009599872eff13e3f008bfe47d4ee7c0b5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨314,105926,0x9b0eeb5c1b17c220000000000000000000000000000000000009766cadef68d68f0000000000000000000000000000000000009153b5ead1871ff00a3a7a98c7551e49009f034cff308619d00a1f5d1959411e84009d28b8d4f157af000a104d7c9f9052f2009b14d0571d79e83009dc96cc564569bc00978f259f1669e75009b1280950f50813009315b1bb76bf1690091f02220dffc22900891e88b166db19b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105970,0xa105855638fffe9009b3da89a2e9ff80009f357109fa4e11500996b000e3f6ac4a009d407f5dba24193009750579accc8fca009b14aff9176b7770093d13db9bf1635c00973c0302cf061d6008f1585301c0ad3d008f16ff01d1db706008509d3c8198ceb9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106617,0x93797120351fe17009384d613d753b3500938c70b454e2593008fb71b886190e2a008ff68f9bd4df70a00910d375c3b112c7008902ac6c36047b7008b213b96dc09371008b7157ed1ddfa26009d4098f0c13189300978476133b69e10009b78129c02a96140095b7107bc4fc4e100997fda394f370c600939179d25d17ad1009742e269a0f536f0091187cee10018c900935fdd1fc9b13ea008ba4273ea3c94fc008b2cfcc9b6b92f800818839294f563b1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106846,0x8fbd37fc045194b008fca124cdd12f7900000000000000000008d0ddbc206f2a02008d3438e064153680000000000000000000853b38da2227d7b00875f69834a5597e009974bdbbd52c3090093c280628f1da970097b4500e294c21e0091fcbf633bbe1250095bebbe13ab9b50008fd2e30e4eded5100937fc8fdd81fa13008d4d58e88224a4e008fc0e5f2625e96e0087f0e4b7d6688a800870a7eb1a4311350079648a950c219f7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106626,0x8d0298e849d776f00000000000000000000000000000000000089479b7fba1987d00000000000000000000000000000000000081599af7f16e2940095a4a0e71ea32f2008ffc35ac79a3c2e0093ed8f2a46efe68008f1fe32629119a40091fafcd6148b619008d087a47ac72991008fb3f2528295de600897085b87e69b79008befd99831955570083aa93bea0ba58a007f0a08da12fbb170071d270a800b23d2⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106957,0x91d8fd5aacf5788008d1d58e1d22a91d009113b45e4882bfe008b40656948cafc1008f166be2205509800891e59ef6ed3dd8008bc96153d441a5a008567fc60500411e0087c3c14ce542624007d95c98f03cef2b0075c19136994043f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108893,0x83fc0edd35e152e00850b44c5ca57d62008512c3d407b6e77007fa141b59a037e400810df4526f4b17c00812c2576d1210d70073f56864194c9d300793292bcf301db10079a3b0c6b22b8fd008f00f34447487f4008933b25f43bc263008d2421b83a62e2900874ec4c21495b8c008b18d47c026652c008517df6f0e6f7cc0087a32c1fb9d98f400813f385d1fc12b0008340bd13b47cbb30079e690952320d3c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111602,0x7fe04ba13995fe8007ff79b3b4164d7300000000000000000007b7f3663c46c69d007bf478359da006a00000000000000000006f79ae7d09b134f00753c20f2973ccad008b03b21ae565de0008533bef963201a100891f5767cdcaa08008344c8effeaa93f00870af41cc26448b00810388f43ccc4c1008384d15e80ac0b2007d1e5da159f0de3007f43e470e82c4b50075f5bafb3847f460000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113529,0x7bc7ff98f63e357000000000000000000000000000000000000778f89f104df2dc0000000000000000000000000000000000006b85741615dc1370085f11815e6c49e70081245ea1b52309200850e509a892862d007f2f046ed8a29720081ed43f10b9e742007bd9cd75ef8f015007f63dfb3dd8ef550077f8b86cee34091007b3408d0d36ff1e007179ecb2eed87580000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114824,0x81cc17e57c9e423007d0d46f68294923007fee217b12af560007b1324b0ed36fab007dba87a1e299db90077a284050bea9d7007b344b24528a11100738c858186f9d060075e7aa75d05d62e0067d1952a0e057d10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 221637410357826400539708399918992786015946459014013828413957492

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
