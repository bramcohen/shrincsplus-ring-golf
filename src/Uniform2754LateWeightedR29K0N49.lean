import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,29⟩
def factors := Factors.ofNum 4932 8418 5500

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d508616595281ac000000000000000000000000000000000000d708616595281ac000000000000000000000000000000000000d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨282,65538,0xd72b481e983d05f00d707923be8dfb9100d78f6e332f9521500d75fda92c3d97ec00d90a1c0f5aac44500d7d274a0091885200d961148f3aaede200d930adbccca064600d9c84c7c2f9074600d96b47a086cf6da00d9bf708adecd55600d3438f9a6d0e853⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨221,65538,0xd9277f9521e9ff600d9298fc67a8699e00d92aeaad5d3092e00d7ecf217a34905000d9013e632a7699400d907617b966e0a600d356c56bd8417e900d57a94df49a4f2e00d5eb0990b88bbeb00dd2c24a344f10b100d913c7c5dcd344d00dd4547cace5801600d928d2815666fff00dd51f1b61935f6a00d92bd704e67808a00dd43774d58edfb300d90b46718d910d300dbea0393d619d4200d717ee3e176555b00d7535119166ee9700cdeb80e9d84104d00d927b2ca9da578900d929c2fbf64213000d92b1de2d8ec0c000d7ed5492506238200d9016fa0810332d00d90792b8ecfaa4000d357f48769bfcf200d57b2c6d12641b400d5eba11e814ae6f00db54947b3d006df00d913f41db30f88700db71a1b5632aedc00d929033af7f2f1100db80ab9023c837f00d92c0a3a623381b00db71320b7ace9df00d90b77aee41da6e00db177ac7e520d4400d7183a04fbc4e9e00d56e6465ccb080d00cded70e144ee906⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨235,69399,0xd78526bddf9891000d788f629f4182b50000000000000000000d5dff153787d42800d5fae33346cc65d0000000000000000000d13091c9ed9a5bf00d31409a0b31a9f000dd3672b31ab37af00d90f7629cb8e11000dd1d2b92b1cfba200d7eab4dbcb8b09600dbe594fe93b027a00d78b9322a9c40a100db6c44a35bb4c0300d70630b2c35008100d992430f99c5a8100d37729485d5b9f700d352c54daf67b6b00cb2349361df94610000000000000000000d78524cd717cf7400d788f4d119eee620000000000000000000d5de766b4bffeee00d5f96c3dadc3a490000000000000000000d12351b84089b1f00d30d80ef0cd1bed00db63d069a8ca5e000d90fc2dde07ed6f00db47dfb1c20191100d7eb1c0fce58df200db1801d32704e1200d78b9231147937200d9a5fb0a163e28500d70576789a085e800d7d312ffa98189200d370aedf948815900d17f53fcd79461300c9ed1ff59d9ce45⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨222,77050,0xd573a5e22f4bade000000000000000000000000000000000000d38a856bee7df56000000000000000000000000000000000000cf173a8d4f7f1d600db8e72c66398f9500d74fc8ac9ca696900db47bc254d9f7c200d70e0f0df986a8600d9ea25cda3fc13e00d57778650bba67400d93c60c9d3bee4a00d3a066dd1c6dc7600d720dc33d33f97d00cfbf902fab238a700cfa8f294925a3db00c73ee3365eb8d30000000000000000000000000000000000000d5710ff2b39859d000000000000000000000000000000000000d383a2a0e518528000000000000000000000000000000000000cdfe8d481380cb800d9cbeaaec7d8f5f00d74f6f956525f4700d97bdfe1e70661100d70d462847b560800d91d0c4835a151000d574e28fc23a0ae00d771f247209212600d3997bd97c2cd1800d5532e265c5122a00cfa676e453c8a6d00cde80084c3382d800c70a630763e711c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,82705,0xd7b9595cb8d2f0200d535774b41899f900d75301b6732665d00d3ca7335369d3c500d5d1ee67a244a5600d31cdee3896762300d50ff045b4032b800d10e1af38eeb32600d1adc8a922dd91400cb9f5b9cab303b400cb0cfda28ea559d00c3003063a4e55b9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨462,87118,0xcf671c79d91afc300cf713112323a7d500cf77cfeea07610e00cbfb7fa26b2a6e300cd23f1a0388d7c900cd39b4e348c3c6000c52b239f1d2075200c77cda71a52efef00c7fd6e25b9c5f6600d72a1a0112f624900d1ded0bb15e858700d5acc4f0e7c4caa00d14d51840b7741c00d50ef24e2b65f7b00cf7c52a12ef628000d31a4ffa89c48da00cd478435fd4bf5900cf76de3ff8a577800c9260f6a78e95b300c7702cc22bee30a00bf24049b48060a400cf6a384ced1a4aa00cf744ce54639cbb00cf7aebc1b4755f500cd00daf2808aed200cd270cc1838332b00cd3cd00493b97c160c54007bfcbe69e000c78421f84533a4800c9025ad62ce54e100d701f95b251d84400d1e250d5e0a5adc00d57528b0e18e02000d14fcda4f85793700d3d9d0fd6be3e6100cf7f6e7442f576700d1f211ec9dff5ff00cd4a9f574841aba00cf507ee327dd82100c929b32dc8ebadf00c73917a63165f7700bf309938e4a8423⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨475,90220,0xcbcc8005c3f7b4800cbd8a66c200d81a0000000000000000000c94c16a2147cb6d00c979e906a8023df0000000000000000000c1ed7b166165c0e00c3fb4584f3a137700d39c4787a80d27900cf467dcf91b1e2100d31e55adcbec6bc00cdb67110d6fa4a700d15d429dfc49f5d00cbe118bc305946c00cf64de175f8d61900c998630e347daa200cbef317f719286e00c56a116f618b31800c3c3eaa186fedee00bb67d2396086a3f0000000000000000000cbd4b430385dad300cbe0ecfdd893e780000000000000000000c953c9faa60a21f00c981dc1e309ec8b0000000000000000000c3065080ece371200c506ed96c6234ab00d365a9f20a60d9700cf4b7bbe7310da500d1f3af52de87f5000cdbd629258933bb00d131fa85dc4eefd00cbe96bd7a9e959e00cf3ad17d4322c9e00c9a07e992b32e8500cbb943435d5dcf600c5740be8f85519500c393d466af01e1100bb69a536fe597d0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,91716,0xc92674405adebd1000000000000000000000000000000000000c5bf7ed2db68d30000000000000000000000000000000000000bf9f6c0480acde300d10b5aeee5b2fbd00cba49d31f448ab900cf6da9ef194474700cb161feec99934700cdb78ea074e815c00c92c7eb2fd1e31700cbbbeb95810c1c600c5f1499dfb1cc1200c92eeab50c8168d00c179f1669ecaa5d00c10ca1491ab5dc400b77d42a7062b1b9000000000000000000000000000000000000c92eac2efef0996000000000000000000000000000000000000c5cee26795edb28000000000000000000000000000000000000bfbbe92c478a12300cfd06ac3f8dddac00cbaec95b3fe64cd00cf3f693ba9a22a800cb1d24fc38c0fdc00cd81629d33e039c00c934cad4a14761600cb87b3124dcce9b00c7009fa06bed58e00c90db03d471ab8b00c18b5a8c4d848b000bfdc1c3a1af61e300b786dd583357608⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨714,92634,0xd100999f90f25d700c915c499f0f8ad100cf5afe84125839900c76b668581b5b6500cd99f94babf79d900c581b1ad9ffdbe200cb90ecc94bb745800c32f0649d73493800c7fa3ca8af6be4400bd7ad8efd8ab48d00bfb2cf94f59e5da00b385bcb5ee5be8d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1017,93694,0xc1a4990ae149f3c00c1b23efacd837cb00c1bb35b29d77cb400bf0a06f23b1b0f500bf34e06ec4453c200bf4d4ab2486c6c900b7649b431b48a9400b9727a2fad4009e00b9e7c08f6a754f500c9b2f8b006fed5100c553339ee906dad00c922256a9c36e2d00c3b3d7220fea35500c74f8dbdb227c7d00c1c15112e00f75400c53d6d8b457c12400bf5cc8e3c0bab1c00c17987eae95172e00bb17c34060f2f4900b96b6e448f06b1e00b133a77b98d5aae00c1a4990ae149f3c00c1b23efacd837cb00c1bb35b29d77cb400bf0a06f23b1b0f500bf34e06ec4453c200bf4d4ab2486c6c900b7649b431b48a9400b9727a2fad4009e00b9e7c08f6a754f500c9b2f8b006fed5100c553339ee906dad00c922256a9c36e2d00c3b3d7220fea35500c74f8dbdb227c7d00c1c15112e00f75400c53d6d8b457c12400bf5cc8e3c0bab1c00c17987eae95172e00bb17c34060f2f4900b96b6e448f06b1e00b133a77b98d5aae⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨473,94480,0xbdf3c43c97657ab00bf0159886a406570000000000000000000bb4e848c699867500bb806dddbe95c4b0000000000000000000b5080f17c698a9300b5f3940e74532d600c70133c4b0cac9b00c18fb7313eefd7600c55493783c62c4b00bffe226f9ba4af600c388c14bcdff98600bf068d061edd44000c17a125d346898500bba1abe8f13dd5b00bdebc4e75ef898500b75ede19f4f83f700b5ca936f0dd09ea00ad6263351682d590000000000000000000bdf3c43c97657ab00bf0159886a406570000000000000000000bb4e848c699867500bb806dddbe95c4b0000000000000000000b5080f17c698a9300b5f3940e74532d600c70133c4b0cac9b00c18fb7313eefd7600c55493783c62c4b00bffe226f9ba4af600c388c14bcdff98600bf068d061edd44000c17a125d346898500bba1abe8f13dd5b00bdebc4e75ef898500b75ede19f4f83f700b5ca936f0dd09ea00ad6263351682d59⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨547,94446,0xbb3194f4b0a3430000000000000000000000000000000000000b7bca561d88606b000000000000000000000000000000000000b1ae2ff55c8c69a00c32e60fcfdf646000bdd5fccade84f2700c1913c3f68880bd00bd2cf537db1f8d300bfd1ba43e6ba1bc00bb387c17dc0f21900bdc5ea8ff24336200b7f17f73df6730b00bb2bb389390cd1500b374d911924a93900b3099ed62ac788100a9792988f8831a9000000000000000000000000000000000000bb3194f4b0a3430000000000000000000000000000000000000b7bca561d88606b000000000000000000000000000000000000b1ae2ff55c8c69a00c32e60fcfdf646000bdd5fccade84f2700c1913c3f68880bd00bd2cf537db1f8d300bfd1ba43e6ba1bc00bb387c17dc0f21900bdc5ea8ff24336200b7f17f73df6730b00bb2bb389390cd1500b374d911924a93900b3099ed62ac788100a9792988f8831a9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨671,94316,0xbf6588c8cc33f4500bb1604eb2b6b7a400bddabb0358eb11200b9641afbd94d88500bd12ca1fbf4b5e300b76f59ba828104c00bb07b1373e725c800b5178b54f49d5dd00b74982f2ae0036f00af571e94fad6fb000af1b6da9033acdc00a55b3807bf0ecfd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨358,109293,0xb53d1609407add300b5486ecf0ec352900b54fe29497219e300b14f22734af0aa100b18872507060c4d00b1a91a245ee5b7e60a94ca6cfccc865100ab7c5d88e31262300abfc42539a6995300bf1bf278115057500b9658a3588da1e900bd446c1110e630000b7885aa0c0087c700bb3ec6510f59e3600b554f6551ba671600b7fec4d42f022b000b1bdd2fd3328bcb00b3fcdb98ae5c78a00ad2543fb59ec84300ab7e873581e67d900a1d8f342d5250c4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,107937,0xb16392c30d0a81600b16f3c0b32f88720000000000000000000ad935a76c2ab48b00add473e1c6a6c970000000000000000000a7046beebe6392e00a7f768e84e4457300bb2ebae6000533100b57bf845b3b7f3c00b95e5f741f9af1200b3a6d8da32c281200b75ec13230ea94100b1775e8b261cd2300b523b171d58d20500adffdcdc91bb78000b142dd9af4aa65b00a967b4ae7a495cd00a7e3547e341c2dd009f1c909bf649412⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,106980,0xada12429ed8863f000000000000000000000000000000000000ab0454be04b3a2b000000000000000000000000000000000000a3a3702452764ce00b74eec76ac5415500b1a316c3885ff7800b587bf6c850a37b00afd836d7a6eabf400b38e8e6e21250d500adab602964ba01d00b152b3edb7eeb1800ab25f5bf75d4c3c00ad811d056448da100a57358087df9bc100a51eeb9b996977e009b3471bc7043aa4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨399,106542,0xb37e5d97dea483200addbd3ca70cfe7a00b1c0cefb82c908b00ad0cf81cb3a4d6500afc9264e7cf830800a9e5f97dd50081d00ad7feba0174579a00a7402ea833b4fc800a99f175bf26856600a14cb408fa5442a00a12766e8ac35aef00971c2f4cf2e61bc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,107287,0xa5f7fc90641b07700a704977676b67a000a70a3d22a2cee9200a30e77ca7b17a3e00a33bbe62b84ecb400a3558a8c6088266609b11a9871454862009d36e34a46d5508009d9de0e58f0a95400afbbdddf66863a100ab10c7567e844a900af01f15a3db612a00a9309d1be587a6000ad02115a2aa782b00a70e160ff44963000a9a370c7b01590b00a365e9502db470800a5a66f2071782ff009ddce8de0ba9b33009d46b46db2ae99e0093898d04349848b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,107955,0xa3225dd0a083f5600a32b7956147011400000000000000000009f4bcacca2651cb009f7fad9594b85c2000000000000000000097b84e312212f760099a281e4b4fb0fa00abfa2cd2d24c57c00a7342687a12f85c00ab24e2a72f5682600a5571e95291cd0500a925bbd78be67e500a331d2a66b27c2200a5e932369186888009fa2432464e3c0300a30fbede4a44dde009b28a8413df60b90099a61ca221ba208008fea2c5dd629c9c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,107831,0x9f5b73e523d92c10000000000000000000000000000000000009bb2c048c33755f000000000000000000000000000000000000956843a8845667200a922eb90b961fd700a3604412b5ad09a00a751c01b0a8012400a18a3c381cb84dd00a555c1409c1674c009f63a5321e05bd800a3213517452ff66009be8e1c1dc5ee09009f48faf9ecdf65b009738c8315034b820095ffc717b71cbf9008d0edb11366dfd0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107735,0xa5543278c587010009f9977e69e385fc00a38b21d6b2627c7009dca6123609e14700a18f1c6e0bdf769009b9b91b4bee61b6009f4d3491298f9a400990f1301dcb4b97009b68ab3d2ba0e110093201fcdad40e4800930c0f9b785fb320087d8d1b36259d31⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108307,0x97a5b7b7b785ee20097b3a9149a8c32e0097bcf718033061c0093c23fd8e2d2a1900950618965545d3c00951aff283cda33a008b3d051cab8fe1b008dea856a911fbd2008f486ea99bdcdd200a182fba9b6d2036009bd003c63caac2a009fbce9a7db3bece009b005686c0dbd5f009db905e199720f40097c32089a19326f009b632f5d2a5a03700952821baf1451fb009761b567c4bb782008f7d2efc9bd50ec008d4968c3c513362007fa44fef142e94c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108903,0x93c52a34648231b0093d3fea145876ab00000000000000000008fecc8a61a6eb4d009120c11e47192d400000000000000000008707b748424ff310089f6d95c76e934d009d9edaf303460e30097efab890d3dd3e009bda9799230125f009710a715aae88960099d58acc0dff17d0093de2ff305035d000977f11c05d8281400913c8f7301319960093945634a67e55d008b88800c5a9875c008536cd4d11d15760077b76653bf1d4b4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109056,0x8fec776588ed4970000000000000000000000000000000000008d175de592e43f70000000000000000000000000000000000008306a03d86498d70099b927d17383a120095075fb38266a690097f7efe492847720093215ac5198715e0095f19879cb1e430008ff923c06133b270093933fa339a7555008d4212d27c28078008f9bb0ebb15938a0087252ce48a434cf007ba8ba5b65d921f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109691,0x95d044fd51781b00091147e3249bb8dc009506d0527e83593008f2c3d06a7f2e6c0091fcb2e668d0f11008bfba6f8ecc0740008f87d3d46fdb2e900891ef7ab57a2175008b5513949c30dfb007f31381a07480970000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111883,0x879ad19d18a8a300087b24a56bc2bd6b0087bf947f9c7b2af00831c1d089db87e000837de31ba7f914a0083ae05e208c9243007579243abed96b20079cd2ffb3ace901007b3bad38b48f0f40091d60304cf9b5fc008d158ef9178cb50009102da0505a3812008b231a0bafb2c24008dda557236bbafd0087c8a2a93b8849a008b46cc8ebc2d2860083cc6ed1884879200858c805a60c5c68007b6dfa253ef1f7b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115003,0x83604792355b912008373e93484dc3b100000000000000000007db5f235017084f007f3463d05fea8320000000000000000000711c14383bda84b0075db8fe39e08a2c008db8606af8a94b2008900fb8d9ea52e6008bd637f3e49816400870419c7386151500899d1046ad31b88008380ea41ea53290008711615dbd12f15007f6b6e924d19fb600816447c8b3818190077796259ddf73e40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117591,0x7f2bd4fb7ab0f100000000000000000000000000000000000007991356d32639ec0000000000000000000000000000000000006d24eef17dfaac9008982ab13e46f7850083bee5c13dee0660087933bd3e3898d50081b8ae08978cbcf008558243e3052d2f007f39e5bbc0a18330081bcc08c842e070007b14f1697ad780c007d338bb2134965f00731c430323a11280000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119603,0x8543cdeeadf852f007f736f7b6e0c33700834b66c4f860b10007d6685c916cc4b50081136abd5a34b9f0079eb3f7c73d5e90007d55ef83295151c0075734d783378d1d0077c8450dbce010700695e31f37e6c18d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2356533370987445789997147747701986042056532188437546687846537453

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
