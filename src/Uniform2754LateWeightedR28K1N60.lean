import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,28⟩
def factors := Factors.ofNum 4280 5233 4452

private def p28 : Recipe := ⟨0,65537,0xcf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨45,65538,0xd7159892007d59b00d71652ac5d44c1400d716cce6815a1b500d753f7f96f7516f00d759c758b17dbc000d75d16d4aea364700d72bb4c469a502c00d75a931b43e2b1b00d7740337fc2abf100d951f231f5b3ebb00d547895b9853cc100d9bd025ed5c5ed700d5aee027dbd390600db227f9b9aee3b900d717202c44cc92100db7588aa2a93e3c00d75f309d2c4abc000dbcb9d6154cef9000d78394af800c45b00dbb5349213f01fc00d1856d489a52d5a00d712a35301c6ec900d7135d6d5e8e54200d713d7a782a3ae300d75017f1f0f26ca00d755e75132fb11a00d75936cd3020ba100d726bb2a86451f200d75599816082ce000d76f099e18cadb600d5d753a47608caf00d54433ecbe98d7b00d73664112e97bd700d5aa6a9e7c6b4e200d7954018e2fde3800d7142aed461624f00d9045ac631d152900d75b5095adc811a00d93e45f3a62e42100d77e9b159cac62100d91a4e6ab94af9800d1540802018225f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨70,65538,0xd74ee580c61184d00d7509217c22a68c0000000000000000000d71b1d505c5b4e100d722e5b5bdefceb0000000000000000000d3860242793c0ef00d5072f38ca5895000db5f22e2c5f83ce00d7412797a726d6600db76dbd5693087400d7544a70c2f82df00db7f29b17d9358d00d751b6de09f7fcd00db692ef9f0d055700d727e3a3f906a3a00db106a1a927253000d536338122e813800d5eca48b50648e800cf2ffbf5f5ab4400000000000000000000d746215182af42f00d747c987c64e76d0000000000000000000d7115089422b83400d719050ca044a660000000000000000000d35b2f3a952336200d3e2031f3f2ea9800d7efd6f19d665b600d73a2511584187700d9091457cb2382a00d74c69fb4eac76700d90f6c1b5af533200d748eb52840313d00d900862072cff9100d71df65ceab054400d78277d375b1cfb00d51f8dcd0f53eaf00d34e6f6fbe7000900cd3efad0cb0c69c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨53,70045,0xd5bda4bd4018cc3000000000000000000000000000000000000d5238d8dc41b61e000000000000000000000000000000000000d163e1cb0ab14ce00db6259ebfbd750a00d73535779b2dec200db4406717250acf00d7164ef6ccc815500db136b462d42bc100d5c09d39e17e45f00d9a01dfe6d68ffe00d52d8c5a63e28b700d7ddf84c06a49e200d1d5916b18ec25700d360dda052862e000cb135ab973ee279000000000000000000000000000000000000d5a26040d6d4239000000000000000000000000000000000000d508c9432b4cd2b000000000000000000000000000000000000d10c80055009a3c00d7f921a3ad5feea00d7281d076b0eb9000d7cf52d2affbf2800d708cc2a92b1ece00d78af1422c4eec700d5a5463132d639500d72b839dc87257000d512811bfdb9c7f00d5581d000e97e5b00d17949065fbc89600cfe305718f8d11e00c93adc4b589eaab⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨184,77495,0xd742f07ca60ff6300d55e5ac85ccaa0800d70c1beb37f4dec00d5176070632fdf800d596cfb0219d6a600d37f4d8e27eb56400d50e2da97a6911e00d19fd1af1bea9fe00d305a8f10d5441c00cda29740a81c79000cbf4a9a8f03879200c53d459682466fd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨364,83068,0xd1156dd968c366d00d11c35fccfc4a1b00d120aa3bc7c180400cdbe515c8c91e6600cdf91e022466c8900cf0d4f668d22b1a00c7275b533f134b800c9826bbd657dbf900cb01ffd2983a56500d788259f7ae650d00d340c4c2cd0fa1f00d728f61f691263700d1d85aa2717506000d590fef2ceba7da00d123b313515f97000d3c79aa8c707acc00cf17f0a9c5e6c9e00d15c608e65d796d00cb29a69051295e700c99eac83c809e1300c1486fe929014ff00d113b17039bc81a00d11a7993a0bdbc800d11eedd298ba9b000cdba8053b468ce700cdf54cf94c3db0a00cf0b66e2210e25a00c71c8d0e353e37f00c97d049ae09335d00c9fe9882ab8a22e00d51adfd759fa41400d33f085f721490500d3ae933778f5f7700d1d5c2072d2340c00d323e5c754720f400d121f6aa2258b1d00d14e0e7d0b9fdc200cf16082559d23de00cf026d6381723c800cb26f2ff0eb419900c722614cc8591b100c13cf8c4a6497e6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨421,86905,0xcd88a106e39f8fd00cd91a1b81ff50f90000000000000000000cb39fe1622e976000cb5f7ebe58936ba0000000000000000000c3f25cc6e909ed300c70383fc25b823400d5349c5c3229e3500cff0150b176f93b00d3beb38923cac2500cf5c77bd5cdbfcd00d31f6999e42de3400cd97e0f767ab36900d13a3e39ba0193900cb785ece2934ccb00cddee0ab255180800c7710988c533e8700c5e3e739582f97700bd946b16ded347a0000000000000000000cd830be7d967e6600cd8c02522e5354d0000000000000000000cb33a83a9d9165100cb5901b8abce8040000000000000000000c3cb6e177a8295000c5f1e6992514dbd00d1bea2f345f0d7000cfea5ec1f095bf900d144ee73884578e00cf583aeeff6bab700cfa3a130e71e73400cd923a910b38a5b00cdcd8bb72a01eaa00cb71c8ee3f8eca000cb624842d318e4300c765f67b54ad66b00c36437e6e82867200bd5805f5e9a4452⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨474,89090,0xcb0d50e7e97f4d8000000000000000000000000000000000000c7b70f8ba133a02000000000000000000000000000000000000c1ae5f3fc05aec100d1bb1714673d7fe00cd60b59786e8b8d00d139000b4d37ea600cbe33bc46d89b9b00cf88090454bdde200cb123273ca615cf00cd9fb7372c2de6f00c7e1f5a0166230f00cb2d25eabf942a200c386e7b90081fb200c3270b2e2cf8da500b9a942f919fff92000000000000000000000000000000000000cb06824394907d3000000000000000000000000000000000000c7a76f62db615f7000000000000000000000000000000000000c17f9d1d80433d200cf412d32e80530e00cd59d668d1efb4800cdc82b4701c7d5500cbd8fa9f6cd541400cd1ead76e9ea00400cb0b5682e827dc200cb31cf57a4b153600c7d1e6d6ae893da00c7be700c7f8c08600c36cc09d340c58300bfa988b517594bd00b959a80a746ee68⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,90771,0xcbb4bac4c19e34d00c9cd1ef16c6bacc00cb30278d642469300c933d81f20af9bb00c973aec43ce985100c74e2ac2d9ffbf100c77adabbd5b2cb300c50ae1e4dce5b0a00c3f7bd50f18d18100bf3382420f3956800bbe40d7ab7a654300b51dbd2a474afce⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92803,0xc36dc6401be7a5300c3799969bed9da600c3815d9120e20be00bfc258528d71eca00c106e94d37a3f6900c11c6a166e6de1d76b7e7f5f9b0c674400bb20791cac1477f00bb7faa24f8ce5e000cb74b1e457faa3d00c723ac12560904400c9f52a5e87c385600c5799ac307c8fee00c9235d8268f682600c386a815329996400c7123f4f77861fc00c12a0f3a383989500c338a67b3da40d400bbb9ec31f08ba5e00bb0439621d7ab6400b1a43477e7ff12a00c374e03a729e52f00c380b364159088200c388778b7798b9a00bfceeb8d46ed55300c10d32ea9461aae00c122b3b3cb2b96376b917f895939ce4900bb2c35d1a1f39af00bb8b66d9eead81100cd84e41f644d68400c728697f20f146900cd0578eaf1b4f2500c57fd51c19a471d00cb3006f2b3c638c00c38dc20f895044000c91e2a4fcb97d3e00c13058d794f73db00c5463cb758b1ce300bbc5a8e6e66ac8e00bd0f88608102ab700b1c51bd6d6307f8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94428,0xbfac3f5dd97eb8d00bfb93792a726dde0000000000000000000bd151517762b24400bd404f288c206a00000000000000000000b59481cbc3b672d00b78c48a7406a6fc00c7be638b8272ccd00c35ada89990af2500c727371f1b5fbac00c1b998eaf48362700c55286d64a0af8d00bfc2404ddcc8dae00c340d9f9af2d26e00bd5d1f5ac77fd3f00bf921ff74431fff00b917087119cc6ba00b7605ca23fde43900af0bde7cb536c7d0000000000000000000bfbe6172711fd1200bfcb83b1a3d178c0000000000000000000bd25e0c4e9e0b3200bd519be128050a80000000000000000000b5ed14fc5f0fb8900b7b5d733cdd3eb100c9d1c99ef27e09d00c366c05cf19ca5600c9340b64557043c00c1c982804f4b7f700c7613cf25a02b2e00bfd4a911326379000c54ecb72a8e9fd400bd6ebdf6507463400c1a3999ae308ac400b92ceaec647b90c00b96faca8cce4cc500af4ff0440a4c30e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,94887,0xbd0198462e57210000000000000000000000000000000000000b96d2f417ac9122000000000000000000000000000000000000b3578f9322fa3d900c505017ab8ee0a600bf94c9a5322c8cf00c35839508b3b8f800bf014728d5b116400c18b850a4b5877700bd078b5a546098400bf7b57219a3430d00b99a50b9002f7c200bbe8d1bad60292b00b52c4dbbb9b634000b3af37581ab361000ab2393d71a13804000000000000000000000000000000000000bd13d7d30a7ad9d000000000000000000000000000000000000b990b8b1e7790eb000000000000000000000000000000000000b3b19686e04951300c710592b2e3762b00bfab9a39aaf12e000c5672ece2b4886000bf10d7e537ec99b00c39cb5325ddeafb00bd19f7d22803e2400c18bd34af007b5800b9bf118c1b7434d00bdfe0fd8148f6f200b55bf3784c19d2b00b5c1f49fcedc6c700ab8b084142ee4df⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨810,94893,0xc33e0260a49ecd800bd004db9310bb3c00c1a3519ce06567700bb4805423c5a2a600bfe0e7e9ee71f8200b9537d5799ce8c700bdc82abf429129e00b706e31e505e33a00bb198cd7b12da5e00b169d9de161822a00b1e6af4a4eaa12e00a79bb1bf691b8fd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨470,100131,0xb5b09a3e36cafa100b5be4ef96c8c8b400b5c74f689e46ea900b30a0eb6dc2cc4000b332a56e646eba700b349c5eb82ca56c76ab68e837117cf4e00ad6f3a54c787dc500ade445f4e8d5e8e00bf21832753606c600b98a02f67953dd300bd69b17c679776e00b7da7ab18fed1ba00bb892bd2411ed8500b5cd716783d9fdf00b9613616465d9d500b35872d98df750e00b59d6d3ef7888f300af15f3f8f14e45800ada18f0b531e4bd00a52c0e00e851594⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,100953,0xb30ba21cc88775a00b3133fe1f37271c0000000000000000000af5cce8493b8be100af8d366025671630000000000000000000a916027bda8757900a9fa4b5310d0ae100bb65863e404b31a00b5df7264bb2495b00b9bbdfc1639b62500b51f5a5756bdec100b7e2dad029d6ea000b3188da105991cd00b5ba9b4ff19bd6a00afad6a9befe4aa000b31767b26da479b00ab61ca2fe39360a00ab0d4cfcebb19b900a1709c8a7c2048a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,101011,0xaf550f31d677544000000000000000000000000000000000000abddf633f963504000000000000000000000000000000000000a5cf8a7f919470700b7bb2041dae347e00b326d248d0605e100b7135e61097d5a700b16248ccfd2ce9a00b52d1303d94c42100af5c4d2898b27ce00b31632ff8fdb4f200ad093ad021e8e4b00af60558df2568f200a782c21aca1833a00a7443e573ab269b009d95f11ae4dcfee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,101270,0xb516c2100e75c2e00af6f4a2cd9605cb00b35934ff08c544d00adb776ce744470100b176979097bbf8400abab07d6a7db6fa00af52c95de2ac85900a935875b19cd39600ab93f0cafb7f9ce00a379d752538f9f800a36b639fa82a9f400998f494b5398cfd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,102477,0xa7dc3f858aade0d00a7eb5beb76d1e6000a7f54892b22abc100a5193199ee3931e00a544f689e453d2c00a55de6f585f58e2769d5e5386df8e9f6009f6f7054c7178b6009fe466f5603adb300b15f77dbebba60500abc7f4eada5b7de00afacd98c3e662d000ab0c13614734a4d00adc6b4912001f3f00a7fc0b80c97443b00ab8c5dfee1117d900a56dba48898423800a7ba3b8eaff93bb00a115fe0c3d9bfb9009fab791100e04a400972628e79f7c8f4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103449,0xa523a10a0db89a900a52c049ac18b2a30000000000000000000a16da1e6fbe540e00a1a15f8ec7c07d000000000000000000009b20cffaa306522009d01bacf049d03c00adae8aac9e35cdc00a9143349f46bbdf00ad04a57e831f2ee00a742a5801bb05c800ab13da94c10af3a00a531dc1e7b6792f00a7e9f23fd09160900a1c3cf6bb6f978500a5297d90a1f038c009d665893cdea086009d2056ac968178b00937aad608804d28⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,103570,0xa170ce09d0bb0e70000000000000000000000000000000000009df5390e7fa45db00000000000000000000000000000000000097e752d0915e6ff00ab084e9ee95665200a550b4b2747186800a9403cdd63d0c9400a38a37abe4737d600a754c9a80d7d5e000a178bb5b2379c1500a5320b32e13e8aa009f167c4bf2c3f0800a178cc3ab8c10f700998ebe6f5e4430900995fa72ff90c2ad008faa83cab889bc5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103728,0xa7496eb7d7dc49000a1a0013f988d82f00a58e4a88708d075009fe5d908280dbf100a3a5ce1ec3152f5009dcca05b853945400a174a0dca5c447f009b46821ff6479eb009db44cca2bb634b00958ff3c1779cbf100958f87af8f93d4c008b8cfbfbe38bc6e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104419,0x9b03f6fdc2df8a0009b0bc4661a7eebf009b10f95e45952d2009735ba7cc19ec0000976242a714cca6c00977b6f66d65e643008f78ba044389d7f0091a2ccb6602740600930b204b01bd7d700a396ac0b75d1cd1009f001551c1b3b4400a1e72c5afafffdd009d27a6d83347fc4009ffc24e0afe90fa009b146c1a32f391f009db51b462322a7600978b419cf70c30e0099e7e5ecaf3371900932fbd21a923cef0091b0b26d389019e008925b8e8a9d08d5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104681,0x9733e6d3aa062ee00973cbc886a5f37a0000000000000000000937e220100def2e0093b4197ca5f390000000000000000000008bcd26842181b0d008dfe6faefa55219009fdb52f2c9a70aa009b2a84c413e50a5009f1bfe79936f2b600995833734de5f57009d28ffa717d2bfb009742cb955ad9eae009b04c43e408bc810093d770b1eacb7c60097382d7f26abd39008f683a3c93f1e69008d80f129599bd34008110384ae3879f8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104491,0x9366bf0792a02650000000000000000000000000000000000008fd0f8ef399782700000000000000000000000000000000000087fab1492247b35009d0d3dd33e6474f0097520b36b0adecb009b426d21df98893009586ed68a1797930099522c3ecca001400936edba351ef59e00972912460691ad70091055307fdcde8b0093599b0110320a0008b362cf7f1d3bde008587001ace2356000796882e05fbae20⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104835,0x992fc2f7eff081e00937cd5c98c89b9300976954cae97d8040091b45fb0c9f948f00957477ad06932c9008f8e42e7344dc950093387312706b4ab008bffdd2a9e800ae008f3b93f5b1af27c00852991422e5ea26007d4e8d3abb36cb100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106750,0x8b623e6bedaf3fd008b74a85cf2a93a6008b7f15697b3db73008729a3f19608687008780d704d3bcd520087abc5165973263007b6fafcd1448ea4007fc1a0293a36906008133c3439219f3200954af417f84ced2008f9bc7f2205c47e00937fdd3b1236bb1008dc91ddc43866bf0091789eafbc7c7b0008b86300c40055ef008f1f0e6272f86610087c6e41545ef3430089c1d0d51c77b1c008164cd5e436143c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109416,0x874fa7aaafed59200875fe3d65139bbb0000000000000000000831236ae39a1108008365a914deceefc00000000000000000007714f50ce64ae76007bcfa3d09c27eeb00914f4b2c9b15f62008b9cd2b4961c4d3008f7a71feb78a4260089bc80419d46cbf008d66d1ed44d59de00876aa8fe36329e6008b0adf7e6d2985c00839916652f50a480085c71f5da346ca1007d6fec5d83f23280000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111306,0x833f62579f205cd0000000000000000000000000000000000007f1e7663b42c8da000000000000000000000000000000000000731d96f2b8b2e05008d419ffc9cc02bf0087891508b40b999008b64d2f2b83e4e400859fa6519a6746900894c431960d2cbc00834bcdee10785680085e9a1ac565368b007f69651282024360081b17762cc3e85600791522ab7f8bf1e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112576,0x892a5a3c891f04800836ad90c46775b7008746dcfad5a6f1400817a422cedcc43900852abdeafe41810007f25ba84f2fbce80081a9064d991d656007b1c92e6354bea6007d576dbbc1a5d6d006f556a75c5c1e770000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2640176715382689258402838680859950719539908576729313143198107087

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
