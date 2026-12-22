import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,27⟩
def factors := Factors.ofNum 5022 8796 5623

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨337,65538,0xd5c72c0f235d6a400d5c7ea7297c983e0000000000000000000d725f17fef7031a00d728858bf466eac0000000000000000000d74392730965dda00d7576248862c20a00d9093a93ad2fbac00d501c9a0af5ead900d962029bfb9f44800d55836a1c70325b00d9d7de144a3678400d5c86c2874ffa7000db3961edfdafe5900d72a28638a04bed00db97591eb4e233b00d7638249b245b0c00dba9abfcc8eea1900d1461be831afc690000000000000000000d7e3779f355b99600d7e4440c3efd2b60000000000000000000d93805397ae200200d93ac9efe2b66a20000000000000000000d956856062b431000d96bcb28bd0d92400d736b36038bccad00d711fa35361db9a00d79eaadd3c9494700d76dbd74feb3cd000d9143cfba682bab00d7e4cf5264e2ac600d96e6a0513c277f00d93c8ba91d7c41400d9d90a08ed25d3700d978d005ff4784f00d9ccefb1b7756bf00d32894e7d867d79⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨439,65538,0xd7216a197465b04000000000000000000000000000000000000d5fdb1a8230da22000000000000000000000000000000000000d3c407062e1358f00db225bf6c7529bd00d70acf955da4b0600db3ac4fd79f677600d71f433eaafb21b00db4739adb0a6ed100d7225907df398fb00db39b0c0e422dac00d7030c589bae19500d9dcfa1754d7f3200d50bb03f04f4c6300d56c5ce5d38cf3500cd679ec532980c1000000000000000000000000000000000000d9335f761206173000000000000000000000000000000000000d90e6056a21a350000000000000000000000000000000000000d5db46a9f45761800d958454724bed8800d91b92cfa08359700d975bed8aa673c100d9313c6d9c30ba500d9852ef20feb85200d934600250fa55c00d97612e5d90b5c100d912e32791f122b00d91c0703865080900d71a62ad434180200d39ba59acd9f6c400cf7128d5d03a2fe⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,69431,0xd96058483994d2400d9124af949cb76400d9447eab85be48200d7ef738de34f61f00d914d4a951ba7b800d78e9150e36c5d300d7a09782edeeff400d7070e39d233af200d5cc97d407454e100d370ad77857b8b100cfb9e8b701038e200cb03f0732f99735⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨335,77095,0xd560355c4eb450100d56742a394caba200d56be44b51b7aa800d34ca6c18de6e7d00d371d95d8496d3200d3870b37d766d5f56cbc051dc723a2f900cf3fd30358796d200cfb1f376e77aa7e00db8a4fd65dd402900d74bd9c8051168500db434a18355216d00d709e9bdf807abe00d9e09974067f24200d56f0c12bbf6f2a00d932d1c565b9af200d3947e450fc08a000d713abadb1f7d6c00cff7cc2d06b75e900cf39f2e0c7d3de000c5cce88849704e100d56095bbc490ee600d567a3030aa758600d56c44aac79448d00d34d202c516223a00d37252c848120ee00d38784a29ae211d56cbc5a660811557a00cf40a6fd651891100cfb2c770f419cbe00d9dba1ceb386e8a00d74c28a891bf9ba00d9879e02355935f00d70a2a6e05ea1c600d9241eade4b297b00d56f6c7231d390f00d7771eec1eb64e300d394f7afd33bc5d00d553588782b66c400cff8a027135682900cd6cff4593d8be600c5d092b71960f36⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨500,82496,0xd315e83e7be6a4e00d31b531fdd941460000000000000000000cfe9f0868d34a9a00d10eb6051b570d70000000000000000000c964cc7c395fa1000cb96b42ab2ea83f00d9741305add710700d53141150b0b57b00d91c7bf0517c0ad00d3c6c1c6f1c3d4400d786f321286bff300d31f131d16c236b00d5cc39da42bca3000d11fba237ac2be400d37bcb8cb5cbd8d00cd29e14a60f529e00cb4e6b6f8cfff9600c312765f6cb75db0000000000000000000d3166e25d1fec0100d31bda2476f64010000000000000000000cfeac8d1b30207e00d10f2708a4024180000000000000000000c961f1d6098b14100cb96a9a0407718500d7c2ecb1bbb609000d531d52683676e900d75a6342189c7b700d3c79d614dcb92600d5dd9d4361ab9a600d31f9ae409252e500d51aa59dad0612f00d1202e3da7ab04200d1d53f4e163ef1300cd29effff93e03900c9a0074a4a07a7700c1fbd28b002e827⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨537,86031,0xcf90c3869289a1a000000000000000000000000000000000000cd556bfd517017d000000000000000000000000000000000000c72aa90413b546e00d72b52f0ac3006c00d1e3302120ee77d00d5b5fa4898d847300d15773c1acdd11e00d51d54110bbf59100cf974b5290f92a200d33a75cbff04b6700cd745d79dcbfcbb00cfd3cf229010c6700c926f0b81e0891800c7891b5f767d51900bf109cc9c93fb4d000000000000000000000000000000000000cf918a45b03fd48000000000000000000000000000000000000cd559a9767b21a4000000000000000000000000000000000000c724fa7abe1adee00d56bd2eadc30e5100d1e46f4d0f5142c00d50b8713c6a55cb00d158452c27f0a7900d35dd03f4677e0800cf98149f1138ac400d183dd04ca1b8e300cd749512f0ef9a700cf22a7529c5517000c924bf2a24d131400c5ec68580d0b13300bded8944e1ba36b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨577,88891,0xd3076c8ccbd2a2700cf597376565bfb700d175cfaa29ec48400cdd7798f599b01d00cfd15ced407563300cd064afa0f431c700cde02a27c1ecaab00c9aae729e7e1a4c00cb3af75219ba33d00c3d0ee37ecdd52700c1fc4ea5465defb00b99b8f4546a8926⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨459,91832,0xc91e1559168135600c9275d6a30de50500c92d75f2911e75400c55a957a7a2c41600c596f35ccf09bb600c5b958c65d8950756bd57a465bddd8b600bfa7031f2f49c3c00c11b77a56bc5baf00d11d4cb2097c7ba00cbc09ed26c8d97900cf83759ee6036f300cb2545c489b63f800cdc661e7e0058c400c9319d20c5afd9800cbac76ef95bf6ec00c5cf2c5fb02a2ea00c7dca5a3cbe3bde00c147821d9d2ac5200bf66d1d5e5f72d200b7114d8028cdc1800c9209555e054baf00c929dd66fab1d5e00c92ff5ef5af1fad00c55f09a385d513000c59b6785dab28cf00c5bdccef693222156bd6f6e5803830ba00bfaf02cd055724e00c11f777c56cc6b700cffe9affb49970000cbc3da377c5cf1200cf5cf4c124dec7c00cb276ecdd53b97500cd9b7184d335f2900c9341d1d8f835f200cb883e2f7975d5f00c5d3a088bbd300300c7c0142bd0de1ff00c14b81f4883175a00bf4d27b44bb150800b71bb7510a5a6e2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨510,94165,0xc547eb55a700c4700c5521362be210220000000000000000000c19bf0fb189861a00c1dfff0c0d629fe0000000000000000000bb0f0bc604f002100bd16f7fd38dde5500cd574379e19558700c90b1b8466b8f9500cbc6b32bf14323200c7544b3681106fb00cb042f08fbe62ee00c5592693746b6a400c7e87fb6f8babc100c306b26a0c0205600c5298cac3ab483900bd90081f280336a00bbcba9faed22f6600b351c1702bf86e90000000000000000000c5559487c2cc99600c55fcb61909c9520000000000000000000c1b3ea7a48a2af300c1f853f37bb9a630000000000000000056bb4f2ffdfc8659800bd3091e0a20c47400d10e1a283770f3b00c9146a8e92715c100cf65c99be3a743d00c76080c3aa860c500cd997585436bdee00c566e8a7808e9c300cb8061fe89576f500c312f9de3d761d100c7d443418ae2d4800bdaa63035127a3000bf69b19061f832c00b380fbb06038553⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1123,95129,0xc17f96e4dcad296000000000000000000000000000000000000bf0725afc4aee42000000000000000000000000000000000000b7bcd3932f85ec400c98c3a5cbca7ce700c53302cdeee6a9600c90439e3a9491c100c3843a2957da75100c72884027fb6bdf00c188ca537a7873b00c518046372a221400bf2a0e3b7b8ffb600c15da91574d8f3600b999ce965afff8100b909aebc4dee38000af5561b62ef8389000000000000000000000000000000000000c19ebdea1ab8ec2000000000000000000000000000000000000bf24873c7c15889000000000000000000000000000000000000b929e36d9b4ba6200cd37c72c58b24a800c54758b23c9dbd600cb99869a2708ee200c39f6df0606ca5600c9d2a2bf6ebcb6000c1a82e52ce1772400c7b8abe80106e6100bf482cb656167c900c51322bbd22176000b9e4073b525d05200bba21cdc972444700afe7b2f9719fed5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1234,95451,0xc963723f112566600c182615bf405bd900c7d134c78f4b06800bfea81a206fef6200c7077d527048b7600bdf46ccc2455af600c3e9df63594ede700bb79a15256ae4db00c12295038fe36f900b5f0922f4c7bff500b7a94f2dd7ad32200abf43af08ebf993⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨690,111093,0xbbc1d1b04dc590000bbd2235527e74c700bbdcdb16f6757ef00b7de0ba131c2c8400b91728bd68437b500b92e074081d6cb856b1013045e7c4ff500b317b054f06888000b375ec4e57a59bb00c5a4e614d15908b00c1057dee3ddd2e900c3d989d22e1baf000bf1a939f0b94ff200c1ca82dd921b58300bbe428649c03e5d00bf6c687b85d1ff300b93c8a50c02975500bb71104a0efcb1a00b3af98610807a2300b31b90bb799f24b00a94ca6e1f8fab83⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,109100,0xb7fa634a0a5395000b90581f791cf11c0000000000000000000b5212b41b25f3bd00b54f1b054640dd80000000000000000000ad6b3bbc70bc48400af66c18b2bc881300c1bdf60c0d644d200bd12a53f5170c5500bfff078fb7f8a8f00bb2ed117a2aa55a00bdfbb8a521ec6a200b90b4ef60f2a5ff00bba5799dc75dcef00b56db9e81377ff700b7d678b59f779ab00b102e6aec05210100af470e92a9c2d5200a56fa499e1d7be2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨309,107779,0xb529b4e2b10d9c1000000000000000000000000000000000000b172d4e100cce9f000000000000000000000000000000000000ab19d13fb1d517900bdeb8eafb7b3bbc00b92e3e18abe2d6600bd1d7e547e2e26f00b75269acd01249a00bb20e997027e2f200b530ff8a752853500b7e96607ebf588900b1a285cb8a5a3d600b514ec365e00d0100ad01f53def788ae00ab709713585e7a500a17325afbbcbe94⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨382,107308,0xbb186e6462a82bc00b556f15a520ba5d00b946c29be28424800b380ec4c15139af00b74a523deaed5a000b158f18dba631b600b512bd994a47eba00adc040f4f2139b500b122d124b3ba6b400a7b316dbb88c67900a76e13a1adcde8b009d43fe29add1190⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,108258,0xad5f26b4bd21c2900ad6b5b7dcf493d500ad735fc2da198ed00a96bffbf472062800a9ab6287454dc2500a9cf8053b3df0c556a1410c1c74356bf00a386d8be7b3562400a506c40c5c4bf3e00b7435363f9ae98100b1865c84ad45b6900b5741280b9c986300afaf5fe065cb17200b36faa7a301c76d00ad78d5f56ff3c0700b1255381deac70200a9e66b6112b02ec00ad1b8b6701913fa00a52ffadfa604f6200a377942221c61750099a35427ef54036⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,109274,0xa98a2aa559a2ec200a996f18664cb78f0000000000000000000a5aeea9ff388eab00a5f661b16ba3d3e00000000000000000009df27271f68b783009ffa9be2386b20700b36bdf921e1dc6e00adb263fccdb30d800b19f67dc1813e9f00abdca2c05f5b31800af995b39081a3ea00a99fda48ef8d60e00ad4c973d503c7b700a71306e34dbb64d00a96207859fb79ed00a16e1fdce56d590009fceeff99c2e8200095f61ca87207f96⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨290,109471,0xa5c9beb3356e87a000000000000000000000000000000000000a3119ef1dde8ac60000000000000000000000000000000000009b8d61ee2689b7400af9986cb809532e00a9e55b6f083f56b00add38cd415e9e0d00a90ab87e4d653fd00abcf1d0819d79b600a5d507ce492574700a97cfe9ea59f74a00a3363c702045b7a00a59e90791a7977a009d6f61f6c7bd75f009d0e0a5f1a73fab0093043b2d51906b1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109618,0xabd22b2a13f046400a7122c240192a9200ab099bb29afed9c00a52cac6fefb521e00a905e3c40247a1600a3063bacdd46cf800a5a786d4e299ce8009f49dd89e1687df00a1b2fdd98dd57b800993648b498198ac00990adee8f15cf51008dab8d062c8b5a5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110398,0x9f0b8eff8e2e2b0009f14713bc8352e2009f1a5ef19d18a2c009b14bb901e3fbac009b41b8f13600729009b5b27f469bd0d70091eec6a488bfb8f00952e7796b18cf98009588091e156d3b200a90703164b8ec9e00a334799f1fed28900a728ae8d48e3f9e00a14decb6bdac1a900a51f57bf8a756d2009f1e4c04e2ce71f00a1c11de93d1f4b7009b6b23cf3de1fcd009dabd15fe5b73620095c0d810d9428d40095021b3c4405127008b3146bdfd8eabd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110812,0x9b2c2b098e6bb61009b35976a9ee4af40000000000000000000974a3dc388505bc00977e00ec2791c5300000000000000000008f7e8b6e23601a2009191fb81e3ea0e600a5207c2a4a51bd2009f51d04cc76797000a344dc9be940342009d6d9bf23ad08d800a13c4e47c9dddbc009b3c11a1a6e76a3009dfc989b47e2b9000979ff93b412650d009b0dfd7af7511ad0093186d0f96243a700914f9494a41358900877e41d4dd41d0a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110295,0x9753d0a31e7f1bf000000000000000000000000000000000000939476e06231a000000000000000000000000000000000000008bfa929b3ee8a6e00a137f405fe5ed34009b6d714c89a8c6c009f6115825f3caa400998e34e5ae91243009d5b2c30f078ad000975c0c81ae0c3db009b1bbb7a50948a10093ca0bb755694e0009732fc7149ee0e0008f0a676b663027a008d0416450b52151007dee98b44d2ed74⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110021,0x9d4cd935395c966009785dcfd57816c7009b7905d926045f20095a8ccebe4e0cb400997103a4d23ff0d00936f019de16c76a009726b813155f3db008fc2017162376cf00932263e0f44fb46008933bbbd064808300837aeca6bc6cdbb0075fb7760585a367⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111107,0x8f463a254adc39d008f573224ab74d2e008f60cdba8fbd53f008b1540e0ec5b950008b61ea3af0a837d008b87a828a779bfb007f855dc4688c16d0083d34413d6edbf800853f6ab098b7b1b00995e3889f5af2dc0093987ce99ea9ba20097868fa2af35a740091b40d2ed9f78ea0095712bff3134f2b008f6759a3f329c5f0093125571cb15ae0008b9f80198d3cb80008dbd40cf68fa68900857221af98ae90c0079f5c8dbac316e400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112899,0x8b3cc0e4331ca00008b4bb57271d74c40000000000000000000870d182128ce44e008757c278d35f5f800000000000000000007b25498529fe7ef007fe1d47ca20944f00955f49dde2411fb008f96f17e7d6d05a00938102075b1bd36008daa2203abea7ca00916494f9c7cebb4008b55a13db30d090008f06ff0c92007f2008785cb8078eb6e80089d124d63fdef6a00817ddafb818216d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114051,0x873757c9520b926000000000000000000000000000000000000832228b469d5e73000000000000000000000000000000000000772e6db7ccc66db009154bad22c00c24008b88fd75531b068008f71caef457092a0089976f852f30d5b008d535cbb95d0c3e008742eb24fc030440089f3783c9346d6a00836675b95dbf5960085c55f8817f6088007d200224629435a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114887,0x8d43e18fbf0f1a80087746144787d1a8008b5c71c47aa6afc00857e1a2bb20cedb00893aefb05c1154d008327925ab62efe20085bf75397d14c38007f24bbe69fbd83800816c7b80c3235a80073698be2ecc4e350000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1096711511399798742011093488251261026251899731951011775711997468

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
