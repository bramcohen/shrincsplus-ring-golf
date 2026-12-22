import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,37,30⟩
def factors := Factors.ofNum 5188 9459 5841

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d529131ed952ed000d529131ed952ed00000000000000000000d729131ed952ed000d729131ed952ed00000000000000000000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨452,65538,0xd5c3b4da36e3b18000000000000000000000000000000000000d7259e5dfc6ded2000000000000000000000000000000000000d7531b1a4dce3b400d906cf500436e0e00d3fee6348b57a9a00d95ec7c9171c4f800d55516c6f07710d00d9d384ec415ad2c00d5c436901419d4b00db3663a0e55041300d7274135920bc1400db92f54b146e70c00d75f3b1b79e7cb700dba22adb80912ae00d10b020db4aea98000000000000000000000000000000000000d9026fd4ae0b1ff000000000000000000000000000000000000d94fcef765db13a000000000000000000000000000000000000d9832255c6971b800d74b127eb5bb00600d72478fcf37f85f00d7b9dacc27f553500d7866cd31af00ec00d92652342622c4d00d902bab778fd7d400d986431af2ecede00d951b2968344c8c00d9f72a361b2385300d991226a211abfd00d9e63a06083a89700d303dc26f256ac2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨691,65538,0xd966da4c729ea8500d928bd7be6ddbc300d9850cedafefea000d93ef1e4a6c732800d99427bfc84f6df00d941452fde8358900d9829935f1ad58f00d91c64f593c79e200d92121929212cac00d7194c157e5c03a00d3513047d6f5edf00cf1660bc09b204c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69644,0xd7876d8726a23f800d78d1cb1c4b174700d790d867f7ea50a00d5bd0514f6f849000d5e53c27d41b94800d5fc2625eac6b8500cf5553794006d4800d1eb89a61cce9b800d34cd8acc9e1c3500dd433d45565129000d91a1c1bebbd5ec00dd273e8b46693be00d7faacd99ac8d2000dbf1d74bd4b459600d7936386afcd10200db6ee7babc95bde00d705583f9194b0a00d988b9060624a4c00d382237916657fc00d31d296609d1cf900c94193dc2e3e40200d7882ad929b306a00d78dda03c7c23b800d79195b9fafb17c00d5be1c0c6d7becb00d5e6531f4a9f38400d5fd3d1d614a5c100cf59fd2ea9fefa500d1edde80d1caae700d34e031a245fccd00dba064064a69cc200d91a944786d511f00db7d9493da8be3f00d7fb8b09caa209500db42c04b152641800d79420d8b2ddd7300d9de021e255496c00d705e3bb4cd682600d900c9cc158763800d3834de670e389500d15b602aebc8b9c00c94886bf64cab78⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,77371,0xd56362f3451bb1400d568ff23499f3b10000000000000000000d35c7c271adbefc00d37bbca930562fc0000000000000000000cbe8025d57a14ec00cf2b0f478c96a9100db8b09f05c4a5b200d74c0b96993ea3200db42d0894241b1200d709362e743d75800d9deb1cfae9b63d00d56cddc9b4daf2800d931d1a41e2463500d3904e2579c992100d713532db70ea4e00cfbba30a286916700cdb9d61fea8303e00c57003f2a7fc1e60000000000000000000d564c91a9c3a69100d56a677b03adc620000000000000000000d35e1a7ebd53eab00d37d662f87876910000000000000000000cbeef3bf5dc4fc100cf2d278bbd0e9c700db00471da82143800d74d373e519160200d9a49d6958aa69600d70a2d854c0bc8e00d938e669eb9b24100d56e479f388660e00d791d7cc6f904a900d391fec4630a05700d56b6f099e03abd00cfbdf38feee821300cd22ab0b44689cc00c550ac0e666fc50⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨568,82793,0xd310bb8d7d18a75000000000000000000000000000000000000cfe940c014e7b02000000000000000000000000000000000000c98b1e7e3adbb4500d96e965b95e03d500d52c59de571146000d916db5ec5ae94300d3bcb1a17c2bfae00d77b5d9329f07da00d314a57db755f7900d5b45ccf14c596400d108b59c38abf1300d35046a1322983b00cba453ea274e8d400c9fbba298a4cb4e00c14b444dd386ac7000000000000000000000000000000000000d3124dc58d33454000000000000000000000000000000000000cfec2120b81b12e000000000000000000000000000000000000c98b5f6908c644e00d7dde2c219928da00d52dfd5b3848f0900d76d49d440fe50a00d3bf2b38dae588d00d5f2c85d1f215a300d3163af75832e8a00d5209e1be50359200d10a345a491321400d1bff499c758dd200cba52fd92c0cd3f00c95418f56f2511f00c137274cee4e9af⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨641,87012,0xd574ef6d32dfc7b00d1cd696d5c9e29b00d50e22e40c6212900d141d30fe08b62300d357a989e7d387200cf6ec38059a78a200d168efcd8c5e9b100cd2fce1e1f93d9a00cdd92a4ca7a391200c732ecacd0f49e800c546f5f9a35925900bbd866bd0769177⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨526,90913,0xcb8eb83329d286900cb9bb2a663ce23700cba438bd7b0539700c7d8c92ef7357a200c9175a55d5bcd8700c92fd4b314ba18c48bf9a36f4cfd360f00c30e00767d0d6f200c36d0330d7f5ce700d38640ffa9bba6500cf341a82fe3760300d30b70282fd6c9600cd96768ef8eb6e400d13bf4a72953c3100cbaa07623355e9e00cf29c8667d5e2d800c93f5d1c0d8836500cb40763a7ccc68400c3a728e7193c1ce00c19de1baf9ddda900b92bb1fe8bbf6fc00cb9227642e0793f00cb9f21d7680330c00cba7a7ee7f3a46c00c7dee9989dfd40000c91a6a8aa920bb600c932e4e7e81dfbb48bfb978f30ae5fec00c31331b0c87fde500c372346b23683d900d36eec78a8f4f6700cf36440f15884d300d1fa2c27979786900cd99657eeef5bde00d12cb0b170b939200cbad7693378af7300cf1eb00563046c300c9426d50e0ec19400cb3de7135d8c06200c3ac5a2164ae8c200c194aee98dd9d1b00b9368d07ce214df⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨582,93986,0xc7becfbd8108b3d00c7ccfba13c813000000000000000000000c50e9f0c0d9f1ee00c53e3b034154ca80000000000000000000bd36bc64af4eba100bf58518e8c95f2800cfd7bfab569935000cb6f6360ca772f000cf388ee8973cbaf00c9d3bd80dbaebeb00cd645e6f86da5aa00c7d6daedd20840100cb4a4f6e75cadc900c55e041c3fd72b100c78431e6e3b997f00bff66a266c7c9c100bdf7f5e0c3cc53c00b5662cd90443fb80000000000000000000c7c6ca5c15772ba00c7d50a949cef0b20000000000000000000c5154da27280e4700c54528786b94c790000000000000000000bd5275d098393d700bf6590a096fc79400cfbc97b9b330ead00cb74d54ab254f1000cf288a67b55f8f100c9dafc19731fbd600cd53ce241a8617800c7def7bb30bb74200cb3ddaeb8af7cdc00c565197694356a800c77bfedd3411ef300c10251e55d2342400bded0696248f1c600b575465253b4cf9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨635,95478,0xc3fb8fbe35632ee000000000000000000000000000000000000c14f31632edd2c0000000000000000000000000000000000000b9f392b6b6217f700cd0c8edd3555f0700c79f8cddd7e2ea000cb5edaac197cf0a00c704f4352aa338c00c98baedb44babdf00c5041d7fd304d7800c76ed788938cb2c00c17f242c55262a600c3b9cc6f1e332fc00bbec436d278ff7200bb1c4b9c9551a4700b163e74929d29af000000000000000000000000000000000000c50a45e8f021912000000000000000000000000000000000000c16517bd66bf7bf000000000000000000000000000000000000bb26f16768ee82400cfbc5f845678aba00c7b0c043cab3c5100cf2245d21a2649d00c7103687fe026b500cd475c6e1060af700c510afaaa29444400cb2f7ff952728b700c1958eafb807d8e00c76d838e7e7041300bd0dab49a6d774e00bdd669bc9fb28f500b1a71cfc0dbd409⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1473,96116,0xcbee39dbd24f95300c3ee2811ce9f41e00cb409e6775e9a6c00c3356efc17aefbb00c96629a919f70c400c133bacfb3c2b7000c745ab09c77fe2600bdb97b4ac5e304a00c372a2e264fcdf100b7ed4696fe1637300b9cf58d85702a3c00adabf9714e155eb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨856,114507,0xbf1acfc7f5b56d300bf25e00819dad8100bf2d242c3c778d100bb11b169a55d5ed00bb43c4e9e9a531b00bb604d4a5f9e6bf48b1e55456b44fe7500b5175c4af3c30dd00b578104b2fea11900c927fbb45c26aed00c369f39ab744d6a00c7422bac0e5ad3c00c1791f5150c51db00c52a85a917dbcc300bf321779794b8d800c1bf0b43db9af0c00bb726862d87a10300bd975301c8b17e100b5b33f2c1b952f500b3fd37e2f123c6100ab0da53af7f23c5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,112156,0xbb29b3ddfdee5d600bb3476941f86bfe0000000000000000000b735c98a36d507300b76d2249c9a2dca0000000000000000000af46db91705a43700b15a65eb604f21800c524b6b0e0d082000bf61eb0b8d3e88d00c3453a31831124100bd79075f72104ce00c135e0b0540fa3f00bb3bfac71df0adc00bde68c87b5e3e4400b792171598f8c3c00b9f171442b5ce9500b1fc2afff96934c00b11360e83c33b7d00a72234f71f53478⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,110658,0xb7497bfed1051d5000000000000000000000000000000000000b37b4655323df5c000000000000000000000000000000000000abed98e703e806800c12d0db30f8a66d00bb6b82e7fd502b800bf5396e53633c1300b98a00c84611cfd00bd4a871482affbb00b75272fe7e6e3af00bb0a5c4da3a69cc00b3b2c54ca0b43d400b718c366a109aa600ade40be15786fa600ad2b590a0dc692200a312a22e9e4a11a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨358,109974,0xbd41f2220b1836e00b782b62cae9ac6d00bb6d1f26e72d61000b5a55655d2a936c00b9645189d5bbdfd00b36984c42367cfc00b71b63eecb5889800afb885d10539dff00b318f51ce9dbfc600a9738299c0ca5ef00a9212211076b355009dbf2b0e3909c95⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,110712,0xaf5adb3ad9cf4aa00af67a62a775dc3400af700d0cd85ad0400ab4f1235a8754a300ab8d5d20c9f3dc700abb0db76f4b0eaa48a1e3b7bdcd24d5800a540de57df9d84d00a5b3df43d2b1c2a00b95d22a96fabaf000b39e9f86cecbeb100b787e1ba610af1100b1bdb8fa4deff9d00b576928b7ab6b0000af75c66ee8c4ff900b31dbc1bcd55a8d00abc76153fb0dfd000adfe5ad3cb812cd00a5fa415aa16af4300a50d4f2215b9432009b1dbbb6e386094⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨281,111625,0xab7181f41551c7200ab7e68b01f8d8e00000000000000000000a777322f0a3856400a7bb9cdb64f3af100000000000000000009f6b4b50d394d2300a19123a6f9f559e00b573e2be438011900afb4acea4d00b5200b39e93cceb19adb00add2b08da9fe85200b18bb88deb67df700ab8769aa5aa13f900af340f2751ba7a900a7e94f78f79534300ab31bdf616a987900a327b0dcd52864500a142b1c97b306bb00974f393b1a442a4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨299,111773,0xa798a2d4f4851ec000000000000000000000000000000000000a3c92600f973a570000000000000000000000000000000000009d1baf09d08fa3c00b18d09972a3743b00abced3e9723057e00afbae48dc3280dc00a9efccd4a22db5700ada95b0c47a781d00a7a39522ed5fc6900ab50145df4be2e100a506ad83845f7d900a758181366a7239009f1ac97045cfdd3009d6dec6b02b2f66009343e9d4d97f477⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,111862,0xadada1e0fa09dde00a7f11a93d5fe4df00abdeb47bf1521e000a709ea1c2f5388000a9ca38c8d45176000a3bf12ef08c21c200a7645e67e16011900a1098316d7eb97300a3588d47069d1790099b2a5595ea97580099671cf63398c79008f0b43115155386⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,112876,0x9fac9e4975d4033009fbc70411b364ae009fc6d4283467160009b95969984aa515009be0adab2453e58009d05bb5afe8f97a48932ab6a9b6d291800957f8cd4ea4a83a0097030c85f7e375a00a9d2a428e7d71fb00a50ae63d88cf7c000a900d05e5756d3e00a319440b35829ef00a5e10260d847ccd009fcde854ba0937200a36719e8427d2e5009d134e8f359afb6009f39d8b4639fc9e00972c3898ae9a8590095561aae7295cfb008b65867f90883ad⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,113794,0x9bc955fbbe63270009bd94869afd9c3b000000000000000000097c9085e2c431d100990dd1dfcb4a48c00000000000000000008fca08b8a822b810091e84c837f5d5da00a5effae4867853700a118d6188ae1a6000a50f36e8fa2761c009f266946109df5300a1fbdbb2f6dba0b009be469922b50de1009f83eb5eafec3fd00992967ced7117d7009b7aba1c8e5a84e009364344bdaabd1a0091a2cd98e1f907f0087aadd4ca00819a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨253,113814,0x97fbaddd7a59f470000000000000000000000000000000000009518ad4be2aa8380000000000000000000000000000000000008d6910c549993a500a3083dbb9ec1447009d298e55701af6600a1218efafd7e103009b39281b7c6894a009f11510cb3fed8b0099049c10cda7976009ba914fcb119a25009541f4c259f0d3c0097ae774d9847c47008f5c63b40eb5ad8008ddf979f048ea810083a3b5d87cba619⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113724,0x9f1dd3275fc5ced00994005ad74a2638009d3966bbc4be0c70097510637d82a0b6009b278c6c396859a0095177042899093a0097c61625594ca9100914964cdfa8501e0093b54c0127fbcff008b15d87c01bd85b0089c975aa6056a33007f4d4bcef12fc06⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114309,0x910957ffaaf8336009112cf72f7d8a9600911920bcf0eba87008bf5350c60dd90d008d27876fceabbb6008d40ed23ea1a328008308fa12498cb090085c4a7c6982d4da00873288450a61001009b2ed894010b37a009551cedb6286152009948c02350da51d00935f19e9670dfd70097301d3393a1c7f00911d4fc1e8675660093c12142235b61f008d50e3251576d28008f85a08185df7ac00876566d6a7060810083e757db3a13a3a0075b708c089f4381⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114911,0x8d0c34b576d3903008d15ce313336a0600000000000000000008901ab107184c3300893364de297583f00000000000000000007da3c15d79bf4b70081c8e13fc5d97d4009730cd731b9e7db009152ca5e32bcf6300954954988e4c968008f5ebfe88f60fad0093305664d5d1c45008d1c6a41b42ed84008fc8ba30adbfd7e0089541500e40c4b5008babb3b78d15b3300836aa3813b095cd007b63bf4a97686c4006d72a7c02fdaa76⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114977,0x891496f7d7697990000000000000000000000000000000000008519d16b71c0ac5000000000000000000000000000000000000799f35a307141b6009330de191676d6f008d52c392a5681b0009149622d87134e7008b5ee418bbbec05008f30bca13b6d2a600891c6bcd2fd52fd008bc9a60037af63d00854a6f8e78d34820087a81b4a5f4ad66007f09e9ae96ce9ab00717d7b50d51e32b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115368,0x8f2f76a893a0929008950b6b6ea1a5c3008d45f98652df0da00875a045a026be27008b29256d01257cf00851177e0d2345620087abbda6f9a013e00811b6c58adb8522008357a0e37d4bbe90075e28c8e08c24750000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117286,0x7faa27471ce25d6007fc370fbe26137f007fd1c26ad6bc682007b1122520c0e9a6007b71b341f0bb945007ba13dd6a1fc9d6006d2a20fdbcc38b900716c911b7eda1e60071f3150f59f1f7d008b255086723022d00854325e79e478bc008933b35a1fdf936008342160522d9c6400870ae1864c54f50007fdb83f824b58bb008359bdf7938cc36007bbf46a003c410f007d81b753b6ff3620073214dafe8e69f40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120153,0x7b646ae072a9f63007b792375b308c2600000000000000000007595e44fbb32d3e007722a23cba5f891000000000000000000067c120699596201006d77ee0f521dad70087091bce89269360081210363a896eeb00850e9b49f5b0c74007f17245bdbd334a0081c431aa547d76b007b86db34e162f7f007f1ab691b786e2a00775899f05b6d8cb00795188b8682ab44006f2a521917768c10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122605,0x772841d629d60600000000000000000000000000000000000007167f120aced76000000000000000000000000000000000000063cf2015a28bded0081c4793be7ecb43007be8e485f7e650d007fc3f43f0264dc10079cceb730898845007d6f6e4e5c96abe007736d443d91b8170079c05e13be7e3bc0071fc6bc7c2ec16000751c256925a00900069c16a64236c4bc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124645,0x7d714cc2306c80a00778c194b9b4ad26007b6a196de47a13600756d85b6332dbbf00791e7d4723dccff0071d93b529bdfa1000754f3067ae71770006d468a5972ef463006f9dc5ce37f9688006114d3edfa1c7f40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 69268003431557059955953366374203522269378748047335716663023829

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
