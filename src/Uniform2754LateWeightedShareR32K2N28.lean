import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,32⟩
def factors := Factors.ofNum 5394 10245 6096

private def p32 : Recipe := ⟨0,65537,0xd1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨594,65538,0xd7ca0696cf07f7800d7cb72ef8076ad700d7cc623a56bc8f500d7fd7279e20576600d9046933eb85d6200d907a6caaad88fe00d725459f4650a0800d7810796436c7d300d7b2d4cab92b02600db2eec8bbfddaf100d7242e31f792f5a00db84b04ced5ccac00d7756c537b9141400dbe68f399d5a26f00d7cd054192fde8300dd23216e05de0a700d909b538110e20f00dd36a596a11072800d7d14f6951efe2e00db9e9732cb1d31b00cf966bc4e6bc26c00d7cb9304a84ba1e00d7ccff5d59ba57c00d7cdeea8300039a00d7ff5cbd2bdb8dc00d9055e559070e1c00d9089bec4fc39b800d72770f856266db00d78332ef53424a700d7b50023c900cf900d99e06e5cfaf76000d72513fff85950700db09dad129c66aa00d7769e55aba621300db4d26fb58ff33300d7ce91af6c4192800db8f10f5abc7a7c00d90aaa59b5f92c900dba782d6b8eaaa400d7d37ac261c5b0100db0527d6ba4681c00cfb6685ba5afeac⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨752,65538,0xd7b333ccde0af2c00d7b5fc6cb9f3f7e0000000000000000000d749f85cbfac6b200d75613e8c10affe0000000000000000000d320802a56db55c00d3d110758e2952200dd0238859beaf1800d7d2fea52cf1f1100dd082d513ea139800d7d8b7f6e347a3000dbfed0d8a0309a400d7b7e374d91a34900dbbe1a445e561c300d75ddd733541e3b00db28407a09271c100d528eafb50f52c800d3bf9f3ba95047d00cb69e79f776a3d00000000000000000000d7b69437d71966100d7b95f226995d860000000000000000000d74cfc929df451700d75921f21e02c7e0000000000000000000d3278cd6e23d33500d3d8c83096500f800db65ca76b85e6f900d7d626b67555bb600db6ed55b07cac6600d7dc15c99f1596a00db637a939b6a0d300d7bb47ba4204bc500db377870f938e2600d760f1b8d064acc00d99d867de90eefb00d52cfb30e74d69600d328f18430cbb6200cb390ea7f38c077⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨383,72247,0xd5dea27d0af824d000000000000000000000000000000000000d514fec9ec8169b000000000000000000000000000000000000cf891667b2dd4e900dbaf14b6ea9f9aa00d773b84e1296ce000db7a91f94f95bbe00d7402ac738d03b900db307538bb9986200d5e29dab731467b00d9a77f9fb2fb86200d521bc24004bf5e00d79c8301ceebb6700d14357b20eacf6100cfaa1d812bc474e00c5f3afa4c105db3000000000000000000000000000000000000d5e48783388621d000000000000000000000000000000000000d51891c843c48fb000000000000000000000000000000000000cf8aa377191220200db2d7a881ac4d6900d777d8f4894815f00db09bc89583a7fc00d743e2106be8ca300d9ace7126f321ef00d5e889f55d88cdd00d92bd85a68a9b9700d525664dcea756c00d72500838ddb09500d14528d2e50ab6400cf21c412e95bd0700c5dca5abf3638e7⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,79706,0xd948f8963714bc300d589c23e1ebf3e000d9051ceaa79666b00d52ef1bfc4e807f00d772d5c9442c17100d388b10a8ce178c00d5bbb834fa6fd7300d181b880e0290bc00d35b64694e041ac00cd151dfcdb60f9900c9d85b86fdfa4e300c1738f1c078118e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨593,85617,0xcfea1917b6d528000cff7fe6b4a8c82e00d1008f627b39b7600cd4fb1306e6a2be00cd863c468e8a98c00cda550407397efa36c511071ae72d69800c7bd4621824769b00c9346ba8fc13c1800d789d0667c13ef700d33e7d4538f136000d71fbd84fa2662c00d1c262a659d8fed00d57065eb086e12c00d103ab412cea39f00d380540d63c236700cdb908d43578bd200cfe827e846ae16a00c968ebba0ef9dcc00c71540c906edccf00bd9dc9186a9a11200cfeb537f3b8a37c00cff938d2cf4192b00d1012c963d943f400cd50f0bcc45d18900cd877bd2e47d85700cda68fccc98adc536c519cca2d21d08600c7c01072cb9b24000c935d0d1a0bd9eb00d716ad224bd13b200d33f22b74afad5500d599940e905661d00d1c3563a5ddc60400d50781b909905a000d1044874ef44c1d00d3158bc7f216d4d00cdba48608b6ba9c00cf680505e2ff35b00c96a50e2b3a3ba000c59180cf861fc2900bda195f1cde3f06⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨676,89938,0xcd2b4a12ff7aaef00cd339b4cc063cfd0000000000000000000c995a8dabff2c6c00c9d4f4e87cab04c0000000000000000000c18a8c5caa4bdec00c508be243bb900900d51024c318be86000cfaf9d289c9fdba00d37a21e0799527100cf2169099e8642900d1ca21d7ba005e200cd3963b701f23e700cfca1166769cd7500c9ff1f25977f32000cd2ad9bb84020f400c5937fd94b16c6600c33e0c69810ed8300b9cadc891444c5a0000000000000000000cd2cd3c285b2f7300cd35289ee8e70be0000000000000000000c998655a38cd47d00c9d7cb06407b7d80000000000000000000c195c20ac2cd43600c50b788dcb6285100d3827ee746628bc00cfb17b75d29934100d30e249e2abef8f00cf22b8d286cb03300d148c2b581ccd9200cd3af38333565d000cf4b4b0ecad2d0f00cb0102c281cf2fe00cbb5d34798c5cb300c5967d96ba3a2ee00c1d0a19de84327500b9cdfce18811776⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨718,92364,0xc96632688ccfd69000000000000000000000000000000000000c5f8e41d199b8f1000000000000000000000000000000000000bf35a111aadf45a00d154acd6f54fcd300cd0b3a8c2bf459f00cfcd14d9807f34200cb5cd2d5210532600cf0fac4c9d4712400c96e37562a7b39000cd08a6256b842b300c71d7c764ce29a300c94e13e2bf26b3c00c168d25b8b854ee00bf59fa7c261383500b598decf1d18da6000000000000000000000000000000000000c9690539e07f579000000000000000000000000000000000000c5fdc35697e04ce000000000000000000000000000000000000bf3e12a5273b19800cfe4bcc4682984400cd0d0f6d691310200cf4a0a2eb32f9ba00cb5f526107c406500cd868c5d1bf50af00c97111cd02e587000cb7f394a0e9406600c7200716cbd6d4f00c7e96d2e6715c0600c16d7cf09a3b75f00bdfc3979e7ca7a900b59dc1a81dda54b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨781,93962,0xcd1f96cf7608ccf00c93d7c9428893da00cb804f67c12ad8900c795d75989a2a7900c9ba9288efeaefa00c59b15f6aa0ffc700c79e9f3067e786200c324ae557079cab00c3db13ed8b5f0ce00bbe17ab146cef0900b9d34a59263c9f000b10fff62d520179⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,95884,0xc18a2a319714aef00c198b6267f71aaa00c1a243f048b3ac100bda1a745d838b6700bdf46d5f0b6e84b00bf11cb99a25351336b51cb408e23b4bd00b794ec2e94b35dd00b914fbe43a3cbd100c9cc62c192297c900c5638eb0f13f8cc00c92a1226e3849bf00c3b8f759beed1b900c7480045dcef5ea00c1a8c63cdd0cfbb00c51c4415af9b9c100bf20c268db8eaf100c10fc90908d6f9200b94297aa0a33f3d00b707994467cc84700ad62e874787ae3000c1903c41982098200c19ec836807d93c00c1a8560049bf95400bdab9e86c92dcc900bdfe649ffc639ae00bf16c73a1acddc436b549eb300f63a9d00b7a34580476826500b91c288d139721500cd1e646eea2c4ed00c567d62471d3e4e00cb72d79562107c000c3be7d258b4ce3400c9981456eb5fcf800c1aed84cde18e4d00c761aab4fafb19b00bf25be0954093a300c352239dbd7f74e00b949c452e38e58000b947f42f9b23f2c00ad748f3efca2cf0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨823,97606,0xbd96089a7beaf9c00bda4b2b31177fdf0000000000000000000b9ba3408ee657c000bb097398a03affb0000000000000000000b19742165534a8900b3ee3b43a114e2600c5e8db4b8d6ee9e00c176b7ffd20d73200c536f318474081700bfc83a08b4b2f5400c3506fc25fe934200bdaeeeb4d894e9d00c12455b787159d800bb271c76b23db7f00bd370a8437f32bd00b5715d1b254526f00b32ceb0481687dd00a99ad19aa7634880000000000000000000bda38862e033fe800bdb2566b7b0c7890000000000000000000b9d06d99811c7a300bb14f6a56c049e70000000000000000036b3123c2e93ab74c00b50c96903fe39b700c9301a6abfbb3f000c1806beccd0f56600c782dd71b4a5c0f00bfd4d1db1905d9200c5a2930b5453a3400bdbcaae92bc14fd00c36bb4a4d59064400bb32e068b46fe9500bf82fa957f9c0a200b5883043a3cdf0200b57662651b0080800a9ef6cb14fbc145⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨958,98299,0xb9ad4c3fed44639000000000000000000000000000000000000b7026d4aab01ec8000000000000000000000000000000000000af3ae5d5c9d0b8e00c1f89b47cd3f90700bd81a009a47ba6900c13f333d8698fc300bbd35ef84bec9c700bf58ddf344fb9ae00b9b9852c45ee76400bd2e9f3813c5eec00b72d841bb01122a00b94f787ae48ed8a00b15494f1efe225500af48545b8c6a29f00a57bda9647d601c000000000000000000000000000000000000b9c4d02e08d154e000000000000000000000000000000000000b716ada0b59cd58000000000000000000000000000000000000afa54cda69b863a00c539e6986a6dca900bd921b26f94f07a00c38d21400bf555a00bbe8f6385e72bcc00c1ad1023295308400b9d14dd30b3fbb000bf7881174499c1700b7429e97339e15000bba15f64e55bb8900b180d54c456a98800b1987cf3e63215200a5ecceb20ad39ee⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1200,98499,0xc141a3af6f5d67f00b9a40a2d9dd4b4700bf960442a96290800b7febd6de38b5d000bdb4c94c8e4463300b5e491f232df7dd00bb79b6f609fd2d200b34295f24a147e500b78d82025ca886d00ad3ef3cc221e7d600ad76f1ea36c7e6f00a19bc8e791b80df⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨710,121179,0xb3d174a2eab2e7000b3e5091b216da4f00b3f1e52713014f200af9350dd10150e100afe26c49ff8e5e700b107bfa334665f736a5f3f0bc499a92e00a95cbbfbfb33e8e00a9dec1ab18854d000bf304c3c6843eb200b95a2b63d8cc6e400bd37fc41411b05200b7527c6a8cfe1b000bb0d44505b4f28500b3faa800813279c00b772b8e70e4f2d700b1160cc03a04c9300b32d1b65db3e5ff00ab172a645a1867b00a900cf72dd75a49009de8236ae4608ae⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,118164,0xafcc1184e230aa100afde4d355fba7480000000000000000000abac2ff636fef7700ad00a55903ea57c0000000000000000000a34e46c0f552d4600a59cbe27136c8c000bb15c0b0c6effd000b53a2ec809d128100b92411484a994b900b33bb1dbdf4f9d500b704b445889d82900afeb0d383d52c4b00b37b1fabd47ef4500ad1d18fb0dd197100af5c84d0f36409000a7389777e20e46200a51050cfd3b2031009b0a7047fef9a57⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨322,116253,0xabe06637e250788000000000000000000000000000000000000a7f20c9de5c7f790000000000000000000000000000000000009fefec266d5217300b70a6b0a73a77cd00b12d693f4c34d5700b51d438349a264700af3529481664eaa00b30517194c8106100abeee3ff0e6064e00af87722d97af5a500a9227772a6843bc00ab761d1e634af3d00a3164a02bd9cb0f00a1218cd00d6f3b10095d9380c9d9318e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨357,115316,0xb30aec9c3db5cd600ad2cb8b3b07c55e00b11fea42beed59f00ab36b7ad058ecb000af08ccbe0177ce700a7f1cd20267b7a400ab88441b7b084fd00a513675b83cc65c00a75f55e96bc181e009d6cf2a4ba964ba009d050277bd12f310091360c983478f9f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,116006,0xa3bde128df4b47700a3cf7ea83bbcd9f00a3db105dbb59b4e009f7f664574a08a1009fcd497f411a900009ff9aa988d706a0369592eaee401702800992d25b6493c4c800999e1e9752e2f9300af0ffa44d7b412e00a92f0b1d0b2300800ad2270fbd37f7b800a734ed8a869d5f800ab0556d2e5cd65b00a3e2f2289c0c1bf00a7710f0eb10fe3400a10ae9f88ddc82600a320358653c78370099e34268e7becba0097a609a61e324c6008d9631e4c8d8e23⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨261,117018,0x9fbc051275b25ad009fcd0cfe478d60500000000000000000009b8c6d4c37bfd86009bdf1f039c2057d00000000000000000009321ea74d38a9d400956862bb08e8a4700ab0fe860222123400a52b903be0ed96500a9202a8e73e31df00a32f47ca129eb8b00a702860854969f5009fd8f2e68be883000a373ec8552f580c009d0b39a69154356009f45d8d3677f64d0097104f2b71b8e6b0093ec243feac6bd10089cca50adfe6ce2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨290,117283,0x9bcb1b6eac1449a00000000000000000000000000000000000097c7176acdde28c0000000000000000000000000000000000008fb5dd6cf54c72700a70f70098146a3900a128e60d435d9b200a51f8b666af02d0009f2cf1199ba614200a3034433bb7772b009bd8de392d81bff009f7acfa51af1b5d00990b5089b0df86a009b5af525b7c986c0091e952081735c490091092ae9357720100859fa86242132d4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨324,117421,0xa311ed103a4d670009d2967edd15d3ce00a121c7663818c6c009b2d075179d8ca5009f0478ef3bf65810097d5f2f407f9345009b77007ffb730ac0093f55fad30298920097453febbff77c8008d44c1d7a51f7d6008be19c4d8b47a8b00811387be30c2741⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,118491,0x93a0be9cff8126e0093b15fcd558ec060093bc4bcd4b82620008f5d92287dd5cea008fa477e203855fa008fccdd592fcb42236856f1d59aa1596c00890e1a119253398008972a1f9f8d11bf009f1543b409d33060099298f79ed6dd17009d21abec0c2bc8900972886d347ba53e0099fce73665288460093c3bcb2a9c344800975e269ca727196008fe67fabec6330700930b455d437c5160089b02890f41975900878916d4aea1469007d6fbae75b6cb22⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨226,119485,0x8f9d937a60d68ef008fad8eaafdf1fd100000000000000000008b6a2461c68fee2008bb57614c874f200000000000000000000830aa52522eb1d80085455def3d3160f009b128b8891ac6ee009523a2e8b26992d00991ce7868de0929009321016cb7e7d420095f42c5fa45e0a4008fb8b943d0ffe7d00936022441bd58ad008be7dab7be8ee22008f2eb5666782fcd0085e9b5d004af4660083cdedf780adda20079a39ad1d1e966a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨257,119573,0x8bab648b2ceee0e00000000000000000000000000000000000087a0c398f43b00b0000000000000000000000000000000000007f93d98b120bcf50097100a32b72b5e600911f53a2b780be200951aaf61de875da008f1da8cf3ac26f60091f403dbe474a46008bb841cbc271b93008f6698ee14821860087e9433f080965f008b433d6d0d252a90081bbbc90879d811007ff36d67236fbab00757d71ad0472761⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119528,0x931147e807e75d3008d1eeb28227f14a00911c0dbc7cbf64d008b1d5d70528c5d0008df5e842507116b0087b600ee6dd2155008b6388f3559f0ef0083ccc607359735c008730877f292f4cb007d2c0a40048ac63007bb872f7939b806006ffd7edeba193d8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,120187,0x838aa776d53d3a40083997e14f66a8100083a365169f17951007f50ca34e5367e1007f8fa24bb3c5157007fb329399562eb400758b9c74d454e0000790fc616bcbcae8007966629a8e429ef008f11bc89b63209900891ebc18e63a782008d1a0a49267f411008719d2d4fc896880089e9d094a9e2cd30083a9f3d95b9189900874e050ab461cfc007fc97cf21d7d6dc0083007ece20d028a00799d516b5eb93a1007769c87ef766b12006d5f9879bc00d64⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120534,0x7f8b5dbf3d31cc7007f99f00587c174600000000000000000007b63280f10a3670007ba7aa6375b15a2000000000000000000073146e4ac74eeb30075500e75896a043008b0b6feeee2f82d008517c9b07401cec00891355e11f18fd50083133b99a6cba4b0085e1561a56d3888007fa3fba61d4ae39008352b5da5d16574007bd4bb419338d97007f272d0cbbdc3a30075e5ee58aa131dd0073b6d8163c221ae0069a057a41d1a67a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119938,0x7b95896d78442350000000000000000000000000000000000007790af7c46c23df0000000000000000000000000000000000006f57bb778374ad0008703ec09eca229100811014c5382e1e100850d28688ff6ce5007f0dbc94e93cbc20081dc13357fcfc65007ba1401177b5466007f5664c405ee4f10077d3aced2a4bbe1007b3777da711c14b0071aad2c6627f008006f2edda24886a4a005f47830862e63af⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119465,0x81f850a1ab9f043007d081158c6f2b56008105d85eb73196e007b06737276b5490007dcee5c680e10f10077937c591443e3a007b4797ed4324df30073a5bb00a36eb590077139c54d9a6caa006b99b5fe630574400651a8cb719eea730055de9b82cbe9c03⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120315,0x73494f281fa91c200735bf6ef8b3cb3000736686ff4d3b502006ddd699db1ec643006f368d0abbad183006f59ebe22f3987a0061fec551de2144d0067361a1116ecd290067a85019eddce97007de5f1d9640b2d10077fb537ba98b0ad007bf27582e30b4c90075efc38d044efb90079ab4d499aa0dde00736db97d6df6cb700771a83280e0b026006f70444bd67e892007180a6fd57f82210067ebd570972786e005b04e3ca06374ae00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121840,0x6f2b5b167716336006f3b081f8d00ed6000000000000000000069acb54722b6822006b1a8fba578c4f100000000000000000005d80bbf4f16fffd00633fc46e92c1d4c0079c2ffeec0aa5780073d447018e8f9b90077c86cf51b631de0071c2db79b78ca6f0075815eba7897d1d006f456ac4d9cc7ec0071fd296446c3203006b449690724c899006d7f0a41f989cc60063fb419e8df8c780000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122788,0x6b15631c21718f800000000000000000000000000000000000065b89030d360e8b000000000000000000000000000000000000598cb9d43022d9f0075982b1fed8d830006fa65f6a067f32f00739a143fdce89a0006d93b5a28b275f300715821b1359579d006b20f08fda933f0006dc7df3cac38feb0067190342a5c3b2f00696875e8e1186f8005f7e46445e1d2a30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123458,0x716c06d2b610198006b77cbf017e2148006f6b5a63c57fbb60069646bcf87523a0006d2d695f01ff7d00065f4211d5fcc5cf0069843ca06940d960061b22ece7b878e600651b8520d334cdf0055da46d5b574ee50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 2392402707647032622713399339140097895003860586903291166720
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 2888718656178054385809033333753887164499968543748908160335
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 3436238806452243540605989043396311684567515088067013602535
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 4036094285181166949224853990711696445544109400818537403642
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 4689420418048685286341922567837386694469273225242829588713
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 5397356576420621794577871945756201305622354502814440060639
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 6161046036504452377010785956756418533461740013267689577232
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 6981635850776746915781675971679818995994374043612589476989
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 7860276731496751369417779052457933931755343836778236984514
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 8798122946125303458159721534297915143373497459875280923051
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 9796332224469214684142892642897381283726717351557386954781
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 10856065677372321381606317972480844113745024502262922476669
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 11978487726775601016145373972258090158941099430817759069607
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 13164766046970060844193093115538209197308869521649798133567
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 14416071516867528318577657702189812920560531602262662744290
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 15733578183116000512191722274274892143691001950875296177607
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 17118463233887837767086155100167933894715814857587198828673
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 18571906983170809400603771996155029478288132612382167448830
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 20095092865393811449813602699458922613092319053179891503133
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound10
end Fast.ShareR32K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
