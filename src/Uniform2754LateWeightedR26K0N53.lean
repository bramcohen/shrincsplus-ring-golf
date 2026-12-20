import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,53,26⟩
def factors := Factors.ofNum 4808 7882 5322

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨228,65538,0xd5cd3bca127cda8000000000000000000000000000000000000d72c37c08a7bfe1000000000000000000000000000000000000d75cf116cab561800d90c4626fa193e300d504bb075fd17b500d96614619a5e7c900d55c265f776a83f00d9dd5c65dba234a00d5cdbd7fefb2fda00db3d31940dd9df300d72dda982019d2200db9d0d3995f43ee00d7691117f6cef1a00dbb3d62fcecef1d00d19619d80c7b7bb000000000000000000000000000000000000d7b606b689923e6000000000000000000000000000000000000d91cf1d62417662000000000000000000000000000000000000d94a6b1f9dcf5b800d7199cc63d4487a00d5ef83b23bdeda300d777d9b498eca5200d74abf1b545e50100d7f4d58cc9559ca00d7b68383d4f965100d94c5709adb13be00d91e84d4313bd1300d9addf32de0d8c600d95615aabe8db4000d9a7b5951d925f000d34ce8c9f6994ef⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨386,65538,0xd9368c93e5dde6200d90062d146f268600d951781d5ac337a00d914575db17f3e700d96029f32c0917100d917f7e4a235c6900d9542f8b73c8a9500d7f69bad0e6c3e900d9064b45c3eadf800d70ad6acf6ffabb00d3c3edf809e806600cfb870509b6131b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨440,69229,0xd767590def49a9d00d76c4d25b63c00700d76f8dfe93ecdba00d5ab026c8d6654400d5ce8ba0e716d3e00d5e2cb176ede88e00cfc83cf51c4051200d30a401aa9fd94400d35cda28532b86a00dd204517c8545ac00d7f823bfcfe033000dd0962d15a87bb300d7c8d37e0ea734300dbc55058992e59900d771c56859ab1d100db55f04e5a3075d00d5efa454cf7523100d9820e1f007f5ca00d38f67b7d9ce40d00d3b428b8db5dc5a00c9e27d4603ac53a00d767201b1fed23d00d76c1432e6df7a700d76f550bc49055a00d5aaad11348335400d5ce36458e33b4e00d5e275bc15fb69e00cfc6bba4eeb65bd00d309dfc69e9b16f00d35c79d447c909500db354e7227cabb700d7f7dbb58e069e800db1da12c0b1d6a200d7c890f93f4586800d9e9524c9ad23cb00d7718c758a4e97100d972a406678b32500d5ef4ef9769204100d7a34e0ccf9b07800d38f0763ce6bc3800d1b751ff79c1f4b00c9df40133727037⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨639,76584,0xd55b2b1a0964d5e00d56044a64d065980000000000000000000d3666c8fc6df4cf00d38364b74f6e38f0000000000000000000cd51b06617486a900cf5b00393f95b1300db717c844bd352800d737b399f31950000db31c196a8893df00d5f909250d79a2a00d9cdf986dfb3ad800d563c8bab11c22700d92fc925544b29600d3966d7108913a800d72045260d42aaf00cfea639ce46492900cf4728dbfa3cc2f00c71feabfdd234c00000000000000000000d55a8743d2c124300d55fa027853ee730000000000000000000d36547aff11a88900d3823c6b8f0a4900000000000000000000cd4aa71acc8ead400cf575de7e3bd3e100d98f3049b810dc100d7374f2751947f100d94ba3c35ee145f00d5f8523d57a9c0000d7f69b71c2ccb6e00d56323c91162c2600d74c05bb5a32f8d00d39542f974ed38a00d53c1fda86e4f3400cfe6af22e4d838200cd5a86bf7b6581700c5f1f5ec107f551⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨542,81802,0xd31af18520eae80000000000000000000000000000000000000d10b10fd8a85ef4000000000000000000000000000000000000cb1b63715d75edc00d96a5599092a30800d52a3e1d9a14b1900d917aaf7686626800d3c0d1b5a1b496600d78477d404864f700d31eb0f007a61bb00d5ccab783d3f5ad00d11e952dc60299a00d37796aa632f47000cd021d07d9e9f8e00cb8a9ce54690d8d00c31d04f240e9afe000000000000000000000000000000000000d31992a0ce90662000000000000000000000000000000000000d108b524334e2ec000000000000000000000000000000000000cb0e5d8404c09f000d7893f649de587f00d5296bd0ad077de00d730ebe093c0eee00d3bf4b72bee651f00d5a9017cc041a1d00d31d509fd48f93900d3fad73c53124b300d11c30a6dde885900d19f940bfdc463100cbf668e0995e84800c9a5bc9f141effe00c1ef57a0ec1c06d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨499,85935,0xd544e3116218b3f00d1df0e0c2af707500d3de0de0fdbf59700d153a8204216cb400d33731a7a6890dc00cf8de0eba59b6b800d152c5221655feb00cd5ac74ae0f1c2000cddee1c78d5161a00c7b0ce60a113dcb00c5d653c183c73b600bdbdc3b2e590d08⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨388,89653,0xcbd0b143abe476400cbdec5944841b6700cbe804ca47715e000c92cf0802c225f100c95df9e0f3fd55700c979ea9f4d4443868c15b526ddafb54e00c395ae72b5ff7f400c50dd46f699819400d3aa87695d5cb8700cf529fea6bbf74200d329447d46a318c00cdc77c6d71eb3cc00d1688058ecdadb200cbee518e1b2346500cf62f7456e29d9700c98ba57f312337500cba963fa79ed0b700c536d3e5294660600c37af932a274af900bb359f4ca9d459c00cbd4727e0f9abab00cbe286ceabf7faf00cbebc604ab27a2700c9307006e17668e00c9617967a9515f400c97d6a2602984d568c16fee0dfa759f900c39ca8b1df3084800c511518efe309be00d3620459a5a185500cf54ec590a0609b00d1f07b279858bc200cdcaa1d75464edc00d12e99acbb973bd00cbf212c87ed98ad00cf2d002bbe7f0a100c98f2505e67741200cb711ed87a42a0200c53a5104bddee3000c34560edd2f79aa00bb400abd7e25a04⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨461,92404,0xc9194b306f8f08200c9215a2d63d4dd60000000000000000000c579715977258f200c5b247c5198b99f0000000000000000000bf1cf921640e80700c11514c38d4a2ce00d1127d47632e27800cbae839c0f12c1d00cf7352b73d9d7d100cb18b42fdd97add00cdb530843b559d300c926f5dbd1cba6b00cbaa5135e63e19000c5d825022a76fca00c9145008fdbe73300c186e690de4e47e00bffb58a0ff493d300b78e5cb642a1ff30000000000000000000c91de50c9c7802e00c925ff26ca9b1dc0000000000000000000c58174a79e5388700c5ba92deb67418f0000000000000000000bf2bd9648428ab700c11db764f3cd38300cfc89fb78c033be00cbb497ccb2c41a100cf36c61c1d2d2a100cb1ccb0d24a4f2b00cd6f88117e34e2c00c92ba267a787d7500cb69375748f2a1000c5e09daab9985a400c7da3a84b5337ab00c190318ee1285d400bfb5342e07099c000b78e60e79a6a175⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨552,93571,0xc559b349db58dd6000000000000000000000000000000000000c1f610eb74d1292000000000000000000000000000000000000bbe185df039ed4500cd4faa5d28d5b0600c905de120de809700cbc133fed315e6500c7521e036201bc300cb0692601b4291000c5615552cd8b1bf00c900945eb71716c00c3190982fa018c500c551aa4355bc03600bda37b38519813000bd33467133d5fee00b3b2a4c03092cf2000000000000000000000000000000000000c56af3461c4278e000000000000000000000000000000000000c30ace914329873000000000000000000000000000000000000bd120900b307dfb00cfeacbc956c4f2700c91147ebdf0534200cf48672b4401fad00c76141af8f4b27a00cd7febe625dbc4a00c572ac47e69dcca00cb7728f0bd14f2700c3291d91eb80d0100c7edb843944b77a00bdc7820c8c7a58200bfc148ef651ad5600b3e761f1cf92f90⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1222,94025,0xcd26ee5a511aa5000c55242e60683bc300cb88a71b34e361300c3b40ac419b937000c9c773c89cdf2b900c1c72ac527ac43700c7b53dd9f6b1aa500bf629e514b7c27900c511468e96a5db300b9e33c4222c13df00bbe7738359ba84d00b11e6cd18f858ad⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨703,106550,0xbf7b7be8e09273100bf8882609f46dac00bf91105c483ccfe00bbaeb7428e4dcb400bbf3cf431eb4a8f00bd0d96d27ff075768b50f3ca4d461a6f00b7143260b953ca600b76bfe1d8540dc500c932898e1908e1700c38e3acf18af7aa00c768065a007568c00c1c20a3cf9d50a000c56df95abb2290400bf96e4619a3da8000c332c609fb34a3e00bd1a1483251492f00bf4bad3bc51985f00b7a1b974268809e00b731a78f71401a700ad9fece51227f03⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,105431,0xbbbe7722890ca6b00bbcc35bc3866a050000000000000000000b91012502a5b73000b93861db117215a0000000000000000000b1947771212cfe700b3733ff9ca319a700c55a0c5d5ac8a0800bfbc02fd1991c5d00c39af3a0a62b0c200bdfc36d9bbce62100c1a966dca80001800bbd5cac7125bd0a00bf71e582aa27aca00b9533a63333d18a00bbb742114a06be500b5052fce5498d3a00b380930068335cb00a9df0acc404bc55⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨332,104527,0xb911aaf203c2125000000000000000000000000000000000000b56b07a1c13ed17000000000000000000000000000000000000af459e8ed7b8cd300c1919a67c00feee00bd00d60da31507e00bfe1d0272d24c8a00bb2981876653a1600bdfa53528df34e200b917ea2b001415100bbc039d88eb3a6b00b595cfdfa933c6200b90dcdbdec584ad00b1153846de84c4600afbcfc60e18600300a7006126f2c75b5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨408,104231,0xbde0f63bf5246e100b9318414c57697b00bd210a31ac4069a00b7625baae2b2d4200bb2f3d2ee7ff1e400b54b96eafb5f04400b908162b58bb2f200b1cacf88bd14c9400b52c271b18c067f00ad03dc026d2b0f900abdbdce50fc7d2c00a1e6f72330c290e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨281,105145,0xb165c117a0827b700b1717ce7daef2f400b17931b97285d8700ad92cbc2721268a00add3acb3b6760b000adf8a44035a882d68a5c00086da8147600a7ed75483f823bf00a9472b9e8b09e7c00bb237ba2e2ba13b00b56d67d6144aacb00b95a3cd256e55ed00b3a1c47e6fa078c00b763f35b61072b000b17e71cae6ce56600b52b4985bd484a600af080cbd61e213500b13d6b03fb3f43a00a97866b17faab2400a90fb3b5d024b74009f5a02c6d9cf5da⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,105962,0xada9c9d9871fd3e00adb689ab5c0ce330000000000000000000a9fd2ff9dd1a2a600ab24611d46c09fe0000000000000000000a36f2b6ae39313d00a5522daec9ee51100b7594afdf43ae1700b1ac8ed744b863500b597b02dcc8d1d400afe79a4bd8708d500b3a320ecf44d0c700adbf6b980385d6900b167ccfbe7b218f00ab3d8bae38d12ae00ada1659a70f34f600a5db72fbce3346300a567d2c3526fcf4009bb725f0e50cc6b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨286,105973,0xab0616d5db5bb09000000000000000000000000000000000000a75509845d08df2000000000000000000000000000000000000a1306f12383108f00b39ac6b156ead5000adfac4618c343e600b1e5de93eb22a0700ad214895f13494f00aff6e9e4bb81f4a00ab0bf9c168567a500adb556ae760cc1000a77d1e0aa50b8ff00ab020b0e2253daf00a300bb9ab0a227800a1b5d91c3cac5070097eab0dd00466e9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106023,0xaff0120fcda7d9600ab2fd6a61b0d9f100af25113a4d1c37100a95a685ba19868000ad2e396f8d2a33200a73eaf55b1a298d00ab02bbb6bc39c5100a3b20fa96646cf300a7221791736f731009decb477a150eef009ddb51480b12ea60093b9aa96641ab92⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106684,0xa34f15fb4fe029300a359e1cc9547a2e00a361163b633f39d009f72c55deab9cbd009fadf8c87a572a4009fcf7073ff371f400971b858091c6f9e0099a9a333cd3961f009b1beeaf3e7d3ce00ad21c38eb511c9400a7617a1ddb49c4000ab529460575357300a58d63202092fa100a9565ad3fbf094400a365dbac54fac5100a71abaeb1fc6e97009fe478d130c2f2200a324f20a0062853009b49092ccd2e83a009930e2121570bad008babddb5ea03831⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107337,0x9f6f520904311d2009f7afe936672a1900000000000000000009b9d9786d5e1a69009be235bc689a9f1000000000000000000091df92faee45b7f0095b6e0cf336267500a93d9c75ada92ed00a381fb497c1102800a77108e7974f62a00a1afc1cd1ed950a00a574147c041fa28009f830366da7f7d300a336baacaee6ea5009d079d234395f85009f5310b75313583009754a044c1fda9a009135db15a8aef280083dbcab07a2eeb7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107558,0x9b95c5ac5e9e41c00000000000000000000000000000000000097da01b2b2964970000000000000000000000000000000000008ddee304ae9f9fc00a558b51cb06f91b009fa2856113be24a00a38f9520633a280009dd309f89b13b0a00a1917c6d862b93e009b9fe7c5611cbcd009f4c193546a71aa00990ff03a5580608009b5c02087ac3866009300136df3cb30c0087c59d4100cf8a900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108295,0xa1713f93cb7805e009bbf066dd28b340009fa7afbcb9e70980099ec52978c918dd009da06f85e9ea0340097a79d2898bc5c3009b467c07fbdc6680093ea14f8f0232740097225acfa92311f008b1646dd1d2323e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110589,0x935abcf99708bc500936e52ff3b88ebc00937969f3da23306008de9b053497e335008f48554b8de597d008f716fb06100106008157d9b6dc6e4470085a47a39bd3e30c00871fcfab26e386a009d7b298728637010097c6f3f44fa403a009ba6b7d3fe854760095e342720091f49009988b5e45df835f009380f85bf8ae20d009712e958eddcba6008f8b673b01a59f50091558d074a8155d00874dabeb5dc1a160000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113788,0x8f2bad19c5544ff008f3c2904c7ce06f0000000000000000000897df3e6e576255008b0b843edf15c3300000000000000000007d0300b32dc4ba70081b1954cd44445b00996723a30187d620093a9a800fdf813f009783b75cf2cb0eb0091b3d1395f87002009558e4ec70c595d008f4714d9cf768a60091cf58b44e08c4a008b3aa29da49ed95008d35849647a1d24008358125a2e3e34a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116412,0x8b010639b442dc400000000000000000000000000000000000085617b56d4dbb99000000000000000000000000000000000000790b1355ca63abe00953e1b616591573008f7547adb98361000934f3d887053105008d74302f934e60a009121a464b42735d008b0ce756dafbb06008d7c06fdf7e9c4d0085e48bd722b806300890d435ae67c240007f032b5cae55e080000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118412,0x910c8e2df957408008b38c416a117705008f15c374ea238fb0089314930e29f814008bd37e5400f49950085a89065c3fb789008926c9e33ac917f0081491aa9b217bad008391b87b6519ea800753f485c8b79d5b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 159840042398951464667576084098459136507810659868950011284387838651

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
