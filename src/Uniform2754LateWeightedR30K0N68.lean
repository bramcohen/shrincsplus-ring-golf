import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,30⟩
def factors := Factors.ofNum 4261 5115 4417

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨45,65538,0xd5d573b1cf702fa000000000000000000000000000000000000d73202a51bade40000000000000000000000000000000000000d765f9588c87bc600d910f6c8327c14600d509414173b2f8f00d96c5a3601afbb900d562350b955caf800d9e5dd711fdccfc00d5d5f567aca652c00db432cd30f9ca0c00d733a57cb14bb8100dba654c38cfcfbd00d7721959b8a14c800dbc58fc0c2ab9d200d310b080ebce56a000000000000000000000000000000000000d7204464a094d62000000000000000000000000000000000000d777916fef3b998000000000000000000000000000000000000d7b622d7dc38c5900d573e4afc25ab7800d545f3cdf8f242700d5f05c0644ee16e00d5b32871f2f854800d74aceb16eb5ec200d7209562066c1ba00d7b77d974a6c97e00d7799c7a86e221600d91d48e65a5506900d7c5470f52faf1b00d91f09c7cfc6d8400d324624f71121ec⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨135,65538,0xd79ef5f251cca5a00d7565074def3c6400d7c3fab5b31f87900d771fa29675ddab00d7d9c4f7d8f984600d778eefaa2cefb200d7ce1082221aac700d756d8d9617a73800d76ea3b411c819300d5833a17a1ce2ae00d39ad31d8ee6edf00cfc1a682a03780f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨419,68833,0xd5f940dde95f42d00d5ffec27c1bc2d200d70226ba0d2733d00d537c5d5b10d95300d550035d763d8e200d55dd3310dfd8cb00cf9f978d84db38700d1aca66ff07eb5900d312426dfd4b5c200db8abc3f1d2062400d759c4001a6f3c800db6e19407d26a7c00d73bf9228b8c66f00db3c6e5f11e5f3100d703a4b178c664100d9e78bd8fd0728c00d56696e67d4af2100d9205e577e8872200d336f09a3c4b0c200d3b0105eb6bdd6b00c9c82a57059bc6200d5f5b6d6734b9a600d5fc62204ba884d00d70061b6521d5f900d53511540e8921d00d54d4edbd3b91ab00d55b1eaf6b7919500cf92be433eca72b00d1a639cacd7652c00d30f0c1b6bc72ac00d912bfb1f4e86af00d7578e0a728860900d7ff1a6acb634d800d739eca5e37b78300d7baee0f6cd2f7f00d701dfadbdbc8ff00d75674e7d36f8ce00d563e264dac67ea00d5954be26ef9ba000d333ba47aac6dab00d11894afcd8c5ee00c9ab105c4ee3ba3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨636,75890,0xd500950e807d61500d50423a8395cc850000000000000000000d313d8352db5b8200d3286d578be914e0000000000000000000cd323c1d04210d700cf20e5430b5ff6d00db070f0fe7a7ec400d5bd4177cbfe44f00d9b845e5585d2d500d56d44134866c9900d9520f235f6077700d5069730f78cfbe00d7c77da093d203b00d335eea8566752e00d5c24c9cabf749e00cf8ceb9c868f20d00cf316dc984d378d00c714389ce5df2e10000000000000000000d3f8ec2258f239000d3fffedbf43db910000000000000000000d30df2b367d3fb900d3226c13658f72e0000000000000000000cd1958572d07af400cf1376160f2e9d900d770a129563c17000d5b73982a374f2e00d735a0ba63a98cb00d56813cad8d1e3b00d5dcd14e49ee13900d5026f6529326d500d542909656b5d7b00d32fdbc6bc5d23700d33faad500a07b000cf7ee16ba83482000cba23d7f59fc68d00c5b86c647a965a4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨495,81030,0xd1b4f1e20bbae31000000000000000000000000000000000000cfab35e1e68f407000000000000000000000000000000000000cb042b09b38042f00d90d71aead7340300d3bd37f3645d61400d7a4e3c86f782b700d35368170020abf00d729182067dd12800d1ba6678d18056600d56855522cf961000cfc80554603e4b400d3311b421756e5a00cbba3a391c32fb200cb788a764ea621e00c31c25932ed8655000000000000000000000000000000000000d1a7f8f3aa60e9a000000000000000000000000000000000000cf99ba1a3d32fad000000000000000000000000000000000000c9c86960f5b28bd00d57b45213f7372300d3b2ea56eb5570e00d52985d1736c5fa00d34adc48870333100d3a56797e676b8500d1ad5ad6bca087500d300e9c67df0a2800cfb628d3894f64e00cfb5308d38172a200cb96cd86a75e99300c9046c747363fe100c1bf00d1208f595⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,85233,0xd346970b4321f0b00d16912d20200ee300d1e5fe1ddb1440400d10291ed2dc38b200d14170043abc60a00cf33756d74590b900cf66239fc5930c400cd1267bfd1ad41400cd0883760ff3c0300c76f204f75f4e9d00c530d01dae0264900bd89b1eb52e1176⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨281,88999,0xcb733d74976dc9e00cb7e1eabfad655300cb8543ec17cac8800c7f103fe83d271000c91f4f77248ea0100c9356b6b8cfcf9086c13581ff11a3e8600c360bd3ff59032900c3d262c23625f7100d34adf50ab2fe1600cf07671b4c0454f00d1d11021b0b132f00cd65a2cce21cc2300d11d62f908c22ca00cb8a222da5e6faa00cf1e10fd185b25700c943730640e1ef800cb63c8860336f0400c50bf81d343d70500c3583658680ffc100bb2893083309a4300cb74286753be87000cb7f099eb72712500cb862eded41b85a00c7f2c0ebf13928800c9202deddb41fbd00c93649e243b054e86c13afe7d13dd29300c3628f4b851019f00c3d434cdc5a5de800d1a62482ed244b900cf07f520e88a3a800d12a71e380e223c00cd66660f3a4691f00cf701e885a6362500cb8b0d206237b7d00cd749ca0db967de00c944517cf7954b500c9d9542a0a70db100c50ce122fbfd63f00c1c5bb2a68126be00bb2b737edb15764⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨390,91727,0xc7d03d8360d8e6c00c7dcf9c6b36a7a70000000000000000000c542efc02faa6af00c570be67eb4afd00000000000000000000bf0d91e0af69f4900bff359eb892bd4100cfb70e02246ac6000cb594838020de6200cf2b8d6f2da9f0d00c9c6b5c262f895100cd653aa1731422600c7e5d59dd5a8d8e00cb62f8a2826d38400c58f3bc4b1ac31c00c7dbd395325b00100c15b090568b113c00bfefc314c5f634b00b799da6d5f2f5b10000000000000000000c7d22920b0fff3000c7deead2e71adca0000000000000000000c54430ada759f7c00c572112b27145f90000000000000000000bf0a41ef2ab671c00bff3f6652fb8f7000cf18ae3ceab942300cb5abb2e475a06b00cd814f61a51f7ba00c9c89672f28dc3800cbcd794a4e6b2d500c7e7ca5da3c6c2b00c9ce00911c69fdd00c59099d932efb4e00c739440331e2fc400c15b832f81b2c3400bf493f39850b26c00b778742412ab804⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,92847,0xc526a705785347c000000000000000000000000000000000000c1bad8675aae3f0000000000000000000000000000000000000bbd5a7ab04016d600cd15074f4e4b8bd00c7b190de99e4ae900cb762d692d3497d00c71adc9ca3c666000c9bb6681f73eed200c52cd6c71e8f81d00c7b9c15872ab51000c1ec2952d38577f00c52c67912354afb00bd85dd38b20300d00bd3c06222bf3b1000b3db0154d7ca8a3000000000000000000000000000000000000c52e66488fdfda9000000000000000000000000000000000000c1c84068998be73000000000000000000000000000000000000bbeafd07a4444c800cf377cf013b0c1600c7bc5147bdd487300cda4b89f3a6c1a700c721d588cc5f02600cbf28e0a31d829100c5349afddf6bb4d00c9f0b47d4b2ed0600c1f9ae75add02f100c751c5931911c0700bd926e9c67a847900bf6355857c1b49200b3cc8b797e2a3cd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨952,93241,0xcb82d2332e6e72a00c5195902555750c00cb04094ed39616e00c36dd82809e71d900c932040fbbe185400c183250eb4432fa00c72c182f48f61f000bf3426d994a9db100c3860a514d6c6fd00b9b5a04a190458b00bb96c48038c50d000b122ef553524194⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨598,98683,0xbdf75def062c59700bf0365127185bf200bf08759b9dca79a00bb3fc3145cf8a3a00bb6eeaff6a2814900bb89c969785519f00b3d176e112e0d4c00b5d4ca079d7773100b730dbba4a5fd3100c73f65613ef02b500c1b8285ff7fd1d900c5955460d9f8b1100c10d78140e3fd8800c3c110c1efc87a000bf0be8edd68e49b00c19cb027760588e00bb9ad63500e3afb00bdf3673fdb9486d00b75bfb91f06a7de00b7162fd967ade5e00adb9068487bea38⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨328,99789,0xbb414acc75945e100bb4a0ddbe9f3e3f0000000000000000000b7b19cf1b28c14200b7eab4809f761590000000000000000000b1783b846af706d00b34ee0db60be87900c39adf68a8057c400bf15c2953654f4100c30252798fbec3300bd5192b5292d5b000c11da394d5958b000bb50271a23948fc00bf0b6033eaa161d00b90854b7140bda600bb5d30e49726dc200b3ca90ffb9555da00b37c5f5b3400e2100ab11ad856fbae49⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨383,99953,0xb7a686b2d8a10df000000000000000000000000000000000000b53271f05c406cc000000000000000000000000000000000000af446191e41d45a00c1077c001079bed00bb61307641ce65e00bf4b5f625d2216600b9adfb15b680daa00bd7014c0045fbe100b7af1196f791ed000bb5b64980bd20b600b551f8246bcc8e300b7c78fbf62a66fd00b106b72a921375600afdf68ddade83eb00a73b1d96d7f05fc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,100225,0xbd56d9b60170deb00b7c6d735f0325c200bbada199226f45500b713b4b9538441300b9d9dd00220886400b5117a37d8791e800b7b68bd8f15857a00b19a4cd65a1705700b5102d7827b2b4c00ad0f02f799a0b7600ad17d09acb1769400a345bd60be32a1b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,101381,0xb13d081ae72bbe500b146b57d9ffff6500b14d10911656dd900ad864664dbd0c4300adc04b4169ede2100ade15a36a11cb4f86a708c55c4abdd2700a90fea76e52b40000a963cf370ad85d000b9bf5acedec4b7100b52418621fa5e7b00b91455206e661d900b35c4a3364a589200b72a2d56341112100b15165152ecc03100b50a96e79680eae00adf65480c43a07900b13793b73f058d600a997272a443891d00a94bfc68624607d009fe54ae3f1fc895⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,102320,0xad92d2926091b7e00ad9dd87cf363eb00000000000000000000ab07565c0a6d5d400ab2a554770b7a5c0000000000000000000a3bddbb5987056b00a58888e6e580f8400b71c5a20d14028000b16f01baff2668100b55cab062d63f1000afb2d8cd19a758900b3779c117d8d89900ada58487cb62e6c00b155d93d7ea5c0900ab419a74cf2d8a200adb001e86e5bba900a70d3968531336700a5ce3b094ab43d3009d408613299fc48⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨354,102453,0xab07f401b12e105000000000000000000000000000000000000a774446d2a25d16000000000000000000000000000000000000a185cb9f7c1a83800b36ad2cd4e2db4c00add0af2f95fe21100b1bd188e54d4e2300ad13d3691a8203b00afe1d71f3e93a4000ab0d50d76b9756e00adbabe39bb8ff1900a79aca0f8679f5900ab1a6479da4889c00a337974000578da00a32969bb170e3b3009979e063c02c326⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨419,102658,0xafd6487bf1fa6d200ab2a5c77c5fa05600af1fb1e9a16eefe00a9611c7d90945cc00ad35c0a09c93d4c00a755e176967c6e200ab17ed7a5e4f9d600a3f546e06733e0a00a75455f98dd0ac9009f49d0a65bbc730009f63ace50d315de009596b0e679d787b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,103683,0xa38f9f0f4efb82b00a39bb8196fee92400a3a3aa25785eb92009fe63ce1c65f85a00a1168f8cc50cc4b00a12ac14897569cd8699546124dd36ac4009b53b69538eb5c7009bb9cf4ebaace7600ad32c6906c3967200a77fcfc6ca2760200ab72c1012e6bd2400a5bfc4838c71b4600a987b44fce56a4900a3a913edd0e3e3900a757b68d38131b000a13791cfa9027fc00a38db740bc82106009bf84b3356825e1009bba2996fe7329b00933bbc6d41302cd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,104412,0xa10123e38c1d90800a1081181d51c52600000000000000000009d4e0d8fcbd52c4009d792fb15f9d108000000000000000000097241903ff341870097f68db9a2dc5b100a9877bb5461bd3900a3e5073084f591b00a7d6c6eea274f0900a319ec92d133c9600a5f237ad111a41300a10ce3cb88a36b100a3bed2b6220c0a7009d95db26601e1e100a118614768c3fae009954e494c175dc4009939dbc2ee183d3008faab277f55f322⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨321,104330,0x9d5611cf0ea6f3400000000000000000000000000000000000099e04feeb1381b80000000000000000000000000000000000009503aaeeef3fed200a5f7baf5c99a15b00a13624a1f92c21200a52faeab1892392009f6a16e5e634a1f00a343cac034f68df009d5cdf79f75a1a000a126016777526b2009b08231667e5bd3009d7599190c1daca009595eceb5666cc600959e29a8b3919a9008d0129d4358d6ad⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104363,0xa34a1759f34fb15009d93474e62f37e600a18da1e49e115d0009bd63da183997c9009fa686d4497ddaa0099c2560f16273d8009d7a5816ba84e07009749221d88f175c0099cc4af6fed39bd0091bbe5d6c8deefb0091f6f072d60e261008907e4c10a05ba3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104946,0x97011ac43805c15009708bb8d7d83b8500970dd2be79b449300933584cfb9da40500936268a0dd06a0a00937bc930a1dc37b008b30bf9cc217e64008d98215afe8d3a5008f0c225f91baecd009f9f60264b72a150099f97ce5d020d3e009def37bec785039009922f23d4549702009d0270179445fcf00971131c2178a8e60099c06a2eed8cc8000938bbbf68c0b2b20095ffb2d49f27dba008f34c512c81ea25008d78ca4fb57be9f00815ca34943983d2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105551,0x932ca758deec86d0093355b664e5c40500000000000000000008f6f8360d543047008fa5b538e218d02000000000000000000087149016b177a4d0089b0b5223e2b421009be6490dd056302009726d38b901e83d009b20528cfbe688e009551be80a3e738400992bebae9eb0b4200933b52f9382f3550097063ad9b4e476a008fc9340a5ead7ab0093352d1500e8814008b47c4c005a4f1d0085f651c5312cdd40079e3f894c35566d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105866,0x8f5e6f2c945f5800000000000000000000000000000000000008bb499a0db2cfa10000000000000000000000000000000000008317e8a84bb6c1e0099195675505d98a009354afbc9abd70f00974c3d0920473a30091847318ff6bf720095570e87a9dced3008f6662c63fa8c5a0093268d697b702eb008bedbdf1dbc1cf7008f4666555bad17a0085fb2c488c4d800007dd2d8e15a8a41300000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106908,0x953ef32319cab55008f80a8a39e5c0c80093737163e33190b008daef6484fafd170091750522cc05aa4008b7d73f0107d735008f2d103747be51f0087ce3c3089fe010008b17cdc77965924007f454e146731a9c0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109549,0x87449a3fdadfe6b0087563d3dad3fd4100876039a4cd0a1950081e02b8d88cf91e00833ed478dcc891500836598f9d913b8e007591f5df48da4620079eb898830c7bed007b50736016a4e4a009156ed361f86a19008b99582e44f26bc008f828f542e574a10089b889c1d50e8a3008d6d492b8b650dd008767078658097ba008b0638f8eb609ff00837e16cca490303008559d32e8c1f346007b860fb41a38d290000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113030,0x8320fd0ac082f2d00833027a5107ecdf00000000000000000007d88e5875f14189007f0d67a0eb6bcbd0000000000000000000712ec60d8006f780075fadb9b64e59cd008d50d3dc741fb5600878cb7362104706008b6e9c1aa620d6100859a4f45bef902100894abc359a86d6300833a358d91468950085c6ef3c2c0fbdb007f3a5462e5b5e84008143f7172782c2e0077923814f54ebd50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115759,0x7dfefc245a4c2bc0000000000000000000000000000000000007979e3023ee77bf0000000000000000000000000000000000006d3835f1e374810008933c24fbc979b8008366bcbe7bba504008746bdc68c3ec4400816922a618a472200851e59d00e09969007f0aa87f0758c490081818bb1945f2a10079f856632469bab007d22303c0a0a88f00732ef7ecb6802ac0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117707,0x850be0c0b84ba74007f35f754ad9cf5b0083174a5b64f4d2d007d31c1b06c5d575007fdd7edb7eacb3f0079b3ca0418b031e007d3591459fd7a25007567a12562f04980077b9e1640e50dc20069753da1d81c0590000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5549309514615525440326529622360403314716465432358159676348129031

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
