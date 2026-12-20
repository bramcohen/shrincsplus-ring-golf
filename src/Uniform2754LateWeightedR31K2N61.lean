import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,31⟩
def factors := Factors.ofNum 4277 5216 4447

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨54,65538,0xd5d07906c55b2b600d5d1376a39c744f0000000000000000000d72c7248bf76a2200d72f0654c46d5b40000000000000000000d74d85b4473691300d7615589c3fcd4400d90e90a8e8c197200d506ee57d2e774d00d969234b85656a800d55f17116c94ac100d9e18004c3a2da800d5d1b92016fd68200db401a7ac1ad20500d730a92c5a0b2f500dba193bffe1d5d800d76d758af01664700dbbc8ba328bc3eb00d1da74ef9e7ca3e0000000000000000000d723526ac392cd900d723cba416b3a1e0000000000000000000d7789c04ade7dd600d77be48bfc3a0d20000000000000000000d7a098ebc313d1200d7b9d3959ff84a800d577e747bf12d0000d54a07672cc133900d5f5b1e082cb94c00d5b894a700a8f1f00d74e4ebd1bdb2ea00d7241e3ae28d1a400d7bbe6cb450970600d77df9ea84c109400d91f9da7d28126200d7c944571e20d8100d91e71849e5108e00d3020dcba3ae57c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨69,65538,0xd731771caaef49f000000000000000000000000000000000000d71138a31d8ad5f000000000000000000000000000000000000d50a25d2d0c801600db2f85e64c3646300d71700f9b07c91b00db49e373309428c00d72d4744194691600db58a748a4ac6fd00d7326abb766df0600db4df6f7b30ce0e00d71581540363ab400db065b03469599900d534c2a5d53faff00d7199863c08a24100cf4665f3fb7f3ba000000000000000000000000000000000000d77f22a18b6aff1000000000000000000000000000000000000d75643e711e6c22000000000000000000000000000000000000d549fb8aa23007f00d7aac496188abe000d75e3775f8eb73f00d7d077386fe816600d77a1733685465d00d7e60206b52306e00d78058ddc28e47000d7d8101e70f150600d75bb8785698e1c00d772306b666d47c00d5803f3f59e070200d379fbebd7c89df00cf8b57e8b320d4b⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨182,68985,0xd7c1ba57760da0700d75e7999e34b2f600d7a1d1849c946fd00d73fcde0d72959000d769c08075cb3e200d70637fd7c7dabb00d717c525b85be3800d56863f3f034ecd00d54a2c15ec0aecc00d31ffa2d952e19300cfdcd6a2302a8f400cb443e8cc46f2b7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨338,76118,0xd3f3084fba3b1ab00d3fc4fb4d57bada00d50133e61fadf6400d1f8afe2a653caa00d315d3020d69a1100d32457c2fbe848800cbaebe47a42820000cf0feedffb6f04900cf691418e119fd300db083b6e76a244500d5beb397238f84400d9b822b7f439d4c00d56c647847ce70900d94f1ad1a21c43400d5034756bf041b000d7bcdc1bceef5fb00d32d8e47bdbc4ec00d5af4ed8af0049b00cf9fa2e008f073a00cf66466a7aad38500c5e1bf532cb967f00d3efea7c6f10a2b00d3f931e18a5135a00d3ff49f8f43174600d1f49bef4737b5000d313c9085ddb96300d3224dc94c5a3db00cb9f36a6d27a81e00cf0c0cf7c7039d000cf653230acae95900d779abf21a119b000d5bc39d87835a2300d73bc389e789ffe00d56a57574d9565c00d5e24c1a25cbf3200d501b86d196edf000d541a74f063c3e600d32b844e0e2e44100d339221d36982bc00cf9bc0f7d4850c100cbe6a4f7fe909a400c5c95ed014d0b9f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨482,81191,0xd1a5fa2213856f800d1ad845b9706df80000000000000000000cf8bb479f1661eb00cfb0eedc09898dd0000000000000000000c959a5c171546fc00cb6858db5f2f4c700d9095b2fd6ad86100d3b5f81a8f2d55f00d79d7dec1b6b65700d34d2b54c25997200d723bde46131eb600d1b2bb4c36ce97800d5646f8fa38402100cfc97d8f5dc0aa300d337d3ff19a0fcc00cd001844cb59edf00cb54c23f59061f500c32889475f7ec360000000000000000000d19ff8d268c99f900d1a779d25e13ab60000000000000000000cf83fe318aa625900cfa90ebaccf3e5f0000000000000000000c93db241f72357a00cb592cf7b9c016900d57cf8a75ee2ef700d3b0cf52e17209b00d52a1be3d1ea29a00d34909d6f94fbb500d3a5ef3a16fa70d00d1acaa7a1464a7100d302fe2629a69d400cfc182e025ff99e00cfc72bbcedead1900cbf04949aec973d00c7e10a41e7f7b5400c1ee574c4eda52e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨478,84752,0xcf41fded874c337000000000000000000000000000000000000cd20796dca1b6a7000000000000000000000000000000000000c7295b8147e5ab900d5c68253677ab6700d17108ffb71914000d552875be2a2e0a00d10b89d72607df800d3c3d0114fedcbb00cf46d047df556c800d3010986dd78d2700cd37e756106f60900cf91f57666493b300c90ec1dae2d55e400c7a24b9988d4dce00bf2f79f8bf960ac000000000000000000000000000000000000cf39af6b01a8f1e000000000000000000000000000000000000cd161eebafc0c02000000000000000000000000000000000000c70780cd83a3a8600d3473b3daadc89800d169a4ee64b9b0c00d1e9caf22c87ab400d105b51fd52f69200d147f292a0f9c2300cf3e73d41e6506f00cf7740d09124b5400cd2d4b9639f76ff00cd2740a6cba3b7b00c7f7ad28bec326500c5291fd2c4f84eb00bdea3f011bde2f9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨442,87806,0xcff54eb766f82af00cf0d6c556fed73f00cf69575a8d4c17700cd7526acfd70d6c00cdcbc43ba23dca000cba83eab745c75b00cbe9168c2b1b47c00c964bda266f497900c952b7662670b0800c3a688e1cfa665f00c151a875f55017500b9923121eb2d33c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨302,90896,0xc7e23ea97e51ab000c7f141d2f0d5e4600c7fb1de71e0965e00c5304be7cc2c0fe00c562bdeaee7015300c57f7c254c24d8a78bd4f8af44bc1bcd00bf8d40d05aef5cf00c10806a0eef455500cfce3535b0f78fb00cb6cd1c500fd59800cf3d7c15113957500c9e322ccf2dc03700cd7a589479652ac00c900eac538b9b7b00cb6d0727330eb9000c591b969cf8634e00c7a9142727a7f5600c1300d01f673e8300bf68b9dbc54604f00b7265a895d5cb2b00c7e36f782d6ea8e00c7f272a19ff2e2400c7fc4eb5cd2663c00c53160b67a84b4200c563d2b99cc8b9600c58090f3fa7d7ce78bd55d2f0bfa782300bf8f50cfce404af00c1090ea0a89ccc500cf2a88836cab9fd00cb6d93df459e7d000cd9cae66b0bddc100c9e4279f2a77c4500cbee5ea5bed3d8f00c901832c904836b00c9e1f9d411d6e3600c592ce387dded9200c71f81ec72e192100c1311501b01c5f300bde28f39291c2b500b7294abc1623368⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨371,93271,0xc51f4c40babf36700c527bcc122359a80000000000000000000c179ccc60dee6c800c1b3d8a9c0dc1880000000000000000000bb259374107bb5500bd11a7a14ac7ca700cd21019380b54f000c7c36ef0902b5d800cb8316839f1b77f00c723307db13793d00c9c2348ccf67c0100c52d9cdf007b7bb00c7b0adbbcab57f500c1da877f0d9900800c512fcd7ac6d68900bd80e2de60a072000bd04306b4676fcd00b396f8e9a6b7e8c0000000000000000000c5265d30863852000c52ed13727c4d140000000000000000000c1862d17e64733600c1c04f2cb18e2ea0000000000000000000bb376086e3953e200bd1eac2a3968d5200cf4884caab4e18c00c7cd1d5892034c500cdb802979ddc39800c7297fa5e80c19b00cbffc1bc0fc2ef400c534b3bbb46a2a000c9ebd57c776c4fb00c1e70c1703383cd00c738956929005df00bd8e192b729c3b800bf27c309f11941600b39387056e9380e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨815,94198,0xc15d7599c3b848b000000000000000000000000000000000000bdf52751626db12000000000000000000000000000000000000b7ee35db114d85700c95aa8e925b2fff00c50da1d2b925ee900c7cc9c61493084c00c35974b2a6db48700c70ae6fb2ea053300c1655696a279edf00c50244b935c7ddd00bf190620ac40b9200c1506e3ff64516b00b9a1eaba077f2e300b93a761ddf8e9ed00afa27c7e9e744f0000000000000000000000000000000000000c16f4e42f3a05df000000000000000000000000000000000000bf0bc07e3ef8eb3000000000000000000000000000000000000b91d16baa86a8f200cb8a0e0105da78b00c51925ff3c73a3100cb05cae14b1913900c368e2fca34bbac00c92f648f86003ea00c1774d261b9a6b600c725941e882231200bf2a8b8501ab08b00c37e6d52b4f088b00b9ce394108a118e00bb657443f51f1e700b11093ff70c7a22⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨909,94459,0xc7d37c2eba3014800c1558eb3f16801d00c735b132380587600bfb660326624daa00c5654154f4e6af100bdc72d92d62165100c3552e28d2166e200bb6157d43aca5c600bfa9a0d8f1e9a1600b5e7d941f2a560b00b77a1b7dc4edf9500ad1f68a17a2cbb8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨528,99893,0xbb226732d91f6d900bb2b92759c534d500bb319812bb10db800b766d8ba4d1704300b79d532d6038ced00b7bc5dac858680978aff05523263c7f900b1f513a12e1fa3b00b349622e89415b600c3818ae7c7eb5a100bf070080e808a2600c1e2d96a819428f00bd3d80b8d5f243b00c10725d4b58c16800bb35b25d421d87700bdda4470a812b4600b7d0103c59dbf5500bb16f6843c6573a00b379a32eaf04dee00b31f0e86e4e0cb400a9a43439f70064b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨317,100798,0xb768e29588a545700b773193802b5a940000000000000000000b3d8cd43549eb7a00b50cf4b7527ae830000000000000000000ad7cf45ab77a80800af5aaedfe32f67100bfdf77604e374d700bb41b73153dfd6a00bf2a21a1ff0edac00b98256478b13f0900bd4506559c1b81500b77a35dcc0ca7ec00bb2ad25994d97b200b5229cc93f8656d00b77b49f1434c33f00afe2defa5698ee800af73bb39d1ad31c00a5ff73a769176ad⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨371,100878,0xb3cddb0a5356a12000000000000000000000000000000000000b145370e8691e8e000000000000000000000000000000000000ab3e5e1f16d233b00bd2a8b09a91d6b300b78d7333ac8324000bb739a0870e990100b5de6b229724d7a00b9972683d0c43d800b3d799398dd2e2200b779558bb1bf7c800b1689d487d5b83400b3e048841a9622000ad09424582ed4e300abc07715aa04a8c00a319f9d999b78f1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨453,101144,0xb97938ae7354da800b3f12f07fad999e00b7d3cdb6a6cfea500b329eb29240345800b5fca6751e7ff1400b1223c5413c42db00b3cd5b8636d836300ada689cf99d2f4800b114594e07b5cb800a90397933adc49d00a7f6144cd6a1649009f145156d34ebad⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,102365,0xad4488e23f06d5c00ad4ece1459f67a400ad558cdc2c1564a00a98041e67fe52e000a9bc01c8abecc1f00a9de0d2b6b332d978a1ddbe1f8d42ca000a3f71de621e540800a54beabe4b3ff6500b5dd4ae17b06bdd00b1359858c8e08a200b523899a1c7aef500af6c8b825eb2d4800b335a22c0cda3c200ad5a254dd79dbea00b10e824bbe1c7e200a9f3a7a41009e9f00ad2ec0eb4dede3000a57d18da361719e00a523d99ef96eede009b91182957e4fc1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,103376,0xa98dfe521a18dd500a9996a9198280fe0000000000000000000a5f3995cae3e40e00a71d219d2c36c5300000000000000000009f891587751e16c00a15f84919cb4bf800b3254d5d5ebb27400ad7821f23af66d000b163628f77622dd00abb7bfe29f75eee00af787e7b854444e00a9a15edf152ec5500ad4ebc7ce2e2b8f00a734a57d82185b100a996fbc21b9ca9900a1e99b05e7111c300a188b1337abc1180099013d84b525068⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,103547,0xa5f783281db7a7f000000000000000000000000000000000000a35610aee8659a70000000000000000000000000000000000009d4aa89c3bfacee00af68f7d920ceee000a9cb6e2496f990000adb5705e73e822b00a90d03cb57157b200abd1a159e0af16000a701290003ef3ba00a9a234835a7d60400a37c23c29666e4100a7014b560f1f827009f0f483602b75b8009ddc88fe2209e90009520b34f9d7919b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨422,103759,0xabc2a95c8e61bea00a71c27c509d8ece00ab1053868568e4300a54bbab0e4cbb7800a92042ebcdbb54500a33a52554dcd08d00a5fcd95413eb648009fbcf200d2b6cc300a3294292e07a120009b0f127b2f5fc8b009b0e6896c38104a00912231af637635b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,104828,0x9f5f3f439c37415009f6a5ea6827b32b009f71acbb79ada54009b98c2ca119b7bc009bd7adce59527f4009bfb875d4b76d017893ff981f421932000970980903a66e2b00975d6a1dcebb83a00a91a9523b923e3c00a35f455f29cbea400a75124fb97d788c00a193ea4b02d5e6e00a55dbb49344803e009f76a6ce7d23f8100a32ae7d155629c5009d09238e93ef90b009f498b9a0feecb8009790c50174560eb009741bf61a90b58c008daae9a0161cabc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,105629,0x9bb0c701aeece30009bbd24a0ffcfe980000000000000000000990bfcb96824b9e0099315ba69e64a8b000000000000000000091a96ef1e805da4009376a52fb6b264700a559fd9c3de66ad009fa9d1c29219fc800a39a72c1181d30a009de782e874dfbae00a1aa15e9aa49fa7009bc5c1084c1b4f1009f73f5eadd133c800994a39a10ac4858009bbe26504b12b56009503af80a163ef30093b4663576b8feb008b149173c0ed186⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,105610,0x991389773bbf0170000000000000000000000000000000000009571b4b2741046e0000000000000000000000000000000000008f67bf48e82b85300a1aa3b4ea47541f009d04a6697f18b8a009ffaaa6609f69ab009b2b80dbacf2033009f08ca41d6c565e00991966f9c759224009bd3e5b217fdcac00959a2b68273209400991c4ac33e6798800912345f19c04bd600910aebe49ba03cd008739e1e70b8e549⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105697,0x9f0b117075de25c009943f86b7ab6102009d3cfe294fc690100977391192f07187009b49ea0b37dfc6100955a87e0c6886a000991ed8108e7bd8d0091e4ac3b885c88300954badb141e132e008d2837e45d7f2b7008d31a7a5a3dde7d0083273f361692605⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106369,0x918a5d2231f3ff30091961a7243c5fbc00919df00a7f3a82e008dd070a08a802fd008f0945956d3421a008f1bf4ea20ac74f00871a74f6b4c98f2008937e5c41c8523a00898d67dcb8585ff009b4bee3771545ac009591a008f86260d0099867ecce1213040093c782ae3e406ad00979071aa0dda7af0091a3203566eddeb00955344f35f6b4f1008f27b30164e6679009176cf32fd67b1c0089c3a38e17c89fe00894e19d527265ee007fb60fa86660778⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106614,0x8deb337619cfa84008df890ddfd7a21700000000000000000008b35044297ad98c008b5d3fd54ea59c3000000000000000000083dd250e453edcd0085be56950da43cc0097925f21b48bf7a0091e662c3d2a1b950095d9527717e0539009114408b890e5120093e8d957fcf90f5008f00dd6553583470091a9e3254f570fe008b7797683468d62008f012f561c5170900872d193051975bb0085cf51b88c3bb35007d22c2a70ee2e4e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106025,0x8b301ac198adced000000000000000000000000000000000000879713efdefdeb8000000000000000000000000000000000000814f680a7a18f010093de8771e137067008f216c52c4534d600931af96ba112936008d4b0032121a4f9009126c734a0b7c28008b366da4782d66c008f03ad5142ab3400087c33b9542c014b008b399373de2bb6300833609359b18a7600818f0dae1d131070075195d700285cf0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105904,0x9115848c0f2a8fe008b4f75ee70bd512008f47d1a953a01b800897eade9daf1df2008d529e26c79c816008760eb0bf763755008b21d0c32283c730083dd2b471b557f100873c359472d50b3007da18ff772c1cf600799f8478e824b31006d761f643c98e85⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107215,0x8351e5f025953af008362372f12a704b00836b745aa000068007f3f339a4cbc328007f907d966a93974007fb882bbb7a9f0c00750f4abe29b9ae300793ecc2cebde0af0079b33282a545f2e008d3b1da4ddb8e9200877aee4054a7e2e008b6d5eb18568a950085a625df800f9eb00896b3a72c726954008371bfeed5951ff00872099ad0bf4b57007fd1cb1f6db07e0008307f1d9ecfbf090079f8031845f5d7800716ac01a02a575300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109226,0x7f5c31a00e49370007f6b34df16d1b3500000000000000000007b4ab88ccb1bda9007b9c0063b6f5e4a00000000000000000006f98b27ce0dff2d007548bbecfa0fb1d0089521bfc9f9eca60083936969cd8c5c800878031122216fe50081b7866cfbe1528008574f07a98eedca007f752d5202746a0008324afd415e66d0007bce25c12924f8e007f1e83149853265007704225a8c2adf30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110541,0x7b6859d2bea6d670000000000000000000000000000000000007771c31211985c70000000000000000000000000000000000006ba56f90c97696200855c86b99a3bab3007f9dbb909d2b21900838761314098c09007dbd4e36cacdb540081775ab6babc7d5007b748228d832068007f242ddb2ffb7220077be1c39990ed34007b1ea6797830702007188fe7a26f5b900000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111580,0x815e18c2fcb142c007b9df03d18bff1e007f84b3ce1888c4a0079b795d06bdb192007d6d847169f7c5d007764db31144ff59007b1068d9b94ba5a00737b638b9ac49060075d44d267db2c890067f7d11b9a0f3390000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 42796175366995108041679662400030789941978017825575019380239627

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
