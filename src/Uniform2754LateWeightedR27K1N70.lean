import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,27⟩
def factors := Factors.ofNum 4257 5089 4409

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33fa7f03529ad800d33fa7f03529ad800d33fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨43,65538,0xd5d5ebb6b86045000d5d6aa1a2ccc5e90000000000000000000d7304a3bce59b2300d732de47d3506b50000000000000000000d75381f6523396400d76751cbcef9d9400d911a6440c30ed000d509eb4096798cb00d96d45770db4ad300d563192d5cd975500d9e71d540b219f200d5d72bd00a0281c00db440ec98fc000800d734811f68ee3f600dba7b5b55af218200d77371ccfb1369600dbc8382e41f526500d31b2398efdb3540000000000000000000d71ef1cc81bb80b00d71f68123a2647f0000000000000000000d77352d294e147f00d77686e2c3cc1150000000000000000000d79cb3a273aafe800d7b5510aa20112300d572eea569b6e2600d544f4117aca56c00d5ef14fd37ff4f900d5b1d4914706afd00d749f901c50a38100d71fb8a63c39d1800d7b673f5d62e05c00d7788f44bd1f78a00d91cc4daa4b731d00d7c4618e16db94d00d91f616298a39ee00d32e78cce13809d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,65538,0xd73b4911bac41d2000000000000000000000000000000000000d71ca2ad0069655000000000000000000000000000000000000d523bf3f5a9d42000db376913b79823200d71e560371ac69300db530245340ef6d00d735c4335ed4a1600db6344ae5c376ef00d73c3f6fa9e406500db5a7d11495b27a00d720f7e18852b6000db156d36350fd2300d54eec7e7345db100d75b1c0a3d1bde800cfb0f59015b7d27000000000000000000000000000000000000d780feea45d567d000000000000000000000000000000000000d75b1c78296c7ca000000000000000000000000000000000000d5600865040ab6e00d7ab2b3b68f871d00d75debb1b16371500d7d1a231cc565e700d77a78d503f107e00d7e8b0cf30fc8a300d78231025abdfd700d7ddaf1c560b2dc00d7607e94bd88cd700d77db35a972797100d595ad4c389daf700d3c6fee0c5eea0100cffeca3c8d9e8e7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,68718,0xd7cb2c7bcbabaef00d766032b5c8529100d7ace10df78a16400d748b99a1a9ac5000d776a6af16593e000d7109f661e3ac6b00d7267c78070fdd400d57f94dd6c6e6ac00d568bb93ce180fc00d3491fb5dc4048b00d13a85fa9cd2ff700cbd812fed751c3a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,75536,0xd50fe1b1c7b7d7100d514b484049307500d517df82cebdb1e00d31e19505ab39de00d339382329b863500d348ac103e41dde00cd1f16fd1b9e12e00cf4b42945fadc5700cfb1248807661c300db16716cada5cdf00d5d80c3250f351a00d9d43edce56202400d5853d61eb52a3500d969acb0070b91000d51a08095f920ae00d7eb44b27310bb700d3527a5a3019d6400d5f1ae25790777300cfef7ee725ced6000cffd8b0421508bd00c7544546d8e2c4000d50ddedba8c492b00d512b1ade59fc2f00d515dcacafca6d800d31b67971242c0d00d3368669e14786500d345fa56f5d100f00cd144ec6dded91e00cf45de7940d585000cfabc06ce88ddbc00d7841623baababf00d5d4ebdf088460a00d747815deb8ba3100d582a0b85d47fde00d5fb58a0bf7909000d5180533409ec6800d55a0702382109200d34fc8a0e7a8f9400d35f8052bdb8d8d00cfea1acc06f695800cd4fed5a0be904100c74052302b72312⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨518,80405,0xd1e0fa66893a9dc00d1e91b014a8dae60000000000000000000cfd45bf7152903800cffd6324354bf280000000000000000000c9d5ac2cf5663fc00cbc7758eb70efa000d92325323b03ab600d3e253574b3a17a00d7caeddef04fbbf00d373a3a6a7c422100d7490f5609da70100d1eeb92fdcf29cc00d59b3d1876c7a9200d10c3543364797600d3751f5acb9fb2500cd3c6da179d26bb00cbdea4dc9181b3100c3aebeb6b65ec300000000000000000000d1d8d98578b58e200d1e0ee3867a6ff10000000000000000000cfc9984f2d2783f00cff26830a868c370000000000000000000c9ac3a48218477800cbb11383b4095ac00d5978a11574cc0500d3db8df0e30abb400d54285726b0a7d200d36e273caacbb4200d3cfd063d998d3800d1e6844a842348800d3231f9279292f500d106a63e1ad3dff00d1091ab77a6e54e00cd30ba8730ac94500c948c7bfabede4f00c35e2950c7e6cda⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,83937,0xcf7db43180c238c000000000000000000000000000000000000cd618711fc4d124000000000000000000000000000000000000c79cc295a194d3d00d703d3ed36e447f00d1a790ca0d7817f00d58774d5fba191b00d136ed28601365800d509446617fd80900cf831b65d54ebcb00d334323b80a589d00cd7c2b4b4544d1d00cff2f5e1be60a0000c960f9ece0eac9500c92f1d450998f8400bfccf3214bfc3a4000000000000000000000000000000000000cf71ebf3c5e698b000000000000000000000000000000000000cd5265317bbe2f7000000000000000000000000000000000000c7689a682bd2d7b00d36cc5183935bd600d19d6e69ee8b40f00d3140bf9ee0973d00d12ed28bc5ddd4d00d17754bd662834700cf77406664ac49c00cfb66cb5ab8730700cd6caf79057ba2e00cd64daa5eb4d21e00c94402022c9e9af00c5a332ffeed0edd00bf6a09dbf7e9ee2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨410,87030,0xd122713959a655f00cf3f4da6df8491a00cfa73270dc1acb100cdbf40a87889f8d00cf115449ed49e4600cd02d35545991c000cd292fda95618b200c9c0b44f04713f400c9acef05de5106e00c5266848d798be300c1f59b5a32aca7c00bb427123dc14b06⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨278,90091,0xc9328ae3550730d00c93bb38b6bc66af00c941b772b05af9900c5952f1212f678800c5d4a229cd77e9900c5f8c941830061d8abf0007e0811dbae00c11e60c036ce45c00c179838979650e000d11abf3d1619ea600cbbff9a25d5fd4700cf8888b58783e6b00cb2c31e2d7c7e4800cddb229a024d29400c945d092e92125800cbd5ccbf7088c3800c707dd1a57d23a200c920d50dad15ed900c1b14a2c1d166e500c11d0ed763fb1f500b7eee60c5e28be900c9334d9af101b9300c93c764307c0f3200c9427a2a4c5581e00c5969a4b9994ba800c5d60d6354162ba00c5fa347b099ea3e8abf046c01acf95f300c11fd7cf09b8ec800c17afa984c4fb4c00cf68086067f748c00cbc0ebc5caae2ae00cdf6d89a397eac600cb2cd6170948d8500cd31d99d1b85b5600c946934a851badd00cb316227448450500c70892b71b215b200c77f85b3cfac34600c1b2c13af00115100bf771f218bc160700b7f398ca5932558⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨382,92357,0xc57ce86811d562800c5877d97bdae3230000000000000000000c307872235c52e400c32ceebd69341720000000000000000000bbc3120005fa7e000bd99b2f13b9468d00cd6edf82847fa7b00c91fb622b1d2bc500cbf13920584941200c7783aa7b7873f100cb26530f38886db00c58eda9c27c149b00c9228c8f06bd84800c345d4b829e769200c583bd4a42ca80a00bf1b41513d6f91e00bda0afd6ab6c37d00b55c173239e8c030000000000000000000c5871985cf0e2d900c591b33633ce4f90000000000000000000c310a9bc853db1a00c3361fe71187bf50000000000000000000bbe332cfa43babd00bdadd80c4953e4b00cf9b580a4e9f40f00c92687e0f72d6c700cf16bf4a85fe71200c78132c58eac51000cd4a0050a8dab7300c599134bf56cac500cb45c4a8bd06ad800c34f0f1f0fe0bb600c7b2bd542b331ca00bf257738982955a00bfd3322728e3add00b553dc36b792cda⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨794,93167,0xc1e322625dd913c000000000000000000000000000000000000bf6ae9fd5507b0c000000000000000000000000000000000000b98ac2ae26b3f2e00c9ca01e1ea7558f00c565e24ed926ed000c934445f5e20fb200c3d15fcda89917000c76c189ebe2f1ec00c1ed56e2a50bc2d00c569f485e7f47a400bf932cdab909b6300c1eccfdb4a73dd200bb428824f9076e600bb0c0abbaf2d4fb00b175eb8a70037a7000000000000000000000000000000000000c1fe2d39aaa4e88000000000000000000000000000000000000bf85c3047da7097000000000000000000000000000000000000b9cbdf094bec5f900cd00c3362a7471500c576c87fc433c8b00cb59a2490d81eac00c3e84b5577fb6d800c9983afabc2cc5200c304464f874c9ec00c795d471c33a54a00bfae874ee051f9e00c5144636aba91c400bb66e74a5ed75aa00bd2c8868bf4145c00b1e903b962040e5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨875,93371,0xc93db34315398a500c1dc30f4f9dab7500c7aaaa6e90c882800c1366949ce1f61800c5f5d774bbc98be00bf4abb16f7dc7f000c3eca0d0e99532e00bd0bf7586a61db400c141b8cd67f296d00b7962a645b6e17800b94cd559fafc49300af15116be502d13⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98361,0xbbb73570c43f69700bbc458d5fb5f4af00bbccf9d157d308200b91eb6204249dee00b947a410ae3ab5500b95ef6407ee715000b1b6cc8659d3daf00b3b28a507dedf3400b51a9b5e050388800c511f128bd6bd6500bf78f8af5c4df9400c35d38e432df88d00bdd02fb6ac7837500c18621297bdd38c00bbd2dac84538f1100bf6be484fc60db400b96dc2b7e8088d200bbc67cb18bf8f7e00b54297f2700afdb00b5065cf8124547200aba218a32d30d4f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨328,99274,0xb91eb0dde2eaaf700b926467825bd6870000000000000000000b58c7cc0716cc0700b5bec6b00228a280000000000000000000af63ac97ddfd12300b138b7b9c43e90300c16679dc1a481b900bbe518571c29b0500bfc5a3b14f551b100bb28fbff1e9bb8b00bdfa92406afe64f00b92b8d6f257ebb200bbe111fd6e1e0eb00b5e03006f2f14d900b94145308ac66b600b1ab649adb5094b00b169f528c8e1dbd00a90862160d5d681⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99400,0xb58042b51f5ff02000000000000000000000000000000000000b31bc1f4942555e000000000000000000000000000000000000ad352962e1cc4f300bdd5aa5b734df0200b93b1a723245b9200bd293e13d8f45ff00b782699c2a8118800bb4d27407eed1ac00b587ca4a7c5bb6b00b93e1d15304b5bd00b337e534ceabd7300b5a7d70c6f8987100adeede4013f9a2a00adcfdc43051d6a900a534732412b84d7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,99745,0xbb37dcb6d9faa5c00b59e0aa101d1f1c00b988ee81ddc59a800b3f9009daee8a5c00b7b496f9799bd5800b1f9915d92268f800b597dc5d072153600af80505f993501600b300982ee84a56000ab04a4a773bc1ed00ab135f4a231d9d800a1478496f30c756⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨321,100976,0xaf2a3b893efecfb00af332d767dbe23800af390d6bd66fd4500ab74d742113011400abab2f6b7d8518f00abca26613ffac968aa506cd3bea9af0800a70a3e4ff33899e00a75aed66c6cd9ae00b79e6e4d99dbfec00b30ec6f2c7b806e00b70131373440e5d00b14491f12fa2d0100b5175cbb369998a00af3d0e0eda1b24900b1f8258743a846a00abddcc8b610a82c00af2b7f9db35f05600a78c4e7ce9f049100a74d9580c47e7a2009df2e45f9357d70⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨295,101945,0xab80f33a95a84aa00ab8b42576496d1d0000000000000000000a7ff6fc77017d3a00a920ca24fc4e6150000000000000000000a1bf14481cbca6500a386b45006650d700b50bc43b3cd242a00af59d6b75eca84c00b349c4631225f4600ad9bcca8c7cb34b00b16580d3b9903fd00ab926eb3890f0f000af484770b826b8400a936c574ee934ae00aba527490209e1b00a509f6b5d6649e400a3d71c4d3b40056009b4db2341a79a36⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,102082,0xa7fffdbab541fc2000000000000000000000000000000000000a56e6358f525a080000000000000000000000000000000000009f8c9e1184b327600b15afa354e3701400abbcb50fe13053500afab7d1df7e67b600ab0941fad94054800add1aa8738e051300a905135949daee900abaf9f761e957f600a593240c0c6740800a9174ea964b1a1800a139aeafea8777100a135cd40e06cf7600978e2ee5039e881⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102288,0xadc8364034c0e2600a921a3f4f64663800ad1845ffa86344100a75872633e17a3300ab2fa07b665409a00a55027993ee99d300a914d793387c99b00a1f37ef3b8a4a1d00a555c2cf0ad2a30009d51db754a3bc7e009d74f67327cb9ce00938fc5f9a08b3e2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102984,0xa191504403a34a700a19cb3974fcecac00a1a44d21f5dfeeb009df89430110e993009f1e5a243fb22d8009f319bc3c8149a6009760d66d19a2268009973141c3b428a20099d49b43008cb0100ab28aed886753f700a577b2a0e6b2b3f00a96936e3ebbf41b00a3b9c4ff477f2c600a7819b3a02e958a00a1a95587ff3b33600a556ed0c0fa5539009f3db5cb133058700a1963f5de155f21009b093b480951ca90099aeac9156cfd3e0091304e6bf838725⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103238,0x9df19d92c7dd689009dfeffeaa3de12a00000000000000000009b45b07823ca12c009b702435fa26881000000000000000000093c5cf0dcd2b36f0095d441454346efa00a76b8f1cc80be4100a1cb290c71323df00a5b974a64b6b69000a10d8b89d2d4a6200a3d83deaca8f57a009f04155aef3fb7a00a1abda5f03c2a6f009b8be921fde5518009f0d724221db0230097446664c688c73009594edfe40aa454008957de9c30cd42c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103100,0x9b2c5e300775dc900000000000000000000000000000000000097973f4edf33c040000000000000000000000000000000000008ffeda9a607e3b000a3ace3fa7698ecf009f0eaba18be39a700a304c5e6803d9b2009d3e6f86a21e53a00a117523923dbe0b009b32be39a9fe6b0009df8b051b43cffa0097c5d1ec413d1cb009b3235e6fd6023a009320816ac116572008de9c9f24364b16008302165970a9610⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103571,0x9ff64212974098b009b3c58a3e78226a009f2ecc99e8abc37009970005494e5b0d009d3de1e99061db1009757a0ea2a28ec9009b113373ce3dc300093c9d5a0922a1ff00971eaecfeb13223008d2d56d5d022ab70085df3174058ac4800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105635,0x933b0f5f4ae83fe00934af2a9ee055f6009353f193d4555ff008f140d6eb56f885008f620c35e6f169c008f88723ad2d04ce00837458e86fffda90087c75326c9e5a49008937a9ec692946b009d1a87206de8dd4009760fa8180df8d1009b4b9561093059400958d16555594a1200994ab85a220bdc300935a12bc721640600970212e293ba6c9008fa0b45cc3c2db30091a95eb7a09d5530089695327ec7b23d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108399,0x8f322e441ac3fd2008f406f2e2c0038f00000000000000000008b06cc7c67eec3f008b524267560000200000000000000000007f1877bfc2b32b50083d58447c057fff0099263732f3b67e400936b956c605fbe800974fa1ab7a604e600918c46a5e1bcb450095432bc8fa3c959008f49e4f5a7bf8a00091ebdb816e73616008b80c6fd23e17c7008db71ac72027952008574963d6603d370000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110315,0x8b2a5ddb9bf7ec100000000000000000000000000000000000087181d2f13321b60000000000000000000000000000000000007b2135a87b1fd1300952172e40c9d6ff008f6304b0a6292aa009344758faa52df7008d7be7cd2dd23a6009132c3548111849008b3579b387c9eaa008dce2eb7541ca4600875ca887b620fc00089a861649ed1cee008118a5f263d88080000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111599,0x91132398e293a94008b4fc8a6df6b456008f3073ef8c09cc600896217c77ceaaf3008d1a4d36cac709f0087184d98a25098f008999a78867b816e008318f7a011d79160085533ea0dba00de007759be52114c0330000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 57662602660993729484898668605092108702494442694938885890287645419

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
