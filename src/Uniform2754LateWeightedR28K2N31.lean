import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,31,28⟩
def factors := Factors.ofNum 5390 10206 6088

private def p28 : Recipe := ⟨0,65537,0xd190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨542,65538,0xd7ca8367851eff200d7cbee5d260f92700d7ccdcbeca1e03f00d7fe6991205d32e00d904df34ab3fc9300d90819a2f6401c900d727ef2ef3c42e800d78357ba671a7c000d7b4f4667459aa600db2f1c3a200e26f00d7245cecc6aa3cf00db84f90539b917800d775b4a64eaab6b00dbe7052b99e100900d7cd7f2726609cf00dd238802f54b5ee00d90a260f58528a800dd376ec8589932700d7d3515135c483100dba1e744bd7daea00cfc60c89e57866b00d7cc358d20f9d3c00d7cda082c1ea67100d7ce8ee465f8d8900d900403b4fbdd8900d905eaa76acf08500d9092515b5cf5ba00d72a4b3bf8288df00d785b3c76b7edb600d7b7507378be09f00d99cb3d200b1cd900d7255adac39a30c00db0908b87413b0e00d7770532f62f52d00db4c31c3450ee8f00d7cf314cc23b71900db8e16aa2ffb23d00d90b318217e1c9b00dba6f9dd9a9d74600d7d5ad5e3a28e2800db0674683624b2700cfe8ca41210c43f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨704,65538,0xd7b6dd297b6840500d7b9a660342e3580000000000000000000d74de8426c4192f00d75a06e8fb4b70f0000000000000000000d32f42a7a36e16400d3e050d8d51c26b00dd03d777fba459600d7d5fb3663efb3600dd09fc0faea102900d7dc0b990c4581e00dd016942b37292200d7bb8dcd9ee561200dbc27dfe36d7aeb00d761d251a17e9d800db2ce440675f02100d530a79bbb465de00d3fbabcfbf727ac00cbadbb0f55bc7e90000000000000000000d7ba8d515dc4dc200d7bd590a9f98f140000000000000000000d7512bedf12972c00d75d554d01bdaae0000000000000000000d336a533395808500d3e86d733f6172900db66a820702311d00d7d975a3cff218900db6fec21759b27e00d7dfbdaa87c7aff00db64e1d2da53c4b00d7bf422dcb9ac5500db394ee36a2cdfb00d7652783389b90700d9a256b8b509eb000d534eed82bcfeb800d34fc0fc3b5638800cb70bf80d30f2bd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨385,72166,0xd5e84f87ec12e47000000000000000000000000000000000000d51cf643830ce7e000000000000000000000000000000000000cfabc44926ae78a00dbb5464a3e9d22f00d7793608e70dda500db809aba8a75f6600d74579bc395c7ca00db361fa1f8d748100d5ec523698fc9a100d9b17e6378a40fc00d529ce5e059c4c400d7ab7526572a65000d15659ccadd151600cff9d797caf3b0a00c731536f6b16f2a000000000000000000000000000000000000d5eea724ac1db10000000000000000000000000000000000000d520b0c10106ee8000000000000000000000000000000000000cfabadc722e05c300db309f3cf2668aa00d77dbc07258d72200db0ce986275c7b000d7498564bcaa5e800d9b32555c068ea300d5f2b1c2f9735dd00d931aaec796d1f000d52da1f66c60fa100d72e4cc45bd41e100d15769b34b2dad000cf564183167181400c72083b097bed86⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨490,79533,0xd94fd795a8b592500d5943144086e06500d90b53c7d97be5a00d537f0d9168bc5500d77d6ec620b449d00d396b42bdd8419400d5cc26d7489181100d194494357a1dae00d36f44c2177669a00cd322775ab8533c00cb1ee56ba79306500c1d3da2cddcb492⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨551,85340,0xd102c201674506800d109f422cb5f92200d10eadfe973df8c00cd6af4f2f27fe7b00cda4201aeda6c3f00cdc4b3047bc85853cc547391c403ef5000c7f686955df41e900c95a08f8628ea5100d7994aca27f6f3800d34b6f3ae671cd200d72c45a75a909f800d1d6ea521ae017200d582f88ba0f75c200d111e64356c163e00d3985d4154ad1b500cdd95e979e09b3800d10abf1529e079000c9940951c61d04e00c7589c8da2390cc00bf01c42b886960000d103771780e480c00d10aa938e4ff0c700d10f6314b0dd73100cd6c6893898532100cda593bb84ac0e500cdc626a512cda2b3cc551b9fc28c0fcc00c7f9e49b50f07c000c95bb7fb5c0cd3d00d72075a138b397900d34c2d4f50809b600d5a9a5743907adf00d1d8021d36f7d9400d5139b40cedd0cf00d1129b597060de200d32588929ba90ca00cddad238350efde00cf86fc2ab30b34c00c995b854bf9b33900c5f0482dc0522a400bf045ce84401fa8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨637,89539,0xcd42c6cb9d9cee200cd4b81639457c490000000000000000000c9c11b1fc3bd49200cb022b88e4275500000000000000000000c1e08edefc9636400c530965efa89cdb00d51f8a908455ead00cfc8dd7820a32db00d391b63fdbc168400cf3447b19072b8100d1ead0e6fe7295a00cd5192a749f18b800cff142762056f1f00cb188cc15811cbc00cd4c74fc3a7e74700c5cae1c61be6f1b00c38ca29c607e7e700bb2195e9ac6483a0000000000000000000cd449287117f14800cd4d514f0f4d2920000000000000000000c9c4539dcc90fb500cb03d6ad7b422660000000000000000000c1eddd42654635e00c533d658227ddd100d396adc2e5dd3bc00cfcb0903940573e00d31dc484ae8742d00cf35ce40e4bb5a100d15eaa3e4594ecf00cd53656d2267ed800cf65f1446f6f55000cb1a4159e415f1e00cbe44a3d8e975e300c5ce72ff26a643500c320dd857b16ba700bb23670325b337f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨678,91878,0xc98a4d7981bb326000000000000000000000000000000000000c71c94467fc873a000000000000000000000000000000000000bf7db90d30e149f00d16edf0469d2d4e00cd2068980b3409e00cff3a7a959ef7c300cb7b2b8f5adbf7400cf291cd33eb297d00c992dafd399193500cd2544d9a1ed6f800c7402366b27aa0200c97a705abf6957100c1a59df5763dc0900bfb6a65e6b467a700b7091464bec965c000000000000000000000000000000000000c98da3e4619d642000000000000000000000000000000000000c71f7881046de73000000000000000000000000000000000000bf87b4768edc2a300d103e9c3e945b5600cd229007b375a1d00cf641b72f680d0300cb7e1d002d484f300cda939e33e140e700c9963a502aea66200cba6b013c85d24600c743274c147c3eb00c913b78a236a8d300c1ab260ea63ff7f00bf41224de3ba6bd00b70c066b4bee118⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,93441,0xcd3aa37a9717c2400c95de5f46a6d3b900cba7249e6e8dd9f00c7c291fdcd674ec00c9ebd648b7143a600c5ce04e676ac88700c7d2ffde9d5115f00c3503709a408d6800c512126601d486200bd2ba8b9cd0a75400bb2f5c4910db18600b17c8f74d21aa77⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨549,95330,0xc1c5d65d476ccb600c1d62fb7b55ec9b00c1e0ec89b45b69c00bdf04a9c38b93d700bf27b048e41a27300bf42c72492e7fb83cb57a7d22a494b0d00b900a70eeccd4ff00b95d6a06999123b00cb02488939ee4c700c58fed98cb7b3c400c950bfac58be73c00c3f3eff7ab6807b00c7766f2b91d169700c1e83d4a6fad11500c549e81e04c2b6500bf53f7c1529dc1500c147ec06b0e903500b9962f5e157614300b76978cd1a1285900adf01dacc204d1a00c1cd96a6cf2c42900c1ddf0013d1e40e00c1e8acd33c1ae0e00bdfd38a9d1bc73800bf2e274fb09bc2200bf493e2b5f699673cb5b873b9312758d00b90a93c5b92424600b96756bd65e7f8300cd4116ac98447e700c595566a02aeadf00cba2a2480152c3400c3faf086500094700c9d17bb3ea0695500c1effd93f76c88700c79a20cf516b0f500bf5a6ec81f1f5c500c397a92b516dac800b9a01c14e1cce8a00b9c15e6cf9a986a00af0a45defa2e4ce⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨845,96987,0xbddf251128afea700bdefe070e55f3cc0000000000000000000bb0ee583ba7808300bb428153a999cb40000000000000000000b312ffb5e9f600100b53eea63feb7a8000c7182a4ce5042fb00c1aeadd4199d71900c56722de2a0b17200c1088212a65373600c389233645aec4500bdfb8cc4c56b60300c15be02e17246bd00bb64ff1e43af95100bd7fcdc8eb6de6600b5d7f527c64e30800b3a177ed56f49db00ab234cf779fec3a0000000000000000000bdf0d6dfa14846200bf00e01127aa8e60000000000000000000bb1dd700c4c5cc200bb51f77fe0653c30000000000000000000b36e2293518f08900b55d9fc8b294c9700c95c4a9617b474500c1bb2acc7d01f7700c7be7718afc449400c110a8d959a099200c5e8bc06382083700bf06c5dca6370ef00c3b077714c4507100bb74c97cd4341db00bfdd219306ad5fb00b5f8897f017d83b00b7037dab66accc800ab65a776a16e515⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨966,97600,0xbb03bb7c641771d000000000000000000000000000000000000b743fa2aee54305000000000000000000000000000000000000afaf09bc90f524400c327fd1d94ee8d500bdc5c9556153d2e00c179a89760ecf6000bd15b43e73dda7c00bf9d440bc0decea00bb0ad482e2e637400bd7183b1eed675700b776cf9b821d7a200b9a6eb5cbe59a8700b1be2062a78057900afd04839cf56b2400a7143ff00141bc0000000000000000000000000000000000000bb13981808fe4b6000000000000000000000000000000000000b7600ce80cb9c12000000000000000000000000000000000000b11fdd0d06318f400c56ff66a06658f300bddb7d5133f0d9a00c3d57dd6303e94f00bd240a7630037b900c300e0ebce427e300bb1addeaa2d18b600bfcb5df7f32a1b500b7940438d0a5f1900bd06e10c05d17ac00b1fe4b99198c35000b32096e4ef00c3900a76df382f76f2f6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1181,97747,0xc1828da1b1bf62800b9fe8bb1888d0bb00bfec5c1b9b7b4f400b939ccb0c782e6f00bf0c5a3cd4dfae900b72f558adfbe18500bbd8fc676c95bf400b3a161b0e49180600b900cb925ae3f4e00adbb3059c06651200af1033a07127e1a00a3400305af0e832⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨687,119838,0xb52a64ccf818a4800b5369f8fc7a914a00b53ea7c182f5f8900b10c790bfdba02200b13f92e771a5f6b00b15cb0c4926951b3ca7754a38db9425300a9edde071fcbf8500ab513355811acbb00bf72e5e0f89042c00b9ab3e0edb3777000bd811d49449f90000b7a7bf8c409d04600bb523ddda4a332000b54420a095c836500b7dd32e2a37085400b16f2ab8f7cae0400b394295032dce0e00ab8871d1769465d00a987e3ca233c03d009f7f029d80289cd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,116701,0xb12e25dbdeb972c00b139b6b1c9c5bb40000000000000000000ad24b1a7e76ba1b00ad5c4e474664e5f0000000000000000000a3f9ff7c93d6aa500a729128fd39858100bb59dea5fc3746f00b58c93cc27ce9e000b970c2b42939fa700b3949ec8a58bec400b74f39a8723eef000b141cc52eee1f0900b3f35bb670cc10600ad8177c2940d06200afdcdb901bf24c300a7bd77bca9afd8a00a5a4f4981c9368d009ba6721419aa334⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,114765,0xad42e293c6fd12e000000000000000000000000000000000000a95b5cf30bac620000000000000000000000000000000000000a17b844edfd699e00b753d47bf65756200b185c8aff34b49c00b5710ce6ef2cd1b00af9609028b93ee300b357f941191e85200ad4c3d62ebc578f00b107dffce4407e900a9922e07c84189e00ad04d364705247200a3960ee9634423f00a1c71c16b8f36c40097809a1570ba743⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,113845,0xb35ce1a77334d0f00ad8e86a995a028000b17d9e3c6fee14c00aba21466fe583ab00af6542d625aa4af00a95636e596b4b8800ad0ea4d5da733b400a587442202b0b9e00a7f5670b211e915009f1a493f5d67774009da5736970f52fe0093114a6388d442e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,114536,0xa53accc1700bfef00a546e8d17eb168400a54edcd9d26bfb700a11971ec84b62ed00a150c5c1376a32000a1704c1cc22254a3c974dc100c1749080099db06ec29cb95b009b44e5ae2b25eb000af6c1d30f2533ab00a99b6c3403d489100ad8a4fe1292fc0500a7a9dfbd678c18000ab69496e2c3f35b00a55447fc771186300a9056853213081f00a1844d45995502000a3ab30ffb6c6452009b7a6070cb9fb2a00996870cd5b4a8e8008f665722afb685a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,115515,0xa14185b5db75b3e00a14d6bf5671d63b00000000000000000009d2c061652d80a3009d677eb429de0f5000000000000000000093e9f82337e9d8e0097217fe24300e5200ab74d4638819ff100a5a0a4529084b3e00a990c90d87894e600a3ac6f84103fe7700a76e4940f4b126c00a155bb43d6fec0600a50e2011d4cf11a009d8f42c8a68350a009fedf03ea14143f0097b0ddad73edbe20095aa3cf93265845008b9bec5976d02ab⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨285,115733,0x9d54ed07337cedf000000000000000000000000000000000000996076979dc4cc30000000000000000000000000000000000009176cf78878dea400a77d81cd845980500a1a75fb30a16ec100a59a1d36fa9c892009fb415c2a64201f00a378e508b58a831009d5eb7e89d8199500a11a4fc672fd30300999a6c765a6b234009d0cb081d817a4600938eed2d371ff460091d38a540ee05ce00877ccff96ea790c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115834,0xa38aecb6f93aca6009db32038a1f7d7300a1a81066d27204e009bbfaadc4d400a9009f8493e7272c12d009965cd063932804009d1eced8933e63c00958c348a75444db009902549f7b33b10008f18ee9aaa0b417008da38a6fbf361b600830960c5ab5d4cf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116585,0x954a9d3c263ec3a009556bc49daf252c00955ed31c4506214009128d8a1fcc535800915ee24b4367ced00917d6ebfa21058a00877f84eef7d0bef008b01bdd6adf245b008b52d64d1a81c00009f962b3eb2aa45d0099be4e313d8c335009dafe6c35b4ed630097c54dd84913e8a009b848f685c29ebf0095642e793be0ad0009913f14b5127798009190a186274f3d20093bfb56a9898715008b86458777c48ff008963ee9f88804c5007f7067f122263d8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117009,0x91526da5767608000915e83f4fa633e800000000000000000008d4069a57fb03d0008d7bdfe33d93e65000000000000000000085112a8438aba23008742c289a799b8b009b9681be67a92880095bdfaea367d2c20099af915ab21dc7e0093c4f032f9e99c60097866456a01b31c009166d7e03498ecd00951da5508a37ce6008da2f90e56870df0091061ad0775e9430087cfaed4cfbd5f90085b5545a20d3e61007bb87f8265b21a2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116485,0x8d61a500d9a98e9000000000000000000000000000000000000896f2a5770af0200000000000000000000000000000000000008157982f1a3719b0097938d6a69c42ad0091bae7e6bed0ada0095aeb15016e7867008fc50a376f7c013009389dfabf6d97a6008d6b841853c03050091262a05fdadc900089a9e4388ae204c008d186c2a107eae300839ce7246dd4a9000813463ddf8d057b00717dce4f82620cb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116078,0x938ed133b3dd861008db5d296d6d60d00091aa989a914ec88008bc0ae850af1004008f8591c2c40aa7e0089656571e2d6528008d1de4e030ab5b90085867202efafd1f0087f65d6076dd999007d9ac7b6004d95600773a11c5dca516300692aae3dc749379⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116972,0x85287d93236705500853903d32dbf3d50085425f019b7ee00007fc0c9ca3429286008122e8be1b5092a008143a7df0c07bde0075008b5a356f6a500793708c1bc32ec00079a98b17bf79a5e008f86dfc50b244830089abacae8931fcb008d9cb7699e509a40087ae9c546bb2190008b6d33eb247a73f008548bf08c5dfb3c0087f44d81ba8905800815857ed98e419e008364b7b385582320079ed3d8a4bc54e1006d3781cbfc9c33100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118539,0x8110ded5153027900811ee185dcea25d00000000000000000007b990c9948bdb95007d0bf4c476b2f6f00000000000000000006f827aeb6585ded007540ba8fc65b8b9008b70376fc669d3700859092495e905a000897f46cfd0d046a00838d00ef9f3acae00874da9a3cb79e9f0081282a51b72aabd0083c80f969fecaa6007d330b67fbd8a4e007f66927ab591cb60075fcba2f3738d230000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119523,0x7bff5ae895a179900000000000000000000000000000000000077a872de6d95acd0000000000000000000000000000000000006b8e86b90c1f173008751aaa4610925100816e0462caf8be100855cbd727fc938b007f67ebf1f84478200832d90982dff8d6007d0a18eb4bea804007f9cefe5514a31f00790cfa09840b2d7007b53d823e021f0f00717f6c826bec1b20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120216,0x8330d2e3bb2af16007d49952f7ebd0ce008138a741f01601b007b417473cad3333007f0b1730f0caaef0077d1a2f25f23749007b633360a424e0b0073a453b0060071400770c82576e2164d0067dc6dd2ae7094a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 12170357165748916011806809454072558186495412916284750277108054

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
