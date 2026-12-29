import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,33⟩
def factors := Factors.ofNum 5394 10245 6096

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d541c29faaac109000000000000000000000000000000000000d741c29faaac109000000000000000000000000000000000000d941c29faaac10900d1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨654,65538,0xd762436de4c79ef00d739b35885ade5f00d7d8cf5d1ffd16000d7a2c2af65aeba600d93aeff052f8b5200d915890f47edb7f00d9a17e30b00db3d00d96a2e1157416dc00db0cc0215d3d6f500d9ad304cd90430700db011a2b68d251000d1989f7159555e8⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨442,65538,0xd950ef65bfb2c0600d95363ef1a0d83e00d95500bd22a38b500d913983b24b4d5600d92065f5720e9be00d927b19035e1a5b00d1e7a07214cb7c500d56eb191fab2da300d5f38d519b3c63900dd59c443701ec9e00d93d94c40de92f200dd75c7f7417722700d954d03f975ea3500dd82705a47c43af00d95619fadf2d3b600dd6e0ad35308c2900d92c52ad9e8ea4500dd0c6b3254911a200d7226e655e9b4f800d59f1faa4ee4cd500cbf85285a272c1800d95218939b5257100d9548d1cf5ad1a900d95629eafe4322100d914b7f1042a54a00d92185ab51841b100d928d146155724e00d1f541675963aff00d57219cf4bd8e7200d5f6f58eec6270600dbdd8e807dce56700d93e8e43db7ae0900dd0283c247c6f5100d955e72cccf3daa00dd0bc09e596266800d9574328baccd2200dbfcc298f48ff7e00d92d72637e0423700db750bfcd67e2fd00d7242284072e56000d510e251ea1528900cd02bf4292fba86⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨338,69843,0xd79cfed44a42e0100d7a15c0b3ecf3520000000000000000000d5e4143e9ec7ad200d7015b78840999e0000000000000000000cf69ecdc4f4988300d1c08e0874a613200dd548273349476f00d9291e98c9cac3700dd3605da4bcc30c00d909d675ed3bef200dd040777c51e74e00d7a45a753d2038700db7b8736d355dd500d70b4fe14245b6700d9889432a49487800d34dca5a361868000d150135411c807800c7e354f617e99630000000000000000000d7a011592667d9b00d7a471ffc0b17d60000000000000000000d5e82f933d323fa00d70374ab4221d900000000000000000000cf71f9487783f7500d1c5a0e8abc5fa300dbdb2e4d7a5464d00d92b177961cc1c100dbb219d9b55190600d90bad7e4f6935000db6d52c212291cd00d7a772c10b4565c00db0bf008d1ea1c900d70d70658277def00d91615e79fff11d00d350a600b70c36900cfd0508075934bb00c7d0dcc90c6afdd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨322,77952,0xd5667b9b53d12dc000000000000000000000000000000000000d360649f396ca1f000000000000000000000000000000000000cd2538ce7f482a200db979ecccadd89f00d755efe0e5b8ed300db49d4d68ecc28000d70deb6215e7b9d00d9e084a8a2d73a700d56a9a5d92b448e00d928806aa975f6d00d377b42a9a699da00d5e95e8571b6a2c00cf3aa0629c6a81b00cd60dc6c91e43cf00c3af591169f71b7000000000000000000000000000000000000d56a59d9e5f088b000000000000000000000000000000000000d36438775b25b24000000000000000000000000000000000000cd284925a647e4700db1e905d593df9f00d75974c9288027e00d9d1deee8a4196200d710c140271837a00d954aed48dd803900d56e7f7cf8e919d00d7a70ff65a5ecae00d37bab08778e22e00d55f5427488ae1800cf3d2138b08aaa500cbf169ee0fd0ba800c3a29f7e57fce30⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨555,84115,0xd7fb8f78abec81d00d5280d396450d2a00d77c6f8d762aed400d3ac03e263d10c800d5f6c2fac0e26f600d1fcd806ed1123200d5125269948278600cfb8aa5d4b087b100d1731680d6e083700c9beed80878cf9000c7c1c04a4e2fb5c00bf24266301051e7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨621,89226,0xcf19739dcf53aa000cf227461b3954f600cf285e15e3ed77800cb4f76ce9fc356200cb8dc6e4ca3e55500cbb1482ccde763a36c1e78b493fa335000c571aa2c667559b00c5fc03aee4f5f2300d7064b665300e9e00d1a155286e7f50100d56e3c29aafecf500d118a77b8d8065800d3b951bb399d0a600cf2c655c9fc3d6500d1a6ffa0fde3c4d00cbc7cfe8319426d00cdc7667497cea9400c72857bf386d2fb00c3de03c5c6f634000bb4e42aa58eee0d00cf1b987b74f761c00cf24993f593907200cf2a82f389912f500cb53668501c65c700cb91b69b2c415b900cbb537e32fea69e36c308b61563af92b00c57866894201b3a00c7016005e04126200d70492976cc024200d1a3de2e69f069600d56e2c2a417fb6c00d11a6dcde77a5fc00d3bbc5a2497781000cf2e8a3a45678e100d1ae57654fdfc8f00cbcbbf9e93972d200cdddedac1cbcb1100c72bb5eda6335cc00c3eae45eebfa7c500bb5735bd5c9021d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨681,93147,0xcb38dd52a57d0ff00cb42cec0d52c9150000000000000000000c77563addccff5c00c7b9d9dd688fd8a0000000000000000000bf5f62b9f6f185c00c1be171920d666000d344aa7a4079b8700cdfb94a6a62035000d1b1bd3be54596500cd45bba03a5d73900cff1f339c8c435000cb49bb89648865800cdce4c7586d1b5500c7e793f9a68e47000cb0bc463539309600c34fef9e763548f00c10fceb6344d8f900b7799d4f5c73c880000000000000000000cb3de19c9a3fe8b00cb47dfbc1062e950000000000000000000c77de4da445d39c00c7c2abd3be2ea000000000000000000000bf849094a67afd200c1cead9a96dea1f00d34384b38c0e0ce00cf0117b4dab18a700d1b31f14df5307200cd4a351ab3ac1ef00cff61e58df5e96600cb4ed52a555c0f500cdd696505ff2ae400c7f09933ff065f600cb158bd1ee8e79a00c358dd66984a6aa00c1181be6e6d274400b7891731d3fadc4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨721,95258,0xc75c3f21a377f4f000000000000000000000000000000000000c3bfce0e3ba29a1000000000000000000000000000000000000bd118990d8106d600cf7219554013ccc00cb1e9d994b42f8400cde4046ef7b203400c968177a962c35900cd1061374e864ea00c765202577a386d00c9f49c315f6fbc400c501f9e861d4efd00c72528d5f683cc400bf31debc2d7864e00bd2739e5343874800b3579f2cdc713d1000000000000000000000000000000000000c76526cb8458604000000000000000000000000000000000000c3cf167f274e870000000000000000000000000000000000000bd2fb7387b9845f00cf71611a1df5e1c00cb24a53ef23746a00cde64dba101fc3e00c97024ac85e591900cd12eeb93a208ab00c76e2115f31210b00c9fd697e5448b9c00c509f28267c502300c72e992761bd46500bf4195094080aa200bd30d848b3617f100b36f5e1cf9d9b58⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨937,96371,0xcf633eb1dad5b9400c746bf924220ef700cdcae7650a303e900c59621e4730c0f500cbfbe35ae58664e00c38c63d126ccf2100c9c50f0205ade5f00c10ed3e502a72d700c5eafba9881a34900b9e17cfbec316cf00bbd4e158d298bff00af271df137fd623⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1388,97428,0xbf74fbbd29838eb00bf8302916bbd03e00bf8c38ec02f539300bb8f72560766b4300bbdc0a41ef35e1400bd03d74ab7777c800b35466904643e7f00b5a16637b50a81b00b71b3943974353f00c7c69699daac73a00c35cbecac35a89a00c721ad09789777500c1a957d2035f8ff00c53964c57b57a1a00bf927fa711e3f1600c30cc853712e7f600bd11b01215bc01d00bf083e773f8a56d00b748d540f94613300b532c4b2d1770fd00ab83cdf2c95b1f600bf74fbbd29838eb00bf8302916bbd03e00bf8c38ec02f539300bb8f72560766b4300bbdc0a41ef35e1400bd03d74ab7777c800b35466904643e7f00b5a16637b50a81b00b71b3943974353f00c7c69699daac73a00c35cbecac35a89a00c721ad09789777500c1a957d2035f8ff00c53964c57b57a1a00bf927fa711e3f1600c30cc853712e7f600bd11b01215bc01d00bf083e773f8a56d00b748d540f94613300b532c4b2d1770fd00ab83cdf2c95b1f6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨589,98292,0xbb82e75e252461500bb90e148837bbcf0000000000000000000b7b14c3b885199300b902352511862d00000000000000000000afbbe7ef87d253b00b1fa5cea17dd15900c3d62163eae06cd00bf674a533db0d6200c329411be4b2ee700bdb30f58b186d2d00c1408de294ffbf800bb9aa307b15ffa800bf18325b65f3a9400b91dfb978ffbce800bb337c961729caf00b3789b622ecb0ac00b144bc4e106d25400a7a86c83ba1254e0000000000000000000bb82e75e252461500bb90e148837bbcf0000000000000000000b7b14c3b885199300b902352511862d00000000000000000000afbbe7ef87d253b00b1fa5cea17dd15900c3d62163eae06cd00bf674a533db0d6200c329411be4b2ee700bdb30f58b186d2d00c1408de294ffbf800bb9aa307b15ffa800bf18325b65f3a9400b91dfb978ffbce800bb337c961729caf00b3789b622ecb0ac00b144bc4e106d25400a7a86c83ba1254e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨630,98314,0xb79f264157aaf35000000000000000000000000000000000000b500cd8cf270a97000000000000000000000000000000000000ad4c668c435322200bfe2b80e51ef33100bb70df4b7789ba700bf31b63b2c17c4100b9c0142b293036700bd4be8cae5228f100b7aacc09603787c00bb26cb496e1dbbb00b529a95dc411c0d00b74f0540726d61500af5b9120d77107c00ad5b62679f6de9a00a38caa45b147b02000000000000000000000000000000000000b79f264157aaf35000000000000000000000000000000000000b500cd8cf270a97000000000000000000000000000000000000ad4c668c435322200bfe2b80e51ef33100bb70df4b7789ba700bf31b63b2c17c4100b9c0142b293036700bd4be8cae5228f100b7aacc09603787c00bb26cb496e1dbbb00b529a95dc411c0d00b74f0540726d61500af5b9120d77107c00ad5b62679f6de9a00a38caa45b147b02⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨764,98148,0xbbf25b368fcc44100b77d18a4b51a5de00bb3c038ac20b21900b5cf627141adbd700b956a5de6a3af8f00b3b70d58cf5d09100b72c0111c51715200b121b2a39c7d5c200b34197335f2bb7300a9ee957edd28e0100a939fa6ac3a46f7009f27042ae9c1699⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨404,121334,0xb1a0027e94a08d600b1b1c01e7855e6400b1bd66ed9a81f3400ad59946f85c773300ada09f359008e0200adc919c8e26b82636a370801461d871200a70ddec347bb83100a772ae0374a854e00bd144d30a64a5c900b739b3d927f75c200bb1a97eedb3fcf500b531b3a6ba9a71900b7e4ed1163aa61100b1c55718943a45700b5488292cbe0c9500ade2c980e6760f800aff63a87a8638c600a7b060440507a7c00a579a5b3fc6976a009b6d04dc179cc22⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨297,118526,0xad8f992bbccab1e00ad9ffc8502684540000000000000000000a961201604daa9700a9ac389671bb85f0000000000000000000a1035c93ef5eb3300a342251962dc9b600b7ecc293d64583800b317f6031941bc200b701d8cd45ff0db00b117760b18d28da00b3c754f08a4dc7500adab72d7c16b01100b143b288c7e9c0a00a9de7a495798aeb00ad1a493ed27422700a3e6c24ac2387c700a1a844807ca07ae00979acc65b930ebf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨326,116913,0xa9952af320b9b88000000000000000000000000000000000000a59224abe8c913e0000000000000000000000000000000000009d85169ea27bb2200b3cdec8d0b9840900af06290d517caba00b1eadf93b309fec00ad0a53b004078e400afbb18d768c4b1100a9a1f933e4e7adf00ad44bc96464407300a5da05d31e79b6d00a92af5e0b121f8c009fb424971ddab3d009dc60c050fe669a009370dbb2e60c527⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,116083,0xafc2432fa707d4c00a9fcb3078f34d9700ade1c02d8743a5000a9043c826bb6af000abb55cd2dacb1ef00a59997d40bcce3900a93e2be02e89d8000a1b8ad4efcd223900a516ea7f070b705009b1f41cfcc74ac1009999eab32ac086a008de6ccc87ce660f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,116660,0xa167832712fe6e100a17601964892a5a00a17f867e8671942009d31236488f6362009d6f73e5472cf7e009d92f56a04bc30c36933ed4767e54cf30095dad8decdd95500097465895e412e1f00abbeff172e453ed00a5f39c730e6564c00a9da381aa027e6a00a3f958bbdfbb77400a7a68384bcb2d2f00a18602be276e8f500a526bd7c2294915009da97d4bf147b39009fc758275f9689300977cc46f5ae5bce00954bc9e0e977019008b3fe02c7421bb3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨265,117418,0x9d6261143ddaed8009d7038dfd4d3a4a0000000000000000000993a0895b44f6c100997c10a6cd2886000000000000000000008fca95a4358172000931c5dd87c9d99600a7b5dbe3c0fcba200a1e44a404a0892000a5ce42be3e1b148009fe814860d904e100a39c6ab53cf8b79009d79e560d9df76c00a126e1adc21e0d80099a84000b5d804c009d00ba88f31c3710093ad73c31eaf5ed009182dbeca91debb00876b99778784242⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨292,117427,0x996c38102882007000000000000000000000000000000000000956792d84b5f5b80000000000000000000000000000000000008d5a72938ae337400a3af037a9d06b9f009dd9b39ec52c16900a1c7f08b9f51059009bdf4921b1aa0a7009f9a200e5748b6a0099774d1c6823aa4009d2ada10384294e0095a6f4ee412dc05009910f35128fb464008f8253c54fccdc1008da17783b3aa8740083492b924182e41⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨323,117378,0x9faf06de9a0bd7a0099d685bf348086a009dc818856e354a40097dc464e2be633b009b99d8dcf31db920095736bc57b1a074009926ec9b97020f000918bd3baaae12500093ff9d61c6b8b8e008b01314495ea6b000897c6f441e95511007db7799aab500ff⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,118316,0x9148a923c3a8fe1009155cdc7903a93200915e6f94294709a008d14420f1aa4d77008d4c3afec735f76008d6c1f6d77623ba368324d0061a2c0f50085acf2ced99af7c0087261708e33a360009bb1d51984dab920095d45e32dd7f7830099c5e6b67a3ad6c0093d35a1801e05f200978f2c1efda51970091645119a3e060d0095130258295a666008d805c489ba7408008fa4f03cc213756008756d0c328d6911008538d48b00c4a09007b27fbbb0a5b586⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨221,119208,0x8d4608192c7faa4008d52a555fca86880000000000000000000891e8574861cf7300895a01c0fd0cf9400000000000000000367faac6ae3cb30aa00830305b8bc9c85a0097ac2611aad1cfb0091c9b9f2aa561420095bd5a0c71ec39b008fc6a5dec4aa5f2009387d4df74f2a66008d5b75be1e8619500911497131b4c19e008981ce38a7e4d30008bdd49b3816c8fb00838548003579c1b0081715c1d1055aec007752cde0eb5c463⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨252,119221,0x895113711e6271e000000000000000000000000000000000000854a2b2478aeeb20000000000000000000000000000000000007d43e3f56b993d50093a7883ae5fe941008dc26296d30ae130091b97074031444d008bc122b794a943b008f87a1f486aa97e00895b393372281dc008d19db83d4b554d00858373ce486b0db0087fe70205210f2d007f61ed2f95cc2f1007d902a2b09d245d00733521a94dcea7c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119120,0x8fa9407d714a3690089c1aa33abcb95c008dbb92a4bf708280087c0d47dc59fd3c008b8958af0ee26af008559cf5bf733592008917d009c55cef700816da95d29c30db0083e20c3752b18d10079e1fb1ee0e4a56007962731e37d9849006d9ff66492f1e7f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119737,0x813830ea799ab65008143e7fa4ad510d00814bb96698bbd53007d0c2bb7c3b3794007d3e0aef69650e7007d5a3c81cbedee900733f79b8ef8d0430075b56f8dde2d853007720489dbf9745d008baa397a2227d460085c1b85b41013670089b8dd04c20db1f0083bbc7fc8035b0400878071070b949f4008150e6ce494f26e00850776644fcf349007d6bf46665be442007f97a794a8f685500774c67ca62965dc007524a0b4cfc25a2006b1f66f0ee6a924⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120049,0x7d3237463499c4f007d3dbbd910c7cbf0000000000000000000790f66001479952007945d5ae8062ce000000000000000000006f42aa5d5d4a8e90071df636b8cef36c00879b7a8c23fdfbf0081b0fbe2cf5816c0085a8b737c559831007faaede3b2d4bde008373d354c17520b007d45ac7b3b8a7320081059f26fd24399007969a42dee62963007bc3d067d2b330c007368268c689b79c006fa05c7b8ab9d02005fc801fc49db2c5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119718,0x7931ccf2dd6096f0000000000000000000000000000000000007525be90ca8e96c0000000000000000000000000000000000006b4b8c389768dc40083889721b1e4c03007d9d1218c1c4214008196c340b08232f007b997a0fa02ba01007f66f24ef03866700793af753aa6c2ac007d003529390cbf700755a74b0650bff00077c48076e65d8af006f1a5077529900a0065915fb1cf40dbc005753ad8ceb9c365⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119577,0x7f7880cd294a5bc00798c55668fb0fa0007d860036527c85d0077885e32d8c9119007b562aade92c8b1007529d7642df22be0077db7b7ffd6b5a300712aec8d40a0bdd00737a1b0f4c8fe5b0067821d59c50404b005b6e93f9a92629100000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120864,0x6fd270526aac59d006fedfb00b5f7f50006ffd931f02ebba3006b34c47d6467dde006b9a9d72d791b5b006bccc1a7b2743de005ddd197130f8dff006323b5df4c2c69300638f58042a7e6e6007b63f11c09862cc007574f48228cc30b00796a97e64b24967007369107ae3e3c9b00773216ec894e70f00710419a2826251a007386da8ee84dde9006bec6ef3b156223006dd4af35184cbf50063cef9d97a3bc800000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122954,0x6b91fe608352cd5006ba89f2166c4bef000000000000000000065f5e83a56387a40067592aed49eaa66000000000000000000059675f197a64825005f2ccd7d25220450077407c0efb60d3100714d4c7489d18fd0075405759f2a0ba7006f3bd1e794fff31007307fdda2e02505006bb79a5ac21212d006f4c4da21ca6dc30067932e1a970c7950069b50ca1ab6da99005fdd680749a6d330000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124539,0x675e0b7171de64400000000000000000000000000000000000061e0390c5c28efc00000000000000000000000000000000000055729298e6c58f3007315cc23aef86d6006d1f476919421cd0071120ce7783d81a006b0c6541f91a4f6006dbd249ac0e1d2b00676e2f57467e2f8006b1634f2b75434a0063419d513baa862006585f236e5873bb005b679a4b47fe81a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125757,0x6dd4f83bbba87ef0067e2e3ca2d9c826006bc9941ce065e370065bd7302afb787800696d7315182836d006327e37178dc2ca0065bb19cbc9a3127005dc7b3850f61780006128183047cdedb0051bb02d6d2005710000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling26 : ℕ := 22626643371812586690309384026219228147458129073456578478098
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 24803057177133309051636766776927665161192451439668627500676
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 27108525585403107190995176383296269901677019649894491443661
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound26
end Fast.ShareR33K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
