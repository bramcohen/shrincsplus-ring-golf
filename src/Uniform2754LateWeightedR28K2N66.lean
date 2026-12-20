import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,28⟩
def factors := Factors.ofNum 4265 5142 4425

private def p28 : Recipe := ⟨0,65537,0xcf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨38,65538,0xd714174d6d59e8f00d714ce2b4e5055200d7154645528efe600d75341a8a1f515900d758f72a7bea1bc00d75c37e9af8f3bc00d72f115d3a472ea00d75d1f0e7db7e4a00d7761dececd6d2800d94f28f70d5a73d00d544e2c798e26a700d9b9bb27d62ac0800d5abced27962d1400db20c4df4df86b900d715981860af0ab00db7430d202193fa00d75e485819e7efd00dbcc09c58dd66b900d7856a1624e646c00dbbaa1f4687541100d1afa379134107600d710c3e3e148e8600d7117ac1c23f54900d711f2dbc67dfdc00d74ee5682a6048200d7549aea04554e400d757dba937fa6e500d72974e58b0bdf700d7578296ce7c95900d77081753d9b83600d5cb4b753d5a5db00d541224d22e8d5100d72eba7e8d0bd4e00d5a6cb1ab6a542b00d78bcc33a9194e900d71244aed49e0a200d7fdc062d9aeda000d759ec17a25322600d939005933fc37900d77fcd9e75aaf7a00d9191d9b1d3285c00d177a1e48289b52⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨60,65538,0xd752baba3eb429f00d75464c8055059b0000000000000000000d720773fcdfca9300d72837ad7f228640000000000000000000d3a112ee3d9620200d514da0e896d79600db610ad91056b9100d74309bf20215ad00db799824d99336500d756fadb2cbecbd00db830c3987f6a1800d75587d087e324900db6ea173f406cb500d72d3050bf5e42d00db17e95ec30d4b200d543dbe759fb11000d718b8b690fe40500cf6daf136ad3f1a0000000000000000000d748b5415867e0600d74a5a6308f51730000000000000000000d7152aabe9d0ca400d71cd4ba3787a290000000000000000000d36ebbb731c58a300d3f5a2712fc3f2100d7e9d0e3ce6756f00d73b116e26520d500d906566483a5c8300d74e029b92640d400d90d5cbade9b98a00d74b7a110e88ea700d7ff9bf46db292700d721bf2b129037e00d786115d6f6e54900d5294bacabd962100d376ddaaf0183bb00cd76110926f8ba8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨46,69895,0xd5cdc266e47e36a000000000000000000000000000000000000d533147e730588f000000000000000000000000000000000000d192022da48bc4f00db6a88de4a2fc3100d73ca50e205195d00db4cb92f85dd5fd00d71e2da0812a9d300db1c7e984dfa6d900d5d0c21d55a719a00d9b26f579c1ee8f00d53d334799b002000d7ff883aec9ed6d00d30332e4b41c9e200d3ad5400625d68300cb65f0db1c23cbe000000000000000000000000000000000000d5ada0797ec0d12000000000000000000000000000000000000d51315c07ca7824000000000000000000000000000000000000d126b04b9796e9600d7fbb731d449d5000d72d7082f28bf2600d7d35c920c2004800d70e66b3630437f00d790b586ed7cf8900d5b08b0011c622100d7331323e6746a800d51ce2edcff38f400d5697bb61da36e700d1955b9e8c8302f00d1207b64c00c73e00c9879c4b74473b9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,77229,0xd74b8f93d1b7a2900d56a9fe634635ec00d71506a95840fd100d5229bd084495bb00d5a89159a32a08500d3923b3352e4ba500d51eb524478f2fe00d1bbca150ee569a00d31f5e888295c0700cdd90b01b9716f500cd3ffefb5e1a75a00c5a25f872adadbf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨383,82652,0xd12b9769621a40800d132b548b9be61400d13761d6793628000cdf04fcced64f6800cf17887c6f8de6600cf29695809899a400c76c2bb3ad810b900c9c3e270cce770a00cb2b28bf727297f00d79de99c864c15700d3533bd06d9f54700d73b64c544be83500d1f719740a6db6600d5adf9c9827767b00d13a910ab41e85700d3f048e2a7e619900cf34c1a75c0c2fe00d1886a44b82233600cb57f7f15390b8b00cb0b74fbf94838c00c1aa249639b7e4400d1297b627c0d61500d1309941d3b182000d13545cf932948c00cdeb98a6d171e6c00cf152ce961945e900cf270dc4fb9012700c75e3f8387c037f00c9bcec58ba0706d00cb27adb3690263100d525473751134d200d351275b0d28e7e00d3c11f8729334e600d1f3f8f4aebbabf00d333570ba1a017f00d1387503ce11a6300d16528d9c38bb5a00cf3266144e12a7f00cf1d4bf55c00b5400cb547ce54a2083c00c76e8918cb48db300c199e4b2e476a62⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨440,86349,0xcdb4ad73f385a9a00cdbe520d76561f30000000000000000000cb67ceac4d496ac00cb90a212dd383a30000000000000000000c53904f03f7828f00c737539cf9f0eb500d54dfa743e1956100d10d1eafe0afbff00d3e72d3d7fde93700cf7d6ac27db34ff00d33d0bd561d569800cdc50267912be4400d1608399ffbe82f00cbabb08a664bc7300cf145c5ba69a9cd00c7b48716231eebf00c737d348aec8f0f00bf0aa6061923bd90000000000000000000cdadacecbbc083000cdb745094b8af5b0000000000000000000cb5fad890295e3e00cb88508c06bdab90000000000000000000c51ef2318df459f00c72937c87a30e6a00d1dab9fe503dfb100d1099d733791e0e00d15bfe8c599801d00cf782ca8743895b00cfc67d1e2e2e7e000cdbdece156fa7da00cdfc30cd6e64b8d00cba3404ede89b0a00cb91070aabdf2b400c7a5c3493a6af6f00c3b4777207a7adc00bdbe7c6e05a4148⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,88473,0xcb33e145399ac39000000000000000000000000000000000000c901b0bb2e6828a000000000000000000000000000000000000c3129357b11ff1400d1ecca8f040eb2d00cd8966385d2decb00d15effca9271c7d00cd0fffa318df25100cfbcc394a25aeab00cb393c339da69d600cddf4450d73853a00c9197f808e3a05500cb64627c60699b500c3dec161f3af12d00c3843bcd72dbe5100bb210839f89f321000000000000000000000000000000000000cb2b10dcdb6d1d9000000000000000000000000000000000000c7eeb1b0ec9ec6a000000000000000000000000000000000000c1e4d43a748fc4200cf5ed032cd713ca00cd80b7f76ecef8000cdf652b299cdeb700cd0975641b8ee2000cd3f54dabcdd72400cb305b3169a7ab300cb5a146bcf56dee00c90ee14f1b50bab00c90322d9714056a00c3baed5d909442000c110f270eea5c2700b9ccdfdb9231389⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨426,90160,0xcbea41c76c4548100cb072b96cc8280100cb583209b3055d200c96271fda793da600c9a9751435735b400c786185fcb24b3500c7b8ca561362ce000c53ecc48597137400c52dabe29d525c100bf899410f48a78100bd43aa841a1c38300b592847d6a165b9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92183,0xc3b77157227117f00c3c53f259b00b4500c3ce500cc96674f00c1174db8432a56b00c1446234268aca900c15e11d06369d2e82b9476f53062899e00bb79c989a2768d400bbf39f4a997cc9c00cbb336f62e36fcf00c7558cbe788ea5100cb26ecd737b98ab00c5be24032c805c700c95ae5bf9e2d53100c3d47d4401d787f00c74c4d88cf6d9a700c16e5e75e4f5e4100c3892596cff8d0f00bd1f17d713c806900bb65b8ad970ec4c00b32d09c2258e7a300c3c0b039444ac4800c3ce7e07bcda60d00c3d78eeeeb4021700c11fa587cd16e1f00c14cba03b07755c00c166699fed565e282b97891df8be039c00bb8a394974efb6e00bd02078535faf9b00cdc4b183414222300c75b9ca7f0feb8c00cd32c50a3c6e76400c5c62978555519000cb68d449b83f95200c3ddbc2623b134800c959a605f60239300c176b6456ee26f500c598efa1468307200bd274fb6fd049b800bd7416804fc7d4700b345a6d5d90b306⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93759,0xc108a9639b2ff5e00c1106030718954e0000000000000000000bd62990852522b800bd970fbad0333610000000000000000000b71805a901492b400b909d019321e04200c90b83c4f1e98ad00c3a0f8cfab530c100c764d5ccbafa4e900c30c01d5e60e70600c59e563d59e58f400c115bf32c50981500c3900af2086b95500bdba014f9a4d56c00c1031b3b8f4960b00b972271e57da8e100b7f6e33b313e9b500af878756836e2fa0000000000000000000c114d651d5b4c8d00c11ca87c9fd539f0000000000000000000bd79be662db31c000bdaee0534933fdc0000000000000000000b754125d728121f00b927ccfa3e13e0a00cb164227b2c0b4000c3b091a6237e60800c9732a82dbdcac100c31687c6432c27600c7aefa2400a9cf600c1221a240f123c500c5a01be290d227600bdd23e8ff36197e00c30d832b8ba28b100b991b098cb2f8d200bb058ac5b4e873800afefbd8efe0bbae⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨707,94163,0xbd476e6e970259e000000000000000000000000000000000000b9df0f5ab4d692b000000000000000000000000000000000000b3e519abddf061a00c5418d0528f058900bff44b885c99ba700c3abe9031fb9e5d00bf41416429fd4d300c1f2218ae6439ea00bd4eaa5a927f72c00bfe6978721de35900bb0b6203f8427c100bd42ef0092f553800b59ae1fbb23353600b53b1db86c2e10400abb8779e03dea92000000000000000000000000000000000000bd60b6d14c0b8e1000000000000000000000000000000000000bb08c4592da4812000000000000000000000000000000000000b53320b1a934e6e00c74e76f705fd3fd00c1098833547864700c5bd1876c7d814f00bf56776f9f43c9200c5031179e12982f00bd682eb7b07c4d300c1fa224d07326a400bb2572dfffca4b300bf4fe729d0dc3db00b5e114196b5adf500b747c581fc4649e00ad2df65e81292b2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨792,94147,0xc391ce97b74435600bd484d61adc94a000c30b5a161cf197400bba8cfbc6232b8500c136abca7574e7500b9bfaa35f6cb9fc00bf2c2e425e832e700b7651d7d7a768f100bb7e2797daf028300b305a477249e6ec00b36e5c25840468e00a948e6f402a345d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨478,99071,0xb724e219c152e7200b72dd33db835aff00b733b2aedee0d2400b375dc23b0d182700b3ac9c7d911425900b3cbced0ed12b1782ad10605b963208e00af108597a371fef00af64db5c72b411800bf77d3b6c3b2ea000bb01181a02c7ec000bddb48d8e00011100b939d7974f0e53f00bd06b8e7ff24dd500b737b2f7d233b6d00b9e33a57933ea1a00b3df9aa6e8345d700b72662f2772ea5d00af98787ab3cf91d00af4266729a823e500a5e9443045e6b8e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨323,99932,0xb37685471b1b6ce00b380b46c18773070000000000000000000affa10d749faca400b11e47e24b4c19e0000000000000000000a9aecfaa140280000ab8179d015aa53d00bbe0bfc5c7d1bef00b743ec87153ac5200bb2dea493a5718f00b58959fa0a80c2200b94dbb804d33b9b00b387cafd494947800b73895699129ab200b13461cb0c506c100b398440895d971800ad0a003e0beb78c00abad3eca4a987d000a3336182387df5a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100048,0xafebf412edb64b8000000000000000000000000000000000000ad63b44d70276fa000000000000000000000000000000000000a770d290cc66b7900b9344a3b13e25b700b39c049f3f09b5000b7835af4291b47500b1f528108c6a9bf00b5add9b55cc2c6200aff5e64743c3f1300b3950a58974a3a000ad88727c526631100b1084c0d9cdc68200a92ca847aac00c400a90ddc0975508e2009f5d7faa952d6da⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,100378,0xb590af4d2278b3100b108f9d1051ac8200b3f538b31f7fc3a00af409f3e6adc21700b313bcf5bd0f56700ad3d0e4f030445100affc4c3ea252d3f00a9d8a415484030d00ad38a5df3b47ed700a5327dde04202a300a537e4a97d0e8e9009b662faea7b3728⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,101622,0xa96d10d8ea09f0900a9784900c5c9c6900a97fa75a4c7616400a5bd33f3d206d8f00a70004c676ecc0900a7130f2edb54374829f28d70f0366c7400a131b9cf36d62ed00a1909a3c6ceb82500b30480f20b5bb4200ad5316808805d6500b140f397d00413300ab931b0517d4a6f00af59051fde6c4c400a984ac82996ebba00ad32b9d5b7283a000a71f244eb35b02c00a962a4174d01c8200a1caaaf48c1df9100a1729ed03053c1300990ab03a9b58e0b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨292,102621,0xa5cc598f1093deb00a5d9126fcfad18d0000000000000000000a32a05031494d0300a352284c873109d00000000000000000009bf111f684a451a009db6b8a027f0b8e00af491da75790e3200a9a768cfa281dd200ad9238ac49f299500a7f3da2e7b788f000abaf6498e6661f300a5e1ed6d4a2db4e00a98645109f9eef900a36cda261705b6200a5e896dbff24992009f2db33fa70b57b009dffc810d5a8ec800955dc7918a4d2ea⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,102779,0xa32b39df037a0570000000000000000000000000000000000009fa23f05bd9c8a600000000000000000000000000000000000099ae42ceb33f14900aba09ed617e7f1200a709efcb01b64a100a9fd4884567b6ac00a53a7e3f30d6f4800a91267df85127d000a331611c142e74f00a5f554cd5582ab4009fce396d52221c300a33d0250580a43b009b59d8e8e5bc817009b4462edd6361b3009195ec4495b7c59⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102991,0xa90b7e5940565d300a3525169f45df7400a7461752232d67000a18ed3780e6ad3d00a55d7190aeed97c009f7feb02d3d8c4500a339d8ae886dac1009d16f7a54de8365009f79c66d885a076009767ecbf459f4ea00977bd4459fe221b008d875a6e42ee99b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103708,0x9bbe5e6bd00a909009bcb5ffa36bf42d009bd40df4b2e4f6a00991162885d696730099376ec9a37e76300994cf127b2ca370009165642847ceab100938211de6ad420c0093e9f7c748e9fb300a553b07733a0f10009fac6eb56ec637b00a39a38ab729e41e009df333038ff227200a1b0f25c079c4e7009bd9cd6b69ba10f009f7ad1f8f7649fc00995a75a3a7cfdf5009bb404f896e80ad009515eeb0b0fcafd0093a855d3f2e3f68008b257606f9bfae6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103984,0x991b4e3cdac5d94009922d093ed61ddc00000000000000000009572c64bab42db70095a18d19d800f8200000000000000000008f33333f108a435009118d660489264800a1a437c4add3cc7009d08b479cbfb04b009ffb39d7edae9d4009b34c5bd7f2dbb1009f0d6d537969112009927f60468fb8f1009be461eb1dc41380095c02a68c092eb900992ff6989a641260091782b3fced0eae00912a38a94eecade00878b06c727ae4ed⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103435,0x9564612600687d200000000000000000000000000000000000091ef0ed42a2c8240000000000000000000000000000000000008bb51ca82ee7b0b009dfca650473ec68009940998d90ce256009d34893af0d56520097785cd91dd4c3d009b4a6a29aa288c500956b98113084b1700992c0cc6492f944009311790989dabb1009577c4930a6de95008d8a3eac0d28e2d008d06574b50be92e007f9cb2751aa30d6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103353,0x9b2b49b342c8e35009578f869a16949600996a80b2017aa8d0093b93900be1cf11009780b8df8f62cd90091a2df7554567450095534281c075da6008f252fde21a2dbd00917ff4db81d386b008911ae6400e05fa0085246f1fa3d9a8300791fec7174941ac⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104666,0x8d969e95479a9c9008da9fc7d33120ec008db4f3abe672e1a00898f0a521cbf9ab0089f2eee0fbbf303008b120e5d44bd3f1007f664436744ae770083a28e9e7f7f7c300851d91e95b6ed3c00975866649059c5f0091af7c77d995d9c0095994db69687d54008fed0a14683c88e0093a1f4e3d91578b008dbc6c6dbb71ce30091563b694a87ee3008b219731d330cbf008d460ccb3ad3fe100854aac47383ecb1007d0c74e22b2ea8300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106655,0x89a7f3bb763a0ba0089b9ea75cbac9e8000000000000000000085a2adc3529470a008703907a373143b00000000000000000007b0ddc8a2f1b0a9007faf9a5ef6034d80093761ae271f585e008dd102a2364b6410091b39ae528796c9008d03c1db71b9ea0008fb2367a2abe06c0089c5d94bb802019008d5efd9b9dfb0200087228e06e50c1e60089647d80866e31600815564705df6c170000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107960,0x85bb31c6a5fde8200000000000000000000000000000000000081d73386cc51137000000000000000000000000000000000000771645d1b34a0eb008f861fde8fb33ea0089e26e687e06473008dc0d0fb3975fc200890a252c5859e68008bb9cdedce7b4f30085c9df35440a79c008961c668ade4a4400831b0a77de3cf9c0085665a826317064007d01fc59d74763a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109017,0x8b8c0f7d54e34480085e7bd9f4395c1c0089c2437102a839b0085095140e1a11be0087b22dc6dc7d81d0081ba6a00dd28d0200854c4a976ba8d31007de4ef764bd2e580081259242c22e72900734cab2d667adcc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2012893632514126255006897207062319722819469001119374124487145023

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
