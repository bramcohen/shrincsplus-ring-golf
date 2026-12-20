import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,28⟩
def factors := Factors.ofNum 4932 8418 5500

private def p28 : Recipe := ⟨0,65537,0xd14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨239,65538,0xd78f66043bbfeca00d79091638619b1300d791560204893c700d7c8379ef9cefe400d7d1904376865be00d7d6e38f003ea8000d731484892eab9300d77cad430b2e71f00d7a598e3c415cd800db02cb76a1bcb4100d5f3c3019a6ff3c00db4e1eb6f9c65cd00d7419427f351e1d00dba69e19f238a1a00d791dbf692403de00dd01a5fd276dbe600d7da44a821a65a100dd1e73b7ea7228300d7bea40fa5afd9800dbb2844a156d12500d1616e6d47d36bf00d78faa0ecf69c8700d790d56e19c38d100d7919a0c983318400d7c88bffd874de900d7d1e4a4552c3c400d7d737efdee488600d731aa325dc16df00d77d0f2cd60526b00d7a5facd8eec82500d9228eb795d8efe00d5f41385db0e02800d9776484ccd949600d741c910358c7c900d9db342627ce3fc00d792200125ea19c00db21db7963aafbf00d7da9909004c3a600db40703beadacdd00d7bf05f970868e400d9c3a94f80ea77100d164832bfee11cf⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨349,65538,0xd79f4f810a2bdd000d7a1bb29eb0d6b50000000000000000000d7490a7ec60a53100d753be52c820c870000000000000000000d37a6dcf1fcf58500d50fa83d056a87700dbd95508c3be76200d7ad686ea85381d00dbea8c19ec76add00d7b8d9125141cda00dbe317e079bd17400d7a362964ff6a0700dbb2258e7f8da6400d75a9ed780a072f00db31ccd31b6e28800d54a9f592ceca0f00d5ab64a7714663500cdc8a0cdf5ed44b0000000000000000000d79f9247a847c6400d7a1fe553c929d40000000000000000000d748b1fd96d5c8d00d7536782890e58a0000000000000000000d37359a09963fea00d50c2d3a1a88d1700db0d421a69c6e3100d7adee99480cdd800db1796ca89b39cc00d7b9532d4c0375000db13e8e02872bcd00d7a3a6063cd2ec300d9f15d6026bfccc00d75a4919fba6f7300d95e0144fbf9c4400d5472d90d23e81e00d3d34b116da9ec500cd4fec6d004fd03⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨244,71311,0xd5f85bf5afcf9a5000000000000000000000000000000000000d538612065ec0fc000000000000000000000000000000000000d13db712d56f35300dbacd6f0e76dd3500d77390b3062792d00db7f2ad5a71811100d746415ffd2c0c200db3c418eaf6602f00d5fc1c8fdc7985c00d9cb376711aafd900d544974c517ccf700d7ec2c0546a21e100d1be66e59f9a55300d30ca917158975f00c981c8cc5a391c2000000000000000000000000000000000000d5f5575aefb7acd000000000000000000000000000000000000d533315a25c32fd000000000000000000000000000000000000d121bca04f1d0fd00d9ec627843bba4400d773604062b922b00d9b96c27fed0c3200d7458a28aade5f400d96d73c3f1cb8d000d5f9188fc61cc3700d90a7c20184246c00d53f65e128851a300d71dfd7dfc29b9500d1a1d2a83c4542b00d129b7a60c9eb7300c9360bcd8311f39⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨355,78406,0xd924631653f1ef600d5a3b6b418ab6d600d7db791325f6cba00d54a57bbb368b9800d75e7d7c7bf668100d3bd6e6c575dc5a00d5be4eb7750b77700d1d7dded0cd44ff00d3901ea6ffc07b400cdc2c2ee429d95000cd22b393585d8fb00c52b573a4ae56bc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨441,83781,0xd138d85222ab45a00d140b9dd4aa745300d145e6ede8fdbab00cde9e6fb1ecad4200cf16504778897cd00cf2952b43e1090000c73917601a560c600c997f1e3b7b75bc00cb11bd9a8dacfad00d7c75f6e1601be800d3735cd2727c3b100d755a9faa6554f800d30eb04493058ba00d5c7ca34c9ce44300d1496dafeba0b0400d3fd53f08994a4200cf3562c34726bd300d17a063166f349300cb3c7079c4a74d800c99481c91b42c5b00c1460306f7945a400d138fc2a37f77e300d140ddb55ff37de00d1460ac5fe49f3500cdea349c05c8c2b00cf167717ec0874100cf297984b18f87400c73a4c3e29bd63700c9985bf09c9b92500cb11f2a1001f16100d7085d075e366c400d3738130bfb31bc00d58ebdf1712b36300d30ecb4ea16687b00d50b15ad5b578f700d149918800ece8e00d32cb88c5d128e800cf358993baa5b4800cfc42aa668c532c00cb3ca580371968d00c7ca2ce7220b1b600c146cac62a5e306⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨468,87516,0xcdafd531062a39800cdba12e5f58f5a40000000000000000000cb50e231e44978e00cb7ac6d517d66cc0000000000000000000c5025747ef52b6200c70dbf0de245ee900d55c7771fde643100d11759ad6acaa7600d3f45ae5e2e87cd00cf84fc0eec1911400d33e6eee167fb0700cdc12ed68cc505100d1570d3706729d800cb96954f8134f0300cdfedea0aecc5fe00c782ea2e6052d2500c5e4ea5f4041eac00bd89e858333e40e0000000000000000000cdaff67b6cd9a0600cdba35048e7be640000000000000000000cb50a8f1481c8fe00cb7a90b117d5f330000000000000000000c3f8815629b69ac00c70c5e42800719b00d395d7311c7a9ac00d1178af81ec73db00d324ed5bb86059000cf8535b80d5a6e000d17639628cd312b00cdc15185b71235300cf95a8c84852b5500cb966125013fe6200cd307b82700cce200c7819361e5bfe0c00c521f0dc22cc99700bd645fe6042b19f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨543,89598,0xcb21fcc44badaea000000000000000000000000000000000000c7cf45d66123b92000000000000000000000000000000000000c1b3d477064fedf00d1e817e66148a4800cd83a2cfded193a00d15656b7f20972e00cd07746044d807200cfa8aa0b95a9ccc00cb276c569d7670500cdbca6a41e0a86700c7fe7d001f879e300cb3bf8cac93666300c390df89cb5538400c31f80ddf2094d900b99791cc6eb468f000000000000000000000000000000000000cb21b42200edc1b000000000000000000000000000000000000c7cd8743b7e057f000000000000000000000000000000000000c1a48270805724700d11cb25a0b3eb2900cd83d058457a7f000cf9186cb5ef72b500cd07754503e950400cdf3ddbdee439d300cb2724219ac12f500cd074c8d282fc1800c7fcbdbfc1b410700c9793aad96706f400c38a84d7baa5b0d00c152a3662d28fb000b969bfd8cb131cb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨534,91145,0xcd7aaacc716bbff00c9ff0e0cb893a2400cd0617bc52af1f300c953a451b0756dc00cb3d8a6c3f019cf00c76e8618f40dc9a00c93fe3749502b9d00c522cc4bc5838ff00c5a13d53dc2e11700bf50ca6844dc2ff00bd73f548d8ca97200b544a037dd46f03⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨435,93042,0xc38db9beee16f2600c39ab205e8b72f400c3a336afac1b27a00bfe87b400a4638200c11d5c82db7d63f00c134ca965518f8160b905f4eda80120700bb38ed61be1d97800bba12ee67ace04f00cb98409360daff400c73f405807e138500cb11cba4143f4d600c59c34e177d294500c93d6cc1569b73800c3a9045b7f4411400c72a0c2a687cbba00c143a8c050b33d600c353d2c19ddd02200bbe0fd1b964bc6500bb178814815cdff00b1bac711654892b00c396a4866f57a8800c3a39ccd69f7e5700c3ac21772d5bddd00bff84e793e4af9b00c125461f757fc4a00c13cb432ef1b58d60b931895f0aff62d00bb47d44d8bc285500bbb015d24872f2d00cdde38a4a31488000c7452f2cd8f5fc100cd40b86ad337a6800c5a403e3fdf977f00cb73d3c4f95357e00c3b1ef230084c7700c95d21002d251c500c14b925ceab59e300c58e10808ccb42f00bbefe40763f0b4200bd4770870508aac00b1e423dac6500c7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨788,94558,0xbfcedde2163e6e600bfdd030f41019670000000000000000000bd2a797f539417300bd597c6e4bc704e0000000000000000000b5a533bba8e246a00b7a5ef2e7d0020500c7e474b5566c7d100c37851906bc482000c73ff3d77b4a3b500c1de6f619ee0ac000c56e4c1d738dd7200bfe6ddbface2de600c35aa8710575a0a00bd78d329db16e7400bfb19262b7e87f100b92b46d6ee477b400b76a4e28b0f662100af0fa4de1793bac0000000000000000000bfe577b1eb5a91500bff3d1a918c3d7e0000000000000000000bd3f6098dd4ca7100bd6f05ecc3ed5840000000000000000000b705e1f7785e44400b7d974604542ab700cb1bbe1af54e2a800c3872198d27c9c200c976c9c2098b94200c1f2448d426ef1700c7ad1368ffbbc6700bffdd05085dbc4f00c596120f644529800bd8ec3b50443a3000c1fbe159632d77c00b94671029dbb87900b9a8664dea4a9c100af5c0c398b50023⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨878,94972,0xbd14859e546a468000000000000000000000000000000000000b985b49f8a13582000000000000000000000000000000000000b35ff84527917b800c519358e84e0a3400bfb413a3a92036000c372804d8ebfdf900bf14dc2c30e611a00c1a90af3691367100bd1afa4a4f053fb00bf96a4f2beb765f00b9b6a44a1345a2d00bd045ddca10ef9b00b53b0e6260e123b00b3b035a6d0a7b9200ab1fa2a09d3c564000000000000000000000000000000000000bd2b181adbd4c20000000000000000000000000000000000000b9b17bc0276429d000000000000000000000000000000000000b3c9cfc1c68385c00c749679c51e6a3600bfd05311d98b6cb00c5b2000ad99702100bf28234365a711d00c3f1e3b3e0b59a800bd31c4d6cf190a700c1dc5677d92714900b9e3f03c5277ea900bf30fd72d1296ac00b574f1f9c2104b000b5fa48d8c7aa78000ab9181dc5833a05⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨999,95003,0xc37dcc5a090cd7000bd15427f128486000c1f6b295e13aebd00bb62975ab37a87c00c11f7ed2c1fa20d00b96e517b9143c9b00bf0f5949d94b0dd00b71a55ac745627a00bb4ac1e8a9d281300b17b57d4ce36e4700b30b5575c16538900a798a3770951ef0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨546,109252,0xb742190296c325800b74d699ee8512eb00b754d8081feeb4000b3608b27702cfea00b39a6d78c52dc5c00b3bb68bf3ce832c60ab914ef388fa1a900adab19cdcd2909000af1c3f8b7b876ff00c11cabae856ce8300bb65f08619f61b400bf45ec6ce5c604800b98a184bae8a71d00bd4249069ae82a800b759e821b16cf0b00bb06497b303d25700b3d0568bf763db600b7114bef70987db00af4784109f9220000adc71b079a8e95100a51a7577a137413⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,107602,0xb372baabb05dcbf00b37e7e81e71b4350000000000000000000afb390bef5f2dbb00aff67127e04f6ef0000000000000000000a9292d43697451e00ab195949cdfbff100bd362d85dab042800b78370e5df196cd00bb68adb4f5f476700b5b1df9b610136e00b96c9f136ab4fbc00b386b2f655f2c5600b734b050b953ae600b111801cb3a3fb300b361acb4931aef100ab915f24923086500ab149e6a73f8f9a00a146ca6428c8160⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,106485,0xafbcde7312c9d2f000000000000000000000000000000000000ad1cc77179db2c8000000000000000000000000000000000000a5d758d39bbab6200b95ecf9b0e187ae00b3b53590928ce8200b79cc6c8b4c51a000b1f043eb93114c300b5a838636dbc15100afc7621fa4ddd0200b36df4ced5b07a400ad3fdd897d25f0c00afa9566dd443a2a00a79d79635014d2900a741f5e4a56d0fe009d592b4fd9a8a00⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,106098,0xb59984edb574ad700affb748a8af11e500b3e310becfbc46700af208d227c55a3100b1efd05fd83cec200ad0754b8def315000afa48924598807700a95feb2a0f5804e00abcbe82ebe47d4300a37262f2c9e878e00a346b84e869029a009937fc53d8fcf97⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,107030,0xa913caef7d4bc8600a91d1c67ef450f100a9233b1d625754c00a5296c569f9b47600a55b2fc9f38ef6e00a5778a8dd0b73a3609d2760a05d79b36009f55415a39a88a6009fc7e93ab63df4f00b1e3bded151236900ad27ba42623567500b119e1b6ef69afa00ab4b57fad0b3a5b00af1b38aca85c0e400a9276680c3a85c800abceab5d7394b5900a58988b4bcd8dd700a7d42bafd9a709700a1070a6940d1bc3009f61cdf9bc7b37c0095a1d203df816b0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨265,107934,0xa53ecd08a8bb60700a548bbc0739153b0000000000000000000a16bf7ac585a66b00a1a5020d31618df000000000000000000099d583f08c52cc7009bc581281e4d45900af1720c9759806d00a951a7089f593bb00ad4315cc664060900a7782597df8f6de00ab44448023b471000a54fa809ef70cc400a90e2802177411000a1cb071478768c700a52bca9b9c08854009d43994bda163be009bc14cbbc6131330091fe597657feaf1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨283,108029,0xa17d2e282e2d2f70000000000000000000000000000000000009dda57cc96995f6000000000000000000000000000000000000977c3b7f1399c7700ab4300da8fbdd1b00a58418c4c268be600a9763cd42a6dd7e00a3b17868a4c0eb800a779dd5862eb10100a186260987ac34400a53ec121c9b9016009f0ae7daca0d7e500a16834e87fc356c00994fa58a03ab58300990cb10b0e47387008f1507c125ba70e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108129,0xa77a916992b6c1a00a1c399d65dff27e00a5b5f12a67afcf4009ff77171369032100a3b8435d0b4f7a9009dc194664f44f6d00a16d2012ac3f864009b253fd9d97a7bf009d863efc2e5efdf00952dbaac885356e009513eb069475f430089d666de77aba17⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108869,0x99da8f3ecadac010099e9ca41cfb75360099f3f442f3a8f40009700753e7c9b408009728742999c371f00973f106f4685a50008dfbf985804c8c500912cd6801622dfa009183efd763e3db000a3b82f6d9100ded009f05d24c579fba000a1f847cbdebee6d009d2045c6cead113009ff2711988f50a60099faaf63efb0346009d909696310039900974d461511e6cbe0099915b1db7c758d0091bb2dd3d2fd1e2009113f1302caf34c008752854b608b713⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109229,0x9713063c45326f100971b478700864c40000000000000000000933cdc52e28cd9a00936bac75e4de4d600000000000000000008b93b02120f633f008d98a91999058c0009ff207dfb26bb05009b27d0b99611231009f1cef431724396009945d1c383a9fd4009d1b4e9c4a17db0009720f30404b27340099d47a738553f8f00938a5f979b1fd0800970402e3491ffc3008f1a2ebb8bf0b93008d6d79e2758db570083aee0a90b89f75⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108683,0x934045a4081f0470000000000000000000000000000000000008f8d161620a7aee00000000000000000000000000000000000089103635a421f91009d15660162a27c2009749b4802e6575b009b3f16903b856f700956da78c04e55e20099404f4f3d0016e009347a9f03c8de0700970ccac3ade12c1008fbe6aa1f27c77800932e10e29979f2f008b128fb7808e2ce008924945f5c4da01007b3d2652eb3718f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108452,0x992feee559ad2a30093692331321430200975daeb0ddd7cc2009190347dcf4e3a300955cff05b15885f008f61e6d35dbcc0b00931da1dcc3f955e008bc0ee00b639ceb008f23598d5fe647c00854cf8848e206fa007fde066c06683ab007361fd1c2715710⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109610,0x8b420f469312e79008b526c29a1b7d0f008b5bafec8b34e1f00871b9682bea6d8e00876810f0726748e00878db7c445f720b007ba8163ecdd3a81007ffa48a8f2e60aa008159f5fd2533a49009547aa448de0197008f839340935b151009372c9f8bca949b008da455c7615534d009164f6600516067008b61fffe7c643c3008f0f90af3c5d5b70087a5811d0fbb1c30089caad030c7aa40008190d5baacb9d7e00775a5f561f09d5e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111478,0x873e8c37aecf4cc00874d2a0dc85518d00000000000000000008319048c925bac300836416fad3520ab0000000000000000000773f70b2df05607007d05083354bc1e200914fc4809b32abf008b8a50e485ebb0b008f750b0fdf0f7b40089a30bd3d05307b008d5f71fd6b58e49008756dd382d6ee8f008b08ed83563a37a00839262764e759630085e52045b496ad6007d9d969b3e440be0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112686,0x833e388dc017b150000000000000000000000000000000000007f32a43768bd7df00000000000000000000000000000000000073496593b0db06e008d4bf8fc4cc25c10087840fe7c783bd6008b6cfbc8206213700859801995cc6c7400895466e4b89d096008349b19f8e5fc320085ff2d972a7ffb7007f77dde208e3c130081dcef9959412ce0079380ecc2f60bb40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113581,0x89411a9c52e4087008376147c547526a00875db0fb7c8b45c008184ea3a8536ad9008540cb6067bb8ee007f323965d37c6120081cfe96ff8497a8007b37194321ed875007d817255c9be170006f89c94a92e222c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 361501930470040158224764438705055039830663918603361715863891514

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
