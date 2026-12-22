import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,37,28⟩
def factors := Factors.ofNum 5188 9459 5841

private def p28 : Recipe := ⟨0,65537,0xd17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨395,65538,0xd7b158e6ea6344600d7b2a94bb1e3def00d7b3863abb7dac600d7e72222bf8cca500d7f1a2a93740bd500d7f79e8bc7b1c4400d72aefe2246250500d77fa7b097a1d1f00d7ada2c570e3d3a00db1c53c38f0dedf00d7125a61b15276900db6db27536ef74100d75f940e89328f000dbcba1caa3c3dbc00d7b41cc0069d25700dd150c446b2443000d7fb6aa014bbffb00dd2c88280d8b36f00d7c9c6c5644377600dba75fc5453720500d10c633edc479dd00d7b28fc872e3f1a00d7b3e02d3a648c400d7b4bd1c43fe59b00d7e8a1c1e18056900d7f32248593449800d7f91e2ae9a550700d72ca56037a36c600d7815d2eaae2ee000d7af58438424efc00d966c2255e01f2300d713116d756ad7600d9cdcd1e575bf7800d7608597470d44a00db227dbf7da74a500d7b553a18f1dd2c00db5e7842b3f5ae900d7fcea3f36af8be00db7a15416a4e76700d7cb7c43778493700d9ed6bcee97b11300d1196e3311cb873⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨542,65538,0xd7ab6f716d6113800d7ae10e0a9ff81e0000000000000000000d74a1998cec64d000d7559d658ca7cf30000000000000000000d3474c31afb352000d3f2fd9531c3a5200dbf2f972fd47d4c00d7c3c918ce5c3fb00dd00919e1d3363700d7cbed9dcf64b3400dbf3d4bce67e90400d7afdd17aaae6d200dbb9acc9aaed10900d75d0498ed1a45c00db2ca59b7488d7d00d53798942373e9b00d533fb90e8abe0500cd1bc1e17a3f0010000000000000000000d7ae087cbcded1c00d7b0abb813b3ad30000000000000000000d74c3f2d512a11e00d757caaa63123a90000000000000000000d34a7980199604500d3f6b1a4eb3081e00db3f144f66a343400d7c64f85788d87c00db48d01667d30bb00d7ce969336b66ef00db40fea8d78058c00d7b279288b57c9500db1c8a073640a6800d75f36becb544a000d98320dc799522200d5399bd8523f0d200d379d4c791c2e3e00cbcbf97ba1cf7ed⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨330,71836,0xd5ea361a3907892000000000000000000000000000000000000d52405d754327a6000000000000000000000000000000000000cfea0983a548c9600dbaf07b1e5076f200d77469bb63e2db700db7d3cdf42612b600d743554255f8f6e00db35ee31c47a2b200d5ee19d62ad8ad900d9b6eea4a2cc0b900d5308d90a7f9b6d00d7bd3e3e8b3c19c00d174b9f61ce00b900d14cc22c86820ff00c7a6366461d5813000000000000000000000000000000000000d5edceee2dd6dfb000000000000000000000000000000000000d5253a8004ef333000000000000000000000000000000000000cfdb27060065ec300db1634d14a20f6200d777812ba4961dc00d9ede35bafba3f800d745f351448c1e700d992d46649ad3b000d5f1b842a70fb4700d91ea110c50afc100d531d2f6ac2d97c00d72372c1fe6ac1a00d16de164ef1063a00cfa02a56695535000c77a694e1a2c5b3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨435,79133,0xd93aa97a8f2cfa100d596c88ab2bffd300d7f88f08d4d71ae00d53c19a5d45ae6700d76bf4e1dbb67c400d3a0fd1f99a849200d5bf234afaed05d00d1a7d636f06f1da00d373550a714b38f00cd5d91c0763662d00cb6c1745f9115b100c34584710b88f04⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨469,84798,0xd1127889b8826bd00d119d940d8755b000d11eb1b51f6bd4c00cd906a8b44d950100cdcc596e7359fd700cdee7f997147bf348c5a21540338059100c92851a877b98d300c99487d82d023d700d7a5c917f3c3f5100d35661dc98a841100d737d83150fcb4700d1eacf233ef45f500d596b9a8f6e8b8800d121fed2166b41300d3b5e4d056fb97f00cf021588681f7f900d12b823b1d444b700c9d6c1d0239a72900c7d23c328b4f08200bf67946e3bd4fde00d11304528740f2e00d11a6509a733e2200d11f3d7dee2a5be00cd918e84b5de0f400cdcd7d67e45ebc900cdefa392e24c7e648c5aacb78805c8ab00c929b914ee2e07500c995ef44a376b7800d71361c070f6e9f00d356f355ec68a2c00d5996fb3d13023f00d1eba5a93c0073d00d50c3dd734aedda00d1228a9ae529c8500d3234b8f4c85e9700cf02a78520a1df200cf954307a8205fe00c9d8293c9a0eec900c735baec7ed44c100bf6b9a4bcafebbb⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨561,88833,0xcd629e6b38efa8500cd6bc7ce09491e60000000000000000000cb012e517c891c600cb2538bf47192870000000000000000000c33bee45c436e2d00c5723f298fd7c0200d5311f8ed772dcd00cfe651f459658eb00d3ae5915e0425a200cf4bc0a0e37a0fc00d30ab22544c2b3700cd722554e3db13b00d114260b2ddcc0f00cb3d30a7d650c5300cd7fee562c3880000c712195ee54718100c510f64d25bbfd000bb9121d76bc96b60000000000000000000cd63fc4e329811e00cd6d28ec8853c280000000000000000000cb025ad6c3648f000cb2670f8be52eed0000000000000000000c33fd3c6360c9c500c5744c0d428609800d38fbb9fbc4b17f00cfe800ed75e32bf00d31b82ad6a833a100cf4cee0020f88e900d160d5ac1d2c57f00cd7388a72bbd09c00cf6fe91228388a500cb3e704e93b37f300cd02675e2209c9b00c71341b154e809600c36fe78efa3dda100bb904a46f0eefea⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨604,91066,0xc9bfc810bf59e48000000000000000000000000000000000000c74f4f5d9ba8547000000000000000000000000000000000000bffe4ef6cbc033e00d1920c01260199500cd3d313c424907d00d114a2f199a53a900cba5f24e1cf3fda00cf4df2709f5686400c9c90204e8ede7c00cd50a3343b88bda00c77644e11dee03600c9c1928cf74e0ac00c30638dbed9adfc00c1318364a37595e00b788a6336be4643000000000000000000000000000000000000c9c23b177fa857e000000000000000000000000000000000000c75141ce02b28a8000000000000000000000000000000000000c1015fb4c5180f200d107d161870283d00cd3edaef7c3fcc600cf6d26e7b7c8cc500cba82e8b2a69e3200cdba827de9974a400c9cb7bd7910544600cbc111df0a1e18000c7784f027aad81500c92ed536aeb856900c30792b9f71ebda00bf9ebe6f65437ed00b77c5124b977faa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨649,92604,0xcd49fec5aed829700c98c49c6c439ae900cbc057e09303dd900c9020e89a833efc00cb086a7ab8813de00c70d86c412ac88a00c9005da5a94623400c394d2222d5301d00c5383d00d83e8af00bd8f8dad2548ce100bb9c8f42b013fa800b3275b93e924961⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨471,94504,0xc3124ab04520b0700c31bd4486ad575900c32217da299fab100bf3926d064dba3700bf726553158225300bf930343c3c9c0b48b713f82bee410d000b95fbef82ecf83f00b9db6e39918d78100cb2cc040cb0b42500c5d35bbac140b8f00c98c1fe8afa3af600c527882273938b300c7bf268f83932e400c3265c5a6d876fb00c5933cf03e885f400bfa7b5d65a5586300c1a614132d9501e00bb1390334a7b85b00b912ba38b7dc5a900af8b8a32d9f061b00c3177c0a535716800c32105a2790bdba00c327493437d611300bf42012dd84157e00bf7b3fb088e7d9900bf9bdda1372f75448b7418ee78afcddc00b96e767b49ed77600b9ea25bcacab6b900cd6cd094984b80500c5da8076a05354100cbe08114b84d85800c52c2d13456077f00cb0f331f22c910200c32b8db47bbdd5d00c7e922034b5a5be00bfb09033cdbb3aa00c3fffc89e362a7500bb1aebf4d80a7f700bb4d3f739cc682a00afad28942977978⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨827,96103,0xbf2be6cfa2ac5fc00bf35e20dcf7e5200000000000000000000bb646f77b48e5a000bba3ba23abdedda0000000000000000000b39cdb2e9517db500b5c1d0cee6c869a00c750c3ca2e7e9d200c303d5402ca532400c5b46452a7844a900c1432c870877b2d00c3e5958a482442100bf3cd7d0671385b00c1b87f5a91629b300bbcdfcd7406b21900bdfdc095e09b02700b747d630d21138c00b547ba715786df200abd4120e26b871b0000000000000000000bf3835203650f8b00bf424f1c1fe78390000000000000000000bb79ed7209125eb00bbb9edd0116462e0000000000000000000b50b2f031430ada00b5f144b9042bd0700c9987ffed7b605500c30c4d6bcf3ef9d00c908aca8b16198800c14e5232adf21bc00c726828672691d800bf4959d050ecc7c00c50b2a1daa1552300bbe4a3cfce8d09b00c1352b01e6cd83c00b760f340bbec58e00b78d89e04c33d1d00ad249fee814c43e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨930,96632,0xbb50cccfa55723e000000000000000000000000000000000000b7b82ef86f0d0ee000000000000000000000000000000000000b14a34424bd1a9100c36ff624ce092f100bf1b3e7d85a033800c1db08cb2084d6300bd5f63e17f4765500c1087d139cd64b700bb597d70fafcece00bde518d65cabecb00b7f7c1b6ede3db800bb21abebb5849b700b341dcf3f1667b700b1746c33e3deea500a7cd1714cafa6f1000000000000000000000000000000000000bb67bf8d04150fb000000000000000000000000000000000000b7e239f4b2464c1000000000000000000000000000000000000b1b37b29a44275100c5be578b550c94100bf2a737e862cdcf00c5201c8152a511200bd73b59fb50f8cc00c340d3f83256d1500bb70ae068a45f2b00c12636e4630cb6000b911b386a34723200bd5f6012c30702800b374b9352702ec200b3c3c0e05180fe200a937f99032abfe1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1102,96725,0xc1e5d1042615ef100bb4cf9970839d6600c13935fa6c9b29000b99f596d42af59600bf5b97924c4436d00b79b961919e422400bd3a48ccd3b300900b5279f5346c131300b964508e3e340fc00af57cdc82e8e91c00afbba01c767a8ea00a520f18bb1c1134⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨630,115295,0xb57e3d00516371100b58d091dbbb79e600b596c10aaa926ed00b173cb824bd03ce00b1b6dbbfd83ed7900b1dd11fa83365fc48a939ccd2d73114000ab7dadb6a11c33500ad023d51dd9cc8f00bf9bc8a383d4b5a00b9ed7126f4f198800bdbd4425a36465b00b7ff01412d8bdf500bb9a8b3f0f0b07e00b59d600c74ea05c00b932dc57be09c8e00b1f5516e301db4900b51a3b1efa1321e00ad2b7d31de76b2500ab52e9b146c131400a1630c4ea9098e7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,112795,0xb195d94627950cb00b1a4553da9b355c0000000000000000000ada8baa621681b700adf345be0e525e20000000000000000000a5b5ae1d24f20b700a7d98849bcad8cf00bb9715d236c28cc00b5e5270c7a68b6300b9c200d1064393a00b5013eb8fb2185300b7ab5735b8e242b00b1ae72e510465d000b54f486b78de4f100af128430bfec54c00b158629d7380f9000a95cc987d19997400a778438927214d2009d8fa16763485bf⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,111208,0xadc4d0b2e078184000000000000000000000000000000000000ab05415d00aa2ba000000000000000000000000000000000000a34faaf5c03f73800b7a5ca4cee59e1f00b1f63e551f10d3000b5d9a94b5c61b1000b10f1acb2c80c3500b3cb9f944a15c9500add0f68d406af2800b171d57ff4e5e9e00ab2ad172398ebc000ad85eb637dc8c9600a54c246b004b88b00a3a3e38e2188c8400997e0cdd1139156⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,110512,0xb3c69a0690b9eb400af0d5fad4baf19800b3009f3ef81d92500ad2444f3fe163f000aff317d6ad67bf400a9f444764b8528900ad8bd45e9661f7600a73087d63ffc95900a9876289a5751d5009ffea60d8574aac009f9ab713c8e9aab00953b1ef819af4d1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨289,111275,0xa5e3970f0e589d300a5f54ae596749b100a70075a3a30d93a00a1d258f6ea72b3900a3143c7cd84ebd600a32cc5d0c8dbcd348995a8e03db848d0009bc064077cd38db009d2f3b9a2fe887400aff0a67178af5ce00ab232038a1c484e00af1569e4412cf1900a937906d8c6bd4900ad081a8207caf7200a7046b889bc8acf00a991855b91d2cb400a33c57b893c9a2000a5658d186805b77009d5f9ab9f1a0876009b87e58e7e963100091a32e8a9fec017⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,112193,0xa303125ad76e44000a30c0a3319ef31600000000000000000009f071abed4bef03009f36862912ffbdb00000000000000000009708a7021e83c9800991c709a6cd9d0600ad09e2b441961cc00a7347c41464223a00ab26ff8099a157f00a5482f420e937d200a9186b58d52cc0c00a3124c4a9c5f91f00a5b31d9bf020d76009f5631697c8ae8a00a1af8988ec93f7100999fe0f96c89a790097de8c64b06d56c008df2aec7524b314⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,112305,0x9f2037afedd216f0000000000000000000000000000000000009b431b9edbfc3af00000000000000000000000000000000000093a0bd7bf123d2300a91d0241f2f862700a348985c34f3f6800a73c88161e7430200a15e8b78c208c7600a52eead3194f23a009f27dc98a25a82700a1dda097a6039a8009b7289a76255624009dea0d5a0e15d04009594f0e962020200095115f881db0c7d0089e7ed39432a2e0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112315,0xa5358f478ecdf45009f629e77edef15d00a357accaefd0dd9009d7a2721fa5d08400a1482c6e6035cba009b3d80fe022ed1e009dfe59ea720f41400977aa13ee796cf90099f0a55c289b5590091404c6bb17a321009103bcb7a2dba9b00858017efd823ff8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112974,0x972d4b8f0d1a22d0097380d223c3b5de00973f3abb30d7a9b00931f168abc62ab7009352ba8d5ba97e500936fec18dfa966200892fc20657992fd008d047b8b2fbd4d0008d60f12156a67c600a1489c684c67bda009b76ec88d07d529009f68e78b54700e600998a3c0b27a8ebb009d51b3e96016b99009743fba55488cc00099f813f0b1b1c0300938244db58e0f700095b8a558d48517b008d9b9574ea59772008b126fd2c509902007bf39c7f9479444⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113635,0x933012e8ad5bdef00933afa0adf82e7800000000000000000008f266ffc949a981008f5f858ce7ae3b8000000000000000000083e04f872809e71008906c651655313d009d4adb77d934b18009778110a9ea0e97009b6973019c6f43e0095899ec8d42c21c00995198dba2ffd670093427bddbd564360095ffa6b94f15ab4008f850c8e30b30a20091e2e8b1d000f0e0089a1669df831cc200818c5f4efb947190073a173fb6d9c2bc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113744,0x8f3904ca79f79dc0000000000000000000000000000000000008b418e2177dbac30000000000000000000000000000000000007fdb0166c7ca83f00994aa53bae13750009377a77e45e858a0097690f7313e593d0091893871aa340160095517d8cd6d09fa008f41e7bf96978440091ffc20ff048fc6008b794d5b4d21150008dde54000d1dfc4008531dd4054d4eb50077a4247de3bdda500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114149,0x9548a3cf3387517008f74cec3287899b009364c0e7396489c008d831e86491eb530091488a16766fc2f008b34fe842fcae63008ddd962677fb5c20087431c29b8c445d008983386eca1bcb1007d14057b5fa362e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116046,0x85e0c99de8307f90085fd5c5071eceb4008706c4f5b6db678008137120d137b3be0081a5289386d1a5d0081db5b5ca15bba50073551046f98fc470077a111cc981d36600791d7a811d7bd1800913d2831277c7da008b653bbf046d3fa008f503e0611f7583008967cdb130776f6008d26a74200ec1d800870c47f678526f80089818ce33fad9220081fd98c86e632ba0083b2154e2c440e100794af79a1b0d5ea0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118873,0x8191b86609483b80081a91d3c807e99100000000000000000007bcd9f8eea65e56007d4ac08fc21f67d00000000000000000006f00e74f12c79fb0073ae11ae6af7a7a008d1e465bdda447a00873f14ca0e8cc7b008b2757c9d733324008537766b87658830087f2b706551e3bc0081b899e15bb720500853afd4d3fe3293007d8842a4589985e007f7b7878f5996940075554874c7812eb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121291,0x7d4d9c6aee9abb70000000000000000000000000000000000007798d6aafdb15e70000000000000000000000000000000000006b08e931bbbed010087e8101e3b7556d00830d96e5b5e0bd00085ecc2cda5339e4008100e333032d09f008394d72666fdc72007d5e0cfbd06d434007ff311c55cc4b3000792101a4e8a6379007b3f21a1b99994200710111a00ee6aa70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123306,0x838df3d0238f037007db46915353242200818a67dd72be300007b9709774fb1978007f3b5755727d67600790a308d9cf2b92007b74afb9b648d18007372998d80660420075d05dc5f4cd64400673cb1e61a6a8650000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 610768606006719522384443680430230460156343854725440647189059903

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
