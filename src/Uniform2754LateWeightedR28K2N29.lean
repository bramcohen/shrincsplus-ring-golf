import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,28⟩
def factors := Factors.ofNum 5476 10506 6188

private def p28 : Recipe := ⟨0,65537,0xd19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨612,65538,0xd7d4bf28c60c5dd00d7d634c9aac736200d7d72a2d1fe292300d903f76e1762ac000d909cc7c9a7db1d00d90d1f35c6bcc9d00d726f840b20598900d78510a4e6ae0cb00d7b822a552d473200db36b9d486afcc100d72baa9bb56796100db8e6ac1172f99600d77eafbe177e17b00dbf226322d5020c00d7d7d15b99a565400dd296f9c60aabd500d90f3b0c7004e2e00dd3bef3e4be6fad00d7d7640b2a564d800dba017762f95c3e00cfaad4923c81b9e00d7d699fe27835bb00d7d80f9f0c3e34000d7d90502815990100d9051be3e63437f00d90af0f2694f3dc00d90e43ab958e55c00d7298a9341f851f00d787a2f776a0c6100d7bab4f7e2c72c900d9b385e2c3e35f900d72cbf61cadddbe00db1777037a1884a00d7801f5bca6a5ca00db5dce71e97676500d7d9ac30fb1c63200dba2284965d261c00d9105f823ed66ed00dbb9cc5c4eb595600d7d9f65dba4906f00db0ce4b4c6c61a200cfd02bd01538f41⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨775,65538,0xd7bbdf169f3f80a00d7beb8770e2ff020000000000000000000d74fe5cadb386c000d75c4383503a4660000000000000000000d32778ea73bd3b000d3dac1771ad522200dd082d9a8a6aab200d7dd9e6fd377ada00dd0df7bf826c32d00d7e2e4399fad5dd00dd04a655de933d000d7c0aaf2e7207ef00dbc68d196f0c41300d76437b991c821300db2d93816cb618f00d52edc15d53b2f000d3d92a24835fefb00cb84d0e8382851c0000000000000000000d7bfe79f08a36be00d7c2c3be37ed0750000000000000000000d7538268905bf0200d75febda31f5ef50000000000000000000d3301ae1ab71f0400d3e42e349997f4d00db77653c620160900d7e16664d765d5600db8074ae54a6ebe00d7e6eaaed95ab4300db740d430600dbc00d7c4b818d87e41500db457ce7f7e5e9100d767e780e3859d000d9afba2f65f5d5500d533d081576a0a000d3420d8774219b500cb547b16cbd04af⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨405,72284,0xd5e8c1e2d9f6200000000000000000000000000000000000000d51b3558ab0eb95000000000000000000000000000000000000cf98762280e6ea800dbb87b94c358f4000d77bc3e67cce1d600db82a9dfe86318a00d746f739357171e00db36e5cc3bdc30e00d5ecd1e086f56ef00d9b0a09ee2dc8a800d528310d1ba858000d7a6892966f5a4200d14d3890cb0e15600cfcaabe13a14a1a00c7113f161a61d3f000000000000000000000000000000000000d5efeb73a369271000000000000000000000000000000000000d51fac18ad6f223000000000000000000000000000000000000cf9c7c013478c3600db3be9945da0a1200d780b9a3dde2f4b00db16571ecce3c8700d74b71a246f9afb00d9c12386384378400d5f4041f1fc1d5f00d93a1b5b9f8b6b400d52cc3875c82b2700d733bd87d8dfbce00d1507e314f3ff8200cf3fc98e4e198f200c7067cae3485930⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨515,79691,0xd9593f176384dbf00d5942106dd0003800d9122465dfa179100d537267f0c790d100d785b39c201bed100d3940700c9480bf00d5d3411a8eee42500d18e88c1a3251b800d36ff2805c18bfc00cd249ef2d3b26a500cb090600f23e99700c1a11d4c118da59⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,85528,0xcffc2889a121bd600d1053a46cb42a0b00d109ec2c5bb7b4f00cd5f7ea35fa27d800cd97d992a07e6f500cdb7f5d7e02135538c52c7f39ef1719c00c7db2cb4204117600c9482b90fe9437500d795ec7836d3cfd00d3486eb7c54129200d72901eaed644c400d1d139bfa5ff24800d57d2f9e19136f800d10d1f0478f653800d38f7859a4e75ee00cdcc5621d527a2200d100b254a25df2300c97f9b8f06f043500c73607c7a48024300bdcfa67ff3e6f6e00cffdab5ecdb524200d105fbb1618c54000d10aad96f20168500cd6109553fbb0aa00cd9964448096fc800cdb98089c039c2738c5376ed8ca07a5600c7deacee56abe7900c949ebae19c99f700d7268a8a01d6e5500d3493a14e46108000d5b17d31b21cc1000d1d2651cc592a4000d5178cdfea4899d00d10de06f0f4006f00d327bb6ca7d8c3a00cdcde0d3b5402f500cf83e064793aef800c9815bac2225ab600c5cc49caca531cd00bdd4b4d1a7d9db1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨667,89783,0xcd391f118724bcb00cd41b956ff156910000000000000000000c9ad411ebce47d900c9ef06ebbfc62d40000000000000000000c1b58df1afa5d3c00c51d34a90826dad00d51a555d4eddc0a00cfc01bca155262b00d38924d7457144d00cf2d3b9f46882d000d1ddf642a246db100cd47b4615fa576300cfe08d3c428065900cb0d6a27f5bf9f100cd3cdfd9d5ea40400c5b032118b228b900c3645a7c1c5c34400bb02beaca401e400000000000000000000cd3b0973034901f00cd43a83180a4c450000000000000000000c9b0b53bc28d70f00c9f29aad58c91620000000000000000000c1c41c63e4ecd2100c520c33aa1bcf4a00d39b219cbfdc1a700cfc26b074e8a3fe00d31ff8a614783f900cf2edb999ed750500d15fa49c903708600cd49a647f99732b00cf6445b90e28e1600cb0f3e12ed1bb1a00cbdbab3b9a2a19e00c5b4151c58afd3700c30b2089d775d5000bb0518f6122cdb8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨708,92161,0xc97a2811f764aea000000000000000000000000000000000000c70d5edb7e55c1f000000000000000000000000000000000000bf59587e15655e400d16443790dcb9e700cd17b927e74fc3d00cfe3761ee6e777400cb6e3f3d093967900cf1dfc76fba6d1200c98281cd9e0b5b400cd1835a0c3956a800c72fe667ddd55e100c965438587bd4d300c187a9f4944defd00bf870dfdbdc0aab00b5d34a1b16b50d2000000000000000000000000000000000000c97db9f28e3dd3f000000000000000000000000000000000000c7108031c44fcd3000000000000000000000000000000000000bf649520a110a2400d103dff137be51e00cd1a0298a8d904b00cf62cc7b2b7944000cb716127e5b934a00cda57bf6b777b0300c9861d2ee25875c00cb9fefca65ed5fb00c7332997316504000c90c2c57bc1a84900c18de025dd2ca1d00bf269d323b872fd00b5daa873245d835⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,93734,0xcd370fb1eacaf0200c94fe973e165b1800cba0d99fd88a96d00c7aedae2162b69d00c9e20c29b1def5300c5b6f662a23dd4f00c7c66210b76574700c33be8c5a21d6d100c5074c5d7639bd600bd0f6198881614300bb125e6ae6eaa8400b14703b8d23ba90⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,95620,0xc1a9f6e209b96e700c1b97f5e954044d00c1c3b303169bd2600bdcad427922cb5300bf1215fd657676700bf2b8a044b9911838b54c2bcde378dc800b7cc8c2101f382800b93a481ba66a84900c9eb34ad55ac8c100c57bd20c71a863d00c93f160a7568e5600c3d8e1f2809ac0c00c760ef37fe729f600c1caa64e823fe2f00c53473cfee2fbd000bf3bb0da9459f4400c12d0b9ba83d98600b96db1fc52f3efe00b7389831bcec78800ada83e345374ed600c1b0f8142336afa00c1c08090aebd86200c1cab435301913a00bdd66e33df26cdc00bf17e3038bf382b00bf31570a72161da38b5825de2e84f12e00b7dddb095e54ba100b942ef8fd49b20500cd3452a08cb6be300c580ba50e17e53500cb90924b61248ee00c3df3a9c596b93500c9bb104eeb0d25200c1d1a7809bbd24300c78338e327a32de00bf417de0bad700800c379ec72885453200b976597081248ba00b9886c0f708b5ba00adc365bd4fea085⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨854,97295,0xbdbc57468c6968200bdcc1df635648040000000000000000000b9ed99a2f8c1eb600bb26fdd9902cdaa0000000000000000000b1ddfb1b864de5800b51b6fc938a784800c707849a9d5d72b00c1948dbfc1fe0ed00c55088010554fdc00bfeec67dfa9754a00c36e4d98ce88f0e00bdd7201656d48c700c1415297946e67a00bb473598ff7019c00bd5c86c3410e9f200b5a5a12b31384fe00b365a79a4903d6f00a9ee148b9c136c50000000000000000000bdcc212e7866b2e00bddc1155d0a4b6a0000000000000000000bb03fa9343e6b9f00bb34a2a971f27760000000000000000038b3409feb3af93ad00b535c5f8211897b00c94ad017994d2fd00c19fc9137dc937f00c7a678bc481192100bffd67396f0b3b700c5cbd8a9b44729800bde72fb6572856e00c393610f09f619500bb5525f530d1b4200bfb587ad5dcbbb100b5c198fc1ff8e2500b5c0fd474f6932000ab2d42ec51f7dad⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨983,97938,0xb9dbe7c86d6eaa0000000000000000000000000000000000000b723df87535a285000000000000000000000000000000000000af73da69e35465600c313349fa7aed9f00bda55065231798e00c15db662ab837d700bd009f1c8a83fcb00bf7c5b326717b8000b9e92c42afd362100bd5111b15c3f2ab00b753071952479e100b97bfa1b507261800b1896c7f011021900af89d244bd587a900a5ce602700d6276000000000000000000000000000000000000b9f7d386c0743db000000000000000000000000000000000000b73c46416a9741e000000000000000000000000000000000000aff25da274a64cd00c5597c2fed2120e00bdb89f5a79c768600c3b704d61e1031b00bd0d54695cd4b2f00c1dd7cfc662b66800bb02b41401f26ff00bfa72596072dcc200b76c6eef78a30b300bbdd031a0a1d97200b1c00959b11c36a00b1ee64570b32f2e00a72fcf79598d380⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1214,98106,0xc166899fc5f369900b9d2e84f4bb889d00bfc6b992f52ac7900b91d83246cb61db00bdec912c4b5e57100b71194403ddf7bd00bbae2b07227187700b372aa906ec87b800b7cc0710f7578ba00ad7c78f37ba666500adcbe2fe802aa7800a304071f98f921c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨707,121699,0xb5147ad235bcfa400b5200bcd3a37d0200b527a47d2ecb0da00afe2ea41372d18100b1204c7d44b7f2a00b13afd00f783a8138a73841a06d93b3b00a9a9da6c96d900c00ab23a7f68b4a3f300bf6bca0ab60bcbb00b99c39befe5bdde00bd73b5f06f0ed3300b791f0deda7ffc700bb404fa86b64d7700b52cd16435ca44900b7b9e0120726aa500b14becac252591800b36aa17e2aeaf3700ab53d6d6a154fce00a9447065ef2069c009f35448a02c7ad3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,118290,0xb1133cceeab656c00b11e0b24e9797a00000000000000000000ad02db24bf2ab5b00ad3575df06ef2680000000000000000000a3a3863ff06d21000a5fb3485ab4e5d600bb4c0b185e3b1a600b576af9544d8b8500b95d001783787b000b378831184c2afe00b737e340aebf22f00b125996b3fd328d00b3c751e3262b69f00ad5749f17702f6200afa6cb9fb486e0800a77e91df153eb1b00a5593272143b0ae009b52ce06e1a86ae⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,116204,0xad21a732e3a9e04000000000000000000000000000000000000a92f5c8b7481931000000000000000000000000000000000000a13874cfb09fcf300b73ff7dbef9604600b169676e48805be00b556ed77bbde05b00af733a42199a81700b33aa4083b89bfd00ad2a48354a0537500afd9ea3c0d6ae4100a960dc99c0c47aa00abc90f44a14a54300a357cc5385a8f5900a171783dd78b6f7009730205b68822e8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨347,115186,0xb342c3540c5b60000ad6b378688e474d00b15cb41574b82b400ab78103a025f45700af41ae7ad7bc1b200a92e99695979e7f00abdeeefb3339d8200a551e26260871dd00a7b11b5be736eee009dcdebd4a4cd251009d50f15df0b8dc900919ba8e81ee272e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,115829,0xa511d12cc4a098600a51c865ed359c5900a5238eb59086900009fdcbb27a2bd16900a11e24fc8ac4beb00a1395e46c9b519e38970684ef46e082b0099807d73b3f24f3009b07bd925e15f2000af4b73a51c39e3600a9710cb70abc7c500ad62ad683d77cff00a7792c9f9dc7a6900ab404ea837002c000a52859449cf029f00a7c72bca39c7f2500a14aa4bcf141a2d00a368cefff6eefad009b337f10d0ac861009917373c8fd941e008f0fb5cbb21bc40⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,116794,0xa1136807907d8a000a11dd2c1c64994c00000000000000000009bf329e18c0d53f009d2c9056b5bd8c90000000000000000000937da611136f7620095cff48e620b42300ab4e208b4c88f8000a5700479801294000a962fadeba0888000a375b42fd4b708e00a73fcd2c2d7db0900a125197cfd432b200a3cf3dbeca3f269009d4eaa8d40f292f009f9bb3087788daf00975ce25e70e799c0095486311fdcd957008b3615f58d88a45⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨280,117011,0x9d1fa5c8a3dba7a000000000000000000000000000000000000992146cf67d5f520000000000000000000000000000000000009121dcf481b0d1400a7508e4e54c333c00a1702e53f9a7d3400a5658fa4bcc145c009f767d3f2784f3a00a343e977e605a61009d281fe7bbe60a2009fdcb0355ee36bc009952937ca6bac7f009bba4c47b94b10e00933d005152b2b5a0091646064c07096900871a944190cdf21⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117108,0xa356e0ebf629209009d7476b16a8826800a16be4c9bcf44a8009b7a6f1d4c1db13009f48bbf65f888440099296c9e3ce1101009bdcd80d2311b5f0095416052985d6420097a303fe1469cbf008dafbbb8a5eac50008d3b5e5b015608400817c38dc97c1a98⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117863,0x950e3292525fed000951846013ef85b100951eff6393c4e64008fd88272eaa6a6c0091181633dd1e477009130dda7469dc8500871f0b642bec34f00898845040037f3e008b0272bbba10f1d009f5b283e96f841c009978186ebbfa1bd009d6cdb01c56e427009779392a3b3be4c009b438ef30cc0a6c0095237357ebe497a0097c335a857fe72300914070342fa3b1800936326dc97f2b91008b29f85be827d3e008904b538c057d70007f06aa282dbd1da⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118291,0x91104e642b234df00911a4010b408a6100000000000000000008bf50b6a8b47f48008d2a689d19653d800000000000000000008392fbbf17dc1810085e683a1dcbb093009b56148071a59ef009572045a090712a009966f2aaa92ebe00093731b566b1d79f00974014b5eec4cdf0091211ab1637a9ab0093cbffddbcb3647008d49e7da962a01a008f9a653e65e190a00875f31fbc471b5a00853d251fe538b61007b37bcedb399f62⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117767,0x8d18a2ab5144ef9000000000000000000000000000000000000891bb15436988960000000000000000000000000000000000007ff6737ec69542300974eaa89de3849700916a20ff7455f9200956105338f539e5008f6dcdd1329ff8100933e484cb1b35d9008d20aa813e95204008fd3249a2b309bb00894aa055255dbd1008bb2775906a27b80083357b2e990ae5e007fb7e3498ee2d68006ff5f28bc821a17⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117344,0x93465877fff9da2008d613b58fa2f46b00915913e7495a2c2008b65929024eddaa008f36d02a9a35c1f0089184951f2b90e1008bc0a66f894772100852b53011a4ec2c0087818f917ba266a007d2ba80859438810075a338e591f6f67006774d6c085bb070⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118210,0x83cb52c477491c10083e53de064695c20083f3eab262e0810007f5413533418419007fba0f30d6fb4ea007fec4495259c2b2007375ba92d69a2800077c5a5b3ea41e600079365b1bc841dfb008f3bd736c08aa40008954c4be94a5df0008d49cdc7a9413a700875312346f227c4008b20000aaf0778f0083fdea84989bb8f008784430421756e5008105fe5e4091fe800830e2c89f5f23d4007967bd581e0ee4e006b8992d2baa068f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119734,0x7fa2c8a87ee19bd007fb89c226f5a51000000000000000000007b327a146811bbb007b936686de75a8900000000000000000006f1982251f593d80073d3c9723831e35008b2636e4d6d510b00853bad05c29ca3600892f095e7af9e2c008335630acd539ef0087048da9d506f05007fc712142edc5a100835ed77c9b5547b007bcf1f644941d64007f0da6e018582f000757305f9eb3886c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120684,0x7b8516fb7017e53000000000000000000000000000000000000773bb13baab63950000000000000000000000000000000000006b22485b785151e00870b20a64b4c29700811da08620778ff008511197515c731a007f15dcd1ff3cba80081d2b14a7085f3c007b9535c1a738ecd007f3af88183233cb0077921759637e9c70079fc640265c77a90071179d3f71d562a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121353,0x81dddfe13a5aef9007bfdbb615153e74007fe555aa9a5921d0079ebff72e554706007d99db9d4dd500f00775f9d427e8b74f007b0ce37643bac380073377ca6004aba90075905018ad3b4ae00675b06b7962652b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7881313544420725588914020250151872283333943299946286219333976

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
