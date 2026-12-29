import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K1N20

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,20,35⟩
def factors := Factors.ofNum 5703 11305 6443

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5630d1be24febd00d5630d1be24febd00d5630d1be24febd00d7630d1be24febd00d7630d1be24febd00d7630d1be24febd00d9630d1be24febd00d9630d1be24febd00d9630d1be24febd00d1bbd062dae3e6c00d1630d1be24febd00d3bbd062dae3e6c00d3630d1be24febd00d5bbd062dae3e6c00d5630d1be24febd00d7bbd062dae3e6c00d7630d1be24febd00d9bbd062dae3e6c00d9630d1be24febd00dbbbd062dae3e6c00d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨1083,65538,0xd5b8db25277feed00d5b97b11a7312380000000000000000000d71c8273b42ee6400d71ed50c0732f7a0000000000000000000d734e66151267b400d7492646191f1be00d900c9bfa4b93fb00d3f344bca06b23300d956c10030e132a00d54d54b992f42a700d9c8ca8c816b3ef00d5b9eb816dc33e300db2f1e560b0b53000d72057daa606fd600db889ceb2967c1d00d75557ddc2ac7cb00db918314902db8200cf0f7c49d3986630000000000000000000d92ec8af646d73300d92f37086fb914f0000000000000000000d986a3193c308f100d989d7a481808420000000000000000000d9a77c75f30ee3500d9c36e426324f6d00d7829de3d2527db00d7571959934306f00d902004f7f1d7de00d7ca02c6b80539900d957b0b7d6dc3f200d92f849d4fd8bcf00d9c77f19dba63b900d98bed70349f8b900db24e7ddd95c59500d9d44212769899100db160597cf1827c00d137d61ec149d47⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨1229,65538,0xd70ab8a4e374d51000000000000000000000000000000000000d5ccb1ec8e276c1000000000000000000000000000000000000d35e9d18b14b4dd00db0ea475eec7b5c00d5f12b1b1a67a2400db24754af519ee900d70aa56979ed0cf00db2e2a13cd3ec0e00d70b815139b92f400db1db42db1e0fd300d5d4380781929ad00d99f4455fb792d000d3b01a22e9ebe3300d31148f2ef07b1300c97ae7a87a2ed86000000000000000000000000000000000000d96e5a37e7472ce000000000000000000000000000000000000d93c2f43be47ecd000000000000000000000000000000000000d5dea7860d96e5200d99c7b0bcf5934b00d955a83805754a000d9be6942155489500d96e6289615514700d9ce168f2f7f0b900d96f6f25fab3b0800d9b63f7c6787ec300d94160482ee58db00d93e49eea9bc69500d7278dee284620300d18b15b430b278500cbfa51eba405fcb⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨553,70010,0xd9920073ef4d05100d93904ccf4b646900d96e03dbd59ca8000d916e29162eac0600d93254d506fda3700d7b5db08158c14800d7bc694b41f087200d7117fb8a9fd8c700d5bf90568d6c32a00d3360fdb7b2343500cd328c5c38628bc00c737b5348fe60e6⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨620,78393,0xd5590c63506a17800d560cb9e28f411700d565e2257ea50e500d323b0cbd7d45c900d34a5d74519aa8700d36066b6db9044426c9ac5160c554dfc00cdcc061051574d700cf45fe63fd4c2cc00dba204a3fa3219a00d75db6d07ba2bba00db4f8fac1b87bd600d71183f9d2d754300d9e2650073761c000d569598cee3c61500d922d97c71c222000d36e62749e9831600d5ce57e27a4937300cf80bc4440cd96d00cba8187b9c7b46c00c34e42b8b88a4bd00d559fa0ec553a4100d561b9499ddd9e000d566cfd0f38e9ae00d324d2b5a5ce13d00d34b7f5e1f945fc00d36188a0a989fb826c9c3c959ed0cccc00cdcf871b49499ec00cf47bee9794555700db4468d803dc27600d75e769bd9eb6d100db05a96e270a87800d71223b071cc56400d979c16b608537100d56a47386325ede00d7cad23119efa0100d36f845e6c91e8b00d570f572a97280600cf827cc9bcc6bf800cb4387262c7b4b500c351e94f2176838⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨852,84436,0xd1e4322c17b762300d1ef216ea20c5910000000000000000000cf7d3c4b4f4b6b100cfae6b54c0f2b460000000000000000000c7293481f2875df00cb00a29d422da1500d965b1a1090201c00d522e293b1fd45f00d909f0ec27b41f000d3a3d60c1f49a0100d75eb74e04b5dc500d1f6b5c358af84300d58469d96b0c3c300cfcf0bff24262c100d32065b30e4b8eb00cb9849e262d75e900c7e0c50cbf0c94f00bf6159f40427fb60000000000000000000d1e704adfa0f08e00d1f1f96f8480b170000000000000000000cf8039d6a9d7f0c00cfb1801e2f33f460000000000000000000c739152f94bccff00cb0465d8ddced7000d917094fb16482800d5244268a6065b800d7a11c9961585ba00d3a5f52d6bfd4ab00d7141d910dbc4c300d1f99182cf9d19e00d533c8c5d80f04900cfd22f8847025a300d1cd13998624cae00cb9c61aadf8a4de00c77aad4c3087c4000bf65f9cf2d10247⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨902,88265,0xcf3927317b40811000000000000000000000000000000000000cbdffaf8a25b98e000000000000000000000000000000000000c3c9eb21519003200d702b55f232403500d19d747a09852e300d56f5cb9208808400d11c2ac9d78c3fd00d3cab4528757f9a00cf3f23a0a78fc8d00d1dbe36e37b2a4300cd0b57dde2f9db200cf3e4ccdd15aca900c74e358e22d023f00c3f8423c97c60e500bb1f94423b37631000000000000000000000000000000000000cf3c1cabbafc1c8000000000000000000000000000000000000cbe5cdf6df00c87000000000000000000000000000000000000c3e24067b10ba7f00d594e6129aacd3300d1a0ab12fbbf00d00d52117fa26ed73200d11e882d586960000d36a6bb808ec27f00cf421fe363770b800d17a9d1668183ab00cd0e5d2dfd1dbf900cdffb5a9c440fa000c754ceb428e0b0400c391a14d269f43500bb266f1eee1730a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨981,91238,0xd30789809d6b31b00cf0be93c78c717200d16acb25a5301fa00cd6197acd569e1400cfafe9a994fc3c200cb73d0ed86dae8b00cda0737b2b1121700c9103d1d2ed75fe00c9daddfe00ec32f00c165e85d527259300bf56c1b351e14a700b5312cd3e0f8b77⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨860,94424,0xc76211b445e2c7a00c76f39ec6e5a79000c777de12de0638200c36479a899121c500c3b177bcc87e97400c3dd56457e8afbe00b95f6b68fc43bd100bd20983b1e3be0b00bd8f6333a7b523f00cf921066dda6eba00cb388a9f8893e6200cf080326afc767600c989119405f56c100cd25ce9c82e25ba00c77dc1325fe803d00c9fb0da84afe43100c3f92cc4017619a00c5bd8d678517af500bdd33193741808900bb2b6cf3a5b3ead00b18336c4ef400d800c7646a201aff6b900c771925843771ce00c77a367eb322dc300c36858fc4f1732500c3b557107e83ad400c3e13599349011e26b97caa13879883a00bd25445e113120700bd940f569aaa63b00cfaeae007d1e40800cb3a1700e66380f00cf1cd873c4102bd00c98b240ef50d2e400cd3f06df52a920300c780199e3504a7d00cb17270e7cce01f00c3fd0c17b77b2fc00c7007223be2a17d00bdd7ddb6670d48400bb5131f940edc6600b18b7db3fcafa68⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨746,97380,0xc35d886c23c91ec00c36abd716ea86000000000000000000000bf5c384d8350e7a00bfac2893ade21bb0000000000000000000b5e82060768e8a800b95125c3c66801b00cbae019f9d7aa0600c749f529f77d7b500cb115dee376b72000c590ab18abdffbb00c92523ca8eb8f3300c373f55191fe19000c5eebace293376c00bfe1b4d15ac6a4d00c1e0f22e01697eb00bb0247107a8612d00b7594a84d4528e900adaff21001aa86f0000000000000000000c3675a31557dc9100c3749d191bd29690000000000000000000bf6bb887874138f00bfbbf84755f1af50000000000000000026b73eca2ffffb1b600b969911d31c242c00cf9434feade3d8e00c7510369f0c42b600cf00f72f80903ba00c599d41e2eaf7d500cd138d58d390d2700c37dde6ee4445e200c9d10c10f2b2a4700bff1b6f3a017c2b00c5c4172646cbce500bb0eed7af15e29500bb44931044256a800add6a6028660bb3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1354,99095,0xbf5d40dad62a517000000000000000000000000000000000000bb7f2b75a9f12e7000000000000000000000000000000000000b36ccf3fd288bc700c7b12748ac45bef00c349e780af8ba7000c70ed4b97a2934800c189f37191a65f000c51e185aeb9e19400bf6801b1f41b7ce00c1e19df477c124600bbca46d1d43662300bdeadef56a34ba500b5c01e7c936b0c200b35b803a9d5d2ba00a977c10af53f6fe000000000000000000000000000000000000bf6fe6a19a6f258000000000000000000000000000000000000bb9db9e61886d79000000000000000000000000000000000000b3f140eb511d53500cb972a514c0fbfc00c3576f04c4cebe600c9fd29dc52b1c7400c19b77ce195d85400c90cee1cd72329000bf7ad4975d0305700c5c4b89e60e1c9e00bbe9d831d9d4a1400c1cd6b7ce8c978800b5fac7b20b9289f00b746a6d5191428a00a9ee715b19237c9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1759,99962,0xc78e9695686218f00bf56da9b0ce6cfd00c5edfeca2e75eb100bd980040532846900c501e8e07f4f0af00bb73d183f01908500c1a973e0b9a37df00b7c9f27de9572c600bd9c4078c8edc6600b176524a0af818f00b3186c112965f7200a5718d3ddb9026c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1028,129217,0xb985e42a221781300b997a5e42d6349900b9a34f6505b62cf00b527046ed99e45700b565c92225e02b400b5898cdc11ce14626ab0a410da6cb9cb00ad9fa45c506b6ea00af207d12d48cb0800c5495717fdc562f00bf589c0d0cd666f00c33b9065cda878900bd39846c71d1a7f00bff63a0f4de2d5e00b9ab4165e4c4ab600bd390498e57705b00b5a03ec1560ca9a00b7b6c648e865f3000af51db9793a6f4b00ad02855c668dcb000a1a6992461e5215⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨226,125939,0xb5682d3a1ff9ee100b577f78512a15440000000000000000000b122ba3bb802cbb00b1644018127538c0000000000000000000a74f0863c0bfbb900a9d713268577a0800c11a3ad0a66e7fa00bb239ab3139776500bf1571cf0469a1400b910c68b7330c2500bbc93826a7156d800b58305a2c052fe900b92e0c6f9546a2600b190211462d70f000b3e45533749460400ab6dba95897e0ef00a900399086ce820009dbbe9efe1523f7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨274,123776,0xb1608984a2b185e000000000000000000000000000000000000ad3faa9955db2e1000000000000000000000000000000000000a3de1551f9185fd00bbf6e3d263a69b900b704637c768c14000b9f8005629552ce00b3f20a535f89ff600b7aab7671bd216a00b16c7bf934b14f600b523cbfa5cdd93900ad7d7faceba0f3d00afed3588282788000a7328f162654bff00a5038d061c9d168009972e5c0ac10d29⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨316,122595,0xb7d46b9befbb47400b1e3f4cabd72ac900b5d9bebca5e8e2c00afd32add16c27ff00b3941182954cbf800ad571370550c79c00b111ced6fd99f3600a950c6e4ee9cefb00abb360555a2c19c00a15596b9ae2aa25009fb55d4072cecbc00939461bda5f3776⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨234,123148,0xa91dcb626df5faa00a929ef4056d021800a931e868cc688f500a3af8f14332c64200a50766dc7cf01a000a522894f65100fc26993d824959d9e3f009d0dbaffc39a10f009d7778c08b074a500b3bcbef83f110bb00adc72b24559e66600b1bde7c1025d2ab00abb1ffa8624c6d600af7451614bc547d00a93757096378e8400abdfa3b266570f800a533c147099c02b00a74335cfd45d614009db82faa90f65bc009b36fe5a1d175f0009106725a0bc7e35⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨187,124055,0xa50a1e2b903b3f300a5155baf35f089a00000000000000000009f9b48525d2f2bc009ffd6a89c6701bf000000000000000002695b22850fbdee650099352691d9fe5e200af9e1e1d36c1b1900a9a42051723bb3b00ad9c95fb9bb795900a78e56da0d95cee00ab57dd35d397e0400a51d382a07c40bf00a7c3caf42da58c000a11f96e4804cd7b00a357c34fff0c7ee0099df4d79069770100975bcfda6c557c4008d20186c438c7f2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨235,124252,0xa1015092b40d50e0000000000000000000000000000000000009bbb85acc7ea08b000000000000000000000000000000000000933c4f848b5ec2100ab80d6cce0dbef000a5846b4b177ed6300a97f71fbc74c10900a370dc4e49f84aa00a7413def3708c8400a109f8f7266daaf00a3acf565d9c5178009d0b733fa4a9498009f597640b3032a4009594f60388d28230093646f0d40b52020087e7bd1d35991f5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨280,124351,0xa7691f731bf9da000a16a530d864410200a5677320c1a49ed009f57b67e3f0617000a32c5559a4dd292009bec72931976276009f8b74e10789bfc0097cf7f9cc6953bf009b2f0fca31e0ad1008fc76b2f89e125c008f2d1160195d37200830c8d792a1cd45⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨199,125436,0x97938153399c47f0097a4ee52ff2703d0097b0602e4a87ca1009328233d87aec2f009369ade19e9edc000938f061f3e78c222687af610dedf3bb0008b6981045e3b93d008bf67b67ed5692900a353aa525c4bee8009d514273d77419800a14df384da4132c009b3af24d6583f6f009f10794167bdfa70097b82c45c3a63f7009b55a80de7618dd0093a6b8b53f0c17a0095c074ad53c6009008d2661831d8d4f60089ad3c335b578e9007f5f259f89072ed⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨154,126390,0x93749b212c2175400938495b19bc7e9a00000000000000000008f197ab26471cf9008f5cf12282ff48c00000000000000000268528bdb32b160ad00879ffc528df405b009f37e59d72ba15300993335bc682a04b009d30d787b9ecd8700971d8903740e2a70099f1908b05d4c4a00938fc3471b2943200973fc7460046026008f8a273fb29c4760091dc2305c16cf1300894198ea6cf77d20085e1077a590e91f007b839f776754763⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨201,126411,0x8f669c112752c8c0000000000000000000000000000000000008b2f41c88f3dd7500000000000000000000000000000000000081b13bb93aec546009b1e56c4275b671009518fc7daec5e7000991860d8f778ce9009306213238451be0095cd4013d189f61008f72d3d40b9960f00932e55991d099b6008b6e02eeaf9f1e3008dde54307970a3200851143cde6edbe30081eece31128852b00774b2c610b56fe9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨241,126303,0x970a4278b6968b3009104235df0b0429009504ed12ba9e54f008de5d1ba9de5c7b0091ad192a1a01802008b565687c88a9cf008f161deaef9643900873d4fc825d29270089a488765e1fa1d007f38beb0daceebf007da59adfd4ac11f007175c14824ae072⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨148,127205,0x8718874ccf3ea59008724a47b6e10fb100872c993ff6a8fd60081980e5fe1532710081f1cbbb680d4f100831276d1a1e966726772e760539d6d0e0079f3a96813fb604007b5aa4ad18e90de0091f1bf362fcb4d7008be20d2ffac13f2008fe2a163b90ab230089bbef688134448008d846174e3e2dc600873204e2d49b7d90089e0dcb38b1432c008322b002e222a7000853978d783dd4c8007b95e4ac80584de007932fc660fb33a3006df1c80abbec438⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨110,127965,0x8303a22803d529000830ebdf230ae8de00000000000000000007d864fd39198b6c007de2e394c000b64000000000000000002673a45a41e0455fb0077212aec15a1703008dc7192b94f35180087b60ed7e1379ea008bb770e12943f9e0085924978f2a6a660089627be72a3771000831683566c69d510085c317c03c76058007f107644a9a368800814e2e43afd850b0077bd7e832be0c9200755b1854cef2a4c006b13ec95c062f50⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨161,127797,0x7df57bd1a7f8fb800000000000000000000000000000000000079a69cb72d50c0900000000000000000000000000000000000071343c77b21d4f60089a0ff4295bb51b0083908feb44565ec0087940488d7755ee008171d3d3a47a60500854914552480444007f033ec07159b010081abe6789b45a220079fcef2b9f537dd007d5120ba106400700737d690c5353986007165c6db5c471310065d98c310236cd4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,127529,0x8583b3b11d04681007f73561bd7a09080083786935c851870007d579f45fc03654008132ea80320132f0079e0aceb252d99f007d8b3255791f67e0075bc1df9dac6106007929f7fdcd58728006dbd5fc7080f65d006d2a23d18aaa67f00610f211f6682a82⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,128111,0x7591b0431aced900075a1f8f44a2e1870075acd6ee080b8f900712c3c4622ed127007168cecbe3ce39e00718b0cf43c2b75300670692cec0db3b0006983e4b4be1a325006b023a98fd70bad008169608066db4c3007b5974c7cd57076007f5c1096f8699e400793c1b2b158ff17007d170d8d9daa6560075b4093dbc4803e0079593ab49e6b21e0071a0920ed1be4060073c917fb44c3f9c006b2affe526e7bd30067b5c18b05d12f5005d6f5df34119977⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,128383,0x7171ce2c4a081f40071811807285623a00000000000000000006d1ab9d3f4acc54006d5ae62eed04aca000000000000000000061f07097b6f614000659d597df6bbb86007d46688e9a2f95e0077373d7a4662072007b39fb57b5db11000751cdd8258454800077fa3ebb69d431900718ba7195fc3ec200754282c126f47ec006d852adfab12182006fe1376e031e78c00673c813c313491300631d2d272cc6c1400519c65ad163bd18⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,127954,0x6d5daf0c6ac61db00000000000000000000000000000000000069245774f57498b0000000000000000000000000000000000005df663c65b29d6400792539f24694b72007317a1d1dc35d9b00771b53cb02d9ee7007101874c4f2b20a0073cd1b4b28b240e006d694e98b7e8cb300712b01fa52b5263006960b2a0567f300006bd09a9615ec9840061e438d44f94c0800579497de83c1e840047dacddb7c396bb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,127671,0x750950ba79b53bc006dfa82674346f90007300adc6e0b099c006bd2ba766e36b27006fa0853275b8d7500694448c7586acda006d08681559450fa0065212038e449dc8006778969812ab21c005b24399167a7744004d17f3dcea4c97c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,128786,0x63e3774f84423ae006500b9fb6b16290006509374153e7120005f206be8c425b09005f82ee3ef5d9699005fb36db4b76dce100516915d3585c5b50055b98d9328f50c500572e3cb696ea86f006fdba7f8333bae90069c44e7fb6400ad006dc5a91b23f0ef5006798b50314f04d2006b636eccaca134e00650f001452195fd0067a0d9b4f9e7e2c005fd2113207662e10061bef4117f4062b00575e656ba2f468f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,130630,0x5f92f3d35ceecd6005faaf3f1a01e7b1000000000000000000059c0fbf6e060cad005b3ac3573d9fe4200000000000000000004d0ffc16d44c8b30051c750d0d55205a006b9952ebdeff65d006582cc2a19a3684006980668c716ac110063577bce28453e700672783e64bded99005fbad4a6ba6bff2006357ea7fb430f06005b7255716c99963005d946e7f49b55f4005369514d69f34340000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,132009,0x5b5465e3c50d15f000000000000000000000000000000000000559ec7a4ef408d00000000000000000000000000000000000004918764f6fab1b5006755a6b768b18b500614158fea14f46900653d6903c2d0e22005f1a0ff09a05a0d0061e21fb6edb3ea4005b6519c3d04c6cc005f16f1b22f6adec00571ca38a7da4cba00595f5b13efe4abd004f1028e3bff07c80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,133169,0x6316c19cd8859fb005d052afe3e811540061005c4e859c4300059c506f518945ef005d7f20ce470753000571720a2ce20fa20059ae1a42b377e14005181c5a724e8d05005505d7e29e0478d00454f493b4daf8f40000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling9 : ℕ := 26872172856017715190806466652489447348013576377960759296
theorem bound9 : Shared factors (atLoad row 9) ceiling9 :=
  h0.shared (n := 9) (by decide) ceiling9 (by decide +kernel)

def ceiling10 : ℕ := 34085142924128284687286378249521733598546213111771250688
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 42347933103092952938058733577272690998343748252321258190
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 51718330793130959658392720610281942304275922207547519118
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 62254766236492190299120330897172062797360345338020621515
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 74016307979678231375287810518805978331631037364980486021
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 87062662670558163084767801902340187211817077569521056390
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 101454179110849536464494907682057010966191731620890442852
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 117251856485197949602196542950238211321484753254415294318
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 134517356689287444962893612766754697750716199067726638663
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 153313020681012219122519847240054952804277890173486948552
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 173701888780704076483881138761676809185092705107598018854
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

#print axioms bound9
end Fast.ShareR35K1N20
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
