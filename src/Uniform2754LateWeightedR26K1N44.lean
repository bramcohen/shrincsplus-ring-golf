import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,44,26⟩
def factors := Factors.ofNum 5022 8796 5623

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d514408c1531c0700d514408c1531c070000000000000000000d714408c1531c0700d714408c1531c070000000000000000000d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨337,65538,0xd5c7ea7341eccee000000000000000000000000000000000000d728858c6897fed000000000000000000000000000000000000d757624924c885200d9093a94067218c00d501c9a10a7c84200d962029c759d59c00d55836a24380dfc00d9d7de14f11bd2800d5c86c291f22f2000db3961ee6fcdd0300d72a2863fe35d2f00db97591f50d7e3300d763824a50e215500dba9abfd9df346500d1461beef4e1b4a000000000000000000000000000000000000d7e4440cf5abd09000000000000000000000000000000000000d93ac9f05f789c9000000000000000000000000000000000000d96bcb29675bbed00d736b360a151fd000d711fa3597f363500d79eaaddcb7bb4500d76dbd75845f4c200d9143cfc0841bc800d7e4cf531b9151a00d96e6a05996df7300d93c8ba99a3e73b00d9d90a09a3d478c00d978d006a995b1600d9ccefb2b0f9d0c00d32894ef1b3e140⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨539,65538,0xd9536920f1fd75300d9187312bba05c800d9705631508715e00d92dcb02a2355e100d97f6059b4f85f800d930bee1123302800d970431c38b0dde00d90f62e41a07d4a00d91711cc14e457000d714f9605bb460300d388d314140956200cf5eeebef16d4ab⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨448,69465,0xd77bea238c1983200d7814e7557e3bba00d784d903439409100d5b87006ee6a53900d5ded0355ab153500d5f4ade495f8e6e00cf8b65e0ee3c54700d300d237956152500d3568f7a7d8a5ee00dd35d02f47a035000d90e9d050a3f4bf00dd1bf1594e3e1a700d7e7ebfb41cdf3000dbe177c9c64038600d78742a465a123200db667083edc8f4a00d70146fdcb7956300d988c14c86adeec00d38b089bee2048e00d3618a712526f1000c98a34c8601fa6400d77c4f9164a503200d781b3e3306f3bb00d7853e711c1f89100d5b90674c85886c00d5df66a3349f86900d5f544526fe71a200cf8df84fe47666300d30176d352efd6c00d35734163b18e3400db730e745ae6d9100d90edd6fe2f24f100db55290cb9654b300d7e862e5011458400db2224540a0784f00d787a8123e2ca3400d9b1f56bf5b10fe00d7019234b8706fd00d7dcee2279c45e400d38bad37abaecd400d18f01562de13cb00c98ecd95b8c4387⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,77028,0xd5628d3209fd8dc00d567f906fe564a60000000000000000000d363c7808eca35000d3823bed87251670000000000000000000cd1fe496a6dac7000cf42d9b7979a00400db82ab05b55ed5a00d7458658ea3487d00db3db56c04de28d00d7059d871b2f71400d9db009c81e3bee00d56bb61b31641ae00d93359263b6bb7d00d3964347f97746c00d71b49725a05ecb00cfd4004ed10fb2f00cf0d4ba3b6e5bf700c5cca0e67f630fc0000000000000000000d5633efd1143ccf00d568abfe40450210000000000000000000d36474731bfd4e600d382eee7c18f2e90000000000000000000cd1fe38947e45d100cf430be4a9b9f6e00d9d26247e8575d100d7462694d3a2ff400d980c7a5cf6dd5b00d7061f1500b1ee000d9208fdcaf760dc00d56c69defe9cce600d7773f80bd286d000d396fa15c3b56e800d55b43e51f5322e00cfd451839b3732a00cd3f27f4aab24ea00c59b19ec5462e9e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨547,82348,0xd3178b50a71ec8a000000000000000000000000000000000000d100a4b74256aa6000000000000000000000000000000000000c9da592ec864c4c00d96fb78992deda500d52de477d7839ff00d9198619bb58f3d00d3c23623561311d00d7828f51f2c84e700d31b69f710c87b600d5c2c6e4f5f166800d114a03090e2f0d00d36472d9f5752e200cbd2299f4df435c00cb3c73d00a341df00c1b4c46d7dfa3a9000000000000000000000000000000000000d3181ff3b31b3c1000000000000000000000000000000000000d100ce11e05096d000000000000000000000000000000000000c9d188cbe4e1e5d00d7bd962d42e8f7200d52eb2a37927e1000d756c2162138a4100d3c355bd664136400d5d8531ac195c8000d31c003c492bf9000d5150518550a05800d114d01b850bdd300d1b8e673a32d56300cbcdfa893a11b1a00c982a0717b6457800c189f12bcc94adf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨574,86521,0xd564beed2e3730300d1d9d3e0bbc6e7a00d5043a832ace16b00d14cfaa50dbb59600d34e8d0e94f162000cf805cd2a2afd1600d165352d0d7f68f00cd462d404791e4c00cde52eb6cce04c600c76ed030e870b4800c58e78ce635df0100bd46ff3fe1f07e8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨457,90324,0xcbb0458dab193df00cbbddf6dd6e66a100cbc6ce39b46e2a100c90ba389e9edfe500c939c322719471400c9540af109c679456c10c58814b18eff00c34c888fdc9a44f00c3be1544ed5a30600d39a6225360946200cf44d7b07decf4300d31b77454d993ae00cdb07b4af863c5100d153120e0e601be00cbcce434569736a00cf466170c79c56a00c964b82aa89f92400cb728f5d313f1ff00c501c9c7af2d38100c319a1532a7d47100b9af9a6c2fc83a800cbb40913e1c9afa00cbc1a2f40d96dbc00cbca91bfeb1e9bc00c90f10f3431d5a400c93d308bcac3cd300c957785a62f5d5356c11f243be23d7af00c352d89b61ac45400c3c46550726c30c00d36ecdfd5c7220d00cf472f0c34e77ac00d1fdee886f6c20b00cdb3ab3dd21576d00d132a159cd8ebef00cbd0a7ba8d47a8500cf2a60ab3e05a7a00c968259401ceee300cb5bce79d4ab5b500c504f1cd71b638400c3051a1a4cb2c9f00b9c02c0a3015037⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨521,93228,0xc7f6bf4d2ec108200c902f751b40ab9b0000000000000000000c54077c96cc050e00c574b143a167f120000000000000000000bda47f3d3c8061d00bfb5dc9fee962dc00cffeebf5abd303600cb8f38d6a08a12500cf55e13e741650700cb0114a8214640700cd8be716c1add7800c90840aefc9a44a00cb78330707b760700c59785c96712e1800c7d05f5bd5e712200c13a54d53d0100e00bf65f394bbc42fb00b707ddbfe66187b0000000000000000000c7ffbe9dc3c77e800c907821e045f6af0000000000000000000c5482e80d3c36c900c57cae52b6a0d400000000000000000000bdc48a166e3493f00bfc601625d6ef8400cfc9b0e2d59b57700cb95417b901b03100cf343d6eab9c5cc00cb051e15cf61ddc00cd66a386beaac4400c90cd3125d5024000cb57b1d2ba411d100c59faf7b838c01500c7ae904adf5c14600c142ff883e35f4600bf4c8b80ae6ab0000b710316573fc205⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨597,94548,0xc528a45f5ccaae2000000000000000000000000000000000000c19ae18dffb61fd000000000000000000000000000000000000bb5a2102b2d117c00cd2cef49177ef8600c7d38afc4941fb100cb8dc74af3b098e00c729981e2b46a8400c9c8930dd8a523900c52f9e55621348b00c7b26eaa1a5e3a100c1d0adc93a2deac00c511591ffa8579d00bd414966ebbf8a700bb9f5793fa3c38500b3142fb309cbeaa000000000000000000000000000000000000c537ce8cf42e670000000000000000000000000000000000000c1b61bfc5ad0b5d000000000000000000000000000000000000bb93df61ceb3bdd00cfd9971226d9f0e00c7e7fbf412023b800cf38ff810a2045800c73711a40bf439100cd674336352871400c53edf14d647bef00cb55d6f3f91f84d00c1ec7f2e05cebd000c7ae2d223360ce100bd5fbcd7c532ca000bf46d1798036c2800b341b40cd5ec926⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1352,95088,0xcd115e83c9d6e6700c521da6f4c6d26e00cb67303a296e29100c3703e00e44d95f00c998bb0c01d69de00c177317b866265c00c77db0b554f4db500bf18974a46f0e9700c3c6a352d094a3800b95a9ec5ebfd0e500bb52349dee8b0b800af5efb15314d01f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨759,110787,0xbf4beda18ff911e00bf5829d1183ad8000bf6032f25d6ac1f00bb5a78454a2e57a00bb961d7316f0b3600bbb8199e90b098256b37317bf94cc19d00b58b395993c28cb00b70763def48976100c933b408d6f76d700c3834e1d10de3dd00c75adedf50a439e00c1a2fdf0ec223c000c54f8e277cdb06900bf65ac74a26dd6f00c308f3e5520b49b00bbcdaa6f68d038b00bf05fa860afa2d900b72fa59957b128f00b5926007583d89200abe0202432fd6bd⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,108926,0xbb6fa74fb024a6100bb7bff36c6f0baa0000000000000000000b79ce148c72685100b7e071cbf2c2d410000000000000000000b10484e38d4bc9600b1fc846de35549c00c5427c6c3be404700bf9186e4c75464f00c371c5efaf9ff3500bdba8deaa845b4000c16e776e955347800bb849c7d88dc9cd00bf2e1877c214b7c00b906c09186ed73e00bb4c1032f94f9b000b36db9e7bcf45fa00b1d080370aa5ab300a90649a91bdb7ba⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨313,107662,0xb7aa8db2a40e53e000000000000000000000000000000000000b5070c4a5fec2fa000000000000000000000000000000000000ad92eb6d24daa0300c15e405619110b900bbb34bb7dfd6bea00bf96fc1c9ffa27200b9e728029a68b6200bd9b0781370d70700b7b53fc912175a000bb5a9d6d676a60900b529cde0d1fdbb800b7859f2478b6b6a00af6deb926fd219f00af0403a27ad79b300a50946c42d9f12f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨385,107125,0xbd8a2fc5d58d77100b7e74580d17077a00bbcbe91b3c4fe8500b711adb55f7d8fe00b9d0e7c2b17735700b3e9da532de3d1e00b78262575e1cee700b13d740fda0cd0600b3992072a35b67c00ab36cbad0f032e100ab02c81080ba1e7009fd183627b688ab⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,107935,0xaff0380bfb5521600b100c6c536c452900b10677fadb8523700ad024ec7c85ab6c00ad2f3296e284cc100ad48c6772302d4e56a3cc632ef2e5e2000a717b164db2faf800a777e6e4adfa43d00b9c1ec96230d06400b512acbd36d3bf000b9039ed9274cb4b00b33053062d0cfd200b701237a1eaf1e100b10a58c45b231b900b39b652a31f8ffc00ad5901833f127dc00af8ffbab4f348d000a7b2c85a121e89500a70b9d27573aaef009d304a951e33dfe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,108792,0xad164a2c892876e00ad1f556788ca6f60000000000000000000a9324de5e6ebd0400a964f536c711b310000000000000000000a16655f03fffa8800a36b66d442f58b100b5f74457e3ee67f00b12ffc4ca494f3f00b5208fded87387200af4f08b463b803400b31da4ffe17424900ad25a3e9e1f69be00afd2970e4f800b200a986bef755ae15000abf426ff5126aaa00a506569c8f9daac00a34b92cac17148800996d87ed953123a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,108867,0xa94369465b22442000000000000000000000000000000000000a5859a3ac9244cb0000000000000000000000000000000000009f1e6978568b82600b31a740273e86c300ad52eb08333e87c00b1444d05544022000ab769fd214b42a200af431d0a0f6946100a94b63654e5435600ad0b8bb7a98846300a5b98d44d230bb900a9255d50aecf13100a10806d7ff15f1b009f83eef7ee1836300957cd6a1b10ca26⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108938,0xaf415cd8fd5ca7800a97ed8281519e0400ad70898ccaef91800a7a68e77a64c78800ab6dcb18737dbb300a573138f05f629900a929e9a6951c8cd00a1d68f0be1c22c800a53495216313a0a009bc019ee6c1f6ca009b814ee2e05a05a009139f4cd3f9658f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109669,0xa17b6da6f2924c700a187ffd6af3553200a190637e95d6944009d8bfc92663df0b009dcc2a50e699b23009df07263d0e989f009567323d2f8c4a60097b5c6ab7cfad3b00991b9058a1bbda600ab6af1f3962142a00a5af31e41bdafd600a99c2e7d35c2f5800a3d5faa728237f300a7920ce84bd1e6400a195f1bd4cb39c500a53ca3c1eadc328009f039fbf12e3c1400a130829265322c2009944958df57256f009775d08916abb6c008dc0e3b74da34ed⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110056,0x9d9c9aeb4af38b5009da9f5426bc3bf3000000000000000000099bf7d90b941252009b04b6390cac51000000000000000000009193188158d6efa0093fa1f889e0f16c00a7864b890899c6900a1ce430db48171f00a5b9b9faa1d081a009ff6ad8d78dae5800a3afa40d8dbfe28009db322d4fb44a3800a15b75f8f579062009b1cf8712dc03a9009d6d4379b57593000956fdda435f496a00932d9e2eaff09600085224f1e2a85266⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109867,0x99c0d065dcc06f00000000000000000000000000000000000009702aaffce8cc960000000000000000000000000000000000008dabc5266bf008700a399e9001846dc9009de5421e778b9ec00a1d110effbffe89009d08cbbdaf7bffb009fc8afbc2b661d80099cc4afa094b313009d722c85547fc290097285a8d12ea1470099827d35ea9879b00912e2d8fc50f0b10089bed876fc8f3b8007d2fd164f42067f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,110006,0x9fae7b0d40afc7a0099fd5003350d546009de69c5cb3b4bc20099146475b244466009bd82aeb439cf400095d670a674313b0009970a1fa0692567009312c5ebc67d3f8009552bc47a980ce10089f3d9cd587054b008127ba2cc17cb8d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111636,0x918bc13980f8afe0091a1817eb78d1e70091add2448a0faf2008d2dd6625d47006008d8b74d61c8e320008db98bf859a7262008134d178fd15d28008579a369c425ab40087027d081aea725009bb8ddb5609da160097032b97258756d0099e7cd04ea7d0f6009511a71655f8db30097c49ad8c3458430091b63680cc7f19200954261423cbec93008dd6aa182a1bb98008fc43bf0c417e6700872bad2956bf5780000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114072,0x8d672fbbcc3b3b9008d79c5892e2a0f000000000000000000008906ceec7a6f1a800895eeac588aab1900000000000000000007bd13ae14fe077200818568aa711bc9a0097a840dfdc079160091ee31faedd3c260095ca4e4ac3d1480008ffbe53eec6a8cc00939c761ee35fd10008d861714697f1ca00911f9e36f81234100899531b8ff6d42a008bb97c05ad1c13d00833504571669acd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115866,0x89483c14f9fd2ea00000000000000000000000000000000000085087f7ea26945300000000000000000000000000000000000077dfbb0b5dbbc200093851164ed5af84008dc224e23eac11800919db3e21cbb5c7008bc6ea6796e50e6008f6e0ebd925b60600895601db855e2c8008bfa577b6acfada008556346feb90d9a0087991766bfb6394007dd18782e7f0a680000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117115,0x8f59f181b5d717a00898e5f56557f909008d6b7e21f1234b400878d313bb32455f008b3c0905d90b62f008522c689735a1670087a754316b073aa008101e358db7725200833e8db6c6277ba00751ec0e45f034610000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10269819878617286774094499236144495089617803321714249591141068663

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
