import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,31⟩
def factors := Factors.ofNum 5022 8796 5623

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨337,65538,0xd5c72c0f08fe48e00d5c7ea727d6a6270000000000000000000d725f17fdd6daa700d728858be2646390000000000000000000d7439272f0d020f00d75762486d9664000d9093a939f59e4200d501c9a0a13f24200d962029be8b68fe00d55836a1b3b74bd00d9d7de143057fb400d5c86c285aa085a00db3961edebffb3200d72a2863780237a00db97591e9cb5aa900d763824999aff4300dba9abfca7e9ff200d1461be725595930000000000000000000d7e3779f190ab4700d7e4440c22ac4670000000000000000000d9380539678b89400d93ac9efcf5ff340000000000000000000d9568560484e6a200d96bcb28a2a7cb600d736b3602886e9100d711fa3526f39ce00d79eaadd266e25200d76dbd74e9fbbb500d9143cfb975c21100d7e4cf524891c7700d96e6a04ff0a66600d93c8ba90a25ca600d9d90a08d0d4eea00d978d005e4e1be100d9ccefb190c87e300d32894e6b8488ae⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨439,65538,0xd7216a191ee8185000000000000000000000000000000000000d5fdb1a76fb70d5000000000000000000000000000000000000d3c40704e1ed4b200db225bf67f6513100d70acf9518b436500db3ac4fd28854b100d71f433e5d3b30300db4739ad56167dd00d722590789aeac300db39b0c082e6db900d7030c5841c82b900d9dcfa1692f886700d50bb03e5c9088e00d56c5ce37557a0800cd679ec03d4b6e1000000000000000000000000000000000000d9335f75b67e94c000000000000000000000000000000000000d90e605642227d0000000000000000000000000000000000000d5db46a8912e85f00d9584546cf8d6e800d91b92cf56adf8a00d975bed849e356e00d9313c6d48ee7c700d9852ef1a47a91b00d9346001f5648cc00d97612e56577cef00d912e32731ba74800d91c070312d17b300d71a62ac8f301ee00d39ba598030b6f500cf7128d08b4f71a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨423,69431,0xd9605846756570700d9124af8007bcfc00d9447ea9cfb8a8800d7ef738b6ce6c0f00d914d4a7bdccb6500d78e914eac3b1fc00d7a097803e1532900d7070e38056c36300d5cc97d01e0bb9100d370ad72f1e260f00cfb9e8a8b22878000cb03f061d7c53bc⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨335,77095,0xd56035560456a1e00d567429d4063ff200d56be444f6b9a8500d34ca6b933c58fd00d371d954e94d47400d3870b2f16fd23456cbc051d1306c65000cf3fd2f3ac072be00cfb1f365d05b34600db8a4fd102a7ee100d74bd9c350979b700db434a138753f0d00d709e9b9edf950600d9e0996c59d0c9e00d56f0c0c5c7b68700d932d1bfaeb143100d3947e3c37c7d8e00d713aba6ae67e8700cff7cc1b11a1e2900cf39f2bbb74134e00c5cce87b04612d300d56095b56765d2400d567a2fca3732f900d56c44a459c8d8b00d34d2023df53fe100d37252bf94dbb5700d3878499c28b91856cbc5a6552b36aef00cf40a6ed8dcf42400cfb2c75fb2234ac00d9dba1c841fd07600d74c28a3ce03f1500d9879dfc8fc167100d70a2a69ef4dfd100d9241ea93f1be7f00d56f6c6bbf8a98d00d7771ee52959fbc00d394f7a6e35647200d553587ee8da4ef00cff8a014f369f8f00cd6cff1836af97000c5d092a995b96b5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨500,82496,0xd315e8323ab666000d31b531387db2260000000000000000000cfe9f068e52a13900d10eb5f5dbe12cb0000000000000000000c964cc7204afbb800cb96b3fbc445ea200d97412f9405453700d531410a6b48e9100d91c7be624b89f400d3c6c1b5e3b6cf100d786f311a64d74600d31f1310b2f666c00d5cc39c50cd36b500d11fba13f5edca100d37bcb75e70d74500cd29e130a2d86b900cb4e6b63da3b11400c312764ecaba70c0000000000000000000d3166e196b9fcc500d31bda17fbd6f180000000000000000000cfeac8b3d7641f400d10f26f949cd33d0000000000000000000c961f192cf2de1500cb96a9718a9214700d7c2eca2b81bbbe00d531d51bb87e4be00d75a6335c2f331600d3c79d5000c866a00d5dd9d30832efca00d31f9ad77fcd17000d51aa590b2183ad00d1202e2e077b17700d1d53f31e6a785a00cd29efe653775e700c9a0073be4e2faf00c1fbd1b7fd6e3d3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨537,86031,0xcf90c35418f75cf000000000000000000000000000000000000cd556bc38ae1f3d000000000000000000000000000000000000c72aa8807a15f0a00d72b52d3d3400e500d1e32ff0783378c00d5b5fa1b96d499800d157739c952173200d51d53f0a2c742200cf974b1fddd1a9200d33a75a2a31780b00cd745d3f07f10c600cfd3ced0d939a5500c926f05e3d21a0a00c7891a5fcfe5ac100bf109cb3f6168ea000000000000000000000000000000000000cf918a1277e2776000000000000000000000000000000000000cd559a5c9da4a99000000000000000000000000000000000000c724f9d1b124d9c00d56bd2c7e5570af00d1e46f1b908b55200d50b86f86495a2200d15845067991bb200d35dd017a8ff70500cf98146b9e99ffc00d183dcd1dbfa47200cd7494d716a170e00cf22a71f9fa116d00c924becb0fddb2000c5ec68361359c6400bded869c23ffc52⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨577,88891,0xd3076c4a5f7028200cf5973197f4ee8d00d175cf4542ab94900cdd77906598837f00cfd15c609538fd000cd064aa038263e000cde0297aecd624000c9aae662f79849d00cb3af6b195e3d9600c3d0ebfdc0ee8d200c1fc4e3c115979900b99b8e8179c5441⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨459,91832,0xc91e14590b9802d00c9275c66f81c0b500c92d74ed41d91ae00c55a938d54eb77500c596f15388356ed00c5b956ad0f58e3156bd57a350a921e1e00bfa6febe4df701800c11b751cbb06b9600d11d4c0131b4ccf00cbc09daf676c69600cf83749a33d474000cb2544f3bc53d6200cdc66089dff611d00c9319c1a0a41ab900cbac755663d4e2500c5cf2a3c36216cf00c7dca2dc461a0a300c1477f5ee9e092000bf66d0ddb85ee2d00b7114c950470bee00c9209444477039c00c929dc5233f442700c92ff4d87db151e00c55f079662c6caf00c59b655c9610c2800c5bdcab61d3436a56bd6f6d263d5dea400bfaefe2e104854100c11f74d49c2f62a00cffe99c46f8912100cbc3d8fe29b0c4500cf5cf3d7b80a15500cb276dee06fa7b000cd9b7049ea2ca5900c9341c054619e2b00cb883cbc4f35a9800c5d39e4543fcc0900c7c0119d32c9d6100c14b7f16cb093b400bf4d26c98f7226d00b71bb660f1b8f8e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨511,94165,0xc547e8bad35502500c55210c0c8377770000000000000000000c19bebff2abcc4500c1dff9d5d2647260000000000000000000bb0ededee5604b400bd16f21d0d7147700cd5741941144c2c00c90b19f8a3ac1a100cbc6b06f0448eba00c754490b3a0dead00cb042d3dd5ae70700c55923ec94abe8500c7e87b9fc77a55b00c306afbbeb11e7a00c5298933094814000bd900171c49566a00bbcb5f583552ed100b35187f578f88aa0000000000000000000c5559138fe9249300c55fc80b42383310000000000000000000c1b3e437fbaa6d200c1f84d74510a3e60000000000000000056bb4ef84790c401a00bd308a92b42e5ae00d10e18a9f2568af00c914688af71479100cf65c7745aef20f00c7607dfa793a62b00cd9972b2afa6e5000c566e54c0186f0700cb805ec6898652c00c312f68ad45b28500c7d43dca313b4e900bdaa5ae2516a82500bf6976d5f87570700b380ba3bf71d931⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1123,95129,0xc17f909fd57913e000000000000000000000000000000000000bf071f68cf2a332000000000000000000000000000000000000b7bc9104aef11bf00c98c35bf83333c700c532ff11535eb8b00c9043697127993a00c38434f5d27c32600c7287fb6d0a7bb300c188c4011c544c000c517ff74dae89f600bf2a07bf23bb01500c15da01de4090cc00b999bbc75b8d27200b90987d20a2686900af552d13b6616b6000000000000000000000000000000000000c19eb526889b72c000000000000000000000000000000000000bf247e742a09cb8000000000000000000000000000000000000b929b760b6cb2f700cd37c38ae1cca0d00c54753664bd025400cb998168ff3314300c39f66a1c6e7edf00c9d29bfcd39df6b00c1a8257ee603f1c00c7b8a4250600d5a00bf4823af68c5a5300c5131bad851edef00b9e3ed1e501d9b000bba1df9eabb961100afe776cd2cb1ed7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1235,95451,0xc96369c6df1e2f900c1825445dc1512100c7d128a61c7198200bfea6f71e30965200c7077562b2ef3af00bdf45692c1d94da00c3e9cd024ef295a00bb798a4bfd9f6b000c12283dab9f483a00b5f03dd12ced05300b7a8f7533e666b500abf397e81a08b73⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨690,111096,0xbbc1b0167d7b89400bbd20101cf89ac900bbdcb849c40756900b7ddce7785778bb00b91707b6170645000b92de4d43ac7fee56b1010531763983300b3176f7160969e400b3759b681aedc7200c5a4dabe962bf4300c10572b8dbdf43900c3d9788e57fb95e00bf1a84767f1628300c1ca6b91fea710600bbe40544654713b00bf6c4cc5ceda4b100b93c6701f57a92300bb70dcfd8a3a49e00b3af3dae5ee8d5800b31b550d3cf265500a94c3acf5f7057c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨282,109106,0xb7fa242707c4cc300b90561df37a1e600000000000000000000b520f32ee0ded9000b54ededce799da00000000000000000000ad6adea200ea4a400af66558ea2caf9600c1bdde029223c2e00bd12914c8c08a2500bffee3b16f251eb00bb2eb58bab0958600bdfb89139b4862c00b90b2e80486a6b500bba543322f47d4200b56d7b1146fb5e800b7d61de8af4538f00b102a18a8cb511200af46a4cb9e5cae700a56ef6ab7baa159⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨310,107787,0xb52978fca346f7f000000000000000000000000000000000000b1726c79644cf04000000000000000000000000000000000000ab1946d2a9f045600bdeb57d5711708f00b92e15ca13021c400bd1d5812144853800b752341c74237e400bb20b9d72c0acc500b530c2ef837f2fc00b7e8ffcc7c9b7f500b1a2179afffdc3000b5149dc0ee3727700ad0188fbc95af8100ab6fa25ef190acd00a171c5b74394e7d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨386,107319,0xbb1835cba6a2a3100b556a0f9f10caa400b9467659502d54100b380849f0b1853000b749f66a8eaaa6700b158802b247735f00b5125f33ab766b800adbf7bb9fad255a00b12247801f6610d00a7b1bbe956d09c000a76bd5c3a073f66009d415fe545ea16e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,108276,0xad5e581e85a948500ad6a88e474e30cd00ad728a86e7adcb800a96ac54cc178ec400a9aa0c31032542300a9ce1a1951e04b256a13e33eaa383e1100a38488fcd8145f600a50566785cc753c00b742e744469670a00b185bf56eac5f7400b57381794f7f9dd00afae97a2ba0696900b36efdbe7f9dc0000ad77feede4e361000b124a549ae6763500a9e4fb11345121d00ad1a91fb59c12ed00a52e7c6e431aaae00a373c20795c718b00999d446d204dc6d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,109304,0xa988e1fea511b0800a995a290db8471a0000000000000000000a5acdfd4023274400a5f42b1521c5e7000000000000000000009ded05065ac1076009ff6a2c9be1fa9f00b36b38568fee45200adb16fcd18b387700b19e84bde6dcfae00abdb689d416e69900af984955a5bb71c00a99e86f606325f200ad4b7bd0c4ca79e00a711dd2b9555f3000a9605b51fe6e57700a16baef37548fd7009fc90c643faeda30095eebe5686693e3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨290,109516,0xa5c7f2d1083a53f000000000000000000000000000000000000a31025cfe0564890000000000000000000000000000000000009b898cb37d6455100af98a9a75ac564c00a9e413b02a9fb0600add259526aabd7700a909e1c489bbf7200abcda3cba02e0cd00a5d3343d18f8b1100a97b738956407b100a334a6476ae98a100a59c457833e97ae009d6c7ffff81c37f009d0b8d4c66507e1009301965ea7a7df9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,109671,0xabd13759853a01b00a711789b03e567b00ab08ef9939fcb4700a52bbea2c0c369d00a905119e7ae613c00a3053e991e50e7a00a5a5dccef4aff2c009f484b60666c46500a1b0d00eeb547000099348fc800952b40099113aea631162d008dd14cb23be76f2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨268,110732,0x9f084af63a6d8d0009f118988225a4b6009f179bd3c4fdef7009b0b66f8fd08fde009b39d33a7495e67009b5446b712442a15691dd7531d22ffef00951ae57d4022c9400957a69f45a1e21000a909c8120b881ad00a334b0cb693f7b500a72ae9b1bfc319200a14d30d0fd04eb500a52041558109f7e009f1bbec220495b900a1c066ca0e5bd1d009b650fa866d48fb009da70ab293439570095b4df11158e68000951e6d1cee7e58b008b388d0c36b9cba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,111623,0x9b288d66f14ca71009b3230d49e3001f0000000000000000000973e6a8e5099d2f009772d250ca8803d00000000000000000008f79a77a41d671400917539c380de85600a528b8084129486009f55423f6f8a8d200a34ba221cd23063009d6e836ebe409d700a13fd73ea5e1859009b38e981be01132009dfceec5bee6bd3009795c70446eade9009b0a04d37bd479b00930b298139c8e2d0091680741b01a78400878039c21c5a24b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨250,111609,0x97599705630d5d80000000000000000000000000000000000009397d9319bcac060000000000000000000000000000000000008d30ff436f5c13a00a14c7162e199fb3009b7c3ca2c17c632009f74652ca07edbc00999a0eeefcedb2b009d6a136d8c7878d009762174258b32ab009b24d9b2cb739010093cdabeee78a2b500973adee980b473d008f125298cf447ce008dabc45fe4893f60083961bdb7e02fb5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111530,0x9d7a3177c701ab00097ae1a28b1d40a1009ba7ce1c660f55a0095cff9b262f306f00999b6baa324daf400938ee2a8fb55ece00974871c80068516008ff1bb6504d6a8d00934feb54e0163b30089e10244b5093010089b11359251d5e3007f5d0149fa5b7d6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112120,0x8f8de185c6882bd008f9b64e26ce99ab008fa4697d1b98ca5008b90a6b2a551f62008bd48934c5a23bb008bfae9a2d1d20b70081f7a7dec79287e0085930d4829b7a0c00870ef38ffd773d80099a3989f8db827f0093db5e69c3abbfb0097d16ffd10c4ee40091fa18ba3ef49ca0095bb5501ac69fd3008faa6251982fea6009354f9f43471b6b008d0983e80105e04008f3e98df1e2c96800873afbf4cccf33c0083feedacd7f4d25007718d1401a8a9d4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112731,0x8ba26339c1a54a7008bb0849893f162d000000000000000000087ad1538b6091450087f9e5b0e0e729a00000000000000000007d9bb2d2b1f7fef00819ac5f167673560095b7ecf39081a0d008ff09e5c386b10e0093e598fd9503786008f07406ddeb8a150091cdc6694dd1c22008bba3c67cb85c90008f682ee783bfce50089162c04242f632008b671dbb4dc1328008342910d38433aa007bbaceecd67a938006f12c4c9579e760⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112855,0x87be694bace541a00000000000000000000000000000000000083e08a78139afec0000000000000000000000000000000000007998eb39bb631580091c9d0525933243008d0245394e43dc5008ff8de3d25b03be008b11a131989df73008ddfb8d0fed0d340087ca49d14c8ab73008b74b62e5a7fa5700851690d7fd907c100876a56cf0ca6545007ddea50e1e4349a0073182cce908610d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113409,0x8dd88132459e7da00890a01076f8baf7008d0285e2553e41c008716f0a65ba20790089e276370b03e1f0083c5985c0d185350087655a9c3079644007fea03bc636252b008329dcc63b50d7f0075db3cf6b71922e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115537,0x7f6a556ff254b1b007f7f4e5395f1fa6007f8b2e3580d21100079e06f174a7716f007b43b1bdd9251c1007b6ccab097c9bad006d259caee0b17970071670b1dc9f6c120071eb85580b8d8d70089d6c030821a2e0008506ea45e528ee40087f5d989ba015cd00830aafa08dcbac30085bc1e54bd19ac3007f934585f42f69f008326d8d98c590b1007b86c1516bf9db7007d55eed02865daa00731ceb9be044ed70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118621,0x7b34020f49b7177007b456ce02316b280000000000000000000756d83e1986f2d4007702e734f30bbd1000000000000000000067ba5273b344fa1006d723bff17f97330085b3a6a5c304454007fe1183f28fc8a70083c2cad9e2be90e007dd797ee193347100817f1612ee666a9007b50f5dbd7ec814007de95a7b22eea72007731c5cbadbbaeb007930685c700c58f006f25cd0bc4c0d2b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121209,0x7703f827b87ebdd000000000000000000000000000000000000714b1aa215d6e6000000000000000000000000000000000000063c81bd44bbce2400817ac616066f26e007b9e557270c6aa6007f7f0732a79167900798bef6a28a7446007d3c6145992feac0077105e20650a83700798a7d97ae090710071ccba79a1901af007504814fcdcf8140069ba9b4f52f52150000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123268,0x7d3a5cacc288e570077554f916c7e2b8007b37ff795e6c15800753f3ddcc328dab0077f5c83ea065e140071a62725d060dd900752c562eaeb94b9006d305a69f67390a006f800a70871c50c006110a23d184e7270000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 99674798446197471869113945144517298382959210688580025944841003

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
