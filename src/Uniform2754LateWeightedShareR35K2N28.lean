import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,35⟩
def factors := Factors.ofNum 5251 9750 5926

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53236c8adab9f500d53236c8adab9f500d53236c8adab9f500d73236c8adab9f500d73236c8adab9f500d73236c8adab9f500d93236c8adab9f500d93236c8adab9f500d93236c8adab9f500d17ec47ad91687200d13236c8adab9f500d37ec47ad91687200d33236c8adab9f500d57ec47ad91687200d53236c8adab9f500d77ec47ad91687200d73236c8adab9f500d97ec47ad91687200d93236c8adab9f500db7ec47ad91687200d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨599,65538,0xd5bda8656d0521f00d5be4851ecb656a0000000000000000000d71fc45a2d6d47700d72216f2807158e0000000000000000000d73981b0068a57400d74dc194ce82f7e00d9039619cc145f200d3f8a893c95ca4100d95a7a28d4a2f7b00d550eb77533cc7a00d9cdc4f7ebaecd400d5beb8c1b34871600db327d3e7cdf86d00d72399c11f455e900db8d5acabc858af00d759f32c781058c00db98e8b845ce00900cf83f1a3f10c6520000000000000000000d9076c14ae06a1900d907cb401323bdd0000000000000000000d9540529e93b2d600d956c8d7948914d0000000000000000000d971b3e8ba91f1800d989cdb45552ab300d751124bbf1249500d72a7878a8a2aa700d7c1dc589459e9f00d78e6d067c3847200d92ba5c8e1fd5d700d9080e291776bff00d98d383570e99ef00d9589536df320d500d9ff63c82fc2b2a00d99850fa86ef1f600d9e92a096f6163b00d181e16f2f5a1e5⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨743,65538,0xd712178c1e3367a000000000000000000000000000000000000d5dc97c32e5470d000000000000000000000000000000000000d37d80d0d428e4800db15103d0e2b48500d5fd0383d21a58500db2bb0337c1a93b00d7114f282ce402500db363d043acf27f00d712e251a84e32300db269b297cac12a00d5e43174fc143e900d9b25007526ff9b00d3cfdd6ce320f4b00d3952a02f594ce700cb414aec8269326000000000000000000000000000000000000d943ffce8739983000000000000000000000000000000000000d919763a2bd9fbd000000000000000000000000000000000000d5bf7b85c13ebec00d96c2b2aec2b2aa00d92d0c81454d46a00d98a7f01debfa4c00d94334cdf5ff0ab00d999206e71635d000d944f12483085b100d985a77c6aba27400d91dfc18932297f00d91ef9750db95dd00d710c10f5f27ce200d1fa1b9540a5bef00cd701a43494b25a⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨493,69825,0xd9689042ecc03f900d918b306958a35800d9497628023e9e100d7f651022b8940700d9156f4797e640200d78d8bd35aeab6500d7972cec5f5a78a00d5f9a72b9fc681800d5a62f97f96970800d332e08fd56edbb00cdb6c377fb58ae400c7c146d4c87aee6⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨438,77979,0xd544c3b92ca506500d54bcc600cb84ea00d5506afde89bec400d31c685dadd15ac00d34028aedfe05cf00d354878c6eb2bfe36cb06605e409aa9000cddd75ba2b14c1b00cf4db9d782168cb00db7fd046b03be9d00d741ac52fb34cec00db3626c21ea379800d5fb02ad5c595a300d9c29390a134d3a00d55390b35c2087700d91492c4009819a00d36174b7169af8400d5c91b7323225eb00cf87dd4246fe3ab00cd2603415f7b58c00c3bbf6c57bbdb5600d545598a301f2e800d54c6231103276f00d55100ceec1614700d31d1f950e883b500d340dfe640973d900d3553ec3cf69a0936cb0e074739c58ff00cddfbf37eaf32eb00cf4ede966205c3200db00cc10b0256a400d74227fc738ff7400d9a0f00c919809f00d5fbcdae74c0edf00d9301393684e3b300d55426845f9aafc00d777d30842f480300d3622bee7751d8e00d539b67991eb4cb00cf89020126ed71300cb81e4dfd41c22f00c3bf5bd07071ee9⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨664,83829,0xd1d8aecfadd09bf00d1e2e056f7c37b90000000000000000000cf81f08dd0fc4c700cfb096eb3fcb74e0000000000000000000c77c846cf13f9a000cb160a7714b40e700d952a0b4360b65e00d5141b70140d3f100d7fbe6d007a140f00d3926f650ee017800d7533931ca268c100d1e9f059a43e55400d57ef041649626000cfcf8088f242eae00d32606431b01bd200cbae39b35143aef00c9437193070cb2200bfe260aa3e27a7a0000000000000000000d1da7433f4651a400d1e4a93227754d20000000000000000000cf83c0db04ec0d500cfb275e8b7e66cb0000000000000000000c78540f5a91803800cb18175369ffa8b00d7c76b6c4ca6b5c00d514feecbe66f1000d75747160c6187b00d393ca11059b02900d5cc4273e43f27700d1ebbb9112faab900d50562c07cc558200cfd168d88baf32b00d194873d255284900cbb07dbf0dec50500c7bb49b5241bcf000bfe36e01c9c25e9⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨706,87564,0xcf3c44a0460ae8f000000000000000000000000000000000000cbf5a4e35731257000000000000000000000000000000000000c52d38ebde265b400d5fa55224aca17700d195d2bfaa0d2c800d56ad92f55aefaf00d119da6d36bd00700d3cb2393c52a12400cf4204286c7614000d1e57c5c15b4dc200cd156299dab885000cf4fd735c06ab5c00c776eb32f9cfcc300c55e659db6ab81900bba14d503f9a99f000000000000000000000000000000000000cf3e147943661b1000000000000000000000000000000000000cbf901d6f4031b8000000000000000000000000000000000000c5333ad0cddaf3c00d555871d167c9f500d197e332d6f785600d3ec291d16b69dd00d11b58367bb0abb00d3389650da234a200cf43d843e488db300d14cba8537ccf6900cd172228ee4d35100cdd0a880e0efcde00c77a2ee0f2b0e3e00c3e5fa97d6f492100bba398cfea1678d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨773,90489,0xd1cb9f70997932400cf0ec21fa0ad2c400d13f5de7f4dd59400cd6911d4ca7670d00cf819677844e28600cb82787bf21298900cd7bdb56a4f703a00c924c771b9b7bae00c9c5484738416ef00c1d1e6d2cfa08b300bfb878042ca7e9c00b700306df5265b5⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨641,93607,0xc7805483d0896f000c78e017cafcd4e700c796fcd34fa367500c39c3b62825252e00c3ef0895b5541a900c50f1b3ae6c7cb100bb07c811770436400bd868e06b35d95500bf0b6393bb5fc1b00cfa2b6437c0cc8d00cb469c65fe4c87200cf15d79c632bfaa00c99fcecaafcfab800cd3a65c3164bee600c79d1b5969c329100cb1748b52f873f200c51e1352c9d3f1300c70ac483f74b9f300bf3785988b97bc100bbe5d97ede98e9900b34d12d8c64408700c782fdc5a147e4300c790aabe808bc3a00c799a6152061dc800c3a0b505e247fd100c3f382391549c4c00c511580c96c2a0236bb1b1a896701b4500bd8cd1f467b3d8600bf0e858a958ae3300cf92f8ea0bf5b3c00cb48632ccc21c1200cf0d431d6ded7e800c9a229633c35d0e00cd328ab3ab93e9900c79fc49b3a819e300cb13d6ad33ed61300c520502479cec6400c71184d93fb2fc500bf3aa78f65c2dd800bbe98c62048ce5300b3541934b364ca7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨595,96340,0xc38e89aefce9d6a00c39ca47e0a7e1a00000000000000000000bfafe179665326600c104150cf8deac10000000000000000000b78593a90e44eb300b9dae99c51acf1600cbd0cb43fab886b00c76638e6857435a00cb2b6616c6815bf00c5b9ced8a0f9b0200c948014014edf3300c3a67b24ee1be2700c71f08adc042bc300c1219c3f82af7f100c32f1c44ac5920100bb63a12ed91d1c700b927ac90de0218c00af804cb218bf8530000000000000000000c39b023932f12e800c3a92cc947f7c0a0000000000000000000bfc43541dd123ee00c10e6cdd89d87c20000000000000000036b7ecd0dfd0d593c00b9feb8e82a1844a00cf88cb473ae9e1300c76f279e3acf7f700cdfa0a1c9ea2c4300c5c5599a90f051800cd1531ce7faff7300c3b30e2bd890a4100c9e523fb2be4cba00c12c1134399c34900c700280ba90671a00bb76200232f238b00bbf3be7b1a3c2b400afa762c0597f8d6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1203,97763,0xbfa422c3c07d82c000000000000000000000000000000000000bbf545c6c1190f8000000000000000000000000000000000000b52b849a6073b4e00c7e94b353af464a00c376c48686d9bed00c736fe5e4f475c100c1c8404fb49f53700c55129161bfce7f00bfb004891f1b5af00c3279e2e80244f900bd25503ebf85f8e00bf44e73f63bc7ab00b74625be64805f900b534563191a2b6800ab621f19990f016000000000000000000000000000000000000bfbd60587f6b144000000000000000000000000000000000000bd1050e70e41168000000000000000000000000000000000000b58fb0a7bc8818400cb9d7fa6c40a79100c3889b1e78ddd2700cb06d187034f76500c1df79d53d990dc00c91cee90c73702b00bfc97aac40cf0db00c5f3a62b38355f500bd3ba398c78ba6500c31292ccf9f150500b7742e100a65bd400b90492b773eb5a000abde32f5c0b6c50⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1454,98386,0xc7a9e31c517a1f800bf9e23f45210cf300c70cf155851ce1400bdf7e12a4a144bd00c5210b9618ef7a800bbdddcf76784a6600c1f1f25f5c2447f00b93d208ce2c4eaf00bf03d41f991bbb900b3369e9c0c45ada00b3dbcc65b24dcda00a791975cc01839d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨873,119213,0xb9acccdd65fa05600b9be9d26253acbd00b9ca5036951512600b579cae2a314ddb00b5c37e05f7c25bc00b5ed7c42dabe67f36abebc140c46677800af4cee4d358f06c00afc8330096ca2b900c50aeb3230387a800bf33e89efcebc3000c316189b2275c0f00bd320b966b01d4c00bfe8313a5961f9400b9d248bafb4cf5900bd558673a3fbf0a00b70410fd011bbb600b919bac8b5854f300b109d1fb9e2bf0e00adf4c16f71c1cd700a3d79c551207853⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨293,117023,0xb5abc97207de75d00b5bc7fa1d4bee770000000000000000000b193300c4ceee9b00b1e2a38696454210000000000000000000a9419768f3f1c7f00ab895e080962af900bff54feb96da0cd00bb1d8b60b8a4bf500bf0a26c082bfd6200b921d6f5e14894700bbe0492433ef4ef00b5c82eb4715470700b96101c85d8f41100b30be0d76410bb100b54858599ef9edb00ad299ab2bad678b00ab0318f1e7fa6f6009ffc79c653616d6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨325,115497,0xb1c16f180e8bfb6000000000000000000000000000000000000add66ab57ad363a000000000000000000000000000000000000a5da3603189d68e00bbe7f93cf642ac100b715966e90edac300bb06fd04963cde800b51eb7505c66a2e00b7e506a0df92df600b1cecff1f96ac4600b56e6abb6c7f85800af11fc2c854863800b161309e8b606b700a908e938080b9ea00a712418221dc5c6009bc2beb225f90e5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨361,114766,0xb7ed8e2d7d330c200b3175b46cac32c500b70b7db182047ca00b122208c185ded500b3eec0a3cb1813c00add3b3ae7a4d31d00b17092c0b2c85a800ab0485f54c61b5f00ad4c23163f37fcd00a35c277eb42625900a1ee26517b5e20200972790e98a0d1d0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨321,115576,0xa9a455cf011599700a9b4e2a40d2b01a00a9bfc14562fc61600a56b45289a5c2d300a5b4f309f6820a700a5deee47ef0b8d6369b7e7697c0617ef009f1eda9b0ff56a9009f8aa0a7240a55900b3fa1705971cb9e00af1b245bcc8b6ab00b30f40d8edaab5900ad21cad2b8d0aa000afea3ceb5d6153c00a9c7290ef16824b00ad5bbc7c071b25b00a5f992186e4194f00a910f97420a6719009fcc95fdcbb60af009d8fe53d96fe729009382ce2b0a0161b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨265,116667,0xa5a36c44301e7c300a5b374f25f4eb450000000000000000000a178106e4e5df4900a1c656596f3641500000000000000000009912eb84d693c7b009b56e65d9403fca00affc1db1b1177a700ab18f87fc26062500af0e13628727d9d00a91d5d981e58bde00abe63bf5257591900a5bea864d0df65000a95f055e407f59e00a1fab4f47bd5b7300a534ce763f6220a009d034953a4356f30099d23ead8aacd85008fb5d5f21f6b046⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨295,116987,0xa1b23ac70fd1eb40000000000000000000000000000000000009dafdebec293e4b000000000000000000000000000000000000959ede0b963b3e700abfcb78c35882b100a71732d68fff50e00ab0e252b63777b600a51bc0e4b3f20b800a7e8855b3df758a00a1bf34f8776fa7b00a565ed9f206605b009dfb32a2a2d5b7400a148d1a8c9acb7f0097d1239e2e3eaaa0095f594920577174008b89c210e292c70⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨331,117167,0xa901350718df57800a31828ca4ac628600a710af73a44f0d600a11c3450d3c31d600a3eb56ffd8ae0dc009dbcc099330de8100a1627c85d9ea4430099db8db750bfba1009d33fa4d5f7ce9e0093335079fe1ea260091c5e8abfac50ef00870362cb523b822⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨291,118275,0x998a4271ad78a4a009999ff61573e0910099a4557864ab7c500954acba777c75e500958e0ab07b778150095b45b94e2e6f17368b586abcd9bf91f008dfda8c1d96119d008f5df6003549b4400a504a750aa89d6c009f188bcef8dc9a400a310cceed085e9f009d1811c517a7dfa009fe0183cbef958f0099ab603bd4b0e13009d4acb3f7463cd90095ccabf3edde8740097f8da7ed9a5a68008f982e9ecb0e497008d6f82d01b396c5008356a9a4d0d09d5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨236,119318,0x9586d78574f6550009595f6863f57b1200000000000000000009155ea2c9ca62e100919d4b06913a58b000000000000000000087f27aa5cb5bae4008b3219c6db86a1c00a102475155e6af0009b1306bf28c5511009f0c5fdb7945368009910e3b43d09a16009bd7ae500c442790095a08749754b5da00994c48e8574a0f50091cd0d3a7f2cf0800951d66ce5e8e7ed008bcd790ae89345d0089adfaf4aa592a8007f860c19187ee09⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨267,119455,0x9193505f98c37810000000000000000000000000000000000008d88bb639d4aa990000000000000000000000000000000000008578dd45170848d009bffd7ce2a4c80600970ed9f6fb069c1009b0a2b6767c7cbf00950d7eb748e784f0097d71600dcd12d400919f7a771e3f21d009551dfa5f02b677008dcd5f4df4c65a60091302d060dd21fd0087a0af4ecf24f310085d024bf45eb1d9007b61d94d023f9a4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨300,119451,0x9900f75602ce47f00930e3c2b2187bdd00970b3bf282c894800910ce2564f565a10093d846afdc6c40c008d9ca52274184ed00914e67f5d9b682c0089b168d3493dc9b008d1de0c657f858a008317d934efbb8c40081a744ffd03d5f00075d8377f239272c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨255,120410,0x896e55ae68c3ef000897cefc35705dcd00898686d406cec1b00852f9fb423ae91100856ce91f683c2fc00858fd4bd55e1eac367b3e25945e5a0ba007dd27d54786061e007f3fdfb5351cd0b0095034ef0d3464b0008f0dd548e6964bc00930aa1842f0c6c6008d08a94bb18dfa7008fcd284d9e7f09200898d0f729c213b6008d38b4c0fbfbf790085a5fd7ffad0afe0087d870cf1f5dc3d007f74e43e1ddc4cf007d5b028576ea79d00733d523cd625d3f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨204,121303,0x856c646b951049e00857a6f26a8f77990000000000000000000813bda0a8187cf500817d1387a66fae1000000000000000003677d0bdfeb13bfc3007b19a14d07f11640091006e50a0b8fb2008b0860c42df654a008f062bd69eefa40008902276c5175d36008bc5afbe28dd88e0085843ed1edc405000893b339718389fe0081a8b6270948d6d00850c391f7419d4a007ba75722f121e6a007999bc056836cdf006f6ad2235553b0e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨236,121295,0x81799c1de7198fb0000000000000000000000000000000000007d6c9255caf26d8000000000000000000000000000000000000756082b70b8b51c008bfc4148810ebd2008704bc2188cc8dc008b046122f2f069b0083ff48cdee71b9b0087c6621eaa5c36c008184edc8958fb82008541d2662d51185007dab77c9b387df600811f15e6132a4e4007780d3148d8277b0075bbeb492741302006b4aedeae80ccbb⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121177,0x87ff1ef6d515907008304d73511dfee900870612d27251ad2007ffffe049a4f5240083c91e868f8b3f4007d8418d66c8991200813fed82b89919c007994120e3369659007d0f38c6d58bea1007306439e2c6b509007188e30d4baee6d0065bdb109aef3b00⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121811,0x795ef05be551d8800796c1628719bb6f007974dc52b28d5c5007528954453a986f00755fb18c415656700757ed9402ad0f66006b5bd30483454d1006ddc1fccd5d2ab0006f39c4d4d39758d008500a3d3e78936e007f055f35d88c1bd008304f49377aaf8c007bfb25d2d790259007fbf85a144fd92900797aabcdcb7af22007d2da619475af0b0075926d97925e1a50077cb30af42a00be006f69c91913075b2006d449f8b46e6fe8006333e2e2757bb6f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122144,0x7560c30a5a1ac0b00756db3737d4a3b00000000000000000000713a0084389875f0071762cc1575db24000000000000000000067e7ad74686bb29006b26fefa59309e9007ff6fcc915b68670079ffa7f059d7596007dff1df4d64b15d0077f0e2f83e14c78007bb939b75a31a4b0075769ecfa103b8a007932e8bc57af1f200719dc116cebce30007509006272c17c4006baa17ab43b227800698aada070cdb31005f6d2df89db69fb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121531,0x716af42bd6640e90000000000000000000000000000000000006d6335c85859adc000000000000000000000000000000000000652fcf784903e98007bea60405c607620075f31eb0bbda1660079f53c97b985fb90073e8842b52e857b0077b5ce7dd3db37d007175614a87b4aad007537396788d6709006d9e25bf56a38390071184db3d4cf94f00677721694a8a8ec006511827d87b1c560055243a50cb70c5d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121050,0x77dd26f59aaccbb0071e5dcf7f91718c0075e91210c6e19b1006fdcb8ede39e62c0073aaec70fd1d15b006d6a162ab9a95b800712a9494f19ecb400697688bc8e61fab006bf11d5e2e0d0c400616a4e79fbbd0a9005b0300a64a090d9004bb0379c17d2da7⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121920,0x69285aa8f2bd280006939186d18db38e006942930a77bd2140063a916b812748eb006514594c09ad376006533c2ccfb4b1cd0057c3d121e69e8c9005d123d873e379eb005d773caa10ee78e0073cd146e5e9e9a0006dd4093175e8e260071d2cb61bd5a9e2006bc37cdae29424c006f8b2369bd194b4006949087ca800674006d0222fd18baa7f0065479b090be674600675bede5659b55f005db2f20e1095208004fe4d6f932fd6a700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123477,0x650df88fe96df8400651c0f69ba8cb0b00000000000000000005f7eb462cbc8261005ff7f203b00b7a60000000000000000000535453e1a5f980800591ac9bf5a7bd42006fad035987618e10069b117c696cfc20006dac7702af23d2000679b8eeac28a4ec006b6528769e0ca390065256510c4d9d4e0067d226bcddc6eb5006121534643ff9ac00635b09108bac2df0059c09651a291db20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124449,0x5ff547260a885f10000000000000000000000000000000000005b89f3ae00c2a2b0000000000000000000000000000000000004f5eef6cb87304b006b85262e98f66e000658782211598ee0006981cba91a090a10063714e8d97f537d00673f999860985f600610509d9553ff500063a22c06735713b005bf5fe047a27a87005f46fbface08f120055521110293c87a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125136,0x675bca383935b7c00615d0e4f9ee81f1006556878708dcc35005f46b2e7f54fd37006318771a8009768005bc4b01de9078db005f64bf80fa5265f00578493509ee8530005b016463d41bbb1004ba388f840512dd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling9 : ℕ := 54396209936152281737634930142028276148580255958978002944
theorem bound9 : Shared factors (atLoad row 9) ceiling9 :=
  h0.shared (n := 9) (by decide) ceiling9 (by decide +kernel)

def ceiling10 : ℕ := 66902267835800222666125989952268564160280112687877193728
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 80818909390910329723026158910037742598774968607067736640
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 96178865508912704530178563063963844956273763559717675752
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 113015019771061013436199193953377260644530841880013438127
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 131360403813350634364497992832157452083018919430485217195
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 151248193072590933927670698959495400159701959361106389076
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 172711702892727371431495326768364701839438552854809995799
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 195784384986516479684815222629895010620078046731496373387
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 220499824247668733400253368329226202394556824410967715131
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 246891735908590672948670697072219175005835264868088112190
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 274993963038878200156172983704690905114426631077518938457
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 304840474379737506638959960868420551229068398473973723369
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 336465362509538443679820882677163774732080169237019685849
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 369902842335737112370913822461680950841133302435633228285
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 405187249908439866685223114966521585168140337462596885445
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 442353041550919609603263512277256931744190455775201382161
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 481434793302437058842205935857373062939867468987845964391
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 522467200668764405482721740360023696550434649702416097935
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 565485078675856333001972673545888515231473285080478378535
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound9
end Fast.ShareR35K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
