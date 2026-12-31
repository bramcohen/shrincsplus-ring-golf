import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR35K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,35⟩
def factors := Factors.ofNum 5251 9750 5926

private def p35 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53236c8adab9f500d53236c8adab9f500d53236c8adab9f500d73236c8adab9f500d73236c8adab9f500d73236c8adab9f500d93236c8adab9f500d93236c8adab9f500d93236c8adab9f500d17ec47ad91687200d13236c8adab9f500d37ec47ad91687200d33236c8adab9f500d57ec47ad91687200d53236c8adab9f500d77ec47ad91687200d73236c8adab9f500d97ec47ad91687200d93236c8adab9f500db7ec47ad91687200d9014856b0e6bd3⟩
private def g35 := p35.grid factors row 35 Table.last
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) (Suffix.last factors row) ck35

private def p34 : Recipe := ⟨599,65538,0xd5bda8656d29a3500d5be4851ecdad800000000000000000000d71fc45a2d8696e00d72216f2808aa850000000000000000000d73981b006ad62c00d74dc194cea603600d9039619cc2632b00d3f8a893c98275200d95a7a28d4bbd2000d550eb77535710200d9cdc4f7ebd16f900d5beb8c1b36cf2b00db327d3e7cf79ed00d72399c11f5eae000db8d5acabca701900d759f32c783364300db98e8b845fc67800cf83f1a3f413b5f0000000000000000000d9076c14ae1c5ae00d907cb4013397720000000000000000000d9540529e9594d000d956c8d794a73470000000000000000000d971b3e8babba7400d989cdb4557c61000d751124bbf2970300d72a7878a8b92bb00d7c1dc58947a2ef00d78e6d067c578f800d92ba5c8e213d9800d9080e29178c79300d98d38357108e7500d9589536df502cf00d9ff63c82fee25500d99850fa8718d5300d9e92a096f9da3100d181e16f32f4e36⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨743,65538,0xd712178c1e897fe000000000000000000000000000000000000d5dc97c32f0c002000000000000000000000000000000000000d37d80d0d57f4f500db15103d0e7009600d5fd0383d2a0f2a00db2bb0337c69c1300d7114f282d311b500db363d043b28c1000d712e251a8a45a500db269b297d0e2fb00d5e43174fccc66100d9b2500753382f400d3cfdd6ce47e04300d3952a02fa8489e00cb414aec8ad24b0000000000000000000000000000000000000d943ffce879fced000000000000000000000000000000000000d919763a2c46e93000000000000000000000000000000000000d5bf7b85c2d4cd200d96c2b2aec8564d00d92d0c81459d34200d98a7f01df279a000d94334cdf65a97800d999206e71d91a000d944f124836ea4c00d985a77c6b3b42500d91dfc18938fdfd00d91ef9750e3d2b400d710c10f5ff6c9800d1fa1b9546ffda500cd701a435331294⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨493,69825,0xd9689042edd1b4600d918b306965b53100d9497628034cf2800d7f651022d2190e00d9156f4798e4cd300d78d8bd35c608a600d7972cec61156de00d5f9a72ba22dc1800d5a62f97fbf333f00d332e08fd85b82900cdb6c3780b7f79a00c7c146d4e3d3bd6⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨438,77979,0xd544c3b92f2b93400d54bcc600f4578e00d5506afdeb2d6e800d31c685db10559800d34028aee33fdbc00d354878c722b07d36cb06605e456f26800cddd75ba34fdf3f00cf4db9d787f2e5f00db7fd046b25a46e00d741ac52fd12ec900db3626c2208491f00d5fb02ad5f9afb400d9c29390a4534d200d55390b35eb4ff600d91492c402edac000d36174b71a22faa00d5c91b7328adde800cf87dd424d6869600cd260341736bd7100c3bbf6c5a00817900d545598a32b05a600d54c623112ca3ff00d55100ceeeb235a00d31d1f9511c97cb00d340dfe64403fee00d3553ec3d2ef2b136cb0e07473eaef8200cddfbf37f50907500cf4ede9667f86fb00db00cc10b18ea7500d74227fc7576b0400d9a0f00c941ac5200d5fbcdae7810c9b00d93013936a651ec00d55426846239c6700d777d30846188e400d3622bee7ae71dd00d539b67995a9e9700cf8902012d6df3100cb81e4dfe0dd13400c3bf5bd0952a356⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨664,83829,0xd1d8aecfb3ebd2300d1e2e056fdf02b60000000000000000000cf81f08dd7e569800cfb096eb471353e0000000000000000000c77c846d062af9800cb160a771dd3cc800d952a0b43930a0d00d5141b7016bb66b00d7fbe6d00cd0dd100d3926f65133561b00d7533931ce19d8600d1e9f059aa7709300d57ef04169eee6700cfcf8088f9c883200d326064320874ec00cbae39b35c580bf00c9437193222ac8a00bfe260aa6ab92f80000000000000000000d1da7433faa141200d1e4a9322dc32c60000000000000000000cf83c0db0bf646300cfb275e8bf507780000000000000000000c78540f5be4461800cb181753734153a00d7c76b6c50dc29e00d514feecc12595b00d75747160fdcca500d393ca110a0981b00d5cc4273e990dd000d1ebbb911954b9e00d50562c08062eb000cfd168d89357a3700d194873d2cd171100cbb07dbf1926cfc00c7bb49b535e72c000bfe36e01f6044de⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨706,87564,0xcf3c44a04c0c086000000000000000000000000000000000000cbf5a4e363d64ed000000000000000000000000000000000000c52d38ebf34306700d5fa552251e8cd600d195d2bfaffc1d200d56ad92f5b431a000d119da6d3b4931a00d3cb2393cd263bd00cf4204287286fc600d1e57c5c1fb3d1800cd156299e15a1db00cf4fd735c99839700c776eb3309bf4b300c55e659dd7a119400bba14d506d4c336000000000000000000000000000000000000cf3e147949892cf000000000000000000000000000000000000cbf901d700e45d4000000000000000000000000000000000000c5333ad0e3273d800d555871d1b43e6d00d197e332dd0ddab00d3ec291d1e3af0100d11b5836805933b00d3389650df88ab700cf43d843eabc05000d14cba853e96b0e00cd172228f50e13500cdd0a880ed7565900c77a2ee102cf34200c3e5fa97eeba17900bba398d0176f581⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨773,90489,0xd1cb9f70a28eedf00cf0ec21fa65a8cb00d13f5de7fbbaee600cd6911d4d2c7bd400cf8196778da86f900cb82787bfc72fd900cd7bdb56afedf5500c924c771c3f75be00c9c548474a2e01a00c1d1e6d2f41c5f800bfb8780447a8b3a00b700306e0828ce7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨641,93607,0xc7805484207b72a00c78e017d001d51f00c796fcd3a03127500c39c3b631732a1900c3ef08964d1a68000c50f1b3b337e55600bb07c811869481100bd868e0808f5de100bf0b63946bd180f00cfa2b643b53cee600cb469c662ee5ad300cf15d79c8c3460300c99fcecaf3008a800cd3a65c34b062a100c79d1b59ba7af8800cb1748b5688b2d200c51e135317109f500c70ac4844fefedf00bf3785993f7e34300bbe5d97efca4c6c00b34d12de32859a200c782fdc5fc7bc1700c790aabedc1da0b00c799a6157c3176100c3a0b5068a207fc00c3f38239c00846300c511580cecf544736bb1b1a89781500200bd8cd1f5d814b5a00bf0e858b5360ecc00cf92f8ea42decbb00cb48632d043b71100cf0d431d958daff00c9a22963895921d00cd328ab3deeb07b00c79fc49b967b47500cb13d6ad6c3c73200c5205024d0878e500c71184d999db0b400bf3aa790270da0100bbe98c62221863300b354193a3da6d83⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨595,96340,0xc38e89aff6b78b500c39ca47f0648f140000000000000000000bfafe17b3ab6de300c104150de9ffc140000000000000000000b78593aa028ca2d00b9dae9a0ea4830c00cbd0cb44b8a3ef500c76638e72294b2000cb2b66174c8e6c800c5b9ced9775a74600c9480140bf258f900c3a67b25eb432b600c71f08ae7a5046c00c1219c407844ab500c32f1c45df076c300bb63a1314bfc2b900b927ac92e43c4dd00af804cc02a3a7580000000000000000000c39b023a8c0dac300c3a92ccaa3540540000000000000000000bfc4354450de20300c10e6cdecb704fa0000000000000000036b7ecd0e1077dd9300b9feb8edea291fb00cf88cb47db69ca600c76f279f1b5ac2500cdfa0a1d8134f8f00c5c5599bbe722ba00cd1531cf0f8966000c3b30e2d3576c1b00c9e523fc665b8ea00c12c11358023a5b00c700280cac32ede00bb7620053c1259300bbf3be7e8622ace00afa762c2acddd33⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨1203,97763,0xbfa422c644ae9bd000000000000000000000000000000000000bbf545cb98dbb21000000000000000000000000000000000000b52b84a242973f300c7e94b37283c16200c376c4881ac01f100c736fe5fa9d191c00c1c84051da7167800c5512917d3f4cb500bfb0048ba80638f00c3279e30667f51900bd2550413c4bdc200bf44e74295fe7fb00b74625c4b3f2b1300b5345642b88256100ab621f3558d5632000000000000000000000000000000000000bfbd605c33746b0000000000000000000000000000000000000bd1050ea87a0e5f000000000000000000000000000000000000b58fb0b29da547300cb9d7fa864e887300c3889b20ddec2cd00cb06d188282b33100c1df79d8748b1e500c91cee923b0767c00bfc97aaffb2d08b00c5f3a62e6e3d51000bd3ba39c5669cfa00c31292cfad724b400b7742e18706ab0d00b90492c5f29d65700abde32fbb8df993⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1454,98386,0xc7a9e320226a5c700bf9e23fa1554c3a00c70cf158333488300bdf7e1320bb3efe00c5210b99800ef4f00bbdddd00667386b00c1f1f266e0160c400b93d20956b683d500bf03d425bbb44fd00b3369eacb88741b00b3dbcc9c87c191d00a791976f1ac7d2e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨873,119213,0xb9acccecf30706100b9be9d360820dd000b9ca5046b05d0bf00b579caf797d0a3b00b5c37e1ce832d0300b5ed7c5aec7785b36abebc1525323a6100af4cee6f050ef9000afc8332904220f700c50aeb3878a250000bf33e8a6a7e564e00c31618a264f39ab00bd320b9f01465cb00bfe8314958bb85300b9d248cb3cfea8900bd558680e129d1100b704110965c124100b919bad91e89e7100b109d211db2a9df00adf4c183a531f5f00a3d79cec1569942⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨293,117023,0xb5abc98e9e0f1f900b5bc7fbee7bf50f0000000000000000000b19330358bce9ae00b1e2a3b2d5ea5ec0000000000000000000a94197820f2140a00ab895e52cf2e61a00bff55001c44a3dd00bb1d8b6e19c836f00bf0a26cd8c328a500b921d7051dc625200bbe0493fa0d73e700b5c82ed1dacd6c200b96101e13196ca300b30be0ee811bc6700b548587a8ab75a400ad299adf091e0a100ab03191f0962fe8009ffc7b084611413⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨325,115497,0xb1c16f585efb22c000000000000000000000000000000000000add66b1a1d50d28000000000000000000000000000000000000a5da371383d9b3c00bbe7f96c6d2268f00b715968b4eff50300bb06fd20b76c13400b51eb7715a2358700b7e506dcd26761e00b1ced032eeba97c00b56e6af2b11908a00af11fc60f71448b00b16130ea84b35b900a908e9a06b75aad00a71241e04d7ac87009bc2c1dcb5b985b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨361,114766,0xb7ed8e99e29f40e00b3175b88277e53200b70b7df22fb78f100b12220d7aad302300b3eec12ed3aff5b00add3b444d9e72e000b1709341eeaa32c00ab04866fb192c4900ad4c23c70c385ee00a35c2932baaf00b00a1ee281cc0823c100972791c7e2dc707⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨321,115576,0xa9a4571325607e100a9b4e3ed83ab0a700a9bfc29258251d100a56b46f673dd11000a5b4f4fa6d6d6f200a5def04c1f141e9369b7e77e2affd35e009f1edd905784e77009f8aa423652599000b3fa17fe4fbcb3c00af1b24f032203c800b30f416ccd9f15700ad21cb7d749877900afea3e26463e0b200a9c72a5e481751e00ad5bbd99c94381300a5f994292246bc600a910fae3ffd7015009fcc99cca7e0159009d8fe67f1e997a4009382dbd9f1357cf⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨265,116667,0xa5a36eff3bcc6cb00a5b377b6f1912420000000000000000000a1781475f65c2b500a1c65a9d3545a5e00000000000000000009912edb0bd4db79009b56edc34423bb800affc1fd3a4c801300ab18f9c17244c8300af0e14a47b909df00a91d5f07446c2b400abe63e9da6be6e000a5beab2ff75574800a95f07c7a9f2a8300a1fab95faca353500a534d1abaadd161009d034d9a01c296c0099d2471bb6b03aa008fb5f6934bac9e8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨295,116986,0xa1b2409e7383a6c0000000000000000000000000000000000009dafe7cd0a86259000000000000000000000000000000000000959ef4207254a3b00abfcbc15af7c0ea00a717357cd11e40200ab0e27d6b95770f00a51bc3e9e9c556900a7e88b00e59908a00a1bf3adea74317100a565f2c8f2223a9009dfb3c108fe69ec00a148d8aaaa6a10d0097d135fc01658020095f5ba3175163f7008b89ffa5743a147⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨331,117166,0xa90138f864611ea00a3182d56761bc8900a710b421d51cdef00a11c398a65879a000a3eb60f51a4deec009dbccad32593fa400a16285b096d23110099db9dff77e6a49009d340674035ef5a009333690e6725b430091c61e3bf8160880087038bed8e2c94b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨290,118274,0x998a536ee3bc4b100999a10bb310c7e30099a4670f162a88a00954ae1dd0be914500958e233376b26960095b47567b38ad9c368b58c2a21c387fd008dfdea68fd80295008f5e1e6fa38c54b00a504ae7f2979b14009f1894014180a5100a310d55c1695ac7009d181b11594679d009fe029d12f6e6330099ab71fbf9cce4f009d4adabab1c62260095ccc69bda2719a0097f8ffb14d41602008f985bb6549cbff008d6fe9d64f194880083572153ce2fa05⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨235,119315,0x9586f4a363496df009596142c18222940000000000000000000915613093765d9800919d773429cba56000000000000000000087f3433d322cd95008b325d9f39e5de000a102511f802db23009b1313eab223b89009f0c6c1837a061c009910f320e2703d4009bd7c929f0dab370095a0a54d747eb7200994c61bfe77f2360091cd3b986edda0500951d876e378078f008bcdcba9269318c0089aebe45ddf7dde007f870ee5c5aa5f4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨264,119450,0x919385adce5a1ff0000000000000000000000000000000000008d890c0049938160000000000000000000000000000000000008579d4fca8fe13d009bfff91e0fa9ce100970ef0f16f6992d009b0a40a2912e60800950d99fcc0470de0097d74580838884e00919fb070c13c02a0095520c8ca99300c008dcdb46053ace5100913069f0d82044c0087a148965276ef20085d1e01ad3b785e007b63ad938ea3d53⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨295,119441,0x99011248f60465400930e64f55a77e9d00970b6018d97df6400910d13f52d5c0d90093d89ad4d74c8c7008d9d0959bb739b600914eb9ef9f449200089b20881811876c008d1e52290a1391d008318f5416a8a6790081aa34e19a0f1f60075dd35b934c7c12⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨245,120388,0x896f0e058f3482600897daba6544adb8008987450b423c4d4008530a65f82df91200856e065f368d817008590fedac0fed41367b423bd6fbd5794007dd5cfe559d8724007f41e0eb8c8eb11009503814c758b23f008f0e22c1e3b3cde00930ae63777ac00a008d09080cc27ee26008fcdc9bee9cba8500898dcf400ee9aa3008d39520a0a7f8590085a72fc768129a70087da1e34b25e2c9007f771b44b481e33007d601d77c918490007343ea18b5956c5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨195,121257,0x856d8ea977f862200857b9f022b3116c0000000000000000000813d91fc7e5ab3400817eef988e17337000000000000000003677d8931bd2f3017007b1c82c6b0b94a7009100b3ef319c5de008b08d6e84699ac8008f0692226100bb7008902bcbe7b5c722008bc6ab819190d9e008585729015770ff00893c3204d4b98c50081aaa9f78c4a7cb00850da0766193646007baaebfd6db43b50079a1c88e4913f66006f73ae97e6d1ce6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨227,121221,0x817b62c42bcbf780000000000000000000000000000000000007d6f489c4c3c95800000000000000000000000000000000000075675d5c46b9a53008bfd13d5917b12c0087056af30384279008b04fcde160c8b80085008388c072c900087c7e22c562e0a4008186bb5cd20b7ce00854355f71ad633a007dae5e60ac6097a0081212f8242d5b08007785a964d024c890075c5d0370f7b649006b548214908ef9b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121072,0x8900320d6a0060b008305d5c75478d80008706fc96bb65d8900810140c41bf06480083cb51bfa87b236007d86a771e5d596d00814215a0f8a31bd0079980257b67b22a007d120930a1b4dfa00730bd844b77e033007193c4d5efe5d6d0065cec0885198e19⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121678,0x79623f39845477300796f7b333185216007978502a13c974100752cc21359f211700756467e0056d16b007583dd51e6abf22006b659bf93639aca006de7728a3bafc91006f410a9ab010d45008501b7294f43aca007f06d7229dc15bb00830660efe7e7746007bfeb5d6484f851007fc2bd4cc46700200797e29721fcd4c9007d309c819a69426007597a284b98762c0077d253757bf333a006f72146f7f3c2a3006d4fb925c6ffc0a006340242463e24b2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121985,0x755ccc6990adea6007569d85930674a800000000000000000007131b5d32878fde00716e9149020697f0000000000000000000676aabcbe3919c2006b0b98ef61b3bdb007ff372450e3484e0079fc0149472beb1007dfb725fedaaf8e0077ed2dc8d5df4ee007bb59d46a72d7d7007572d687296eff500792fa01257bbe8a00719698236f085cc0075033d388129551006b91976268e52da0067e06a713a4daee0059033b7811c609d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121644,0x715d7cd6cda0af50000000000000000000000000000000000006d4bc7a93df13df00000000000000000000000000000000000063750c0b3e047df007bde38758e16b890075e65dad6a3e4c10079e7bc3fb804e0c0073dab3738d2d4ab0077a7f3eb5f372c4007167e60014edc8b00752a5671ae8e3eb006d86d1b05817f1f00710435b2ddcf59000673b4e35f7ad3f9005dd7410b0b8c2cd004f87ef6a8c89bb7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121506,0x77cc39ca76068430071d44752b43d90f0075d53b85c5f7a17006fc865bce0f7bec0073957138b59d14d006d5565709842761007115a15e0af022400695235741f77a29006bb3a9dfe98ab94005fb27b9a506f5890053b5d50be08ca7f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122830,0x690c1ac1b4313a100691be3a03117d40006924d394354a92100635e2064f94a91a0063d15be07aff46a0065050b83393fef300570c6ebc241699f005b4840b0a5620e4005bc15e832d0a9790073b47a294bd91b1006dba094e130e6870071b593f8a7ed182006ba53a10765d5e8006f6bb5d8d32c60e00692aea8b383a08d006bc99202f83c894006516f7067b0cd9e00670ec19b700e7ce005d047c7a56a41cc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124975,0x63cf0f746adf5310063e909bd4c33fa500000000000000000005f1d537e2b43759005f87fcb961d7f100000000000000000000519463baa25f9f90057527be27a05ba3006f8a0de00c43edd00698c117029ec996006d838c4fe374e8c0067715215d8ad42a006b3a604628ba9c10063fa3ce9af8b973006785be8e3de4d0e005fc9aa353ad5c780061f9e130f588ef300590c9af346848b90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126603,0x5f93f867d4991230000000000000000000000000000000000005b11906b26db6870000000000000000000000000000000000004da0fe6f6856cd7006b56568d1e623ed006556221949f4a8b00694c403ddda257d00633a8311560586900670994f25f8b1dd005fa6870f7fc1a91006346ee44a009479005b6de6349a8c927005dc4102f33afddf005394a656bcfcb7b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127847,0x67218e10107b65e0061202180858987f006515ef19bf19f42005f058371e23a7c40061b4ee8798c8342005b5619cebf267af005f04dbba85c203d005703e4d8c826d6e005957a106963e83b0049f281b1cdc3fed0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling25 : ℕ := 1489226979322287865823760995237095082327628106308708382057
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 1638749420887129835657174846018568779776104166841324501111
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 1797553127236399906809643955899098457228001575915691487602
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 1965916885189636618365606961186467740566629536515711683354
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound25
end Fast.ShareR35K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
