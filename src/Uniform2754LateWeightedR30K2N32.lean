import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,32,30⟩
def factors := Factors.ofNum 5351 10066 6042

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨580,65538,0xd5c0b41edbb86f0000000000000000000000000000000000000d7238f415db8d76000000000000000000000000000000000000d7501d726f2c43100d9051396f10c67b00d3fb8d4ce159bac00d95c77fc4ecc20300d552dad7f78b18c00d9d06a0af83769400d5c135d4b8ee92300db344399684e78800d7253218f356ab800db8fe300f803ff500d75c3d739b45d3300db9d13a5a41bdf000cfc5d346206fccb000000000000000000000000000000000000d9118b2ccc3f8a8000000000000000000000000000000000000d9635151424d595000000000000000000000000000000000000d998f48c53ed03400d75dfe7188a8f8800d735990e03dd54300d7d31c446f278de00d79d4903d2ea5c300d937208ad48307c00d911daddd00ff5500d99c750f845639e00d96553f9491518300db09ab17db6b1bb00d9a7da9fc4ad2c700d9fe9ad2d947d3900d1d47826a87ed35⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨847,65538,0xd97940d5fafa56a00d938237b77e69ff00d998bafffaba47200d94f3a9939d632900d9a80c3ece28e9f00d9511b4dc36e63600d994795d325ae8900d92930a1f5391bd00d92bc2feb95611e00d71f7c17ba4ba5900d32b683c84b2f9a00cdd0401c1d4f5a7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69766,0xd79430f8776d7a300d79a27dddce8e4a00d79e12b03606b1900d5c54303ce4e21700d5ef494a03fe47e00d7039d9a7fb44f000cf335c20a06e0a400d1e19cd93ad3e5c00d349cc9dac676f900dd50acee12d211700d925ad9e6c631ed00dd32ce35617e19e00d9070688db84d6b00dd01ad227bd657a00d7a0bde76d6b67300db792ac812931fc00d70b36843d01d9f00d98d24a3812645b00d3804381bd9e5bd00d1e321c6d0d450700c91563c297b62f200d79530d720f5d2800d79b27bc86713cf00d79f128edf8f09e00d5c6baef366b46300d5f0c1356c1b6cb00d704599033c2e1800cf398d938cf67d400d1e4b592b1181f400d34b58fa67898c600dbcd9605bef622e00d9264f64f4a45b700dba60bba4ad1b0400d9079c88eff152000db63a45c77a3e7000d7a1bdc616f3bf800db0593441de63ea00d70bf279f1106c600d9149f4e3ab506e00d381cfde78c078a00d13a2a01d3758bf00c91d4ab519448bc⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨610,77608,0xd567fb18845175600d56dcabebb267970000000000000000000d35b3f69133e33100d37b6efd94f9b7f0000000000000000000cbb10380f7f153500cf1e030189cd9c100db9578c7fd78b7900d754730e2f1b7d400db4a182d606b90500d70ec4a05435f7800d9e6b7a73e6dbb700d571cd0e67e8b7000d93431d1bec9e5100d390a0ab9d35d4600d710e304d9f1c6500cfafd0865a9a0e100cd7e68beefc52a900c52e8ac36b1dc900000000000000000000d569e41ab498a1300d56fb6b64ab04d40000000000000000000d35d87acf8a6e0600d37dc65318efe2e0000000000000000000cbbc63f4ab55a8f00cf2155348ea4eba00db17fc9504915ee00d75604f81555f2600d9c9d67cf6af2fd00d710124aacb045a00d952b11fe6dfef600d573bb09f58a14600d7af30b2aee092100d3930191095733c00d57fb289a53cedc00cfb36d71236774500cd0d1d9c9edaefc00c5236ccb8e423d5⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨639,83107,0xd30f06d9c3cbb0d000000000000000000000000000000000000cfde07db1f945a5000000000000000000000000000000000000c958ca14921634a00d971df03671cdc000d52e9dc87bb19af00d918184044c8b7200d3bdcb8c9ff905400d77a92b9d1d382500d31304468411fc900d5af37b4f9f9ac700d10366ed470c67000d3461668c028d6500cb895cab9b65ceb00c9a6c2a13d6547900c106e0a9bcddbc0000000000000000000000000000000000000d31148c91d8dfbb000000000000000000000000000000000000cfe2a8a8548828c000000000000000000000000000000000000c95fc4167f05e4f00d9009f8ec610fca00d530d7fba8a2afa00d78698520c5c3ad00d3c137eade79f2a00d708f4f8aa8273e00d3154aa671426b500d52fb353ec77af500d105cb994695f9a00d1cec3c43fe580100cb8decad536adb900c92d92f1674570200c10532faac74807⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨713,87384,0xd58955e0ccbf86900d1c9d83936a935f00d51b7e0fb36278200d13da2a98a5e82f00d365edcd381187000cf66aa2e8af1b3b00d17361417667f0600cd23d4d1fbd61e700cdd9c9610b8afe600c70e085317530b700c518fab3d640ef200bb6b848f6bdae45⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,91342,0xcb7c4fbabf32b5000cb8900d01f4a32400cb9156b7d48dd2700c7b4127507b665f00c9034d8520dfd7700c91ad0e8bfff7163ebf4f2b58dae31a100c1d051de24f98bf00c33bc018a42a5b600d37cb15bef74be300cf2bfe0023be60a00d30364caf8cdc2100cd892313fb4d9da00d12fabc57803e4100cb970488896593800cf19b451928113300c929bc9901fcca700cb228bf6617fb5300c36ee88fcd622b000c145f897320612500b7cd7fcf7456caf00cb7f8c5ea56ea0100cb8c3d7405861d500cb94935bbac9bd900c7b9c3568bf149e00c90625f5e2fd49700c91da959821ce363ebf6a744891abb7a00c1d9537e4527f0d00c34040e8b4418de00d37617124739a5300cf2e0ac7ce6efa300d30096b7141841d00cd8bea52aff7b9e00d12e2414bd4034700cb9a412c6fa17e800cf1bb22028cf70e00c92c9509c41a3c600cb2e6f9f92acd8000c373695fdd795d800c14e1981350e80800b7d9c1c334414c6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,94551,0xc79e6dd2f37a37d00c7ac10bfe1d0b020000000000000000000c3e1d57a012c44f00c51deccf003b7bd0000000000000000000bbf0ce5535911e000bf2171274b5cd3300cfc268acd153a2400cb5de8c050d2ec700cf283b02e838d8000c9b9a9879c8409600cd4dcf581a01e5100c7b59181de33b0c00cb2f7f7ae3a28a600c53bff77b01c1d000c756d5a16cf8c0d00bfab84f84a6a3fe00bd859952e47f41d00b50ebb71461fa860000000000000000000c7a5c9293fa78f500c7b37f3fb6d25b50000000000000000000c3edea297e8044200c524318cff5b16b0000000000000000000bd11c3ab700ed6d00bf2cc67a9dbc7bb00cfbbaeac87e9f8b00cb62fd9512415a100cf25d12dd601b7500c9c066596d514df00cd4cd49e3550d5c00c7bd0d0fcecdb3900cb318fae6eeedd200c5426944940508100c75fd5c19587f8d00bfb7b39c63dd89e00bd8e5fa2e6d8ad100b51a82194e7fbba⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,96189,0xc3c942bc028ed64000000000000000000000000000000000000c1228bfb002be92000000000000000000000000000000000000b98899b2c06a15600cbf401c2b76e0b300c781a668c43b16100cb43b62f12dcbdb00c5df5ca197c232d00c968207d1f2e6f100c3d534f9b967c7800c7471d48500dd5900c14f1dd4d122a5400c37c592da05e3b200bb962679e79eff300b9b14218a7ee28200b10227c90e3e580000000000000000000000000000000000000c3df0c26a4f7a26000000000000000000000000000000000000c135415acbb39bd000000000000000000000000000000000000b9d44ecb4ad34a400cfb03225971d96c00c790e4056333ecd00cf17cf51e085ddb00c5f337c5ca75a9900cd374955271bdaf00c3eb23ad021613200cb1ac047a97275500c1624bcd0598f8500c748c3f5784673900bbbcdfccadee9e700bd767fe9dfe7d3900b13547b20e99bac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1597,96919,0xcbd352fbdd4e92f00c3bc3c9c5edfd6900cb2c36dbfc30fc200c31314c55b455e700c94a8d62b7f3cee00c10c5f6a7f4939600c72650b82ec4ad800bd744e41e4f613c00c343441a7b78f6500b78015eab1c519c00b960bac0a3a754600ad2728a1d5df6f5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨939,118086,0xbf0286fd33ba50500bf0d1d37177346200bf141136d62beea00b9d55df3a20061500bb179bc7477723300bb3134c7627ca3d3eb1632bb7c454c4800b3b42ce3d05a17200b527c027e68d55e00c92f45a3093c17200c36766cfda8fc8b00c73f9b1b56c4cfc00c169cd2b4ba6d3300c51ce1aba3c98fc00bf18cdea651d9e400c197320da0adb1300bb417313f31907b00bd5a5a9d9c4636a00b55747edac2248800b36c89d04c4deb400a9628f27e9e47ab⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨299,115280,0xbb05d6f13915da500bb0fdb57051c38c0000000000000000000b5fec127b1072ba00b730290996bd1890000000000000000000add23806603a61c00b107a1b2cac1b4a00c51ebb34d95068300bf4fda9e899049a00c33567b3cec85ec00bd5ac5471bcb5f900c11c874ad1c674f00bb16dbd60497d3800bdac03eb7e214f300b750c341202905e00b99b6c2cb8087ba00b1885e4eea314ef00af7ad43789c96f800a580477aaa35f46⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,113551,0xb717ac94aa94354000000000000000000000000000000000000b32f79c927b427a000000000000000000000000000000000000ab5aa7bcdc1822300c11ab0c9eeaaa4f00bb4aed3e08b2f5c00bf363882ec1601000b95c4b4f0f11be100bd240f39cd0e14400b71fc7559840d6400b9c45252c8780d600b35f7dc7851c8fc00b5c380bedccb0ab00ad693e204cbbe0200ab96c1813b21a1d00a1601202aa6ee4c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,112715,0xbd22a0c5ad5e18500b752a0fa79acec400bb411317d05eda600b566c865358d1b600b92f98e8992c25500b328a6d2c3b2d9600b5d0d4a89a37bbf00af5719ae1e49d4200b1b4be7f9e83a9800a9011dfbf48c0bf00a77ae0441e882ba009d010b49c79b2a2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,113389,0xaf11cada444d52d00af1c4a2b7487acc00af232f1f6ea690a00a9f25340320393300ab29adda852134300ab4552baed44df63ea130cd6e4e6746800a3b076ef36fb28300a527d320e6ae8b600b92fc358ff3ec8700b35dffa052f379e00b74c5519ab1eb1400b16e10f0c13100900b533d34cf835c7f00af27e192ce8fdc000b1c32cabcac2cd000ab56dd76595a56400ad7893f9dce8fd500a5588933ebc306b00a34838ae5755a4f00994cd8d90e2d39f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨277,114305,0xab19408236e506700ab2396892bf89240000000000000000000a70bafaf82a95ac00a74006a2a838eb400000000000000000009dbf4767abeef9f00a107a503444dcf700b5381e39286466600af6395d140dae7800b3532e61786ea0900ad71c21aaf9298600b139b8656a2b91c00ab2ace430bfe10d00add54f932c8e90b00a763044feaf08f200a9b5a9b0704a9d500a18a3565d330938009f83bcb5a432bad00957e6d7feba180d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,114472,0xa72c1c644085ac9000000000000000000000000000000000000a33c02b072a1e760000000000000000000000000000000000009b56a318726909f00b1413099a696fbe00ab6b46eeb714d2000af5d32d206e0b0e00a97a947d52f421500ad44f2da99d21a500a734a5ddea79f3000a9edc0d1eff497700a36f34acca1785400a5de1148608cba1009d6bb2b04c176af009baaad7a158167a00916269b5eb7866d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,114566,0xad4ecc0ad13a38300a777d0787aba6e400ab6b95262df6fa800a5872b6251a96d900a951481d959b53a00a33cd525486967600a5f8a09ec72fc52009f6467f7187b2b600a1cd57792518c4d009901607b877cbdc00978f440a9a20a59008d022425dd44a2f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,115620,0x9f22f7801346c67009f2e2da21a8d1b4009f358aa788ab446009b02307fb839222009b349665a16442e009b514db8f63f01e3e913a8b247e5b1380093b574909e051c200952a66875ec6de800a95e2adb083565100a3846f25d98c09e00a777878e1d24bf100a18e0bab0ba5f6d00a5547b58bb0410c009f3a8ee8212452b00a1e77285b1a2d5e009b63869c2da6a2f009d8c36612aaad9600955b2933882823100935a9b7940bafe10089537015ceb3134⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨245,116626,0x9b29f6f40ff8d31009b34f865164ee93000000000000000000097152d397dbb27500974b7ebf8ac586000000000000000000008dd19c8c5ca146300910ccdc54d1a65700a566480beffec18009f892ee6979f99500a37d83dc7b585e0009d908109331416c00a1597c72734bdbe009b3ca7f74fc51d7009df9928b3c5694f00976fcf87f7c3ce90099cccb21e83759900918fedcdbff05d8008f9b9c5d4c80fe4008588eb99f2ea03d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨272,116742,0x973d6fc39b486330000000000000000000000000000000000009347b0e31060e420000000000000000000000000000000000008b65b2be9d2561d00a16edf9fd999157009b90164132c0983009f8716705b392e0009998bd491ec1d70009d64b08bf1e65ed00974680bd270fb90009b0997a0e8586e600937cca2a5021f460095f8a41777cd8e2008d74be13d3d59e1008bc693ffcc1ee0900816f860875f75a2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116733,0x9d7cd8edf0eb7e100979ca5cc2def237009b95f36360ea6a30095a58f383a6fdb6009971a5e5e005a5a00934f2f2de41cf4800970fa5d30889944008f72e8fc87a45e10091e9af0493c922f00890d3396bcbf8d600879c4386061ae5f007d07002ebe0b9eb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117401,0x8f3872a5b6d1155008f43cd8e93c0646008f4b617b76ee156008b1987f4b3b8643008b4c1e6d74e62fb008b68b798ca646860081760cd864512ff0083f13b332ef562f0085465331a03f173009989c8f62f0b6200093a9a6a1fec3a7b0097a004902c847030091adb50fc60fbe900957462397ca9c5c008f5066295edd707009307d54db6c4d6e008b7ab09884baf44008daee9a1959d5840085779c9d457e0900083646478d85f86100796e7701b2db56b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117751,0x8b42e5484bce551008b4e47a3df35e800000000000000000000873384e1333628400876b7647454a09000000000000000000007f0d0ab5993bd90008139641a6c712cf00958cf4675314e50008fac875cbb659b00093a2fef0572c24d008db0ed2222b722f0091797654ba264cd008b561f281cad945008f13cbefa6e2c150087903d0bae5d31a0089fd0561d05e1310081c0b9dc5ea37e9007fb8f4db112d2090075b873cb04a3e89⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117163,0x87547306f23164e00000000000000000000000000000000000083632fe752021150000000000000000000000000000000000007b546e5f53b5c4d00918d40acd1cf093008bad1935661eb38008fa5bbbb9db1be70089b4d651ee71918008d804996f7503e600875dcee1d66943a008b1ea4291fd3cfb00839aba8ad070a370087123df987bee1b007d9274bd459293f007b3a85f7515c108006b910134c3299c1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116730,0x8d8bcb2c809d3780087abaa711dd1788008ba530edabec8eb0085b43ee529a025e00897f3c8e4165bd500835abeb77ed0b56008718c8419f29b94007f7bb4163cf22c10081ee64edab4e588007797a9edf51d57700714ea853dd3e5de0063449735abb2be9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117639,0x7f220662053a55d007f320e8faf0ee7f007f3b225c416cde30079b7e674e788b65007b1ca29b8b01fd3007b3c7b19b8fe6e8006dfdc48692066e2007334befaf77a6840073a662ed39d756f0089870b7cbbf302e0083a51d69db8bbaa00879ab826d38a9190081a5f879d7c708e00856a06ebea22def007f4151bffc5602e0081eef8d098ca77f007b509973e6ad248007d6234dec6045c40073e991e6161ac2f00675861572ebd27900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119246,0x7b0c99a48daee5d007b1a4147cf6de4d00000000000000000007593fbb2ef87420007707d296c1b26c70000000000000000000697ffa87513d4ca006f3e5e86fa4abd000857316c13f1f3fb007f8d4a0afce301a0083801b208d6502f007d87b6b0236a6b300814cee5a9617866007b234e08f9a8b02007dc5dc7e9ed755a00772ded50a466f0a007965bb0e2a2e7c8006ff8f40a58a924c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120262,0x75fa35cbd26cee900000000000000000000000000000000000071a536f1a29cc77000000000000000000000000000000000000658bf25f28c94ce0081568e1276cdca4007b6d63fbe60d699007f5fbae15ca9d910079655bdcb9feeea007d2ebea1a64f3740077074ebdfdd775900799d49e7e34f35b00730a1105f1dff350075543ee2935b938006b7c9a66766b6f10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120978,0x7d3722b3e5cd90d00774b04594ef607f007b3d35d5ca999f900754108e4e7f358f00790da5e97d43fd70071cf49b8e3acac20075654921e60684e006da21e2c6e1546500710d6c4011bff8c0061d958636bd55430000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1622478464533468422694960737214733658679814264072514658963830

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
