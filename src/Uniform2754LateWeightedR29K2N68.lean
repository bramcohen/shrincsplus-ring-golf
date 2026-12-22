import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,68,29⟩
def factors := Factors.ofNum 4261 5115 4417

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d3414a05c209247000000000000000000000000000000000000d5414a05c209247000000000000000000000000000000000000d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨45,65538,0xd573e4afc0f779800d545f3cdf7aca4a00d5f05c06430db5200d5b32871f13faed00d74aceb16d7099b00d72095620541c0d00d7b77d9748b3f2400d7799c7a854e34400d91d48e6592aabb00d7c5470f50d837300d91f09c7ce32eb200d324624f6582b66⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨38,65538,0xd77b5a3347c481100d77de7c1f56942000d77f94fed39fd2900d7420c5fbadc52c00d74f65c13dca07d00d75700ee8ebf86400d325b166fe7d51b00d5141c07ca17ea500d55a4463027764400db7d764dca9832900d75ea36a9edd21400db9e7d7e128c4af00d77a85fefdb51d900dbb0b7ce30cde3700d780b96ea6baf2400dba256dd017de8d00d75bd48a634da9b00db46495f154e8df00d585344638f43a400d7397095605d0b500cdff7c47ccb53c800d7768781b3e594600d7791510618a55400d77ac24d3fc0e5d00d73d6418efd20d200d74abd7a72bfc2100d75258a7c3b540700d317063ec33feda00d50cc673ac7938500d552eecee4d8b2400d906fbad28a9e5700d75a70d492dc46400d91e23a1195cd7d00d775edac9d6a73d00d92b3109ae0841600d77be6bd12dc05800d921f74d3409dcd00d7572c43984364000d7c3d3dfeedab7100d57ddeb21b5588300d39af59ec0bedee00cdde6843324a178⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨45,69021,0xd709a5cd4bc646400d70c1592a3f47830000000000000000000d5561bfd6f3310100d567789e0ed8aa60000000000000000000d126607e2486c4b00d1cd15d891cd4ce00db9b72edd49ae6800d7687671fba247400db7d1126dfee42100d748d823b30fee400db48ebd34bb5c6a00d70dc147b30a98b00d9f9fc3690b5ba900d572bba3c27b66800d927e30e3fa14c500d3282555ccf6d7400d37018ca64bc78f00cb76c663864e57c0000000000000000000d7012f80219de0500d7039822228ecbe0000000000000000000d5467891a014f9a00d557a56751f2d5a0000000000000000000cfe6e6ba7c1254700d197e6642f2612200d91e6cccfdca7e400d75f429561544e100d90a0f115c0df9e00d73fe0e40b66b3600d7cc990c4a2836f00d7053efa3d27d0800d763b069a66b33400d562ca192cb95d700d5a09877e61409600d30cdca33cca27a00cff90e9bc6b9ea300c9d7a660a1a149f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨43,76407,0xd5138f33bbb84ac000000000000000000000000000000000000d337ffc3e203e0b000000000000000000000000000000000000cf2bbac3c2c1fa900db186042e42471e00d5da7e175dccd3e00d9d42e0a845532900d58421f4b08927200d9667e0160d6ba200d51622ceb4ce17900d7e1cc79fa9771a00d346ef0391a241800d5df9b34cff9def00cfa585c281f7b7500d110bcd72f6395b00c7e3456fe2f5d1c000000000000000000000000000000000000d50039e4e989614000000000000000000000000000000000000d3176c9f44567d6000000000000000000000000000000000000cdb5351a4cf356a00d788fa6364273ce00d5c37d7e687694c00d7495ca844a1f9500d56e96645a2ad8800d5f9f1373f4df9900d502bb04532ffd100d55586fdd20d2d100d325e4e18401fff00d354d081756288000cf4e527b94fbd1000cd798b2e3936eec00c7190cda0f71a26⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨164,81847,0xd592ef56718167d00d3b1875d9a9195500d53c652eafd528b00d345b6c3080deea00d3c221b3dc9d0e600d19e953b1a1407400d316337ff69838900cf9ad637f64e1ba00cfef950d103d98c00cb6ea42245ba9a600c9e1601bbf2936c00c3311dc39500ca6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨374,86012,0xcf16b629dad0ee400cf1e0bfb58a38a800cf22dd4778da28700cba69e68a4082f700cbe0b6b265b72ee00cd00e85ca33a65200c52540813ca945e00c763bd33d2f6ad100c7d53c45820bc6200d5b57606bc6ec3500d16104581633f3800d53f743d4d6906700cff429ba12da5ae00d39d43217f7f15d00cf262584345775d00d1bf3a96d3ae8e300cd0b6904c6c532300cf425616b00a3ef00c90d591b98f123d00c79cd83d3071cb800bf4e53d1cfb771d00cf17648a833f3b500cf1eba5c0111d7900cf238ba8214875800cba808bce9cd51b00cbe22106ab7c51200cd019d86c61cf6500c528f403ccd57c700c76596f51b0cc8500c7d71606ca21e1600d51665d8de9dfc500d161c2d4e4291f600d398c3ae5f6753d00cff53b18a6ea65100d3098576f934d7400cf26d3e4dcc5c2e00d1219439dc8b18600cd0c1e2ee9a7c3500cda6ffd28c3206f00c90e45fc3cfc31800c5ff54b979d959000bf5264cb4b92f01⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨431,88854,0xcb7d84f49418fea00cb86c34a0fa1b740000000000000000000c927b2046f77f9300c94c03529df8c2e0000000000000000000c1ffed0bd80235100c3f1a4dd342900100d34019a3d79608a00cdfdfdc63b3c78c00d1c4c53d9ecfa9600cd5d97bb70472e100d11bade9fcfcb4900cb8d2ee7bf00d6f00cf2dada5cd70c2300c9641f955db624100cbc0383996f40a900c55a6130d7b530300c3f7642f3f71faa00bbaefb0ecbf7bec0000000000000000000cb7f21ceef9223400cb88642cbaf47c40000000000000000000c928eadb52968d600c94d4aafa9640210000000000000000000c3007ec84c6e50c00c3f2bf0c46c62c600d1985a544556f6900cf0012b9a7425a500d1225c2ba4c8d4400cd5f0e06d35c1e700cf6d2a89465e23600cb8ed289b8f7d7000cd86b6957192a1300c9657029d1edf5400cb2486aaa534bba00c55b1aefaef3af400c33f30a51b0f73b00bb851ef70ad340f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨478,90211,0xc90343e005bcf72000000000000000000000000000000000000c5a34474efb38d9000000000000000000000000000000000000bfc3d30e918067200cfb95999d2e785400cb5d72d6851768300cf33afb4b4e1e2d00c9d8442b737a4e200cd7c16cfce6b66900c9081b42c93204e00cb8e8de2e65473200c5cc6273a3f371a00c92096d0f50429d00c1826120bedd8ad00c13ea927fcef35e00b7decdf9bf687dd000000000000000000000000000000000000c9048ab4a5d41d4000000000000000000000000000000000000c5a484ac4db534c000000000000000000000000000000000000bfbce8218eb7a3100cf19d0eae4604cb00cb5f81c371571ad00cd8b0a526ae3ebb00c9dae473b23305500cbe9ab175eca73200c909662504ea3ed00cb023a2decb311600c5cdbd02bcfb43000c778b92fc405a5800c17f4ad467991c600bf92224a97720ab00b7aaaf1a0851213⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨509,91168,0xcf4b79ec74a539300c7dcc941b64fa1700cdc8bef5957055b00c73daac05e351c500cd1507aba3da0fd00c55ab73dae686c500cb1912a9ed0a16500c31c39c1f7fd87800c779bb3882f3bcc00bd81f89958bdf7200bf91aee247fdb2500b3d3ea5d262b2d9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92460,0xc18dfdca42b27e400c19a42a1354647200c1a251717ff172b00bf07f18bd2138cc00bf302282c97c39c00bf470905c9c823200b77ffc104337bb000b98cb628fdb8a2a00bb021887e33c9c000c986f719a27c05200c5327ad4f6dadec00c908bccb7dbc82e00c390729a6cdf53600c738a441259bc7500c1a7ced310d1aaf00c5306d46152931f00bf5591298e6da3400c17d30eb6e3a5cf00bb26a83ffcd40b300b9a73ad994dd7af00b1833027d582a6100c18dfdca42b27e400c19a42a1354647200c1a251717ff172b00bf07f18bd2138cc00bf302282c97c39c00bf470905c9c823200b77ffc104337bb000b98cb628fdb8a2a00bb021887e33c9c000c986f719a27c05200c5327ad4f6dadec00c908bccb7dbc82e00c390729a6cdf53600c738a441259bc7500c1a7ced310d1aaf00c5306d46152931f00bf5591298e6da3400c17d30eb6e3a5cf00bb26a83ffcd40b300b9a73ad994dd7af00b1833027d582a61⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨414,93325,0xbdef698750cc17100bdfd4bd338cc1b90000000000000000000bb5cdecd317f5c500bb8cd765ab9232d0000000000000000000b5377771df5bef200b7197efa6235b3f00c5e5511da1dbd8000c17af46c49dda3300c545e63b93ed9ce00bfeb66a5b209d7500c37f79352c9053b00bf037af8de2479700c17ba223621e77d00bbacc14c78220de00bf02f5bd88a496b00b7824a889231dde00b7223e59db858cc00adda31979fac27a0000000000000000000bdef698750cc17100bdfd4bd338cc1b90000000000000000000bb5cdecd317f5c500bb8cd765ab9232d0000000000000000000b5377771df5bef200b7197efa6235b3f00c5e5511da1dbd8000c17af46c49dda3300c545e63b93ed9ce00bfeb66a5b209d7500c37f79352c9053b00bf037af8de2479700c17ba223621e77d00bbacc14c78220de00bf02f5bd88a496b00b7824a889231dde00b7223e59db858cc00adda31979fac27a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨482,93305,0xbb3d2f90b08356d000000000000000000000000000000000000b7e461941a8cd98000000000000000000000000000000000000b30a9e7a843f6ea00c32b1edf02791b800bdd329d90e2933e00c1928a66437387c00bd2fefee3cc075d00bfdcc0edb62fec800bb43d895ca1cb9000bddde329b2d917b00b90c48f98967d0100bb4ab13dd2371b700b3b5df0eab7f52900b365af576adf69500ab0e60f6b424d37000000000000000000000000000000000000bb3d2f90b08356d000000000000000000000000000000000000b7e461941a8cd98000000000000000000000000000000000000b30a9e7a843f6ea00c32b1edf02791b800bdd329d90e2933e00c1928a66437387c00bd2fefee3cc075d00bfdcc0edb62fec800bb43d895ca1cb9000bddde329b2d917b00b90c48f98967d0100bb4ab13dd2371b700b3b5df0eab7f52900b365af576adf69500ab0e60f6b424d37⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨575,93156,0xbf72fa8aea0dafa00bb21e2fdfd4dae000bdf3b9a960e0a8600b97967d991b52e700bd275d979b8467200b7900e592f76fa900bb24299604088d900b53f0f0d8bdda0c00b78186f346412bb00afb9a9ef783527000af97a085e51567200a71095dcfd7c904⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨343,98734,0xb5035b9ba10df0100b50b538cb36a35800b5108f5330e98ac00b1449799f3be02e00b1756ace37c6acd00b1913cae79dbfdc86a9b750e518227db00abc8388f8109cf900ad2b396c907a86c00bd4be791c93404900b7c7c261c5ab31400bba4ae22d9ecfb200b716a0c5c2e503200b9d0f3ceda541d400b514201add529ef00b7a8a11afce769600b1a2e3f7fb9870a00b3f7b1b422b7afd00ad56bf1fa421b0b00ad09aa7de7ba1db00a394b3dcc2d42c3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,99914,0xb146d693badf84b00b14fe02f7d04bbc0000000000000000000adb1c18d5d9d3ff00adec594661c28030000000000000000000a76d49deab823c800a9465eff61c653700b9a4f2a8b43b83500b51d3b5f14df4b500b90824cffab54bf00b359c14c0bb5d8600b722d831691c55a00b1562a985704caf00b50dfbbf2e4091700af09a8d1d0c4fd600b15a6e0bfabea7f00a9c19ba8aa9f29300a96eaf3615b6e2200a1095b9b32eb0e0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨381,100165,0xada87a4a1a849b3000000000000000000000000000000000000ab2fdfda0c1ef12000000000000000000000000000000000000a53d20a5ba7785e00b70af10c438cdaf00b16698de01372b600b54ec80954353bf00afb30c0fa4ef6e400b3720ac07a5a1f100adb13792e0a5dc200b15a8ef77e87af600ab4ff0e4345089000adc0e01668d04eb00a700dc50c6e6ec300a5d39d26a02e593009d33280d7e333d6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨458,100439,0xb3573e7ce2340b000adc85ebf127dcb300b1ad02560fd3e6e00ad13c5e6343a80400afd73c51d6a697300ab100cff448fbbd00adb19ccaf1f915100a794c8ab1e52c4000ab0b0427c1f986800a309a232030f82a00a311b2af6aa310400994005cf92b2793⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨325,101526,0xa7393965a57611d00a742d9dbe49c12f00a7492c72717d02300a38051a7bb8c1f400a3b98ed3c97fa3400a3da2c013d23ae8869d05c15fe880a64009f0b8c1f8485795009f5dc6af292d76500afbb624af76448900ab223e4b15bd22600af116c1c16f83fb00a95962d85f315b200ad2647f03b857b500a74d7b2e260355e00ab064a62da0ed6d00a3eede17f10883600a731a05a8246b42009f9019cd853fa84009f4736bfdbd0a800095e0ab11156d139⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨298,102357,0xa38cb221a1bf34700a3979c93ce52dcb0000000000000000000a1031bf8c4762c200a1259b2af652fa5000000000000000000099b83b37e568a33009b832847a1f15ac00ad17b8aa8f2c2b500a76a226cb33c9e200ab56d7bd784517b00a5acd273c6f681e00a97109a21ce598d00a39f35b01d65f4700a74f99caa54d77e00a13c8ba31c5193000a3a7eb5a6f7b26c009d092f42097a1ab009bc7a28027ab7f200933dbbdc0708d7a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨358,102393,0xa1036bd28b540190000000000000000000000000000000000009d6e1c05a4d9b5a00000000000000000000000000000000000097808d968a665d100a9631d959ac555e00a3c85f68ba44aeb00a7b3e3e99eaeff500a30f08213f40cc000a5d815f0e3cdbb200a108b6d8888b72000a3b20d2518c3107009d940ee48bc73d800a1152ade98e16a5009933420f17e38b4009924f5abc175950008f744c2966c08ab⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102533,0xa5ca8d37a0bc3ac00a123f3bacfa893000a518d9d0b99efb1009f59edefe08ecf300a32eb94ea3ec272009d4f431824bb20200a111eb22f8793180099ec1fb8d7c7fd8009d4d7bfd5e59e46009543cf23e8650d800955a74eff7f9d34008b6c057fb91b3a2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103200,0x998947f9499c83c009994a38edd80b2a00999c37ef03853740095e784381effc34009715517596a2b030097284a53ad851c7008f476b7ffdfb26a00915e4697f284d590091bbbf9c25a0df600a3252d6198dedab009d745aa192c95b500a163f089a583025009bb4522cd1f167d009f7a19b245083390099a13ce93fcef49009d4d95a0b5964af00973436a1c91ddb2009984fabbcea9c9e0091f7087a874693500918793472bb8aea00891266bd7e352ef⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103443,0x95f78a56239952a0097025dd97f31d4f0000000000000000000934d8fd11ab64d6009377054ca5d9d5e00000000000000000008d1bb59121eca72008f00bebf6fceb5c009f6d8eab7b9f5120099cfd2adb8c03e4009dbbbb4c0affbad009910232b18d5342009bda9a3cb984bab009706e2ecd21ecd50099ae34c00e0412e0093922650286e3b400971130206843049008f56c70c4a54a1a008f14fbe22b5b348008573cd62394aea7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102883,0x933f0cafab9d7220000000000000000000000000000000000008fc031c9e8ecd700000000000000000000000000000000000008995f7db50fc164009bbddc4a32e06d200971b09eae7db492009b0fff047f6b18400954e4714fd4a04100992541a2e44ae520093456e1baaedfbd00970c780d045cb5a008fee6b8c833d83f009353ea85ba5130c008b6a32579d9d1a00089ec2e40bba190d007d921b3c099a8e4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102807,0x9908119c46ce8f100934efd0e2c76b42009741a575800d54200918a6984a59f2870095579c7370a4b54008f793bcbe21152700933167ad38d0171008d0abb1eb4ed923008f5d7698be5d6e90085fdc89f0fcc4aa00831ade25de7f8ed00771eb48aa7d36e5⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104124,0x8b708ee67488d58008b81fff365e42cc008b8be013aea77c100876deaa4726c5e30087c8cba205f3a100087f5896c87d988f007d4ee703855ea3e0081862126ec6681f00830a1e51c62ab58009531c0a1991cf55008f81ca0814639e700936d5e0a8fe46df008dbb614fd1f785400917781c59702f12008b929ab0d3963a3008f35ef21bb92ace008908e6b04cb9147008b2b17dc5bb11ad0083341ffaa58670f007b09aa03e58d8ee00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106116,0x87825af29793684008792984b3706b3a000000000000000000083821edf652d4770083ddbf5d4afdcb3000000000000000000077f8867e8a59bc2007d924a13012783d00914e06e84149eba008ba2211bbfb9b1b008f8706d11fd030a0089d5ca7127dfe17008d883edaaec0f8400879d6232e39691e008b3f828c0d7e76a00850b24d7452ebb0008748150958b3977007f3e23736c4fd2f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107424,0x8395c0c8f4b3cfb0000000000000000000000000000000000007fb3d7cbabb55410000000000000000000000000000000000007504201a2537bd6008d5e33a59f788300087b41bd60e30cec008b94ffa9f2a76a40085e3d6cf21d8c1a00899119a242931560083a313aace19580008743755f7eb83f30081054e619e2401700834a7eb9361c5a90079e0ed7cc99786d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108497,0x8965434a54df3fe0083bb05ae60a9c710087982de53cca4800081e47edf8d1ab7600858bd10195b6984007f9680a5889c3f4008330d4accbbfc87007bc127591bad4a7007f0f19f20cab1e0007136f9544dc1a780000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 986295411630458933912474768738694250490021986805189157144426899

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
