import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,26⟩
def factors := Factors.ofNum 5314 9934 5998

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨550,65538,0xd5c14db685c03bf000000000000000000000000000000000000d723f85c9bbe0ca000000000000000000000000000000000000d750b55eb5a2e4a00d9056c675a9a53700d3fc38bbc615a0500d95cee62d07eecd00d5534d36a97e65800d9d108efe4bee5c00d5c1cf6c62f65f100db34b0216ec61ab00d7259b34315be0c00db907f158ae68e800d75cd55fe1bc74c00db9e13906dcc49600cfd59251269dd08000000000000000000000000000000000000d90e3f70c2430dc000000000000000000000000000000000000d95f0f34e0215d9000000000000000000000000000000000000d9942ee520cf93000d759dd0220f46fa00d731dcc80fbaf2e00d7cd98ca2e9752500d7984c71a1d2b2d00d933752cb241dd500d90e8e163efb38f00d9979bff92e8dc300d9610b1d2d9ff1800db069678ace5d3100d9a2e2f48cb9d2b00d9f93b4029ff79300d1deabae4b9ed05⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨812,65538,0xd9753759b6b6de000d934c2dda01eea600d994688491e697200d94ba730d9b83a500d9a3ab970e57e1a00d94d9ee2673f4e800d99085ad42c094100d9265acd5bebe2100d9295db51cb225a00d71e01e16f996e500d332da6386ca09600cde208728b5888d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69742,0xd79148aa471101c00d7972fc58933c0a00d79b10391f963c200d5c33b00028ec8d00d5ecdaa329dbc3400d70249097d0fb8e00cf39d78a4acf51000d1e32b213d7d7ab00d34a1eada71223700dd4daf895a3bffd00d92319b4b10e53700dd3038230982fa500d904da684d1daa700dbff651f970551c00d79db45fab4a41100db76c97fe8d6f9f00d709cf65250603200d98beba0426aa0b00d3804dea972a31300d1f3e5cab03a25b00c91db67eabd2e5600d7923af8b9e39b400d7982213fc065a000d79c02879268d5900d5c49f26230955f00d5ee3ec94a5650600d702fb1c8d4cff700cf3fb9baf38bd3400d1e61c3991dbbbd00d34b9739d14144000dbc37a19c4c776000d923b3134b9b6a400db9cfc3d805921d00d905688183f026800db5c439c60eff1800d79ea6ae1e1cda800db007e2e994759500d70a8178354349c00d910198aaa0e57500d381c676c15951a00d14094f5e7f550800c92578a21e49aba⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨597,77561,0xd566c19f923062800d56c85a7a20daaa0000000000000000000d35b32b0fccd81f00d37b2b3179f8c4a0000000000000000000cbbb81a57cfc44800cf20579a944901500db930a17279217600d7527a587d2ede400db485b8e5c92ae300d70d6d17494f2f100d9e4b30c4512ba600d5707feb30b709300d93374d5ed2c73700d390380aabd14d100d711223f71926a000cfb1c690d868ed000cd89aa84499579700c53b3b9a40244130000000000000000000d568904c688ba7e00d56e5721b1f35800000000000000000000d35d590f280c23800d37d5fd661d1d4c0000000000000000000cbc6073e1a2d14400cf236cfc63ce04e00db12a551cb6a5de00d753f7aaed71f1a00d9c16e185cd2bbd00d70ea959e38640c00d94cd6cb9a59bb900d572534de48fff400d7a8785b619573600d39275bebddfba900d57aefc58621a1b00cfb522ee327e6f300cd11a71a87e5e2f00c52bf97274bf4d0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨623,83045,0xd30f220238a688a000000000000000000000000000000000000cfdfd75182f1c84000000000000000000000000000000000000c96267ce04937bb00d970e76401b2dbd00d52de87b84a35d400d9179c2e2223a5c00d3bd31ff39291aa00d77a6816c1c381900d3131aa815e13fe00d5afddab0eeae3500d1043a901ac43e500d347d11f81b136b00cb8e5592897548b00c9b6dbfd660514600c113717d5f06332000000000000000000000000000000000000d31141314a119e6000000000000000000000000000000000000cfe42032111aa89000000000000000000000000000000000000c96810fc35eb9d400d7f92a1e05fdc4800d53004ac750befe00d780c7568ed417c00d3c06e1c696dd6400d705583cd6654af00d3153e0aa697f0000d52c21ecbd8c05c00d10672203709c1600d1cb046f2815c4500cb922bf72067fd100c934f743a503b4e00c10e991d63d942f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨696,87310,0xd5848a013b1d04600d1ca2af9d59c67b00d518504fba29d3100d13e328241b36a500d3627386c43a20b00cf67f66dbbf38be00d170ab286f48d2500cd25f1ff8931a2a00cdd8ed30b6913c100c715090a390330e00c521a83eb77a7b700bb7fa36d9a946e8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,91256,0xcb7f9c5d691e3d900cb8c59348dccb2900cb94b6d4fdd01ca00c7bae47e28f349200c9070310546bf8500c91eb20e6dc0a8340bf5d27bbd181e2f00c1de967426915d300c3450d56439f4db00d37e432b74b313300cf2d5770ffd2a8500d304c3343635c4f00cd8b6ece146580100d131d57fe5a41a800cb9a69e86e3108900cf1c9fcafaaa16500c92db969fe8eb5c00cb2825ac211d46f00c379896f60fa3c500c1563dae735e36900b7e6ce5a411132500cb82e29f687c2b800cb8f9f768d2aa0a00cb97fd16fd2e0a900c7c0aa7d34a57cc00c909e60fda4512100c921950df399c1f40bf793271acf16c500c1e7db5834235df00c349afc84a684e000d3741b1f28e19f500cf2f69d6ec343ef00d1ff07266f4fea500cd8e3db05bd1bd900d12d6a9e06f5bb700cb9db02a6d8ef6900cf1be5097a3e4b300c9309c698467cf800cb311db3bf48a0a00c37e2be167c33cb00c15b42abd38d4c300b7f3c33f94149dc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨624,94437,0xc7a468ca0ee60d500c7b223bb6856ce30000000000000000000c3ecf951a97d0e400c523f7c4c333e890000000000000000000bd03f5a9a8b546c00bf2bb737015f09300cfc6398746380ec00cb610c5434ec83600cf2b2f5c4971ad200c9be6732a52649900cd51f1e5798d7ef00c7bbb50cace6e5000cb34792c93841cf00c5425a09fafd2b000c75f57903003f3200bfb995703d2d60700bd9a8cf7ac15a9700b51eab50bfdcfb50000000000000000000c7abe2827b3d18d00c7b9b0d64d154650000000000000000000c3f94be900d439800c52a5c4f5de83790000000000000000000bd1dba21bf55e0b00bf37620924806a700cfbb3b5b0f3b44c00cb66332d20fb73800cf25f1d9c3fd9b100c9c53cf21e77de000cd4dc14507779b400c7c34f5c777b7e500cb339627afae61d00c548e42cfa1e04400c764f1b4985761200bfc61fea358d00400bd9fd92d8a5774600b52b075d18491a0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨665,96044,0xc3d2a4418985360000000000000000000000000000000000000c12aea1f76a847c000000000000000000000000000000000000b99c598dc3abd7e00cbfad6738de359300c7872a07803485200cb48bb89cf6e51200c5e73f86011e7ac00c96ebd2397e6b3700c3deb8286d612cc00c74e88d2cb6735e00c1581b6a2a009b000c387d82d597c57900bba62fb0f191c4100b9ca26119b837ae00b1132f90d420dcb000000000000000000000000000000000000c3e908552459c58000000000000000000000000000000000000c13e37ed5230293000000000000000000000000000000000000b9eac0abaf14ee100cfb20453c3a887000c796c7d6628769e00cf198057ea98bfd00c5fb9c7a77b424a00cd3a0c06d2bb96000c3f54215d79c3af00cb1e783a421dc9c00c16be3ff1d437b200c74f8ba61578f2200bbce71a2b65630c00bd8852c963e37ef00b149d611dc41f23⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1568,96753,0xcbd80309998f52100c3c58e589022c6300cb2fd69472f604d00c31980166f934e900c94f8c000ec9c3b00c113bb39be0634b00c72c1272513e0f100bd8137dca89147b00c34c09cd2cc505a00b7942c65cc94c1700b9749ed9c01a8d300ad3ebc6360e9131⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨920,117284,0xbf06a68e2a63b1400bf114dbb202875200bf184cdca5e443e00b9e37e838461b1700bb1f96f15d7249700bb39b5c6ce5e30240b17aa4730d6ef5100b3ca91441966e2c00b536718029cf2e100c92c67c8ff05ee700c366947913c6e7700c73eda129024bcc00c16bb86fe7da6ec00c51ea2f89fe262300bf1d1125bd9a9c100c19de249ea1742b00bb4a490062d069400bd654edce2f98c900b5681d1dd5f6e8100b38662271f88c9400a980dbf36f5877b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,114579,0xbb0c2ecce243a8100bb165212eb7fb330000000000000000000b709466bb4a94c400b73b3c8949888bd0000000000000000000adf38958985d64300b1169e11748ce9a00c51eb6844ca4ed000bf524bb721b1eff00c3376516f7c617300bd5fb6c88b3b8dc00c12099fd0a6b24800bb1d67e3b0e8eca00bdb63a1cbb2f10d00b75c9ec7fcb859100b9aaeb2fdf1be8600b19d68f6f15806f00af98554afaab91e00a5a2e04d97ac102⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,112900,0xb720a046e07a311000000000000000000000000000000000000b33d46edb963b40000000000000000000000000000000000000ab7505394ee26c900c11d37e99f637d500bb5047a7fb45e5700bf3aea6d923e84600b9643e86a34d80500bd2aaafeab7278c00b728e0e1210533a00b9d2a135378d55500b36ea46680f9e9400b5d75ffed4783d100ad7f8175e9ab0fa00abb9096ff5aa57900a1833ce793d3144⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨358,112095,0xbd27b62f89f5ea500b75aff31776c65400bb489dbb4305f0f00b571f44aec8809d00b938ecaef10ccc100b3346c45fdb7ae500b5e3336f774fe4400af68e568b3ccef000b1cb796f31a7d7300a915dc971c6ffd500a79f2a253562242009d2270b400a444b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,112776,0xaf1f37b11b34b4f00af2a21a4a11cce400af314ca15f2e64200ab09093c1f44e6200ab3c11abe31fad800ab59259bf22909340a1525c569f111ba00a3d7395d9758def00a541a047a1f963300b93795f745ca1a700b36996346a84b9200b756e2d3219df7900b17c8e30b75d20f00b53fe11b6d5a0ec00af362ecb7e87d2800b1d925f8530b45a00ab6b9943dedb5cf00ad9127bcac1f7b800a5764474da0657a00a36f73b60908d4e00997a77baff49741⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,113675,0xab2993470823b6200ab346176056c8f60000000000000000000a71faf106e4846400a756f987e870bae00000000000000000009df470932bcef9e00a1217bbf3ada1f600b542ac5b6233ef300af7252da06e7e4c00b360bfaf21b88c300ad838e18b469b9700b148adc0f24ef7300ab3becd5acde92700adf055af3bcc6f700a77bee3daf382a500a9d5dcbbc9b299700a1aef22e0e358d9009fb507582d6439c0095b576ab99b1659⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨297,113819,0xa7403ed828ba1da000000000000000000000000000000000000a35657b5c14b3100000000000000000000000000000000000009b814a7c8a2989200b14ebfda86f202100ab7d7b86d2a9b8c00af6e31f7ee5f69b00a990320ac9965b900ad575e0729b757b00a74939e30ae846000ab0760518ad58c300a38cac8ec18e50400a7029c618db669c009d91b04514dd55b009be3f135b04360d00919909f9869993a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113893,0xad5fd876f7ed71c00a78e045b55f84ed00ab80877fd07d6ca00a5a11b058909fc700a9677fafe1dc0fa00a354fa03730a27a00a70f93e1b0e01e0009f84ed277be6f6600a1f7cd9cc6e63a60099227333fb163d10097b732431ad0741008d2508ba3414e82⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114637,0x9f400e26ebd158c009f4b9b4bc4f2661009f5350bec3a9816009b2826d3b58515d009b5d32581c4db6b009b7b2f203938bf80091959c580b07ddd00950cbf8fb9483990095609763334d08700a96f52b90dcfcd300a39e660943ed0ee00a78d8556d8dee8400a1acb364f308aeb00a56cdb2581ac9b9009f586ba002beeeb00a3093e83ac9b882009b8e079c240ed68009dbcb76a2338713009595c4b875b0f1b00937c8263626d67f0089986c9451df2e1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115072,0x9b4c289bd42141e009b57c9f83c988d0000000000000000000097447c87b7546c900977f38075d014e700000000000000000008f247bbeac2dce9009153602a0217c0100a575030a84fab2c009fa421e9677c4eb00a392f1dc5454849009db27b85156ca8600a173ba896c96160009b5fcc8c84241c7009f163d75939a3d80097a5d3b4757121e009b0744b5423f17d0091e57c2a0f7af65008fd7726bb22f0040085eb857acf91e32⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114572,0x975f418c1e0151400000000000000000000000000000000000093778f8531467130000000000000000000000000000000000008b72a722bb93d9500a17738650f69938009ba6c18f1d167fd009f976484d6b0bab0099b83a2c893049b009d7bd27207d2e94009768d9d98eac4dc009b21f9b6abd5b2e0093b1f32e2911fcb00971c322a77980e7008db444407fed34f008b511c1d5603975007bc51ff3364b5e5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114198,0x9d772d0e53fb1a80097a6c7ee6859dff009b9825441c4dbc80095b8ed7747bc1f300997bc7ad0139aea0093668b858846ee200971ca88dd2ae072008f9208d4e5567c0009300968de6dcccb0087bc0ca0f567ff600816aeb830f0f3f0007371fbcfe8d0fd6⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115117,0x8f2c8eca31b7ce3008f3d22a304082c0008f46858446265670089d2c0e18ffc3b4008b2dddb4ce9eded008b4f95a96760456007f15b71e3f6cfd300835052c3ea9f1bd0083cc1b474c19937009973b099f21437c0093a166174060fde00978efafb7411b4c0091ab80446f28a5c0095678b09831f033008f4ceaca52a63370091f6c937ccc4a4c008b64e2ea54068d3008d70895f32295ea00850aa4a982d440d007778954e541fe6e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116709,0x8b16d280bb42fe2008b24f587c42d8b0000000000000000000085ad7faed14e3200087184201b5de56a000000000000000000079a25fb6d806534007f5ace5b612f6d50095617c49c3e83a0008f8a9b9815b881e009375de5a1d9ef43008d8d9a30b0581ec00914b3c2799bb98d008b2e54250a46826008dcdbfebe56821b008740a110a384de9008974aa61aae96fc00811305fe61af49b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117715,0x87072209b1987ab00000000000000000000000000000000000081c0624c43ec40400000000000000000000000000000000000075af6a010b09bfc009146e6d6a121315008b6b92d4684c3f0008f56f30aedb4e3700896b584131aba57008d2db1c4b891cee008711b572f08fa5a0089a51b1b9ebff9400831afd2c89bb96e008562c73f97ff8c4007b9e9944ff296210000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118423,0x8d2968691c7a385008749e80d6c8701b008b35c839d959ee6008546eb8457af66400890d1d204e86d210081e2496300cfc4400856c85f94389b20007dbd5d2c348582900811917d5464bdb6007301df70b11048b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 466559868908788591210949171073389107241318777890946803138223255

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
