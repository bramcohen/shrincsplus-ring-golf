import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,29⟩
def factors := Factors.ofNum 4282 5249 4457

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d349b4c39812b0e000000000000000000000000000000000000d549b4c39812b0e000000000000000000000000000000000000d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨57,65538,0xd57952b212c23db00d54b702f8b607cd00d5f795cc966985d00d5ba74f870d55d300d74f8d60badd95f00d725586716c4f5c00d7bd7d5ab68a0b800d77f828d2ec5c5b00d9208001fada42200d7cac226d77299100d91e8309da5d4a200d1f11ed180215b4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨47,65538,0xd77a4c3ff2a48d800d77ce49759829d100d77e98e961c593800d73e3a6e4d167e000d74bc931f80732300d75382ca1313a9c00d1fd624a3a5a01200d5022c06f412b5200d5492d8d5052d4800db7e70e744d953f00d75f72193b53b9d00db9ef9e5c57e9bd00d77aca99dc9faed00dbb01f02861207b00d77fc22c80d2ae200db9f96f9f28019c00d75869b31f4561600db3f4a3b8c7ff0500d574a259370ef6100d706c64565b966e00cd903c6d605def200d77648e0ada7ebd00d778e1381485fb600d77a958a1cc8f1d00d73a5d4b90a42af00d747ec0f3b94df100d74fa5a756a156b00d1e558a2e25609400d3f8533a3c236e300d5432b237a51d6900d90e94efa74daa500d75bf4c2541367700d926027538d4cb000d776f7a2b6f38a400d932a7fdedc347200d77bbecd3bd60c600d927b19cb8507d800d7548c9062d30e400d7c5f8d55d9826c00d56e9fef610df8200d361a2f62cb170500cd78e66c203ed90⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨53,69230,0xd7008991ff9fde200d702f8cf1d206c90000000000000000000d5431824adfa60300d5545f6000ae5800000000000000000000cfdfea22bb8aea500d19220c917ebd4500db93936e380a86b00d76131492801bf400db74295278f0dde00d740a330c1aa79400db3eefa048c30a800d704a432eb5bbe300d9e44b22bffb8a100d55f95cc6dae74700d912ef74ecbd5f600d309748049b491700d31a10de8e6647100cb063a8eb1706e30000000000000000000d5f384f860b16a500d5f8579198ab2450000000000000000000d536df545b1c2f600d547fee958604f90000000000000000000cf943a1dd55f4cb00d16a6eeb20f62ee00d9205d953e3fcd300d759afc0ac8747600d90abb9021dfde100d7395dcec21053100d7ca857ca9fd93900d5fba64162f522c00d75d99d8ba1629600d5531c2cbbb227900d58db18701a17fb00d1ea152166fbe6500cf8dd7e1d060a5700c95e377f38b22d8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨50,76802,0xd3fda9313e389a9000000000000000000000000000000000000d317173769f462e000000000000000000000000000000000000cdce55df3fa3d4300db0a7e231e4fede00d5c2012d42acbe900d9b982c6b8c038c00d56cd76ad16011a00d94de746fa2088900d50155b94eb42eb00d7b77306324188a00d32582f68647fe100d5a257ae8b83c6a00cf5945823d99c6b00cf7eb7bdf4ceeee00c735383b30f2062000000000000000000000000000000000000d3e05c42114ea79000000000000000000000000000000000000d1fe427edb51db5000000000000000000000000000000000000cd5e0e92e6bc75a00d77f770e1c4c10c00d5b0010ad3736d300d73eed632dc486000d55c316794782d000d5e3f96738db9b000d3e540d1683725500d5400e88348941000d30d2f2cabf861700d331b4fbd78b71200cf1c85666f7eec900cd11279f5e9c04400c5829d200f26c31⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,82437,0xd57ae59376b0ad500d3922c397c69f1b00d5261428a8f479600d32b15a31c453ca00d39ade046a20dbe00d175f753f72a39500d1ecf62cb35b90a00cf662dfe05a520c00cf9ce9ca062617700cb1b966ceb0bdd700c93f762d954cefb00c17bc4b53c1e928⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨353,86848,0xcdde20145a3b22b00cdeb5bc67e0d9e900cdf40cb7943183c00cb56979cb438d0900cb893db663de94500cba6199e9a247cf00c39d041a7c2215900c70718ea60d1ac500c75ee245b04248600d588250b7469c4500d13b3b2ae314c7500d51afda711d965600cfb8973e3b9458100d36773f896bfd1700cdf9f88e156235a00d1796b533c81c2600cbb869b86f98dd500cdfd5a0435b302a00c7949c274ece0af00c70ae8ee3603d5500bda80a74463b84900cddf497a5d47fb800cdec852c811a77500cdf5361d973e5c600cb57c267b7c5b8d00cb8a6881676b7ca00cba744699db165300c3a539ced6e5a6800c7087e2142cd34b00c760477c923dd0d00d3faba5650ade1900d13be255afd4dd400d36fbafcbd2a0ca00cfb9848e7bcf9d000d1d53d12c08a05b00cdfb21f4186f0e800cff0f635a2a73a500cbb994837325c5a00cd54f3c38ed937b00c796015e30c993600c551c8332033d8700bdad615ea3d2f87⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨407,89935,0xcb36c324cdaf25b00cb3ed092fcfa9a30000000000000000000c7c6e03eeb92ccd00c902106cc53627e0000000000000000000c15e01b6fb9ca1c00c362d6ff0ed421d00d312ab3af1434d600cdb37727b258fcd00d17ee90dcc3409c00cd2598f7b8ecc0900cfd594ae427ea6900cb446961617366100cde3a50f3abcb6a00c9166d31a80ec4400cb54491b2eeb8a200c3f77bc9e322d1200c34772fb60cc69300bb0a9512923ed590000000000000000000cb3820d89ef432900cb4031b71a341630000000000000000000c7c90429b8be5ac00c9032e5c54eac910000000000000000000c15c7f38e2a1fac00c364486211ca56d00d163ccf33d98cdc00cdb54bf8737d2ee00cff2d9b98c54f4100cd26d5be6d488c800cf33182b8fd74ca00cb45ccdd3c2d93600cd3e7113dd97a7f00c91792bae4b69ee00c9c46c5ae345d7600c3f9308374bfcb900c1b4f4ee6da5edf00b9e7063ac36acd5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91413,0xc792a39586bebcd000000000000000000000000000000000000c5360cd7427ab9f000000000000000000000000000000000000bf2a95a7aab6f1300cf68f08817594bf00cb1c3a40ea774fa00cdef86a7e678d7e00c9797d66e51a17c00cd2b778b824cdef00c79abbdaab4e9e200cb30c9e024c8d6400c5579bd3db696c200c7a55b90c03bd5e00c10b3d6353fee6300bf8c77dde88e67e00b71bace273b17b4000000000000000000000000000000000000c794e6c50e6c3ec000000000000000000000000000000000000c53779301a05ea9000000000000000000000000000000000000bf266e9574dd0fa00cdd418005a960a400cb1df42df02dea500cd4321ee614a8f800c97bb805c87df2e00cb87fe5831be7a300c79d05ea538f42400c991767d849887000c5591eb5f67331100c717e60b9bbed2600c10a550a7d460cf00bf02982384fe68800b700451519ebc61⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,92348,0xcf06219d26318ce00c7711865338b39500cd63d2070dfe1bf00c5e3d595f10a2e500cba6bae7100003700c5014e68445487700c9a0baf1803b9bb00c194cee702cf1a800c70aec86c7910b500bbf1a2f62e01d1f00bde4100e78d26ac00b303bb3803d4674⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨772,93610,0xc11940c259bd66a00c1225ba739f381200c12856848c78c7600bd623cdd66fd7c000bd9b7aeb203c77300bdbc1899292c2f600b5d5204f41e256d00b7e92cadae16ce600b9419c586fdfe7a00c922bdb056bb0d400c3c57af1e4a330300c784157a1720d6500c32374a4a4d294a00c5c0de8006d844800c12c697c4b7dd9b00c3a7f9af365643a00bdd0cb017533afe00bff4cc54bc70a7b00b970bfedebd848200b7e548829e1416900afa14c88038208400c11940c259bd66a00c1225ba739f381200c12856848c78c7600bd623cdd66fd7c000bd9b7aeb203c77300bdbc1899292c2f600b5d5204f41e256d00b7e92cadae16ce600b9419c586fdfe7a00c922bdb056bb0d400c3c57af1e4a330300c784157a1720d6500c32374a4a4d294a00c5c0de8006d844800c12c697c4b7dd9b00c3a7f9af365643a00bdd0cb017533afe00bff4cc54bc70a7b00b970bfedebd848200b7e548829e1416900afa14c880382084⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94505,0xbd4e5820b1aafca00bd585259942cd870000000000000000000b9be40fd658e03e00bb006b4c06fb2a30000000000000000000b365f4d4516609e00b54ebd9dbc5a82e00c55901d15a8785c00c10bfb0950ce64200c3c8991ee7b89a700bf55c198e5803d500c306ffb796080a300bd5f458f8c286db00bff940fce28123b00bb169816310e0c900bd477f63312d2e100b5d3c058c39867300b53bd86d97106d900abed4b6cd2e46130000000000000000000bd4e5820b1aafca00bd585259942cd870000000000000000000b9be40fd658e03e00bb006b4c06fb2a30000000000000000000b365f4d4516609e00b54ebd9dbc5a82e00c55901d15a8785c00c10bfb0950ce64200c3c8991ee7b89a700bf55c198e5803d500c306ffb796080a300bd5f458f8c286db00bff940fce28123b00bb169816310e0c900bd477f63312d2e100b5d3c058c39867300b53bd86d97106d900abed4b6cd2e4613⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94509,0xb999a792c6bb94a000000000000000000000000000000000000b72a345364fddff000000000000000000000000000000000000b127d31ffd7d1b300c19647ddf84624600bd3b90a4a15513c00c10d573adedc0d300bb93c9524455db300bf385c726e7c10d00b9a2e2b6b317a0b00bd303aa49353f3100b74d752ac98337600b992617537b751400b1f94e90f0a4b3100b174dc72526cd6b00a90ba959b936ee0000000000000000000000000000000000000b999a792c6bb94a000000000000000000000000000000000000b72a345364fddff000000000000000000000000000000000000b127d31ffd7d1b300c19647ddf84624600bd3b90a4a15513c00c10d573adedc0d300bb93c9524455db300bf385c726e7c10d00b9a2e2b6b317a0b00bd303aa49353f3100b74d752ac98337600b992617537b751400b1f94e90f0a4b3100b174dc72526cd6b00a90ba959b936ee0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨582,94341,0xbde16730232e68000b97630d48627fd300bd3f8bbadea9f4600b7df3fb7eae2aeb00bb7214f53f7d55c00b5eee180114bc6d00b963d1d556e7ff100b37a4897d8d6e2300b5bff80285ec30400addc79007ddc9bf00ad948c46b62f29100a3f90e3af7b8979⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,100238,0xb334c5e8f4a587e00b33ec6def5620c900b34558d63ab4de700af6e4fdebd16bef00afa8c5a6822f39c00afca14f2a92345674a7b9b2f26b9dd2100a9da4b0a1778b9d00ab3a3e42731992d00bba3235ca7ab11700b71dd1ee22fb81900bb0519b3d0970f400b556d5f667ebac600b919cdf72cd321300b349d2bfba57b6c00b5f1fc69fa8a4b900afdf3810a9e230b00b316808f36a74dd00ab696d4f01ed43900ab018e4254e50af00a16c3b0554ea696⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101327,0xaf72ee5ba1ca62600af7de34445417b90000000000000000000abd2874990c7ecb00ad0b72526faa53b0000000000000000000a565a3ca91a75f800a7465e7499398a700b7f917e1f79e8f800b35437a68a0d81800b737de311c2dd7200b194ff836453a7c00b54fb5b3d554f8c00af85851f1f4194900b32e17cb95a0b4f00ad22356d0e59c4e00af707c3b9301e8f00a7ca0f3f48227b100a755e373e906bf3009dce71380e61835⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101514,0xabcc8172ebfc93f000000000000000000000000000000000000a93a64c4b134641000000000000000000000000000000000000a3297ff1653f83100b530c6890af893700af97470bd46923c00b378659a64aadfd00ade5a87ba1c416e00b19738bdd989e9400abd6b3bc8b0325900af7288824459cfc00a95ecd3ca7b89ec00abcab412ea9bab500a3f1af626b73bfe00a3986ca4f375f4e0099fe3386c78840c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101715,0xb1757e14152867500abee4e5a9cbdac300afcc14acbfddf8900ab25dd1748debd900adef28d0fd7240900a91a6f0e33ec48300abbae7bd4218aae00a592d14fc01489100a90430f9ced5dbe009fe35b67dda1ee3009fc80bd7c9094730095f3b8c5a32dedc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,102769,0xa535a721f448de600a53fa5a71a0ab3e00a5463603fc4181b00a16a0138e5b1eb300a1a2f7376fb124500a1c36bd684614507499ba7e8fa8aa545009bd378f7074c83b009d348cafe6360bd00adcc7b78689324300a92c3402bedc79a00ad17f6b13ea3da500a75f87e1342ee3c00ab273627aead3ac00a54aaed5e3d309b00a7fefa0895f632300a1d80430f08569f00a51a4355692802c009d6255fee88621e009d0aee13003152200936e3abf2b8b2e5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨275,103570,0xa1770cc10a4087800a18205f09df902b00000000000000000009dd2b0dc2df7a4e009f0adae6c20900e0000000000000000000976be177c90ef620099460fb8bb3598900ab153bd0d4ce6af00a565b6cd308dba100a94f252ed3f4e8100a3a1041585ad00200a761a8683bb8ebe00a189aaaafa6d35300a538cc293e27972009f2129b24793cc000a1795aa337cf2170099c6886ba821beb0099670502749f012008fd6e06e5bdff51⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,103558,0x9dd62615de9389d0000000000000000000000000000000000009b3dd023735475b000000000000000000000000000000000000953147cc4a1f1e200a74fedc7043028a00a1ae99f24c5f9ba00a596f0205dbad46009ff7e03a2f0e29b00a3b08095c1c74e4009de06aaf159354e00a18388316b8ca01009b61be0760e858c009ddaf8857a2a9320095f62faef9440950095b25e66bd378e5008d0758291d8d1e0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103628,0xa39e676326a03d0009f075b181d4dbdd00a1f55c0a7d9610e009d33aefe8692bad00a10966e688b687b009b235863ba4aa48009dd4440bb914ee900979b8f854de8077009b110862d1f3e940091f2e4c971e2f4d0091e9faeb6c12adb0087e587531c9cfcc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104270,0x97463996a7875b8009750184d1368d32009756ae808505693009383261e22c70a90093bb47eb1d82d390093db0376b597dad008bcfdb0b2f63564008f03af65aa8cc94008f4bb1267231a8c009ffb23b1423f4ce009b417cc68fe5524009f301a8bcf326e9009973761d9390fea009d3d3c6d1639c3f00975b0b28388b809009b1090892b6ee9c0093eef4b78ab86e600972ed1fe5397445008f795cac5f40352008f0726c297d4f5300856618732a9884d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104505,0x937fef82a3adb0000938b0d81a80d9aa00000000000000000008fdabf6f5ead05a00910f43072cc2ac20000000000000000000891a14e8ad1bdd0008b3b279fa9ed35a009d263ecb65973560097741b7274944e0009b60192a0b8eae10095ad864a25e0101009970662be1ceb54009392ad9c5475b780097433d1d5cbf8a200912574fbaaf80d3009381b28945d8375008bbdddf62fc99990089d0e20fbc2a416007d4342a55ad6544⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104296,0x8fbd2a1813893fe0000000000000000000000000000000000008d1fca7e0ac1cdb0000000000000000000000000000000000008535097f38f3adc00994b60ed3ae715b0093a2edc80b6817a00978d7b71966bd440091e520f6b8eb4ba0095a13ef2f467ea9008fc751de98e59bd00936e8166aa22c6b008d43e26e59dc55a008fa990d2a26788200877e6983edb99190081cd699c525f9080075a4fcad111376e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104613,0x9573ea47a568b77008fd58b8b3e501fd0093bb41e0138707e008f0d792551d86870091c9830e2124615008bec343d3375d54008f7ffdddf31bb5200893bf751408a044008b835d9c3b3c60a00816acd42d91e3f2007983ad37548238500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106496,0x87b40e8951863120087cad0698a2ba4d0087d7b30ac59d68300836dcbb3139938c0083d9731cb0e4a2d0085073990552b93f0077c04b05843ac1b007d1218f7cb06dae007d773b724be1f5e0091936e9853b2694008bf986ee088314f008fd4f8167308bdd008b19287f93bf2af008dccdba28979e350087e07aa9590dcb5008b5f82d2d98f191008517f75f826055e008712aa1d6b5aa84007db305bb39c06620000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109134,0x839bd5aceb8ba3b0083afda8a4fd7fda00000000000000000007f4f9242443f30c007fb67410b4c85b200000000000000000007351ac5f8f5bc4700791aa40c2e594f9008d973946a8282ce0087f8fc31ff58552008bccbe562d0c8be0087107864bbda1ee0089b5a2d70b645e10083bd221b5c9814d008745c459e7a4a9b007ff5db17d8d8d410083152bba25110200079c094dcebe6f1c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111011,0x7f86ab804daa2fc0000000000000000000000000000000000007b5d9e2dc0b268d0000000000000000000000000000000000006f5c32bcb2fa30d00898555c7d3bbbf50083df43e2376dcdc0087b104120b8e4fd0081fbee6d89d8fb6008593f3681c5c268007f95f2d2776afa2008329e98e83dd22f007bb9deaf1ba62ec007f077666fb4ede4007551e3fe67f23d20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112274,0x856805a0a7228d4007fb90244a38546900838b6bdb79bf9e6007dccce57cac5ed200816a194d8eb95e0007b6649a38d3c4ea007f01e3dfd66370900775adb311eeecae0079a0f779950b738006ba0435055f099c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 771088829939499292630033091501716982773795468164716953752630823

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
