import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,27⟩
def factors := Factors.ofNum 4272 5185 4438

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨51,65538,0xd5d1ae726a9b16300d5d26cd5df072fc0000000000000000000d72d4befdb5454e00d72fdffbe04b0e00000000000000000000d74ed63a0e7040200d762a60f8b3683300d90f40184cc93af00d5079849dfbd52400d96a0e50b7685e700d55ffaf5eb492a700d9e2bee787507cc00d5d2ee8bbc3d52e00db40fa68c2b180500d73182d375e8e2100dba2ec88dc5aed300d76ec610b75013500dbbf1368eea65d300d1ee5da36ee70030000000000000000000d722344405ba42600d722acc4e8824df0000000000000000000d7773edcda17fed00d77a826551209090000000000000000000d79f842c727d46100d7b89873a1bfff400d5769daa6ccd1d900d548bccd2bd03fd00d5f3fb1dfb45fa100d5b6dcab5285aaa00d74d2e4805ec75700d722fede0c2d79e00d7ba78a5389e61a00d77c949857f5aad00d91ed61eeff981500d7c7f1b71da31b500d91e7cf8f0cd5a600d30baf96b8572a6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨65,65538,0xd7339da125353ff000000000000000000000000000000000000d713b50a094e8aa000000000000000000000000000000000000d50fab4899c674c00db3142ad09c6bda00d7189e487fbb15900db4be4be1f4af0100d72f24b5cac878400db5afad816921be00d73491dbefaf21600db50b22d397fc9500d718007f968d05900db099d9b3d9967a00d53a67d39ef3b2e00d7278e113d2394a00cf5c8582beddb80000000000000000000000000000000000000d77f5ac819b9e20000000000000000000000000000000000000d75727c3e3a8a98000000000000000000000000000000000000d54ea1dae61dda200d7aaa75daba207800d75dfb6e736c56900d7d0801019cd05a00d779fd6f46476d500d7e65c846349b4c00d7808ff1c5a8cb000d7d90fa360b200f00d75c978961c490e00d774837d003dfe500d584bb26a15b6f900d38a7284331579300cfa3766420b7b7f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,68927,0xd7c393e3557142200d75ff3f7d5e20ab00d7a4075c60a691400d74197c31ce54a200d76c60eff6d25c800d70859464474cf800d71ad02513b619300d56d374e018586400d5508c5c4e099d600d32895291b72ffd00cffc28054df744a00cb615da63623c08⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨341,75989,0xd3fc5800048905c00d502d958619678400d505ebba31cdaf600d3035c12b127b7b00d31d2e7b483095900d32be5008ee4fc500cbcb872142227f900cf1c098deac779800cf77d8b9b77d30900db0b2bef809670e00d5c3f3490fab7e500d9bdf7d06a67e0900d5718d85779d15f00d954a13cd63488d00d508037bf28132500d7c682faeca01d800d3353b19e19252600d5bd0a973b3b37700cfb008dc9d1882500cf84333d37b892a00c70487ebdf5543d00d3f909c8f3cc42000d501323cd93816800d504449ea96f4d800d3012f8c8767a8d00d31b01f51e7086b00d329b87a6524ed700cbbac8bda80bcb000cf17d9f50441cc600cf73a920d0f783800d77b8f16454408d00d5c1563de60113d00d73dfe6a61234d800d56f622b418fb3500d5e739accbe3ac300d5065c606a22d0600d54691150e24a3800d3330e93b7d243700d340f8c78eea7dc00cfabd943b692d5400cd05c3326b36bb500c5edb851300905a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨491,81016,0xd1b22e0e797628100d1b9d785e46cbcf0000000000000000000cf9aa290c21ee2400cfc0a735b2d94230000000000000000000c9726c3cfb6cd6800cb7b90516842aa700d90eb6bb438745000d3bf2e896a68e4e00d7a6ebb08831cd900d35525f1e91626500d72b7821b9d754b00d1bf23e8cc4392f00d56fbd3da36e1e300cfd9b9757bda33300d3445f0c494fd7400cd0c58c6f4c3ba000cb7000a702de4ac00c3428d54cfb2a3f0000000000000000000d1abbe1ade9a23800d1b35dc97fa96820000000000000000000cf924f85d4e0b9900cfb8278cdee0dbc0000000000000000000c953d50c3d8b7b200cb6afaa71290ebf00d5824b5c00e7d8d00d3b9b057370ed9300d52f08ab81a06a400d350bd21f8eba3700d3ae6e83eec098500d1b8a381e89661d00d3098872ffd6a4600cfd11d7cba101d000cfd66dfa3bbd5d900cd03a8f10f674f800c9020d91bb8892600c30b60370f898fb⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,84569,0xcf4e391a9454681000000000000000000000000000000000000cd2db360e11bcb0000000000000000000000000000000000000c740313267487bd00d5d3f4531a072c800d17c4803142b1e600d55d6d41d4547c200d11476a0e4744d100d3d3f7d0ef13c8400cf532a4540e672700d30b7bdacebfcc500cd45cb1d0b37ca200cfa59584d3d04bd00c91f31d7abf798000c7c6cdb952655df00bf4daa44c2077ce000000000000000000000000000000000000cf4539889567177000000000000000000000000000000000000cd2268afb4b69f2000000000000000000000000000000000000c71ad442b7364e700d34edb58981471400d17455dc4c0752200d1f674d9c37733c00d10e2cfdc5763d300d151940447c718a00cf4a1bc674fffdb00cf84124ce56fb5100cd3a3a32d013e3100cd33af643ffa18400c90a581b502f72f00c540fb29398700b00bf0bb7a8df536ac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨434,87631,0xd102b9e8ae8ca2300cf17a2e550f084100cf75e001d97999f00cd8448795326d2700cddd55d849fd29b00cbbb3ce5f86e6c800cbfe4b24a31638300c9774e07ade370000c964bbb496b7a5f00c3c76278bffc2f500c17138803f9a8e800b9bfef057a25a29⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨296,90713,0xc7fc8d8ad3e268a00c9061e6130c815200c90b44eb63e21af00c5445a853c07f9300c5796c8d0bdbefd00c597a9af907dbe77cbd714ca1856da7300bfaf794fc1ce85d00c11e3880613be2f00cfe32e2adbc9c5c00cb7db0596157d1100cf4cae75fee82c000c9fad935d8db2c400cd8ddd8e1d6236800c90ec73b5af2a6f00cb820627fb1c1c000c5aad9eeb084ebb00c7c743efd2c13fb00c1495b7c37f407200bf904dcb2074d5e00b74b4dda9029eca00c7fdcf925c98c4400c906bf64f52342f00c90be5ef283d48d00c54580c16886fa300c57a92c9385af0e00c598cfebbcfcbf97cbd78137e1098aeb00bfb1b535faf0e3f00c11f56737dcd12000cf36fec295e26cc00cb7e7c54088619a00cdaee9674b1ba9200c9fbebdde1eac7c00cd0301d92928c2900c90f683f1f4dd4c00c9fbcb3c7d6170d00c5ac002add03ecc00c7328c39af4ebb300c14a796f548536200bf0ab06373f860300b74e9353762fe6f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨373,93062,0xc531e771d8535f400c53ac6a2fa9cb0d0000000000000000000c1971aba267132d00c1d4828c3eeed450000000000000000000bb43f08e484974e00bd2bd00b0906faf00cd30a8ff6f5f06a00c7dc5534c6e918b00cb99283fec2ba0500c734344ef50c2a100c9ddd0cfc4da06c00c540f39b4cadbc300c7ce1241fc8861300c1fd6bb0eaa268c00c5290ab52b9cf2c00bda4019702c281f00bd21dd450d972c500b3cc4a6c7b827c10000000000000000000c5399566ac2350600c542785102aa3b40000000000000000000c1a4a0e22afd7a700c1e2204b09e9dab0000000000000000000bb568af1fbb378600bd3a33786c68bb300cf5928f6a42520900c7e6cc5c9468f3000cdcf8c61ab88cd200c73b09d796b29eb00cd0eaabcf1be91300c548a7d2be1650800cb05bf8fa91131300c3058c33d98c1e000c7508769911128000bdb29aebd7805ba00bf4865b7238dacd00b3c6d39172aa258⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨810,93960,0xc177b784a93dbaf000000000000000000000000000000000000bf1061f34b09d13000000000000000000000000000000000000b913195a874289600c970cc6aa263d8300c51f284aa7a5d0f00c7eb8013dd9ec9200c3712c32ff213c100c71e0ec9d058b4600c1800f853ad509c00c5168dbbc53f2f500bf30c7efd23ddc100c16ea57e2c93ce000b9cd281a8e9a86a00b9636fe07141a1f00afde61370fcfa38000000000000000000000000000000000000c18b56f8b5c647e000000000000000000000000000000000000bf236817972bcb0000000000000000000000000000000000000b93d42b90d1371600cba1d3172f4a2e400c52bb9e9db75d0f00cb166b3940d666800c3820f8ff9cee3600c94415b11452ff100c193cf6d1d1876800c73b9543234fbda00bf442e9cb26d2eb00c39f62ee1a70d4100b9fecfa0cdd0bde00bb92afd7bf4fe3800b137ced565ef7cb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨900,94205,0xc7f48bf213248ed00c16ff318306f0fe00c74ca414120665000bfd9faee07fbf7e00c58179e3ea7110d00bdef253c492188600c372856bed3101100bb844db8393596000bfd349d917c688700b711c21d805bff200b7aedecafb4b88000ad4e839d4c64da0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨529,99527,0xbb3ed58e1b2099100bb48c5f9ad7fe1200bb4f4d13e531abd00b78f13f3421388c00b7cace7a3da282700b7ecd6cfb3f487b7cb11b1ed2429f09f00b31c2682156ab0500b374891ae5c897e00c3a10be0d979bf200bf1d188ad7c631200c3064115778f2fa00bd59cba7b54d1df00c11f8591399db5f00bb53bf96ae50ef000bf0533f10fc0dd700b90137ac492445300bb37930fd46282d00b3aaa0c54cb3ddc00b34a2c411a7e7ae00a9ed7072c7372b7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100435,0xb790eedbca722ee00b79c1904cfc86d70000000000000000000b50a1466b16346c00b52dffa20b3913a0000000000000000000adb7c08f1c063da00af8d7b10d9c6fa700c1067f73ade4be800bb60ff73b7bcc6000bf47cb38ca6676300b9a9dc3abef3c0a00bd67668be86b0fe00b7a3dee065fed7e00bb4cf8a4d1bbfae00b545e2c9127b3ad00b7abd4cf6623aab00b113625efb53a3000afb27759bb096e800a73063b2f53fa40⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨367,100521,0xb5039d89f754738000000000000000000000000000000000000b1721129f328d0e000000000000000000000000000000000000ab74f209180448800bd4aff6461d2eb000b7b99199610c04d00bb9dad440198c2200b70af6daf1ff31800b9c7c516057edb700b508fdc3213f36a00b7a9855a3581e4b00b199642c5f4e1e200b511fc7038bbc1d00ad3363ff55c071200ad0c01c572e054800a357319c5c69bad⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,100788,0xb9a7c179b6d9f8600b517df44a5c3eaa00b907d6684bdf6b800b350f0e8140193f00b72083d4ae2ff0a00b14aa74f64e5cec00b507c9aa6d1d14900ade7434830d96dc00b140791784862eb00a9349024239d05e00a93433c82a69c19009f5d169ad23cfed⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,101971,0xad78b63e52a0d1b00ad846993fc1ab8900ad8c18d402d91d700a9c65d07ad7e89a00ab05a1f8468b90200ab19432cc419fb27ca32b79431cbf93200a5339b1443ed47300a5931fa7e370e8400b7101ba728bdaf000b161facd9f48f9500b54df8092bf97d900afa300052b6126700b36519dc8f9e05200ad91551a3ca718d00b13b201dfdd43e400ab25b7fd62e771300ad67c742473ee2c00a5cd94d6137a6ba00a57354c1d6b4102009d08d073eb31d5c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,102900,0xa9d707fdb80aa0000a9e434ce112374a0000000000000000000a72e37827596b2900a7576958457799f00000000000000000009ff624060860e1100a1b9d52200288d300b353d2f1f6dc93f00adb55043360424100b19e0d8bc2aa2cb00ad013f2b688558000afba2e13b20674000a9ed60d82ad73f700ad8dbbfc3dc756b00a772d092fcb31fb00a9edb2b620e4ac700a32fcb77a80eb4300a3006e03d3428be00995c812f34d06e4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,102979,0xa7302f3f1c8815c000000000000000000000000000000000000a3a6c41ebab1d4e0000000000000000000000000000000000009db222daeb2a27100afa9d8ac1e5594800ab101dff28e62b100af03b8d0f47e8a100a9410357dbf184000ad170728591dd7100a736830d82486f100a9fbd3d508887a100a3d3b76d793965d00a73f8c9a2ee1063009f5c594e1515d78009f44ba0e3c300a1009594785f39f9537⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103096,0xad0f1808bd8c5fe00a7578906bde852600ab4a1c82deaaa6000a59471f279b0fd100a96128c21ce819f00a384779e7d4cf1400a73c8aa186ee31200a1197c80933c2b000a37c28575891c6f009b6adb610576dfd009b7bde877bdf41200918a394008ce47a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103732,0x9fadc62a9b53cf9009fbaef2d2772f12009fc3b77bf804eb7009bfe437e26a20bf009d2585f3c4880fa009d3b3a0a424104a0093d0af95aa824ea0097453c2b8f468760097adfac30248dfa00a94bc44338c721000a3a2afd566061f700a78f97fdff9fed400a1e64423abd4a5000a5a381aa54b0d57009fc98862572b28b00a36ba8011352124009d48ddc56a8ab0b009f977fda8dc1d580097f069cb117e9f300970c27346cf86110089cf32617b94668⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104356,0x9bea58368ce64ca009bf90d2c203771d00000000000000000009927dd63b435c7b0099557bc2e2094c000000000000000000008f99cb32d140000009354ba70b6715b200a57ad579a7b0cb5009fdc517f01877bd00a3c5bf68ab8fc17009f1337c87d12f3e00a1dad095ff052c2009d019227a6ea7ae009f9f578ece8eba00099736197155677e009be447c92a5863b009504addc425f3c3008f428e7c155bc07008327a44cd453437⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104633,0x991800cc3a8b3bd000000000000000000000000000000000000955ab1e73751f240000000000000000000000000000000000008b9c50b693c7d3300a1abce88acf54dc009d0ca0c52bb63d1009ffea466f6585c0009b353f33d78bcb5009f099c1db4dc67d00991e971ff11b8fe009bc9d2aa2a7dfef00958a25d306281060097f9ad6bae0e406008f8e8e5b8a4fd3e0087120d351f9d66100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105542,0x9ddab2c9346bc79009928fe5426b928c009d17c9471e58d4a0097508492b1da5bb009b1bb2c41d58cda00952bfd67a2d2a0b0097cd0f80bd4d87d00916ba3a5970373a0093acd1141cd88b10087df2f7778c22850000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108010,0x8ff7004592437260091095ee80f01eca009111395d4368d7f008b73c3883baa270008befa920527a3a8008d165425714c459007f280cfe311332c00836a068db18f6f80083ef9a78107acfe0099f596a6f29e989009536c3a9397752e00991e8eeac6b6b6e009352be059aad9a8009711d9c1ad13608009116933fde9f2e700938c551a55619c5008d299899e4fce6e008f03b6e9a66887a00851f496ffedadae0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111334,0x8bba926dfb5711f008bd23ac943b2d100000000000000000000872a6ad70057be300879cb4cff726f0b000000000000000000079bdfef717930e6007f754f3a9e19da70095e5e42a5d06ae90091292563bcff7ce00950c4ba4da5a199008f37969d257301f0091ea0563dd525be008be1e8d13923efa008f53d410bcf63f00087e3131ca4c2ff50089e03eaedfeabc80081283dc1eabadf00000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113988,0x87828a6a79d4884000000000000000000000000000000000000831abcb184e628f00000000000000000000000000000000000075cbe5a83bad8b20091b69dfcf67658d008d097ebb30400cb008fd891cf245e78a008b0efe1589f856d008da323da4787c9e008793cfcc78460b6008b1c3edc862310e00837d4a0839ded400085a951a105cc2bf007bbe486da25efd40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115929,0x8d792f9884714a80087c53bcb7460da4008b8ef6da0f1f89e0085c51df96f08bc9008958f47f17e1cf00083457a5fc953bc50085c2491c7d2f81f007f0ad375249a3f20081414d3e82c0262007312e5f12fc21920000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 96940794471422695557428564386883512090418905972616617364394325113

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
