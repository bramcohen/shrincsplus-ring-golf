import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,27⟩
def factors := Factors.ofNum 4257 5089 4409

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33fa7f03529ad800d33fa7f03529ad800d33fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨43,65538,0xd5d5ebb668fd5ab00d5d6aa19dd697440000000000000000000d7304a3b98a2de100d732de479d999730000000000000000000d75381f6098786600d76751cb864dc9700d911a643e0cba4100d509eb406b1d1c700d96d4576d30a47200d563192d2232c4700d9e71d53bbb53a300d5d72bcfba9f97600db440ec959fc88e00d734811f33376b500dba7b5b5122cc1600d77371ccb26759900dbc8382ddf7b4c600d31b239766a78d20000000000000000000d71ef1cc506a96200d71f681208d55d60000000000000000000d77352d25224d1300d77686e2810f9aa0000000000000000000d79cb3a21960b8200d7b5510a47b6cbe00d572eea52ee14f400d544f41144eacdb00d5ef14fce87a8e900d5b1d490fe27f5c00d749f9018f3728c00d71fb8a60ae8e6f00d7b673f58d4f4bb00d7788f447a6301f00d91cc4da736647400d7c4618dbc914e800d91f616255e728200d32e78caf8b14bc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,65538,0xd73b4910f5c8f67000000000000000000000000000000000000d71ca2ac304cc67000000000000000000000000000000000000d523bf3dd27229c00db3769130e8369000d71e5602d2654d100db530244757023a00d735c432abb7fb300db6344ad886cf3e00d73c3f6ee4c0d9b00db5a7d106491b9b00d720f7e0b78733e00db156d354c6141f00d54eec7ce4413eb00d75b1c073fab3db00cfb0f58a28c9259000000000000000000000000000000000000d780fee9529494f000000000000000000000000000000000000d75b1c772896d1a000000000000000000000000000000000000d560086320d640300d7ab2b3a814aef700d75debb0ec957fa00d7d1a230c70958900d77a78d426ad48e00d7e8b0ce0e72d2b00d7823101674b70b00d7ddaf1b1bcdc0e00d7607e93bbd9d9500d77db359576842800d595ad4a4ce699100d3c6fedcbe5b2ee00cffeca35569d24c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,68718,0xd7cb2c772bef2f800d766032808874fe00d7ace1097a2876800d748b996e7397f000d776a6aae9d1f5200d7109f63349ecd200d7267c7468d3ca100d57f94d8943c00600d568bb8e56409ef00d3491faf5fc35aa00d13a85ef80007d100cbd812de96ae793⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,75536,0xd50fe1a8d81aa7100d514b47b07c4aac00d517df79c9454d400d31e1943e9aec2500d33938166103f8c00d348ac03439723500cd1f16d08e737cd00cf4b427a660a17900cfb1246c0bbe61700db167165502bd7600d5d80c2577cb00000d9d43ecfe15402300d5853d56bb6e60400d969aca5259ce7200d51a0800543285100d7eb44a1b4e3a4100d3527a4d15bad5900d5f1ae0f9d130a200cfef7ec9ef921fe00cffd8abf6f05b9900c75445391283fef00d50dded3477371c00d512b1a5771d75800d515dca4389e18000d31b678b61d888600d336865dd92dbec00d345fa4abbc0e9600cd144e9d662a4e700cf45de60d1e580700cfabc0527799ca400d78416197c9312d00d5d4ebd30a7bce400d7478154d86d5c600d582a0ade523a2900d5fb589187b47cd00d518052ac38b4fb00d55a06f6753435800d34fc8948de49b900d35f80434dca6f400cfea1ab05b6d88b00cd4fed29e36a4d700c7405223c1ff0d2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨518,80405,0xd1e0fa4000d4b0700d1e91ada8838c4a0000000000000000000cfd45bc6053a54d00cffd62f1eb86dd60000000000000000000c9d5ab982454fcf00cbc77539f804f9200d923251fa236b5500d3e25337978a7de00d7caedbff47fbd400d373a38cb16c5a300d7490f3dd151fdf00d1eeb908f2ece3900d59b3cf616b394b00d10c3529ac3682e00d3751f339ce819000cd3c6d7385916d300cbdea45023d084c00c3aebe8f1e630ad0000000000000000000d1d8d96277ed0e600d1e0ee153039e870000000000000000000cfc99822ed71ffc00cff268033e4dc880000000000000000000c9ac39c7040ddbe00cbb11339485fd7c00d59789f760c785000d3db8dd41002d7c00d542855cb93de4300d36e27250b933e800d3cfd041d22aae300d1e6842727434da00d3231f7a324bf2e00d106a627057e0ad00d1091a9b9014ef900cd30ba5e8b4fa6200c948c75644fa6cf00c35e2883c1f05f8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,83937,0xcf7db3defbaf372000000000000000000000000000000000000cd6186af5b2979c000000000000000000000000000000000000c79cc16754c340d00d703d3c0379055300d1a7907e78e6ece00d587748e7a25f9a00d136eced87a81b800d5094431490763a00cf831b12f70536b00d33431f5b7bbbae00cd7c2ae6f3fccec00cff2f5509747afb00c960f948e21a5e300c92f1c4b3cdb7eb00bfccf2c09de742b000000000000000000000000000000000000cf71ebaa816e433000000000000000000000000000000000000cd5264d9d124829000000000000000000000000000000000000c7689950184cfae00d36cc4d93602eda00d19d6e26af80e4600d3140bc7aed0a9e00d12ed257733d48400d1775472e1368ed00cf77401ccec301500cfb66c52878e3c500cd6caf1fcfa084d00cd64da3d935a07300c944016a7cbabf600c5a331838ec5c5600bf6a075628108c0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨411,87030,0xd12270bb198ce7700cf3f4d23e462ef700cfa731adf361f1000cdbf3fe380cd7cf00cf1153bef33ee0b00cd02d2d09bfa99e00cd292f2a408ea3600c9c0b31daaab5d800c9acedaa7d5c4f300c526666e64b948100c1f51ddfa887b3c00bb426b696c9cc26⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨278,90091,0xc932893f9b073bd00c93bb1e30001e5d00c941b5c72f4d0d300c5952bbfe755fb200c5d49eac74265a000c5f8c5ab8f70afa8abf00063cedf786200c11e5c6baf26a7d00c1797ea213492b700d11abe25c6da5a800cbbff7d85617d3900cf888714e79dee700cb2c309595628ea00cddb2060564ddb000c945cee54e56de100cbd5ca114e2f75900c707db478fb896d00c920d28fc251b9d00c1b144ead4696d700c11d08d61778b7200b7eec444ea619b700c9334bf0b39d8b600c93c7494189835400c942787847e35cc00c59696ecf44c48400c5d609d9811ca7500c5fa30d89c66fce8abf046a569902ee600c11fd36c7ac55bf00c17af5a2dee7df800cf6806fe02fc40800cbc0e9f3d41480900cdf6d6875c3108b00cb2cd4c45ae287d00cd31d8308271acf00c946919666ed2db00cb31606ce81206000c70890de1633bd600c77f827408b08ee00c1b2bbeba00821800bf7717e3d9b9cad00b7f376ed877630d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨382,92357,0xc57ce3b10616b0b00c58778d532b38760000000000000000000c3078245c197e5f00c32ce9b079e87990000000000000000000bbc30b4f2450ae600bd99a4a65f03fc100cd6edc3e4ebed0c00c91fb37b509296b00cbf134581fe8dd500c77836dd88285d000cb264fd8d4770ab00c58ed5d1b37191700c92288b8e13b2fb00c345cf8bac6822500c583b5fdc1c777800bf1b3970788b01200bda0a32b19f807b00b55c0e3fb2b9bb20000000000000000000c587141f3cca5ac00c591adc3fbbf96d0000000000000000000c310a43d43554e500c3361a36d47c4c80000000000000000000bbe31a5eb22bf2500bdadc83bc5df57000cf9b5460bc3a62000c92684c71e9a26300cf16bc9c374387a00c7812e63a2302ef00cd49fcb694f818c00c5990dd1b9c3e7200cb45c05b8a4864400c34f094ef36539700c7b2b5252c2cad400bf256e93ad53c6e00bfd323f26b75e0600b553d203569c37e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨795,93168,0xc1e3158629ca321000000000000000000000000000000000000bf6adc7bcccc359000000000000000000000000000000000000b98aa94f6086afb00c9c9f8f151ed3da00c565db121ff51db00c9343ddd8d9eb4700c3d15584361dafa00c76c0fe962d130900c1ed49eedb7f2c800c569ea2875c2af700bf931ef7130898300c1ecbcb78c5e6f400bb4274f7e8c8cd200bb0bf233c497ebf00b175af35321a8cc000000000000000000000000000000000000c1fe1d6023ab419000000000000000000000000000000000000bf85b258168a4b7000000000000000000000000000000000000b9cbb539338c18700cd00be332931c3a00c576bf7c24ef06c00cb599afd50b159500c3e83e9b40d731700c998313725139c100c3043e558f706e400c795c8d2ad48f0f00bfae7637b73db7c00c5143b7bd60d20d00bb66cf346b87fc800bd2c6ce79b0476500b1e873699b972ee⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨876,93372,0xc93da8b5f676ddb00c1dc1d56f422cc800c7aa9af4291618300c1365b3c0d587ad00c5f5c2acd19e72a00bf4aa94c13cf19200c3ec8816214e4cf00bd0be403076d7d300c141a27c8d1f6f600b795f1573f1002200b94c9819ec265f200af14ab070ddbd4a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98365,0xbbb70f02a54d70500bbc431b2eb132c900bbccd23770fce2200b91e8fb981d297300b9477ab5f43c19200b95ecb37066c47000b1b67e0fe64239700b3b2287c94df8c400b51a6146a6d7cfa00c511e968658f80600bf78e53b4876fbf00c35d2aa9d5513ed00bdd01183e441c8d00c1860ac83a2409100bbd2b2dd67b6b6800bf6bc680944dbc700b96d969d19dba2c00bbc63ff96c1186e00b542583d35af69f00b50621dfbba780d00aba19882401df9e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨329,99280,0xb91e848b70c269100b92619916f4ca030000000000000000000b58c246af5e449d00b5be694e190c3940000000000000000000af63158232221d100b1384a9b9bffa1900c166604e3bf37ed00bbe4e8fa4f2bba800bfc57a89812560800bb28d8bc542dab500bdfa572239cda9600b92b6021e7d009600bbe0c86f5cd193b00b5dfcf55345b24e00b941003233b041b00b1aae3e96943b1a00b169461504c0ca700a9079abd43f01c3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99409,0xb57fd9a4d4de884000000000000000000000000000000000000b31b5851075b2db000000000000000000000000000000000000ad343de161ffdd600bdd562db0dfaaa600b93adede3f052f700bd290830f489e2c00b782145f1c9aa6500bb4cddccb15eb1000b587604c88fb2f900b93dc5988ebf8e000b337778218fd6db00b5a737fb837e1f100adedbe9f225a63e00adce005ba987f5600a532af57e3fc63f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99760,0xbb377cd1023694e00b59d73a9d65a58500b9886316c82d27d00b3f82e449db0b3d00b7b3deaa0453c5a00b1f891a4b35d95100b597068a574d7bc00af7f4d1766bb0f300b1ffb4d27b1dc0d00ab035b631588f8400ab1130ef8351ee400a143e195e69894c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨327,101002,0xaf290a55166844500af31f7bc0f8ffd900af37d4b8affbadb00ab72aa51305e77800aba8ddd09af7a3d00abc7bfe258a9d6a8aa50301a459c0b9c00a707a47dc4f69d000a757eda74be6c8600b79d6ecfa99d77100b30e053bc76785a00b7007be56d40fb000b14389ac4c95de300b51672a2a0a75b000af3bd3556daedfe00b1f6139a2ea13b000abdb58cad08ceee00af29b4b122758ff00a789105c1e0a78600a7483c7415fe586009de889b426f7083⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨299,101993,0xab7e7995d31756f00ab88bfe9f6fb8820000000000000000000a7faca32b584a9500a91e54ccce8f9840000000000000000000a1b73ac699b028e00a380f55f7dc2a1400b50aba0e42f585100af58483eeb6af4e00b3484a3fb82dab400ad99abffef3dadf00b163977e9b1e56c00ab8fe636b4ea4a100af4617f49747a8100a9343983865821300aba14af308d1e4300a5069efba589d7900a3cd9777339eca2009b452d360e1fb4c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨358,102156,0xa7fb33a334ded1c000000000000000000000000000000000000a569ce169a6b39b0000000000000000000000000000000000009f83c80d6835d5f00b158ebd23e7680300abb9b5e837444a300afa8957a533976500ab0736c24e6e2df00adcdee02aa1d25700a902a791156f06600abab625b8cce7fa00a58e57b88fa33d900a913a681994b32800a133ddfba0e855e00a12d510f1804a20009781607077cea9c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102390,0xadc45d24ed1be3f00a91ee382be6a5c100ad15949f4627e0600a754b9e9675c8cd00ab2c363ed317d7200a54bd2f41c2301900a9110f2492bd2e000a1eb3a8dc84caa100a54f91786ccb954009d491ef8ad850be009d688c7d1ca8d7f00937ec0030d2abe2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103113,0xa18a4826b456d8400a19585eb32e8d4c00a19d0665694cb40009ded2dc53b98573009f18169b6539176009f2b06a3c75e57f0097540f82c33cf92009967a8143475a310099c6a9a1e9bd6e800ab252a943f06e7900a572cdf3e044fa700a96466a42b456c300a3b34a20f34256300a77bab86d7b244f00a1a1fe324867ccb00a55099e5d0b4c3e009f36ed6483aa4ea00a18c71c3329c59c009b0175bba6d563400999cf82454df85300912240800bb114b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103391,0x9dfe8b011269439009f05db4646baed400000000000000000009b552bfb82a0cdd009b7ece170f9e3fc00000000000000000009529813c2fda40d00970a0be786ba24300a77218b2965505700a1d3951eae4f64a00a5c1aeba7a6729f00a112bb9429605e500a3e21f3b79c8256009f0a5e06a4fa74700a1b6dababe7faa5009b9a0aa5f709e36009f18f8bb338729a009761d1c02af3f690097265fe2833df0a008d8c5cbd98986db⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102854,0x9b46854c645cb4200000000000000000000000000000000000097ce021382892f500000000000000000000000000000000000091aca50ab5d642c00a3c83ce9ac24b83009f205cebcdad48a00a316855114db4ba009d54f030cb48b4a00a12ce173a94c11a009b4cf2d3081f7fa009f146aa1afa20e90097fcb9c1ab6631a009b6063747e2af5b00937993d4fcd545c009308b80960758ff0085beac8ca73e16e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102805,0xa11091f3ebe5dbd009b5839c3cc9d0c8009f4c217a2632e2700999597dd61a82b9009d635baffa49265009784f11a08a48ec009b3cd3164076e7e0095149a9be14f5f100976d021534ec713008f0e0f2f019182c008b3b8fac3f19512007f46d114532fd27⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104148,0x937f01dc5e95439009390fd7e5293b2c00939b2c15ce1c019008f7f1dab67a3349008fdd5bcf5f982ce009105e0c7db143be0085647fcb2a7c2da00899dc2ecaeb7c93008b1a29988c88aa0009d3e12fc6813be100978f80d73b96db8009b7c230e27c99920095cb5e16afb6fc500998731df7bd14800093a21c29f575244009743e35ff5b4d7900911488ad1cea74600933b592811d29d5008b46ab285f82b8a0083308d5c11b671500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106159,0x8f94277430068dd008fa4f9f1c910f2000000000000000000008b970985c150236008bf65c7e2a8603e0000000000000000000810c87c22f91d770085aaa8691f397c100995df55db66cd7f0093b40ad412bf2a0009799a5483b3f0270091ea0f9044d35d000959b5d785bd819c008fb02746737a4c700934ffcd084f5385008d18980068771ee008f5b41cdf8c2fdb008751519b0812e770000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107484,0x8baacd98b46e35e00000000000000000000000000000000000087cd1069a59afab0000000000000000000000000000000000007d14e66a8a29837009571510d913f1c7008fc9c18c08bfb6c0093aafe25f60388d008dfbe4f00d786890091a732d28db56de008bb8acc642d4cb5008f55eeb1b239251008913ceecca970dc008b5eb0560ccecdc0081fe0f468062dc70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108586,0x917afc785d58f0c008bd3b530b8354b3008fb0bd9f1f4cf160089ff538cf0f7a6a008da3b505b9a2f530087ad70500a42ada008b438609ba85bef0083dbe863c2d47c60087201c82cb9b32b00794b071549faf3a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 17764246734498021401931957795260987919528615557140053996321672723

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
