import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR39K0N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,28,39⟩
def factors := Factors.ofNum 5537 10711 6256

private def p39 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d550654d191c30b00d550654d191c30b00d550654d191c30b00d750654d191c30b00d750654d191c30b00d750654d191c30b00d950654d191c30b00d950654d191c30b00d950654d191c30b00d1a47ea05f633ce00d150654d191c30b00d3a47ea05f633ce00d350654d191c30b00d5a47ea05f633ce00d550654d191c30b00d7a47ea05f633ce00d750654d191c30b00d9a47ea05f633ce00d950654d191c30b00dba47ea05f633ce00d9014856b0e6bd3⟩
private def g39 := p39.grid factors row 39 Table.last
private def v39 := p39.nextRatio factors row 39
private theorem ck39 : p39.check factors row 39 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h39 : Suffix factors row 39 g39 v39 :=
  Suffix.extend p39 (by decide) (Suffix.last factors row) ck39

private def p38 : Recipe := ⟨737,65538,0xd5bde52489fd33600d5be851109ae6810000000000000000000d71fee784856b6900d72241109b5ac7f0000000000000000000d739bc01181c53900d74dfbe5e014f4300d903b3c3ea1cfae00d3f8e781cd4d01e00d95aa383ed887b100d5511734206a44e00d9cdfe9a0a0c13800d5bef580d04082d00db32a55638f3e4400d723c3df3a2ecdb00db8d9279ec68f0500d75a2d7d89a255100db9935ef7724a1900cf88fbce8be2fd10000000000000000000d9218a9209d3b5d00d921f31eca1e32d0000000000000000000d975bfc2be1840b00d978c930d7e33a50000000000000000000d99670a65b1162200d9b0ea90c4677e600d77275bee7a550e00d7480cbe6ffccf100d7ee6e686e0d96000d7b5eb75096044e00d94957b7f88683a00d9223ca01cd2dec00d9b49833ce4bf2700d97ac2f06f9e02200db190d66f49c27800d9c0dc08489fd0600db0ce77ba2bdbeb00d1ae8104af21ea9⟩
private def g38 := p38.grid factors row 38 g39
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 g39 v39 = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) h39 ck38

private def p37 : Recipe := ⟨908,65538,0xd712796e5a1bad3000000000000000000000000000000000000d5dd6b3063dc0c4000000000000000000000000000000000000d37f0f922d4d07000db155e88d11154c00d5fd9ae9d6e00c700db2c0a9b6c3579c00d711a63b693748c00db36a3fc1758e4b00d713444e704ca6800db270d8b3bc98db00d5e505df7a4cae500d9b33fe4c1bfc0100d3d1773c71e095a00d39b473e3c97be300cb48c49396d3f16000000000000000000000000000000000000d9646e9afccd870000000000000000000000000000000000000d935bdd83e1ed1f000000000000000000000000000000000000d5ed9d3e49374f600d99080d6517b3c500d94b1b5a15861a300d9b1e3673bcfc0300d963818b07a5c1e00d9c2082664d0ea400d96577dd2ad15f700d9acb460ffff39500d93ab67c0cae5c200d93bef1458c608d00d72caddc78888eb00d31a37eae80e7d300cd9df43e29a3c6d⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨554,69815,0xd98d3fa32f945d300d93540226b7435900d96b12dddf99c1e00d914c826678b62a00d931dbd5036ed3000d7b6541b17466f700d7c1322dc5a02a700d7171020313c80100d5d28b7de00450300d3543102e40657100cdf176fba4a0ef700c903d523e873d97⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨446,77953,0xd56adfb7168c3c100d571374a090445c00d5757e93ef339b700d3461718a2a2bbf00d3681a898b27e0200d37c5bc7fb1478b36cb3be7fc0610d7200cf09dfc57a1661200cf7582702b8321600dba7dc6231c002e00d76354778ca47fb00db56b0459e3aad600d7183169d452cd000d9f293f9000f3b100d57880a2afcdf2d00d932a4f7eb2531b00d38988fbbda4d0100d5fc61e28f7e32c00cfb65311eb38f4300cd563a636e0dcc700c505c89710096de00d56bfac591eacb600d57252588462d5200d57699a26a922ad00d34771baba688ed00d369752ba2edb3000d37db66a12da4b836cb4a62f5ac995f300cf0c0b8c251c22200cf77ae36d688e2800db3789266ccf57100d7643dd235660c700d9fa10c8096437b00d718f10b0e7a39400d971a90198f012900d5799bb12b2c82300d7c9d192a82942400d38ae39dd56aa2e00d57f4a2d99e620300cfb87ed8963eb5500cbedfa2138bb9c700c509247e9e735b1⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨679,83731,0xd309ce2dcc8ac7900d30e8eaeaca1b3f0000000000000000000cfbb7bc8343566d00cfea0cc7cfda92d0000000000000000000c7c45643d984a3e00cb3a22bc1563c1900d977caa1609ccec00d53297e11fa1a6000d91a3df7496f18f00d3bf9f658a5d62f00d77a1fb23c027f600d311ef9633738ee00d5ac490f0a94a9300d104d01f2eb312b00d349fe08731abb400cbe66983611579800c97e8b0256c4ba500c11fc3ecb5bfffd0000000000000000000d30b868a2e5251e00d31049cad5b83430000000000000000000cfbf22a0157db3800cfedcca8685c5d30000000000000000000c7d76f7815aee3800cb3eaf15ccc98d300d915959f28661f500d5344853b08cd7300d7a313aba334a6e00d3c236297fdcc0e00d719cf16338a61100d313aca1299efbf00d54130ab30766cc00d106b8340a100d700d1f2c19af2e8bb700cbeb5f39df23e8200c920669b8d4a62600c122c106cdb6a42⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨722,87392,0xcf664d1062d5fe8000000000000000000000000000000000000cd20f762b84427e000000000000000000000000000000000000c567951909e16f700d71b08c4555c46000d1c61fcc6405ec400d5969c8d90a056400d13c3a9c326e72100d502516cee0d66800cf6bd5eafc4e4b000d3125d3e22057ab00cd3c3bb93d813ae00cf7cf9cc27f0bae00c7acdff36416a0000c5a3083850e1ccd00bbf7d338c07cf97000000000000000000000000000000000000cf69f8631688a10000000000000000000000000000000000000cd2490a962de19c000000000000000000000000000000000000c57639ad79c176a00d5a365325d1196d00d1ca2329259529e00d52ee297eb2445000d13f2a8dbb9076200d38263c3a171b3000cf6f885b506bf0c00d19d2f3776a49f000cd3ff404a779fad00cf2184fdcea3bf300c7b4d8585193b0700c53fbe1ec9f913200bd00d2baf70ccc1⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨789,90252,0xd31cd7af85f171300cf33974fb99394d00d18d0bbf7fa041400cd9bc679b86473900cfe1f35d5b10f8900cbbcf2bd9f03d8600cddd940ae96e70f00c955f9d7dfd37c300cb1e4f13f57aa5800c31deba7bd8bfbe00c1264a7efce2a6500b754ee34925e1cc⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨674,93247,0xc7c10c04a7f37fa00c7d0caba8cb1e8f00c7db21fbed73f9300c3ead68128bb4a000c525c6c74f2056700c5415476b7919a600bb50382eac8b2d700bde3fb2ba7b0bc200bf4a7fd19312d0400cfe0e8869607c9b00cb77c822942158c00cf409b7d35500e000c9e0ffac6d8eef400cd6d50211dd1f0200c7e22d8a9cc005600cb47e2e69f3da9f00c552d07abb92ec800c7409fc580938ee00bf80aad8974987900bd3b6fdec1aca6c00b3b3d1712d0e17d00c7c4de0103233ec00c7d49cb6e7e1a8200c7def3f848a3b8400c3f157964b8c33100c5290751e088caf00c544950148fa0ee36bb6d231163cffa100bded7b51df0725d00bf4f3fe4aebe05000cfeed14cd0f9f7e00cb7a4ca6b167acd00cf4c2524507aa3400c9e45a339092ca300cd7cb809923590400c7e5ff86f7efc4700cb5a0cc5f256ec200c55611054cfb61000c75eb19c68a486200bf856aebb2f4bc600bd535d3facfa3e500b3bf59ede982525⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨610,95947,0xc3d840b588623b300c3e8a4babd930020000000000000000000c105aa920136b4700c139998920356e40000000000000000000b7f37331c91540900bb28a9ed18446ac00cd0e76424ba51b200c7a1adb6809be0900cb5e2250654e5cc00c70302af391801b00c9825b3fbca627000c3f412f42baeac100c755d0c445a0aef00c15c53bc67dfe8800c370ed90f29ad5900bbba24bbfce519400b97f87d94c190fc00aff90119e6307940000000000000000000c3e997fcf317ff000c3fa129fd088daa0000000000000000000c114011a7fca50900c14832d0666b3170000000000000000036b9465cffc59447b00bb42da5c348606f00cfe8dbd0a42a55b00c7adebdc2a0031200cf3c6ecae04e1dd00c70af7f509667b900cd5d2b2f4e21b8e00c502c820d985a7e00cb34ea38215d03900c16b175e567927f00c74d6af32b00e6700bbd53a68c97fcfb00bd5a9d69e5c1f6300b120d4c6bcfd288⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨1331,97340,0xbff8f31ad95325e000000000000000000000000000000000000bd339b27e291219000000000000000000000000000000000000b581dca3d5f0a7200c9209bc77a4968900c3bafea2c4d505700c770c5f9f3b716b00c30f4307787960b00c592dbb9c14299200c103735430dabd500c3652c60e124d7b00bd66341599e9ae100bf9003da71dd26b00b79a4ed9d69969a00b592fa697dc828c00abd6d76336b6368000000000000000000000000000000000000c10e31a6691570e000000000000000000000000000000000000bd52861fd5bb2da000000000000000000000000000000000000b70b1da7df7866e00cd04d448fb082fb00c3d3a416833397d00cb4d472bb0bdcb500c31f687eee4435e00c96c150b94248c200c11552e379c0d8800c742cb675df927e00bd8609b46a790df00c369833b7f3f79600b7de07cd96569b600b96c30c72e68d0c00ad483d09f023803⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1550,97940,0xc9107707353732300bff66623fc5b60a00c759f4d6f8915ba00bf33d0ac877ef5000c576b32c53effed00bd278915b9b443a00c3464ec4849c44600b99116eb382a6f800bf5a8c76b86704600b3a25c0bce0df5000b550edcb5878c7500a9206a28b827b65⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨911,122571,0xbb33e994fd9bd4100bb40d4499982b5e00bb4950097efcb9c00b70c0432b9861e100b73fd678ad9b1b600b75d5d69b48ec6336ad635f82e512c3900afdaf16f81efe8f00b1450154bd2e7b500c59f4fff3eb76ce00bfd1a1705308dea00c3a5685c663ca9a00bdc2db5d1a60fce00c1689f6269c55a600bb4f17a2b345cd700bdee8b5f115e66000b7701a0bd0108bf00b99562ccb9a2cd500b17a9396bbc06b200af6e857a1415a7e00a55267c67655f0b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨276,119144,0xb73317d92923f8800b73f2427b8445e40000000000000000000b31fe94c0eb84a400b357f792382f0c00000000000000000000a9cf3e41aba496400ad18d610207b97900c17d298c3ae914700bba782567e611ee00bf8dccc202bdf3c00b9a6a2661be70c900bd612be24397dec00b74790d9f398b8800bb0069f2644e67100b37d6fee3b4f74a00b5daf0d3a41c2fc00ada85d2692b78d300ab7935ec4580c8a00a16b158d931c9df⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨309,117015,0xb34399607106672000000000000000000000000000000000000af5141746a3e5ce000000000000000000000000000000000000a75521f74e763c900bd6f8713c1fa53500b798dff0dcb707200bb8737d90f89d2200b5a133345ecc33400b964abd4658df0900b34d392df5fa3c800b70b12af51bffd400af8825d831550b900b3003071eabf4b900a97a978dae19e4b00a78eeecde0ea6c1009d425c1b9d580bd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,115990,0xb972fecbdf4dbb500b39b416c9f0855a00b78e0aafcf36a4a00b1a6e43927df03d00b56cb40aebca42b00af51fd4a7b752e700b30d98b4b6860aa00ab768c376ffd16800ade33057081dcd400a3f4fd00e99908900a3681f6a035892a0097a8134e034f9b5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,116681,0xab30fdc9cc7cde300ab3cf393c571d3000ab44ce78ff1cf7800a706298cc0f4e4b00a73b202c854870000a7594db1645d4df369d1405dc2c0bfb6009f9d33e95c51b5d00a11c24c4bc4239000b57ce0c65cf2ada00afa1b06a862900400b394883fd08954600ada7ae16dd9f41900b16a7b31c7d785d00ab4a287b72ab94200adfe7fb687d57c000a76c7407c1011b000a98edcc830d7cf300a14b99a18f1714a009f244fd8bcb2de80095168ac29c35215⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨251,117728,0xa73149c83a4e84700a73ce75d08d9e650000000000000000000a31053f1715b1f000a348ad16fefea140000000000000000000998e1508d45042a009bee962081c5f4d00b17f37d38f0c89c00ab9f9ee9460013d00af93caa7e10787900a9a27dc42ed3faf00ad6882060010e9200a7450485754d86100ab0257b92a9102e00a36e5faccb2e91e00a5c4228c6ad65cd009d75ba80c884cfa009b55a5310e5f12100913b93a2c4f0427⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨282,118026,0xa33cf0a649bb0d60000000000000000000000000000000000009f39770286b795c000000000000000000000000000000000000972cac0dc2d863b00ad808f45b51924400a79e218316bad4500ab94e6d08147d8300a5a153c90acbf7e00a96b22e7dcc86f900a3465d30030513800a708154735fdf7e009f6fc633e1aa6d900a1e24579e9a9bb900994fd3345d8b73300976ff4af1f3901b008d1c483992e8437⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨318,118192,0xa985b7f2c4359ba00a3a09e2f093e0e500a799a5894551e5f00a1a3177410ac58b00a56e147dc71eae4009f456bc8683f28800a306216d23b01ef009b59c3cc31dfc90009dc487e0e74c65c0093bdcfe852f93fa00934d7e19fd7fbcd008776f6b9a9f5a4f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨276,119298,0x9b2137af7810dc2009b2cbb9e9474379009b344bbcfaea6450095e24934cb8dfa80097220949777b1fc00973de51f68233a0368bf5650834d17c6008f72182215b64fb008ffc193c2d9603800a58bb3d0a6f19fd009fa225755e46fe200a39aa6259fb3991009d9df925fe234bc00a16673605eb3eb8009b3972cd8d94c50009dea4ae4e5fbc7100974f92bad9acca4009973f54a309d523009128477840df687008f0e871388c57350083f1051dfe2e259⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨224,120336,0x971f49a97a555e500972a5e6d9749a5d000000000000000000091f3a4f10f3be9c00932dc52c08368830000000000000000036896bb373a2146bc008bbd1302f1cba3400a188b35f696ea86009b9ab799a4666b0009f94a5e566fabdc0099942d661b64f52009d60c2a18f30bff0097321c77cacfd710099ed4f5adc6e19900935086c503c0d2e0095a51ed29a707d6008d4f4610cc8791b008b3cfe82a98aa8f00811b07be6c1b3ef⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨256,120460,0x9328f9c6f73bd310000000000000000000000000000000000008f1f64b7b77663d00000000000000000000000000000000000087130dba0b2faab009d85a71e1f570d80097952c885a25ef8009b91eb18eaea4bb00958fde79413d1fc009960dca3b7f02b4009331e75dae8a7ef0095f663526317ff6008f5166134fda99e0091c1588cd1378c600892f296222c57530087564ab48e16b4b007d00cfc8ee630eb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨291,120443,0x9987b498fd0ce85009394da113d4c7290097940aabe89e15600918f96a98486a7500956239a49a40d9a008f304d3e8b176540091f1e510edff48e008b3d7d539201fa8008da6c953e60a5390083986f839622eb7008337e918308473900775609b7e7efeef⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨248,121399,0x8b0e833da5e8837008b1947dbd7518d8008b205a539a3ec8b0085bd58dd170e51400870b918d05e22fa008725262c5e0ff1c367bcf1cc1a0ff795007f541233f6843d2007fd2815747fad1600958ba6e26033e38008f94bb0b94d053e0093938ac0f10327e008d89ce643b6d30a00915a4150dc4be22008b252bc942855bf008dd219a0ef944ed00873561b1bccd62100895dd204451bef400810ff1263d8d53c007dfdbb2755f003e0073c9fa6fc95e526⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨196,122293,0x870d603049908b6008717bd3cc0dae2d000000000000000000081cfc9d0b996cec008317b1c122b949400000000000000000367952e0ede00e6ab007b9a89fafad6d6c009187a1a9be71be6008b8d0077b358c73008f8d2e80e48579500898091db0b0cb4b008d54f96f79d42df00871efae85fc53c20089d637b49070e46008337ac066c9e1ea00858d61d68f61102007d34a628c6da86d007b2d29e9311df1900710681e7789717d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨224,122280,0x831779753b80e550000000000000000000000000000000000007f0bf3859d6977b0000000000000000000000000000000000007701a7207df8423008d847a7eeadad15008787fd97fb4614a008b8adbadea310a400857d4a11463df6a008955d7bd0a5f8e700831fd5d29828a7b0085e08da7687c399007f3a110965bce130081a99a6940a0615007918cf766f84114007747f96fe1956f0006be2bbabd752d90⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨250,122149,0x89871318774bd14008388b3ed656be3300878de3b46635fc500817e66f2faff41a008558587bcedc8d0007f1fb5266091a900081de6afa4375917007b2984156220f22007d92d32d400d3680073812f393c9259400732f9a8382e96df00674b9a22216acb4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨188,123008,0x7b01af8527cd70a007b0bddd0947bc3e007b128d8df5b62ce0075a6569d5b615ac0075fa7ac39e5e1cc0077153606122fbe3366bc66218a2d1e8d006f45621dc5d89d0006fbc9eae3c7f1c900858c202e5089a0b007f8a4308b33b59200838eecb50a4ec29007d7ae5108068c93008152553f97929af007b171bc059a6fc5007dc30b479f8bbb90077246c1dcff345d007951885f19fd46e007102cbfbe7d40e3006f00d1f9f531fdf0063ccd24c8942dc4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨144,123771,0x77029b7cd7d457d00770c7340ffe8aab000000000000000000071bcf5f58d75abe00730b7963b1136cb000000000000000003669528596188d3a3006b8e1adb64cfcfe00818935c7f09861b007b8492477677061007f8a3a922d4d4b40079743f73abf859d007d4f019958bb83c007713539a3278fe70079ca526a0a4e4b1007329914467cd958007582c96b48642b7006d28fcb9e479a93006b351aff01a8fad00610b27809743f3e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨176,123608,0x730e8c3241637310000000000000000000000000000000000006f0392d062c331300000000000000000000000000000000000067036bfbfccf627007d878e187f55292007781d2722fea653007b89efb87e16455007573a3d1d7b873500795214334661c6e007316882f18428920075d846431271389006f2f31ed53da6fd0071a2309f30c2f82006912c3a134055a6006752dee1d9f5d7e005bf09dafa3f1077⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123330,0x798c0cb1b833a67007384fd0aa5f97f900778f5547c0fe876007177941be57bf08007557114e3d2be1e006f18fdb8d99328d0071da7cbb514b8c1006b22e056f860dc8006d908e929d4f48d00638502baf24fef50063324e81bca7b2f00575c12fe233b446⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123862,0x69f687e521c7eb3006b04c8dce296529006b0b232339a1cfd00659e81048a67d2c0065edd923c8175b300670d5a004523c16005b4d9bf48246932005f3388dace51164005fa3d42ace73f8b00758c02b9a7897e6006f839a3aa492f4e00738ba2e0f2b760b006d71983b5a7f9dc00714d9612a96fe9a006b0f581b91259f1006dbab5d63097abb00671b72361e4752d00694b0518bfb2935005feb0d049e99db8005d1b6356fc92604004d6403a2f7deef8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124425,0x65e455c60024dcd0065f6f1fb32eb28c000000000000000000061952fa907789140061eadda686799d4000000000000000000055ff775b1f95361005b33a3f494d3bb400717adf3ad06a991006b7197820a99d09006f790bd7d75917400695f60370355554006d3e0843eb48d5d006701e37ee10f97d0069ae29ed2a0085f006311a014c38d37d00655fae3fafc483f005bedd6d1c095be300534cec7dfb071e30043edbad9faedd17⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124391,0x61df15c52acb2d80000000000000000000000000000000000005dade8069f39e6f00000000000000000000000000000000000051f832310916e41006d690410887a6ee00676033b07eef7ec006b67afccf24d39000654f80179be24b80069306ee9d4f30350061edbd65c00a0e600659e2e9961857e9005dffd157a0ef72800615526027eca970005765d5a0808c02200491f3c75e40cfcf00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124605,0x6957ac57a76b67900634f087886a75810067552c70b3dc9be00613d764d1145d8200651d93dbbae8c96005dc9b3dbea28b67006176c9ae97cc1840059a8fb8fe29c2e1005d0fb02c90fb8c5004f24fbda6472bad0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,126371,0x59598a9ba33504e00596eb41d244fd3c00597aaf85f2d5af40053922c05cad4e370055117c13d32de3500553520bee62506f00456a05e47185a9a0049bab323f590324004b2f05a7adc8be900653fc516b738265005f35d497f1a92cb006336e68d6fb6630005d1da8e322c13ae005ff1333779e5cc2005982d99801b01b5005d27407ea3e5f3000554ba5458279f6a005729d346f98b566004b5f4e6171072a80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,129097,0x551b6d41732929e00552c7a52b6a7b7100000000000000000004f2324db29df8bd004fa602e47e1ffbd00000000000000000004110b0eaebd60ad0045c87f880d4ffb50061187e41fa83d3e005b0d3d8b6270d07005f0a36fe91f78900057e2dfbbc365c75005b9bf4ada0ef3ca005537c2a82b04f020057dabdaf6e9368c004ff68b30846398b0051ff46cf47a23ed00476a41860e21cfa0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,131462,0x4fcf0e0648c841400000000000000000000000000000000000049f7d5ce921c1e60000000000000000000000000000000000003d1930c6652b9ec005bd3c5a9a12d5250055bd66ef648a48e0059b355167db2e61005386b39ed8a543600574866327199041004fe6afa40071bc70053718a9a28a2fa3004b6a1829cb47cba004da63fea496f6a9004310ddd5a0909010000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,133548,0x5776426daaad83a005161db8446a9c200055561a993a02376004f2ff2a0c9d55540051f64cce1fd554d004b6b0a68345bf0c004f0e95d107c15220045c1ee7e51ff0a800492eedf8cdb65b3003950282559df31b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 3944927678519050209475185589597219472401438192317308928
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 4949716709816231221629677167003702472691236292848937361
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 6109264335605731552007510152066493382372416607240838308
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 7435210155161227604358663113222543327760848540406563916
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 8939472208276523124022821193120046906809811042975124731
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 10634279448199511030628901550487906359896409511769779751
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 12532208971108414777389015999083601021830410664299006303
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 14646227875156241514202436845210585272441215628460215425
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 16989739646076769665926188346827722102515749706412444135
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 19576634991699537302555341342642265652153733456786783382
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 22421347074193905947760870818663518250983757908865586169
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 25538911116238237007639284426241742615631115222877890710
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 28945028385421357825833063999122539297067180332644251091
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 32656134589903046487635372196405824780712937119738177335
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 36689472747598006708809895126470970406302163155225955920
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 41063170620845774975768106887017314357788200143020095509
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 45796322838657747186252929601627161757120142766279718785
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 50909077859187806198179123461376844215643301936259020460
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR39K0N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
