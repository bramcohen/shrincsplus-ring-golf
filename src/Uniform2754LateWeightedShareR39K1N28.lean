import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR39K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,39⟩
def factors := Factors.ofNum 5537 10711 6256

private def p39 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d550654d191c30b00d550654d191c30b00d550654d191c30b00d750654d191c30b00d750654d191c30b00d750654d191c30b00d950654d191c30b00d950654d191c30b00d950654d191c30b00d1a47ea05f633ce00d150654d191c30b00d3a47ea05f633ce00d350654d191c30b00d5a47ea05f633ce00d550654d191c30b00d7a47ea05f633ce00d750654d191c30b00d9a47ea05f633ce00d950654d191c30b00dba47ea05f633ce00d9014856b0e6bd3⟩
private def g39 := p39.grid factors row 39 Table.last
private def v39 := p39.nextRatio factors row 39
private theorem ck39 : p39.check factors row 39 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h39 : Suffix factors row 39 g39 v39 :=
  Suffix.extend p39 (by decide) (Suffix.last factors row) ck39

private def p38 : Recipe := ⟨737,65538,0xd5bde52489f82c700d5be851109a96120000000000000000000d71fee7848533a500d72241109b574bb0000000000000000000d739bc01181780100d74dfbe5e01020b00d903b3c3ea1a86700d3f8e781cd47cca00d95aa383ed850ef00d55117342066a6300d9cdfe9a0a074e900d5bef580d03b7be00db32a55638f092f00d723c3df3a2b51700db8d9279ec6454900d75a2d7d899d81800db9935ef771e3dc00cf88fbce8b783830000000000000000000d9218a9209d06c800d921f31eca1ae980000000000000000000d975bfc2be13b2000d978c930d7deaba0000000000000000000d99670a65b0b12c00d9b0ea90c4612ef00d77275bee7a1d0100d7480cbe6ff967800d7ee6e686e08b4500d7b5eb75095b89500d94957b7f8831cd00d9223ca01ccf95700d9b49833ce4737100d97ac2f06f9973700db190d66f498de300d9c0dc08489980f00db0ce77ba2b930100d1ae8104ae96512⟩
private def g38 := p38.grid factors row 38 g39
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 g39 v39 = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) h39 ck38

private def p37 : Recipe := ⟨908,65538,0xd712796e5a0fd3a000000000000000000000000000000000000d5dd6b3063c2c7a000000000000000000000000000000000000d37f0f922d1de1700db155e88d107dec00d5fd9ae9d6cd86600db2c0a9b6c2a94000d711a63b692cac800db36a3fc174c8fa00d713444e7040cab00db270d8b3bbc0c500d5e505df7a3354c00d9b33fe4c1a42f600d3d1773c71b085d00d39b473e3be9aa300cb48c49395ab17b000000000000000000000000000000000000d9646e9afcbe12b000000000000000000000000000000000000d935bdd83e0e590000000000000000000000000000000000000d5ed9d3e48f9e4200d99080d6516d98600d94b1b5a157a04c00d9b1e3673bc008900d963818b0797ea600d9c2082664bf1cf00d96577dd2ac1e8400d9acb460ffebb3500d93ab67c0c9dd5900d93bef1458b219700d72caddc78693ff00d31a37eae79375400cd9df43e2823f81⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨554,69815,0xd98d3fa32f549ed00d93540226b4444a00d96b12dddf5b32700d914c826675d04600d931dbd5033492300d7b6541b16f27df00d7c1322dc53c9c800d717102030f888e00d5d28b7ddf7582200d3543102e360cb200cdf176fba0f50ed00c903d523e48e116⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨446,77953,0xd56adfb715b131c00d571374a082804900d5757e93ee5688700d3461718a18605000d3681a898a02e0800d37c5bc7f9ea8a236cb3be7fc04c427700cf09dfc5782c00000cf75827029645f700dba7dc62310814100d76354778c0004600db56b0459d9956200d7183169d3c56d900d9f293f8ff0719200d57880a2aef04c600d932a4f7ea62d6500d38988fbbc77abe00d5fc61e28db1cbb00cfb65311e8faa7d00cd563a6365bd51100c505c897061cc6900d56bfac59105b4000d5725258837c86c00d57699a269ab0ab00d34771bab93f6dd00d369752ba1bc49600d37db66a11a3f3136cb4a62f5ab4481e00cf0c0b8c231d62f00cf77ae36d455c2800db3789266c4894f00d7643dd234b956c00d9fa10c8087708900d718f10b0de613a00d971a901982d2b800d5799bb12a44ceb00d7c9d192a708b3400d38ae39dd43114c00d57f4a2d988d8d600cfb87ed893ec0ad00cbedfa2134d74a800c509247e945c301⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨679,83731,0xd309ce2dcafe75000d30e8eaeab1304a0000000000000000000cfbb7bc83083f9500cfea0cc7cc0efa40000000000000000000c7c45643c85a34300cb3a22bc0f7f16c00d977caa15f0b48400d53297e11e45ca000d91a3df74826cc200d3bf9f65883113e00d77a1fb23a1109700d311ef9631e334800d5ac490f07f310700d104d01f2cc49b700d349fe08704833600cbe669835a9889500c97e8b0241612c700c11fc3ec9f2de1c0000000000000000000d30b868a2cae8b200d31049cad411f7b0000000000000000000cfbf22a011998ff00cfedcca8645d2930000000000000000000c7d76f7803bf43500cb3eaf15c6a1aba00d915959f273e9f400d5344853af1a22b00d7a313aba14face00d3c236297d8d74100d719cf16321989700d313aca127f702d00d54130ab2e8012300d106b83408077de00d1f2c19aeeaadaf00cbeb5f39d85fe4c00c920669b8860efa00c122c106b6e1f91⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨722,87392,0xcf664d105e252ca000000000000000000000000000000000000cd20f762b2f07f4000000000000000000000000000000000000c5679518ee7b1c200d71b08c452b437500d1c61fcc5f8182900d5969c8d8c764f200d13c3a9c2ef940c00d502516ceb0b91400cf6bd5eaf7971d100d3125d3e1e2b44200cd3c3bb9380de4c00cf7cf9cc204930f00c7acdff353c2e4900c5a3083820e2d7e00bbf7d3386d17a43000000000000000000000000000000000000cf69f863118a787000000000000000000000000000000000000cd2490a95d3c3ad000000000000000000000000000000000000c57639ad5d1e5ab00d5a365325925e2600d1ca232920bd57f00d52ee297e80e8fd00d13f2a8db7de3c200d38263c39cf8b3700cf6f885b4b6710200d19d2f3770e0e7400cd3ff404a1b6ea600cf2184fdc8dda9f00c7b4d8584083eef00c53fbe1ebe66fb900bd00d2bacc8d0e6⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨789,90252,0xd31cd7af8148a9b00cf33974fb3f4dbb00d18d0bbf787ae5400cd9bc679b008c7d00cfe1f35d5109c8700cbbcf2bd94223c400cddd940add07dff00c955f9d7d4132bd00cb1e4f13ea0244c00c31deba7a08061700c1264a7ee64b6b200b754ee34745a6ba⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨674,93247,0xc7c10c04957545900c7d0caba79d11c900c7db21fbda526f800c3ead6810867fec00c525c6c73d4d4be00c5415476a4cc2d900bb50382e94e20d400bde3fb2b6c65e5300bf4a7fd16c6fa6600cfe0e88688e5e7a00cb77c82289623a400cf409b7d2b8f7ce00c9e0ffac5e003de00cd6d502110bb38900c7e22d8a897260600cb47e2e6901a1df00c552d07aa833b0e00c7409fc567c777000bf80aad86b25ae100bd3b6fdeaa7144400b3b3d170c3e00d700c7c4de00effd8fe00c7d49cb6d45966d00c7def3f834dab9d00c3f157962a070ac00c5290751ce1cd1f00c5449501359bb3936bb6d23114938a9400bded7b51a17713f00bf4f3fe486f83dc00cfeed14cc38b0e400cb7a4ca6a64021900cf4c25244675c3300c9e45a33807616200cd7cb80984b6cad00c7e5ff86e3faaab00cb5a0cc5e2a141d00c5561105390336e00c75eb19c4ea568600bf856aeb85ae45800bd535d3f94a6f7300b3bf59ed7db9f8e⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨610,95947,0xc3d840b56b1301600c3e8a4ba9fb0b120000000000000000000c105aa91e84a24e00c139998904e16210000000000000000000b7f37331996920c00bb28a9ecec4428000cd0e76424085c6e00c7a1adb66ea0cc200cb5e2250552eefb00c70302af2c6880900c9825b3fa7aa22000c3f412f40d6681a00c755d0c42e30f5d00c15c53bc4af5b4400c370ed90cd9ee5100bbba24bbc12929200b97f87d914dd6a300aff901195e12fc40000000000000000000c3e997fcd279fd400c3fa129faf53e460000000000000000000c114011a63df65500c14832d0480c86e0000000000000000036b9465cffa509b7500bb42da5c01df3b000cfe8dbd0900fcd100c7adebdc15ddbb200cf3c6ecad1bbf7200c70af7f4fb457ba00cd5d2b2f3b2ac5e00c502c820c8b6ed500cb34ea380c2ec7700c16b175e367c8da00c74d6af3099445c00bbd53a6886e68dd00bd5a9d69b3d74a500b120d4c6944c8dd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨1331,97340,0xbff8f31aae2b98d000000000000000000000000000000000000bd339b27bdd41db000000000000000000000000000000000000b581dca3985bc3a00c9209bc76928d0400c3bafea2a96645e00c770c5f9db5d60a00c30f430765836ac00c592dbb9a25b7a700c10373541aeea4d00c3652c60bfc311000bd663415722e2d200bf9003da4011aa400b79a4ed9915d06b00b592fa6911f3cec00abd6d762a6c2f7b000000000000000000000000000000000000c10e31a64fafb4c000000000000000000000000000000000000bd52861fa9b3df7000000000000000000000000000000000000b70b1da7b33fa2c00cd04d448eb8d9e900c3d3a41662f976600cb4d472b9abc17b00c31f687ed80981f00c96c150b7836e4600c11552e35ffb59f00c742cb673fcdee500bd8609b43b4378b00c369833b523ef6f00b7de07cd40421ac00b96c30c6ccf573200ad483d09b9c6dc4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1550,97940,0xc9107706fe20f1a00bff666236150b1100c759f4d6ac8007c00bf33d0ac21533c400c576b32bf61724a00bd27891545cb5bd00c3464ec42285ecb00b99116ea66c249400bf5a8c76249f5f500b3a25c0a1df7f8d00b550edc83135d7500a9206a287538de7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨911,122571,0xbb33e993edded4700bb40d44884b4d0300bb49500866db0fe00b70c043146f2dee00b73fd6771ff99b000b75d5d681782c9736ad635f820ae953800afdaf16a842d85800b1450151e3e573300c59f4ffe4cd12d400bfd1a16f335065c00c3a5685b599739f00bdc2db5be54863b00c1689f615ed7ae300bb4f17a198dfd6500bdee8b5d496f7ed00b7701a0a293c42f00b99562ca839d32900b17a9393ab232a800af6e85793c1303500a55267b960eb4c1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨276,119144,0xb73317d6f88abe300b73f24257f73b3d0000000000000000000b31fe948d4bbc0c00b357f78ece709ff0000000000000000000a9cf3e3e09971d800ad18d609e38583e00c17d298a70be5af00bba782546147eb500bf8dccbff38e74e00b9a6a263c10f1c800bd612be022d195600b74790d7b51946e00bb0069f07c0538f00b37d6feab24516600b5daf0ce8337fcc00ada85d1f775194300ab7935e4a51147200a16b157071eb91b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨309,117015,0xb343995bccef123000000000000000000000000000000000000af51416d18ab841000000000000000000000000000000000000a75521e4ccc6e6a00bd6f8710349779a00b798dfecaa211f100bb8737d4e370f4f00b5a1332f968d70e00b964abcff9c10a600b34d392945ca4c000b70b12ab3c9c12d00af8825d093735a300b300306c3d7568000a97a977e3df3f4700a78eeebcda2e3ec009d425be5fb36ec8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,115990,0xb972fec48719f0b00b39b4163f9937c400b78e0aa717ac63100b1a6e42f3288ff500b56cb4019611c1a00af51fd409df466400b30d98ac09df67400ab768c276999af100ade3303f721fb9900a3f4fccbda851f700a3681f4a39954370097a8132f24a025b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,116681,0xab30fdb67986ce700ab3cf380191da8600ab44ce6518171d700a7062972145a55a00a73b200f949375c00a7594d93291f654369d1405c7429a7f8009f9d3395850235c00a11c24929a3c05200b57ce0b6e37bcca00afa1b0587ba94b600b394882d89f436800ada7ae023b8c5b700b16a7b1e792445900ab4a286763a8d4200adfe7f93e1b552100a76c73e8b40453800a98edc9cd88ebc300a14b996a66660cb009f244fc37d14f300095168a0c8dc8ec9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨251,117728,0xa73149a16cba56b00a73ce735a6c81040000000000000000000a31053b9aeba8d800a348acdb95f14bb0000000000000000000998e14ca07d4c19009bee955b1cc908400b17f37b3cf96eec00ab9f9ec4b1489a000af93ca82c5d292c00a9a27d9acba44d100ad6881df33f03e000a745045dac9216e00ab0257966d04b6e00a36e5f6efbead7e00a5c42231eea4290009d75ba0ceaf52e6009b55a4bbd8cbae800913b9202ba8fa5f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨282,118026,0xa33cf049e977cb70000000000000000000000000000000000009f397675413f248000000000000000000000000000000000000972caa96ad9f83900ad808efad24f1da00a79e212cff5a43b00ab94e6798c508b800a5a15368517e8dd00a96b228d2f8623b00a3465cd2cb4497b00a70814f5b1d2019009f6fc5a12720f9100a1e244a01fe820700994fd2183860b9400976ff3a9d5a721b008d1c4408ad1d9c8⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨318,118192,0xa985b74086abadb00a3a09d63a1d607600a799a4ba5dc8eb000a1a3168f7738b8200a56e13a5afbab23009f456aeb7902c8d00a30620aa506d8b8009b59c26f5d6070c009dc485dc4576ab10093bdcb2fbec720e00934d7b8b88f1fac008776f45ff0bb210⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨277,119299,0x9b2135d05032794009b2cb9b79b2d484009b3449d0df2bb400095e24408b1b6132009722068216e9fa300973de23bec82b79368bf52d01e3dd560008f720fe65bc0a88008ffc0f8a53d7d7300a58bb233558ded0009fa223a2fe6204100a39aa448ac7c8de009d9df71d7c04f2600a1667173cb2b765009b3970ddf24c53c009dea47823e42f0400974f8fc5885225e009973f10fae5dea0009128422cd83688a008f0e6a07a6bb4a80083f0e01270eeb55⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨224,120337,0x971f466f21c9b8700972a5b252ea2686000000000000000000091f39a34c750eda00932dbf77e8fa6d30000000000000000036896b92de47b829f008bbcfe96f3481f700a188b4de2e23c3b009b9ab60dbd1e1a4009f94a63c79af2070099942aa7f19b5a5009d60c1b872c360b0097321925abe93490099ed4bca685bcd800935080d8862ab3f0095a51801a181240008d4f3a4114d738d008b3ce62e44a3e9600811adac3b9d7d27⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨256,120462,0x9328f40f07bea520000000000000000000000000000000000008f1f5aeb2c0edc40000000000000000000000000000000000008712ed09bd743a8009d85a76a0a6514a009795298a0918951009b91e9996b2583c00958fd99c37bfc75009960d95d2172c1b009331e1932413f270095f65acf16cd052008f515bc32146c320091c14a7d164947c00892f152c67d58ac0087562241cdaf396007d009c4a2860061⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨292,120446,0x9987b0ead7b754c009394d29320ae3bb009794044f03869ab00918f8c81d1bb5c7009562310fef51858008f30422a401ab410091f1d2bc4cc4bbb008b3d6ac5ee5972c008da6ae8c0e1b0810083982d885c64d86008337905aff08ab60077557ba132b7a7e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨250,121403,0x8b0e6f6bfccbfa4008b1933a5d0b59a9008b2045dba8e1b580085bd1fbb747c60600870b725c93b30bd008725057d3c9427b367bce28958d16d24007f53b777be847ed007fd2122e4391e2100958b9f3b5dee437008f94ac0dab78e1a0093937e4ba91b166008d89bad2ff6087500915a311f3369091008b25172468800d9008dd1f8228a107a8008735400fc4c891800895da30036bd78800810fb351b29e820007dfc8c775bd71810073c8aad2f5ea853⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨199,122301,0x870d3aee7ab83a1008717975f5440f52000000000000000000081cf5ab5388eb64008317762915b87ea00000000000000000367951a5dfe2628c0007b99cc4d1192302009187933dacdaad4008b8ce3fee1b53d0008f8d174514e34700089806d2a292ec5a008d54db808d4295500871ed49f3fac9ab0089d5fa03f2f636c0083376dc56e2b33500858d09ce5a128b8007d34333eb11873e007b2bf4420b9088f007105173ef69778d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨229,122295,0x8317314cca311c10000000000000000000000000000000000007f0b82ef711b8020000000000000000000000000000000000007700388a61ba721008d845b3ca0efc07008787c5b20cb2e0b008b8aac769c6752300857d0372ed085370089559ced8e3acbc00831f8cd6113fdd10085e0167a66f8b4d007f399ab924bd11c0081a8f0c2ef5a7bb007917f72f0159f0e0077459c3514174a6006bdd8ee88d392ba⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨261,122176,0x8986cd4df47dabc00838842fd965ea4000878d805f5b9a51300817ddb2b00d6895008557e0da668ba72007f1f26743dc6c020081dd7da29d9ad3e007b289fc2d94b6f4007d91872d3a5c3af00737df1f3532071700732b30e0d2740e5006743fb5ee86999e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨208,123060,0x7b00a0ac7bb5505007b0ac9eb4011706007b117657a64b6470075a35347142912a0075f736dacd834de00771381ac39c8258366bba837b5b0546c006f4083517fef6b4006fb6bf2ce127f9400858b8e94c0a7923007f895ef721dd6df00838e2179bb98db3007d79ce390202e6300815164083abc427007b160247a2a0fdc007dc1339b1f58699007722ac1786e0bb600794f015e3181c72006fff1b5b0d5c91a006df22e1f35938d80063b99590d26f646⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨162,123873,0x7700dce254e7b3900770aac75f2cd007000000000000000000071b7da5bec101ab007308b721ff8e3850000000000000000036694705cffbb87dc006b859dd6b8bbf570081885d1742af522007b8329b60241d15007f88fbdc11062140079727c2ff0c6db8007d4d7b9f315fa500077118725238ae210079c744e01593ca9007326ac8a512da2b00757e824b1fafb2a006d23b7e1dbe3082006b28e3270e55e4a005ffc2ee7ecedbca⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨196,123771,0x730bdaa5fcf1c730000000000000000000000000000000000006dff05cecbc433600000000000000000000000000000000000065f286f2aa8abaf007d86360bd3578f300777faf8b7052cc6007b87fb2096e0583007570f51af1acc6400794fb4d6fd548d2007313cc58bab93110075d38f6a7293166006f2adb1849b40c900719bbd3825010a300690b991b86c30c90067436ca39abd5ef005bd3fbc92b44305⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123560,0x7989f5f3cdc1b8a007381d857421be9300778c617ab8c6323007173ac8f465906600755391fd0c23856006f1515176c2a09f0071d3bd349126245006b1cf08e70ed7d2006d87df311267afe0063745a1279ca23c006321643b99cd0ad0057420b768826934⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124151,0x69f954f93de6b6f006b060d80e6748f3006b0c5127f3e695d0065a6d335b3a02e20065f48cc5481feca0067103ea2f0b28cd005bf5984fa7e5e21005f53eed1c22cc89005fbf6b11d643c0100758e1b086cf6bba006f85217638556e700738d5b9b121ce92006d72be24412c03800714eebce349b6ef006b1077251f6467f006dbcd7c8da0d9b100671e0d347424b6d006950068ee5187ef006101cb8ffef723f005de59fc2be4c76c0053be521ac565e13⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124449,0x65f3fa1bf4f4971006703460c886250c000000000000000000061b02d625f395e3006302b1aafd3134c000000000000000000057ff5a634ea0a42005b761eaefaaa3600071838ef19b4aa88006b79cf0769f45d8006f8213bf823054e006967b9d1a78b61f006d46bd47fe934d0006709ac441c2b53d0069bd880ca3f09d800631eb6921fe67600065771b4087a5a2d005d184c678e50b1500595df7f511f977f004972cbd7c18edfe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124095,0x61f716619e290310000000000000000000000000000000000005dd6a4b86e59f0e000000000000000000000000000000000000550758a7f309c4e006d74c240c31e9dd00676b574e1046d16006b74c259674313000655bcebb468b18e00693df5d9e78a2e2006302fa99842e3d30065b7a214c5fb47c005f14c0d412164c70061799170cf0577d0057b90c3e2d1691e004f5edd1251dff0d00411d835c26de665⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123962,0x69685175291dd3e00635f5dd36474d390067682b173a7ed0f00614fd28b0f3944c006531531cc543eef005ded4748763b30900619a9b556a592250059e0cd845e3c7ca005d3cd19d2b9a9ae005132c074c1cf1b500454d06413c7091900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,125332,0x5984cf412197ae600599b9dd8db2ed840059a887ad5d79a120053f328457f9e71d00554b7c97daa8b9d005573cfc20762d4c00477b0909f97cb3a004bcf80d49e7dd4c004d3d4304d44ef120065571a25ecb200f005f4cfda7fcbb2b300635128890f047e6005d371a433f40ff6006112de6f2bf35be0059b15433e99695f005d536e975a2a18a00558d496fa3a474b00578b296cb495592004d6fd09a73f5b180000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,127549,0x5550a104c9e7b340055636f04b2f848a00000000000000000004f98246db726fb6005117f21850e912a0000000000000000000431d816612c3ceb0047ddf337785fc33006136cec358f8afb005b2b59777b4eec0005f2b8c0f005bbb700591196605877417005bdc7d25e3a33a900556fe290e6dfba4005921cb2f6282bb8005146aacbb9c2b2c005372011e568351900497b4778f3d0e610000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129232,0x51265d108e9be970000000000000000000000000000000000004b8855b6b1c2f080000000000000000000000000000000000003f2667812b5013c005d0ec95647bcad30057034e067540a12005b017f325823ebc0053d330da33acfe90057938d84152c4a5005133d2787ac19b90053e75ecf1099db3004d05e8c0a0b4c7d004f4b4a63ca3523e00451db06d213c1880000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130510,0x57cb41cec8402f30051b5df32492d7bc0055afe4a453ef180004f8570f3d6ab24600534cc9b15355a00004bf3b88c4ad630e004f85d36f55f17b0004775442d3073d680049f8536f37b5df2003b5ff41f183e3e00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 1244660704004514078138027401266711614539769913795494882
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 1514316462053022543659551325929360285532718168680183388
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 1816289910759525712555543273276647479557121216948036560
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 2152070644046732072130833162286347216701104484345693598
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 2523162176257135977501332975400132093783305584898297811
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 2931082009026655600793415975174202890295561094480243537
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 3377361801739068716055740890899717974373125098066372534
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 3863547643261497902273272490142756098713835510741431716
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 4391200422709753162841857329866528519414295174431177232
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 4961896297049198735304416702977557008652050054030897480
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 5577227253401205054126327300454082873719410418972048169
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 6238801763996466045255011708658707287099256255119404986
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 6948245531793849069170917985497997546791686584755709926
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 7707202324866392964385819203017432414483581389835676737
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 8517334897744019098096118539288756266371820613038946884
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 9380325997994955900339114490219362134994793288513372720
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 10297879456424325689041885044530262661570394681235219544
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 11271721359368369705588047926099519674002902179167736419
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR39K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
