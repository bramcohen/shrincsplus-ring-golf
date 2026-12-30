import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR39K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,39⟩
def factors := Factors.ofNum 5537 10711 6256

private def p39 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d550654d191c30b00d550654d191c30b00d550654d191c30b00d750654d191c30b00d750654d191c30b00d750654d191c30b00d950654d191c30b00d950654d191c30b00d950654d191c30b00d1a47ea05f633ce00d150654d191c30b00d3a47ea05f633ce00d350654d191c30b00d5a47ea05f633ce00d550654d191c30b00d7a47ea05f633ce00d750654d191c30b00d9a47ea05f633ce00d950654d191c30b00dba47ea05f633ce00d9014856b0e6bd3⟩
private def g39 := p39.grid factors row 39 Table.last
private def v39 := p39.nextRatio factors row 39
private theorem ck39 : p39.check factors row 39 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h39 : Suffix factors row 39 g39 v39 :=
  Suffix.extend p39 (by decide) (Suffix.last factors row) ck39

private def p38 : Recipe := ⟨737,65538,0xd5bde52489f5bb600d5be851109a6f010000000000000000000d71fee78485188e00d72241109b559a40000000000000000000d739bc01181528000d74dfbe5e00dc8a00d903b3c3ea1955100d3f8e781cd4545200d95aa383ed8365800d55117342064e4300d9cdfe9a0a04fd800d5bef580d0390ad00db32a55638eef6500d723c3df3a29a0000db8d9279ec6217900d75a2d7d899b29700db9935ef771b23200cf88fbce8b445c40000000000000000000d9218a9209ced3d00d921f31eca1950d0000000000000000000d975bfc2be117b600d978c930d7dc7500000000000000000000d99670a65b0802100d9b0ea90c45e1e600d77275bee7a01ca00d7480cbe6ff7c0400d7ee6e686e0655400d7b5eb7509593d000d94957b7f88175e00d9223ca01ccdfcc00d9b49833ce44ea800d97ac2f06f973cd00db190d66f49745800d9c0dc08489670600db0ce77ba2b6f9600d1ae8104ae5282d⟩
private def g38 := p38.grid factors row 38 g39
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 g39 v39 = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) h39 ck38

private def p37 : Recipe := ⟨908,65538,0xd712796e5a0a121000000000000000000000000000000000000d5dd6b3063b681e000000000000000000000000000000000000d37f0f922d06fb400db155e88d10346100d5fd9ae9d6c487000db2c0a9b6c2549000d711a63b692785100db36a3fc174692600d713444e703b08100db270d8b3bb57ce00d5e505df7a2704d00d9b33fe4c196cbe00d3d1773c71992dd00d39b473e3b951cd00cb48c493951ae89000000000000000000000000000000000000d9646e9afcb6910000000000000000000000000000000000000d935bdd83e0658d000000000000000000000000000000000000d5ed9d3e48dc0f000d99080d65166f8000d94b1b5a157426300d9b1e3673bb866300d963818b079131200d9c2082664b677300d96577dd2aba65200d9acb460ffe237b00d93ab67c0c95cea00d93bef1458a86ae00d72caddc785a0b000d31a37eae757b3300cd9df43e27698c5⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨554,69815,0xd98d3fa32f3620a00d93540226b2d52d00d96b12dddf3d43d00d914c8266746d1c00d931dbd50318b0900d7b6541b16ca4ac00d7c1322dc50ceff00d717102030d7f8900d5d28b7ddf3113600d3543102e31179900cdf176fb9f3312600c903d523e2b31c7⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨446,77953,0xd56adfb71548b8000d571374a07bef5e00d5757e93eded15600d3461718a0fe3e100d3681a89897721a00d37c5bc7f95c6e236cb3be7fc04256f700cf09dfc5774276100cf7582702861bcf00dba7dc6230b05bc00d76354778bb194b00db56b0459d4c61900d7183169d38200900d9f293f8fe8918800d57880a2ae8692b00d932a4f7ea061b800d38988fbbbe806500d5fc61e28cd629d00cfb65311e7e8e8900cd563a6361c905a00c505c8970164f5900d56bfac5909873400d5725258830eb1400d57699a2693cd0b00d34771bab8b1c0700d369752ba12aa3f00d37db66a110ff0736cb4a62f5aaa1dfb00cf0c0b8c222a2a400cf77ae36d34971200db3789266c0850300d7643dd23466fe400d9fa10c80805e7a00d718f10b0d9f6e600d971a90197d031b00d5799bb129d64e000d7c9d192a67f07800d38ae39dd39b88b00d57f4a2d97e92f500cfb87ed892d09cc00cbedfa2132fca7700c509247e8f90289⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨679,83731,0xd309ce2dca41c2c00d30e8eaeaa5531c0000000000000000000cfbb7bc82ec1f7100cfea0cc7ca407a40000000000000000000c7c45643c03133400cb3a22bc0cb198700d977caa15e4c17600d53297e11da029300d91a3df7478a78100d3bf9f65872831100d77a1fb2392429300d311ef96312495e00d5ac490f06b257300d104d01f2bd938100d349fe086ef047500cbe6698357825a900c97e8b0237368f700c11fc3ec9473ae20000000000000000000d30b868a2be6b3300d31049cad348f340000000000000000000cfbf22a00fbf73700cfedcca8627621b0000000000000000000c7d76f77fb3885700cb3eaf15c3b43a900d915959f26b1eaa00d5344853ae69a6500d7a313aba068bea00d3c236297c73f0000d719cf163169e7e00d313aca1272d2a500d54130ab2d90e2700d106b834070fb3400d1f2c19aeca5fcd00cbeb5f39d527ed300c920669b860ade000c122c106ac0824a⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨722,87392,0xcf664d105be95d3000000000000000000000000000000000000cd20f762b067457000000000000000000000000000000000000c5679518e17098f00d71b08c4517055e00d1c61fcc5d5ac2d00d5969c8d8a7aa1500d13c3a9c2d53b2b00d502516ce99cf9f00cf6bd5eaf55846500d3125d3e1c55b3b00cd3c3bb9357593c00cf7cf9cc1ca46ca00c7acdff34bfd8fd00c5a308380a0ab1400bbf7d338455f79c000000000000000000000000000000000000cf69f8630f29d99000000000000000000000000000000000000cd2490a95a8dc66000000000000000000000000000000000000c57639ad4f7cf7700d5a365325747dcf00d1ca23291e6ee6300d52ee297e69679800d13f2a8db61ba1900d38263c39ad773f00cf6f885b49033e300d19d2f376e2243100cd3ff4049ef8a6400cf2184fdc61e0e900c7b4d858386514f00c53fbe1eb8e6db800bd00d2bab84f320⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨789,90252,0xd31cd7af7f1098700cf33974fb147adb00d18d0bbf7513b2b00cd9bc679ac0dd5c00cfe1f35d4c434a400cbbcf2bd8ef3c7700cddd940ad72049600c955f9d7ce7acdc00cb1e4f13e48c38400c31deba792abeab00c1264a7edb8982800b754ee346610979⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨674,93247,0xc7c10c048ca6d5c00c7d0caba70d3bc900c7db21fbd1363ba00c3ead680f90347100c525c6c734d064500c54154769bdbddb00bb50382e899e10700bde3fb2b50294c700bf4a7fd15a0960500cfe0e88682a4dcd00cb77c82284440f900cf409b7d26ea93400c9e0ffac56979fb00cd6d50210a7f99900c7e22d8a80412bf00cb47e2e688e49f000c552d07a9efa25100c7409fc55bf88fe00bf80aad85620a8f00bd3b6fde9f61ac200b3b3d17091c5faa00c7c4de00e6df58500c7d49cb6cb0c3f200c7def3f82b6ebe300c3f157961a109c800c5290751c5570f200c54495012c6288736bb6d23113c8f78b00bded7b5184259de00bf4f3fe4740789000cfeed14cbd2553d00cb7a4ca6a0f036400cf4c252441b051000c9e45a3378c9cf500cd7cb8097e499d800c7e5ff86da79ae800cb5a0cc5db262cd00c55611052f80cfe00c75eb19c42444b300bf856aeb701ed1a00bd535d3f891215600b3bf59ed4a62865⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨610,95947,0xc3d840b55d1dc7e00c3e8a4ba91756d60000000000000000000c105aa91dc6b7c100c1399988f7dda540000000000000000000b7f3733182b558400bb28a9ecd74f31c00cd0e76423b39c8200c7a1adb66610a8100cb5e22504d8156f00c70302af265df3d00c9825b3f9dabd9d00c3f412f3fefabcf00c755d0c42307c2100c15c53bc3d3091500c370ed90bc01f8a00bbba24bba4b64ec00b97f87d8fa8eea900aff901191d3bc500000000000000000000c3e997fcc2f15ab00c3fa129f9f835f50000000000000000000c114011a5693a7600c14832d03995ddb0000000000000000036b9465cff958a97d00bb42da5be9bf40500cfe8dbd0867cd8b00c7adebdc0c46e6200cf3c6ecacacb8ff00c70af7f4f48ae6300cd5d2b2f3222bb400c502c820c0b5c9600cb34ea38021896e00c16b175e2740c9600c74d6af2f9a958100bbd53a68672e96900bd5a9d699c1101000b120d4c680eb8b1⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨1331,97340,0xbff8f31a999e357000000000000000000000000000000000000bd339b27ac54d46000000000000000000000000000000000000b581dca37b06a2900c9209bc76100ac300c3bafea29c55b8a00c770c5f9cfc49b900c30f43075c7bbdc00c592dbb993a3d7a00c1037354107de3f00c3652c60afdd21100bd6634155f41e3600bf9003da285a71300b79a4ed97062bb600b592fa68de95c3800abd6d762622f893000000000000000000000000000000000000c10e31a643971e5000000000000000000000000000000000000bd52861f94bb848000000000000000000000000000000000000b70b1da79e2f56300cd04d448e42e77a00c3d3a41653a02ca00cb4d472b904113100c31f687ecd7334d00c96c150b6ae9e6500c11552e353b528f00c742cb67316fbc800bd8609b424c759200c369833b3cd01cc00b7de07cd1741ade00b96c30c69e8921500ad483d099fe24f2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1550,97940,0xc9107706f3912a500bff666234a85eff00c759f4d69dc3b7000bf33d0ac11d969800c576b32be3e812c00bd278915345b5c500c3464ec40fbd89e00b99116ea48966f400bf5a8c760b4811d00b3a25c09f6712e800b550edc801477f500a9206a285556800⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨911,122571,0xbb33e993a40de3000bb40d4483a20c3a00bb4950081bc6dfa00b70c0430e27e4f800b73fd676b79f1ca00b75d5d67acefaf236ad635f81ed5403200afdaf16916cd55800b145015124f031f00c59f4ffe0b3530300bfd1a16ee3dd0ae00c3a5685b118062600bdc2db5b91668f600c1689f611882fbc00bb4f17a14d7459000bdee8b5cd615f6300b7701a09bd4057100b99562c9fb7661300b17a9392e71e30d00af6e85791a9b57800a55267b42b2d15c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨276,119144,0xb73317d6382002f00b73f2424bd098cc0000000000000000000b31fe947b181fc300b357f78da08f7390000000000000000000a9cf3e3cec8fb0100ad18d607772595a00c17d2989d2e8e9500bba78253a59b5a900bf8dccbf3f9d94200b9a6a262f26dfce00bd612bdf6ab1a4100b74790d6f14f6df00bb0069efd8c6db200b37d6fe97d7ca0b00b5daf0ccc6bde4400ada85d1cdf2cb3300ab7935e1d1c2d3900a16b156348bb086⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨309,117015,0xb3439959f96bcab000000000000000000000000000000000000af51416a22b02cc000000000000000000000000000000000000a75521dc7aea43e00bd6f870ed1c5f0f00b798dfeb050098000bb8737d343c062700b5a1332db84686c00b964abce41099a200b34d39276e73cb700b70b12a9a302e9300af8825cd870113e00b3003069f34f6b300a97a97779c086fe00a78eeeb574a97c3009d425bcd125a23f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨345,115990,0xb972fec16d436f800b39b41604fb3bb200b78e0aa367a812d00b1a6e42af80c65400b56cb3fd9d8ac2800af51fd3c6385ba600b30d98a84e839d100ab768c206676e4b00ade33035089a3bb00a3f4fcb357b8aac00a3681f3bbb796b70097a81321210afd8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,116681,0xab30fdadbe3788400ab3cf3773780d0000ab44ce5c1d5240400a7062965cc5287100a73b20024eb3bfe00a7594d85529cbe4369d1405bdbdcb3a8009f9d336e3a37c9e00a11c247b29a28a200b57ce0b002892ef00afa1b05071255c400b3948825638415500ada7adf900e8eb000b16a7b15cfe20bd00ab4a285e57c06c500adfe7f842fc86c300a76c73da81b9b4600a98edc88d607eb900a14b9950a369ffd009f244fb9d73a45400951689b64903e4e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨251,117728,0xa731498f6dffb3100a73ce72365bfb7d0000000000000000000a310539f8ef12d500a348acbfd0c3d070000000000000000000998e14acc0985a7009bee94fde02151f00b17f37a53f255c900ab9f9eb3e1b946600af93ca71b4c91f700a9a27d87b8ef62200ad6881cd4936e0200a745044b3db974200ab0257864ac897a00a36e5f5222097c200a5c422078d1a9b3009d75b9d650c1ce3009b55a4848fbd0de00913b913d18b60d2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨282,118026,0xa33cf01e6ca3e330000000000000000000000000000000000009f39763278a116d000000000000000000000000000000000000972ca9e489eda3200ad808ed7c00971d00a79e2104a3a582900ab94e650c4b835400a5a1533ae94a24e00a96b226293b15e600a3465ca6eb85edb00a70814cf4b2769e009f6fc55bdbbe97f00a1e244392a8652a00994fd1916e4095b00976ff32dfad1e68008d1c420a36eb848⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨318,118192,0xa985b6ec424e3e500a3a09d036cfd0da00a799a4587bb7f2500a1a31623447eb7700a56e133f5c7f0ac009f456a82c6fd1f700a306204df37226c009b59c1c9cb10b1b009dc484e6f5e874f0093bdc8f0ef2834a00934d7a54687040c008776f341fd7b86f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨277,119299,0x9b2134ec9911eb9009b2cb8d02fa1bea009b3448e704bb5d50095e24192ee625fc009722052fcb9009300973de0dc4a09a76368bf52b45f676e1f008f720bfb491ac17008ffc0aed515e6d300a58bb16f23605cb009fa222c5916d94600a39aa3663346336009d9df62646339ba00a1667089cbed912009b396ff26f7c69a009dea45e651d6e6300974f8e5d6ebbfb3009973ef0cca230410091283fa7e3ed712008f0e6929e02c3830083f0ce6f7c31c46⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨224,120337,0x971f4483b75dfed00972a5933165510d000000000000000000091f394b42daf15100932dbc8ebf681180000000000000000036896b8ff0058677a008bbcf4c4d59ab5c00a188b32fb863547009b9ab42da622dce009f94a44f996d7ed009994289417961b9009d60bfbed71183e009732172ef6cb6e50099ed484fcee225c0093507dd492ea1fd0095a51382a690654008d4f3495192d992008b3ce059efe645400811ac59ce96db53⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨256,120462,0x9328eff4b4121fc0000000000000000000000000000000000008f1f54bb9aca65e0000000000000000000000000000000000008712de4d42dbd25009d85a3da8e4f82f0097952599435548e009b91e58710802ce00958fd53e9a59f45009960d52d82c648d009331dd6e6b2a5250095f6535df4c087b008f5155526539dac0091c140a98c88edd00892f08f41fcaa0b008756087d032e281007d00740956a0868⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨292,120446,0x9987aabbfb77f7f009394cbd5665248d009793fd319fe1a8300918f84f84b3f32f00956229b20ebfe43008f303afc2823e040091f1c58736abee8008b3d5fa2e10a19d008da69d7ac5993a50083980ca0651a36c0083376b448695b6900775545607a00ba5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨250,121404,0x8b0e637baf5d18a008b192774784c160008b20397f98952cd0085bd013ef0ae11800870b618b29bd830008724f3c61c13c69367bcde2c6d301bb5007f538b4cbc782bf007fd1dbd38ec062b00958b940720c66ef008f949fed9c97a200093937183960a491008d89ad6bcd2e47a00915a24208193019008b250aab3da7a2a008dd1e1cf459dd3e0087352dc6dfc248100895d88c9a28740d00810f950660c6beb007dfc30eef5beadd0073c80b2f65e1fbb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨200,122303,0x870d25a7d8a97f000871781b934c8089000000000000000000081cf21a39ebe481008317575a80bf141000000000000000003679512c768d6fb73007b99705609186210091877ee555e2633008b8cce27bcb504f008f8d00513dc255a0089805555c43455b008d54c47121b830500871ebeb6fad82ec0089d5d27b2e53f7a0083374d76e54734600858cd9298d312de007d33fb5a5621f95007b2b6b4b2b373340071046a8b68fb834⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨232,122299,0x83170a537b09fae0000000000000000000000000000000000007f0b4a6b59f5f4200000000000000000000000000000000000075ff2d0d56a7fce008d843aaf3f106190087879fed3da2de8008b8a8694009d28500857cd965c92e85600895575b00894de400831f656103b6ac50085dfd0e6d81a7a1007f395f1fbe9bb560081a89733d135ddb0079178ed1edf558b00774464558369d65006bdb18297181ae7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨266,122186,0x89869b5fd0fe2e300838801a6bfc707800878d429b49b55fa00817d8fc1edc09f40085579d81d766d33007f1edd98ca0f15c0081dd0126713e330007b282fb83422b46007d90e271d9b56ac00737c74ec8100fc80073291e62fc12c9a0067406c092b688de⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨218,123081,0x7b001ba4991eb36007b0a424f5d21a01007b10ed0a4b089630075a1e48e3399da80075f5a8721df75de007712b170e248efb366bb4e266d2818b5006f3e3d5fac2e7c5006fb40347fb412d500858b36cbd750664007f88e5f789eb52e00838db0fb428ce8c007d79404de017be8008150e66fd1df304007b1577d2f564502007dc0493170d8e24007721d621b541d3c00794dcd8a7fe5a74006ffc174684faf81006deadb29d6736200063b09753968391e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨172,123919,0x77000624ad4f6d9007709d1a8f887b0d000000000000000000071b57205d3458fd00730769b21e92293000000000000000003669417536ab57215006b81a54c1751e3d008187e5dadd01377007b82731fac69c16007f8857108d204190079719dfccda31f3007d4cb9f78cff23e007710a989062fd490079c5cba7a3892260073254e7ce844b3600757c7d2d66498ab006d21423884cbf36006b2307270dbf328005ff00a35197149a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨205,123846,0x730a93c73b1c7bb0000000000000000000000000000000000006dfb35a4e35882a00000000000000000000000000000000000065e8dcf28db8da1007d858b26426502300777ea5b33fc3b64007b870813c4f50d600756faba666f8b6700794e9287a2367ba007312807b01752f30075d154f30fc9679006f28d1319924870007198b708a91448c0069083fd5db55fc900673c556fc8d705a005bc6c233a1755a0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123667,0x7988f1f374bba9600738057519a16f0a00778af709dbfdf51007171d220385f865007551e8cc8d96e7f006f133d79df05b550071d08e9ec169816006b1a287011ded0a006d83cb960111cc700636c7d551de421d0063198c2c3d378af005736130db0414f1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124287,0x69f48a47022a6dd006b03982daa478b4006b09d12b2da40f90065a0dd933a35f840065edd4e30126f6500670cabc9b96ac13005be7b8e187af3ef005f4bef4d5e9dc34005fb5268af6bf34d00758c65ef4250b78006f82e925a3f0c2100738b2771fbb8d30006d701c2f44b97d200714c7c591e7f361006b0df018c2feacc006db871da663241800671a57d9ad3246200694acc7add6664f005ff7e2186b359bb005dd56e05b97412f0053ad1825a16f1f7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124613,0x65f9c38b201cb6c00670616dd025536c000000000000000000061bc07cbfbfa30a0063082283b9fa3d6000000000000000000059579fe9b1943fa005b9ca8ced8113a70071865a9b2ead8fe006b7c9467dad08d1006f84ec03bc572cb00696a7cff1243364006d497c8b7db0c7400670c6f79592e70d0069c26e7580eb7ef006323d627b37dcd400657f898c63fd049005d2986739bfa13d005b1e5f54abb0b63004ffe38759129349⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123977,0x63056b8d9ad239f0000000000000000000000000000000000005df85da12ada4f700000000000000000000000000000000000055ad71d586214ff006d7e6c3d271286500677511224f9de5c006b7f48c594c4033006566234fd3c7edc0069488d82a8569ae00630cddede1df81f0065caf7b2ab286d5005f258b4c02dc8a50061972de262cf7bb005906df4c05f591800558f66666d729d80045a309d02021db0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123488,0x6975d486f932bce00636cd336a6b5b4b006777b13eff5af1c00615f1265d436714006541cef26f59696005f05dd190193a130061ba256bc1ea715005b0aa06200cca10005d6a3a691ba489300530043631ea252b004b82e24af9d12a8003d3b941643bf0e9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124388,0x59ae7e26ed1c5510059c6b52596429eb0059d46b09ab608f900552fd2a2f0c32b500558aaa846ecf8e20055b763d2cfc76ab00493fbc358f7ebf4004d83fc7a5276567004f096dd9349229700656ad02d86c36be005f60f4cec8b6f7400636818a4c7dd1f4005d4ddfcdd7760ce00612b0d8be6bdce30059ddc29b33d1148005d7fb704e07e1ba0055d3a4f18c4a9730057fd5a67ec76263004f33a95daefa0ba0041719fca4a0d3ea00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125998,0x55897086334d84d00559dddd51ccef690000000000000000000511299ead3c3b1400516903155833b45000000000000000000043e1ad1bbb005bf004990144c6baafb8006152e4b49918366005b47da4dcda56f8005f4bbf4eed7e8fc005931706d33dd0b1005d0f3a761a9019a0055ab66a56a6002e00595b825ce02b54f00519e41f0ee8b5eb0053fd4d140b1e632004b3d507bdf4fc2c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,127006,0x516e55c892373af0000000000000000000000000000000000004d1b64e9689f60b0000000000000000000000000000000000003ff0b0800c0644c005d34771952409bd005729617d4d10ae4005b2bb383586b6d1005512f96f5e13b370057e6f2927b3cc7d00517d72daf7a5c0a005538a942597bb3b004d687e7729acf4e004fe0c6dd20393190045de491d95e39850000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127717,0x59148f39f1fe8a1005309f857459db0000570ae96ce4bb94a004fe7fa4595181200053ac933c01427be004d4bb317070ff7b00510b7009958cfce004917e24d63fe970004b7ae74d9b306ea003d28e3f28b22e620000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 455072108628324973545626406874472508753403004501701571
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 541918621065437273916231146286827153615889144552626749
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 637180832748253987380337874029515138022344122474412647
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 741055838219411640609523973815119282072590141716506368
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 853741822552428352389660664235661825382306571245493128
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 975438040244011037549906350681398199017852570821051407
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 1106344796218603796359283194381386350198140410100645323
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 1246663428919696978882089236802501478509108356713302534
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 1396596295462455303213132692721481502278308042794178823
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 1556346758822289283120075951046923565942066290352996666
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 1726119177034085882476337536868791178431084409197279530
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 1906118894376930600680859532772108100839729187969438073
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 2096552234519292985175913701828183884440760027656857283
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 2297626495599809783611267206705450034348571773695934453
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 2509549947218983546725000675297908458987683904237336967
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 2732531829317318468220222042262376584161269686076283166
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 2966782352915638630381269885925010185691830786689316926
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 3212512702693575679382678810516616168272106239140571949
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR39K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
