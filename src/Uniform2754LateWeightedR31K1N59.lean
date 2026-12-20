import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,31⟩
def factors := Factors.ofNum 4282 5249 4457

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨57,65538,0xd5cf43b905a630e00d5d0021c7a124a70000000000000000000d72b9916102e44800d72e2d221524fda0000000000000000000d74c374bacb992900d7600721297fd5900d90de125e180b5c00d50644525e933d600d968383817389de00d55e331f289064b00d9e04140cbdd42500d5d083d257486da00db3f3b04cac341a00d72fcff9aac2d1c00dba03d252e2dbaf00d76c2722559965c00dbba0cfd6ec8d3100d1c6d3062e4d0fb0000000000000000000d7248b4cddae79c00d725054a875f5d80000000000000000000d77a1bf6227dc7700d77d69cec99a3420000000000000000000d7a1d4dcd1a944800d7bb386356df16d00d57952b212c23db00d54b702f8b607cd00d5f795cc966985d00d5ba74f870d55d300d74f8d60badd95f00d725586716c4f5c00d7bd7d5ab68a0b800d77f828d2ec5c5b00d9208001fada42200d7cac226d77299100d91e8309da5d4a200d1f11ed180215b4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨73,65538,0xd72f54ec6d1bd62000000000000000000000000000000000000d70ec341472f795000000000000000000000000000000000000d504b7f99d9851a00db2dcb1d5dfdee400d715659b284d53000db47e5097b2948900d72b6ca5893dd2300db565820062108d00d73047ef48b1d4b00db4b42ed671e8a200d713092f00b329c00db0324ef948ea1b00d52f3547a37053100d70bf75fa50ddaf00cf31214725c0b3e000000000000000000000000000000000000d77f0d461ae0a3b000000000000000000000000000000000000d75580c8ec0f43b000000000000000000000000000000000000d5457d637416bff00d7ab06d38c8aa0d00d75e9234960706a00d7d09727a2eb93700d77a5289bc8aceb00d7e5d32220de5cf00d78044b0f4668b400d7d73ce92d77cca00d75afaa5e09b95f00d77004d3efbfbee00d57bf0974073df200d369e33f1273fae00cf7413c02234a8a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨188,69044,0xd7c00ba8f7afe5a00d75d210d93b384a00d79fc598f42df8000d73e24b1b2e20c100d76747b73d826a500d704348dd18c47000d714de642a8ea2c00d563c3faa836ef600d5440a4f59a898900d317ad725b9baf000cfbedf8dd45396e00cb29104b668cb12⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,76246,0xd3ea168e5f3de8600d3f34bb63aa8c8700d3f957d3036712200d1eb32fe45ba48600d30ec0d9f1b390f00d31d15e866637db00cb93928e72da6e200cf04681b899e7ee00cf5afb9aac225ac00db056d70b4986f300d5b9b01b79a0f0800d9b28dc9c02f46200d56772f9fd493c300d949cdc68aa69e600d3fd768afbe8b6900d7b39664982443c00d3262e28d3b5fd400d5a222f50b4b0ff00cf8ff7d93c7382b00cf4a4325b6350c100c5bd49700805dac00d3e727837b7f49a00d3f05cab56ea29a00d3f668c81fa873500d1e76155c27fd4900d30cd805b01657100d31b2d1424c643e00cb85310ab75f6d300cf00cfba9abfbe900cf576339bd439aa00d778122985debb800d5b758c9443873b00d739c89d2fa7f1a00d56583375668fa900d5ddc76839201e200d3fa8780182a17c00d53d0d1dc0f324f00d32445549218c3600d331b202342a46a00cf8c5f784d94c2800cbc40043358f4c100c5a79c8d550df37⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨473,81367,0xd19a4750ebcf5c900d1a1b39625ccbb10000000000000000000cf7d6f9db35d02500cfa1e7bf77557210000000000000000000c9425bca4543ec100cb562968baa7dcb00d9043692ae99bcf00d3ad20169a0dc0a00d7947144f33f76c00d34583205bd314500d71c549d54789d100d1a6d5f751fec0100d5599d3d2f1708c00cfb9f81d9acf61c00d32bdea7adf8e8f00cbe8eebf3e7b48600cb3b63eec058f0700c3104bb7ca121c30000000000000000000d194af6bb4e1d1d00d19c1301dab2abd0000000000000000000cf764d6da791ae100cf9a9e5edda09e70000000000000000000c928dced4f6a2f400cb484e7c3a9e13b00d5780220e2f7ab400d3a8497cbbcd1e600d5257d004aceb7100d341a5fb2f6bf9500d39deb1f2476e8a00d1a12f78754e57b00d1f9997b32fa7b400cfb295deb47fdb900cfb8b55b49eef5800cbda6652d6f608700c7c04c5580ad92c00c1c8b2f19027527⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨475,84935,0xcf36533260b6078000000000000000000000000000000000000cd13e87db2c91a8000000000000000000000000000000000000c713f92cf76c33500d5b9a2bc0d0ca1900d166455e113a2d900d5481b1d2cb460e00d10301be98dba3400d3b4634b6db4b8d00cf3b08023829c4f00d1ee2d99f999a6300cd2ab3c025c6dff00cf7f5ca3a749b9f00c7fe8e2dc9f687a00c7805718aba3cae00bf13eb2080544ce000000000000000000000000000000000000cf2eab3a26499c2000000000000000000000000000000000000cd0a6e5ae009e31000000000000000000000000000000000000c5eabcc64a001d300d340065e26edece00d15f6828c9023f900d1ddcf91e66422d00cffb372a458c21d00d13ed410cb3ffb700cf335308d90e8a900cf6b1e1136ce0f500cd20fd18280822300cd1b81c3de9953e00c7dc4c58c020b9900c512df7ff82cf6a00bdc081fa1704a22⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨450,87982,0xcfe6089cbcddb6100cf03b006759006600cf5d7cd06c07dd400cd66bf4b2365f0600cdbb29f458fe59e00cb963542364025000cbd51512aef702400c9532eeabcb23b600c941ca61ab1729700c387d97e31709ab00c134c065240ce4d00b968a3b237a0637⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨308,91080,0xc7c96ff3469d88400c7d7cfb8608c9fd00c7e1407ce47689600c51d82a2755561a00c54d7910dc976b500c568cd26034c69e74bd30a7ad449abe800bf6d93bebdb497600bfe6e07f4599e7d00cfba52200cac49f00cb5cd4dd855c5fe00cf2f18b44f889af00c9ccb395ea72a2300cd67e84bd0eb47200c7e7af03f59d4a200cb59440e5d5d06f00c57a249c952f6e300c78ce10b1c2bbdf00c1188e851a4749000bf44c2bd45f591000b7053ab0ec5d84000c7ca909f11facd300c7d8f0642be9e4c00c7e26128afd3ce400c51e872d290529400c54e7d9b904732f00c569d1b0b6fc31974bd36799e23f02b000bf6f7b20f377f3e00bfe8c7e17b5d44700cf1ebe235d1115a00cb5d8dabfa1ae1100cd8b73c6336521600c9cdab6918d36d300cbd810225e08fed00c7e8cfafc0fa8f000c9c9b05357711b400c57b292748df35c00c70db4bcbcabc5d00c11982363528f7500bdb4453d78960dd00b707dd90b4cbcfd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨373,93483,0xc50de561979973b00c515ed496d40da20000000000000000000c15e9a8306cd52e00c1957cdc047a5240000000000000000000bb08db09a41807200bbf36b4e644dd4000cd1244190c21fac00c7ac00ba9d42f7400cb6e587aca141d900c7133646c78387400c9a853b132745c300c51b84c6571959e00c7953e7e8a1e7f800c1ba12b17b72b7e00c3fd1d1802561bf00bd6098c3eddda6e00bbd0f0f510ccee100b36620954ce1c690000000000000000000c51466a1e0a0efb00c51c71e02cf98350000000000000000000c169eef5cf8fa1a00c1a0e6321190c420000000000000000000bb19c813528c77f00bd057c513d9e04c00cf38de3eb29f23100c7b4f6916aa4a4b00cda1e85ed25542700c7190a2239f673e00cbe40cb8bb164ca00c5220ba33ac05fc00c9ce47f2497f1a500c1c58948b79909300c722628c25b525500bd6c8d5e20230ee00bf0930af876922f00b36453ca14348a9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94440,0xc1451f489858153000000000000000000000000000000000000bdcd0b65128ac4f000000000000000000000000000000000000b7baac21521e72500c945fc25389e9cb00c3fa8e82511cf3a00c7afd37662d8f2b00c34360dad003e0600c5f2377094a45e800c14c90890f9ab6e00c3df055921d4e6500bf032476fb0de2200c134b38cde972e700b97aa055da2dd0600b915956c383f2a700af6dd2302bc8d59000000000000000000000000000000000000c1555d14f932a41000000000000000000000000000000000000bdec12cdec99c17000000000000000000000000000000000000b7ff19ebe474d2600cb73ddca55beaf900c507d6808c4c9f900c9ec9ab1a4728b500c3517cd25703fc100c91c2b67128810800c15ce9e53b930cf00c7113888eaaff2b00bf12f97207d204e00c36026724a4b65b00b9a22c94f29b22600bb3ca71c1b89ce700afdbdb1202ad920⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨916,94717,0xc7b4e7356b2429600c13d3b09fddae3300c720830319d08d900bf95a67d96a530900c54b4b78f640eac00bda29f06d18767f00c33a525c818bc1b00bb41a1b3ef7362700bf83cdf2ea0389c00b5b22715aaa594800b74bee30bcf30b600abed8bfa4f6a959⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨526,100261,0xbb08ac52d6d630000bb1122a5ea3ef2800bb16b16d96f8f6400b742ca113df152400b7747e90d73e04300b790d0cfb78417274afb31b0812f06e300b1b9ed39d11535900b3233659370b97900c364a7c2023680700bde5963239d6e6800c1bcca06b5abbe400bd23ba03ac9057200bfe1f9841eab75400bb1a7ac230b6f4000bdaec5730adad8a00b7a2c98ea99ed2300b9f38a4251e156900b34e348b59bfaf600b1f341a8d3e47c600a9663559a901464⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨313,101163,0xb7453227e8c4eb000b74e8b71c4d168e0000000000000000000b3a48d50de190d300b3df96534e511fb0000000000000000000ad4b8ebfe5ef0c600af2f171008d5bc600bfb6560f4d09c7b00bb25885a959d17c00bf0f6ee07b0018300b95edec1b1a880400bd263c8ade37e3000b7550e418dee1e100bb0c6fdc1f83d0e00b5036f6ac4b1c8d00b7509571eb29ecc00afa80101666454400af3f9cfa52a262500a5b0beccf410c75⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101230,0xb39bcfc4b66ea48000000000000000000000000000000000000b11eb51a8bd79ac000000000000000000000000000000000000ab125238b5ab48a00bd0dbfffbc5b5e500b7667570ddde7f000bb4e6ffad3f52b200b5ad97a88c86ed300b96c782a3ff1dbf00b3a4a614d7894b100b74f6672226080c00b13e98d419216d500b3a654a14a3645e00abcc7f40d294e0400ab7be4d5862aec600a1d796ee5cf9537⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨450,101475,0xb95100f09f6929400b3bb6f174cd35d200b7a0620facb5cf400b3089eb6913921a00b5c2754183f4e6600b1002910c74f7dc00b395c8ce0203ecf00ad712f33d0fe11700afe0b7c1eafae4000a7bc1934c8af82900a7a469c3268c1bf009dc7671511dad9b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,102685,0xad1b3349a2daccf00ad2443cd2dbdd4200ad2a37d93d92abb00a94b76550abe2da00a97faacdb59577c00a99d69b26ec498274a19075829582c4600a3aa2732bad87d400a519d03f9d4917200b5a5c8c83eb270000b1112b15900df9300b500b5dc11bfc0c00af405c70cc9c2ce00b30f46bdd11c53300ad2e462bf3d050d00afd6a59752cfd4900a9b049d5d81912300ad040b8edf5950900a543e18b5cbb73800a3e53705d189a2b009b47ca8e8a5ad7b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨278,103689,0xa957bfb99d40fbd00a961c18409042480000000000000000000a5aa723b7b9104600a5e7d826d004d3600000000000000000009f483809bcd54f600a12720dd8a8c71e00b3006ee121252cf00ad4863770a746cc00b135a15521e250000ab7e6da3224fe5a00af466ac4b1e5f0700a968b9b587ee0e000ad2040cf05a595f00a7085bfbf62766b00a95a925fd80996500a19cd9773a8ca3200a1442f9c02f4c6f0097a24bd92f93e63⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨343,103850,0xa5aead48643c64f000000000000000000000000000000000000a3218631724bb3e0000000000000000000000000000000000009d11b8faf83f8c300af38405e038684800a98cf11dd557c5900ad792152e4abaf800a7cf192340fd3f100ab8f8d6dde3c05800a5b8115c6a3e35000a96494813beff9100a34269725eb4f2a00a5b25cbba46037a009dc47bfa10eac81009d85727ffd0d38a0093d17f9c2ee44f5⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104047,0xab81d595031910500a5e61370587f62500a9d0d2cda40f21900a51ab7042926aca00a7e9d35f930273e00a30a5a0174d0a4800a5ada4d4fe5f575009f758be1ef3231500a1f0cded7de0f9e0099be5459a3e04f20099b53c27020da5b008fcf1a81a429db2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,105105,0x9f26ba2eac8d798009f30270429fa9fa009f3657b25395842009b53913b7386a63009b88639bee09883009ba67c7996df41174939e0cb157792ea0095b2a167c2cf54b00971e65c0be111c600a7df30dc4d2783f00a3299a7642f475200a71cfccce82c50a00a155059545a549100a526551bba29870009f3a8f542440ab600a1f3f6d52061b65009bb995b4e04a844009f108ad543ef006009748ad269d0d17800970293da167e146008d530907025be39⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,105893,0x9b68096aa2ed67b009b7272aa62602ca000000000000000000097b9a27883acc630097f818121241d490000000000000000000915922d0c3e0d19009330ffbb99e5eb700a5229eda5be7951009f6573bc495996800a357c6cc94f4d3f009d97e9531c081ff00a1636a3b7bbdd49009b79b2e3f65330c009f3483d9399acc9009910d5095e5dbb1009b6eac6306a9b540093a7e8a02113cd700935ec0261628ec20089b7e2e9d22bf8b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨315,105847,0x97c6ddebda9d810000000000000000000000000000000000000952ebdb61d4ab2c0000000000000000000000000000000000008f224dd929d072d00a162ab21f73b724009bb1aae7e4f2c21009fa48462e9cbe630099f0dd708b07f87009db5ef85305386f0097d0acca62f0e4d009b8108fe974e13000955065652535d910097d061dab9dcfef008fd840e34f57b28008faad5ea085a47c0085f12b586d48b34⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105896,0x9db87891b6f77da00990b340cd125d48009d04d666fff11e7009731b39f6665c68009b0e9dffd32a88400951bf13baea860e0097d48916cb494d500918a906bd3360a200950cfb6ed9cdb16008bdc262dc2d89d2008be4a460c7c0a860081d0f80ff08e306⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106543,0x9140ae58c5b521600914a4cdb50996f1009150b8364784ad4008d7724d25793c40008dacf52ef9affc8008dcb613edbb76d60085c0e1035aa17220087f2c706c8ea7e700893e1cdf1c0d713009b0f921517dac7e009548add7d48e5be00993edf421ad9256009373f32eada62120097460e4587647bd009154f87e4f6453e00951319908492db5008dde7fa9f436b9c00912daf1e3ed56c6008969b360ce2bb340089074897911ee6a007f58156fea0f065⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106769,0x8d7c47ccdbb05bf008d872d32693897c000000000000000000089cf8a7fc021014008b08692c952a994000000000000000000083130c51edf254600853023feef07f1f00973d7217b950c9e00917f3bd99978171009573f38ad47cf7e008fb150be746b6ec00937d8305467c9be008d8ea61b4ddfc20009148af621d18ccd008b1dc8ea208fe40008d82741309184d20085ad2c4d3a584250083d52d6fd7fb9ff00774009dab3e1a82⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106553,0x89bb989757d705b000000000000000000000000000000000000871a40388a5661c0000000000000000000000000000000000007f2e550ad88adb0009367ebee0f77e17008db25c43a506c390091a6b68c05a2c13008becaad23e5a314008fb2e86533cd9cb0089c59bc0ef252d7008d76e018c9ae1e600873d2a75be8da620089ac1f71cee5c04008171b5a2d79e761007bddec4a3760b28006fa8e03e85f7b3e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106899,0x8f967ebabd6e58d0089e9ddfdd40c061008dda3995378464600891343a35a4afa3008bdf80992440a120085eceb89bdc56d600898a9f22763a526008336dee4c340c350085872062631d388007b6321a28f42ea900739a413fa662d3800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108856,0x81b6cc8f4ed17600081cd96e91c7e0aa0081da7e56c498476007d69c21a0136590007dd3ad1443a8742007f03e9253fc70e20071b6d0aee12d3b400770c4d71b957af900776f4c8ac4bc36e008bbb4f5bb2351df0087091644f016cbe0089f840b730c960800852099ce4ebe8770087e53d52628a80d0081e3493a5e0c8f700856acb4b4870528007f1461d708cb40e008116ef49015ce580077a9d3380f69b7b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111582,0x7d9ffefb8104834007db41963181a7980000000000000000000794d7ac31fb6e0d0079b2dbae7fd998300000000000000000006d4a88c09795be7007314aa48c6b7f490087c17795f14df0f008309f44a9dcbf3d0085f17a690952dea008118d1ffe657e4f0083ce94c90802d6c007dc16f7efdfb93e00815172df7a9628a0079f156228aecdfd007d1a53dfa945d300073b718f6a02ea930000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113515,0x798c029ec0abe0f000000000000000000000000000000000000755c81005f1f43f0000000000000000000000000000000000006954d626c61df190083af67b317af080007dfac535b0290f00081d5518ef67f263007d06bbfd8a72be1007fac8f8145d165d00799b65720d16a75007d35b28765c6db30075b78e6ab53928e00790cf744e232bbc006f4abf3265ef2e80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114812,0x7f90650d29bc8fc0079d406d7abfda05007dae1edce5161570077de6c73b6debd1007b817f49bfd14a800756c57cb3fe83dd00790cefcc85bc44700715a44af06179f70073aa440167639cb0065977655be76bb60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 100549317051337017415210802163877486910278971912497365108971981

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
