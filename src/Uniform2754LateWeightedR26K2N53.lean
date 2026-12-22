import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,26⟩
def factors := Factors.ofNum 4808 7882 5322

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3ef17d3d22a03d00d3ef17d3d22a03d0000000000000000000d5ef17d3d22a03d00d5ef17d3d22a03d0000000000000000000d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨228,65538,0xd5cd3bc873a2ce7000000000000000000000000000000000000d72c37bf706299d000000000000000000000000000000000000d75cf1154b337d200d90c46261c385c600d504bb067f9873a00d96614606caf36a00d55c265e468002e00d9dd5c6440ee2dd00d5cdbd7e50d8f1900db3d3192f6583e200d72dda9706006de00db9d0d3819ac5e800d7691116774d0d500dbb3d62dc9a064900d19619c7c311945000000000000000000000000000000000000d7b606b4fa6b12c000000000000000000000000000000000000d91cf1d514aad7b000000000000000000000000000000000000d94a6b1e2cd0b1700d7199cc5544fde000d5ef83b08c651bd00d777d9b35c4028a00d74abf1a2efdaea00d7f4d58b1a3fc9c00d7b6838245d239800d94c570888509a800d91e84d321cf42d00d9addf314ee660f00d95615a94d8f09f00d9a7b592feb942600d34ce8ba4af6998⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨386,65538,0xd9368c8d015c29100d90062cc1c66d1f00d9517815a219e1d00d9145757ee5b84b00d96029eabb6387100d917f7de66e9e2100d9542f82a637d7f00d7f69ba055adae000d9064b3d787d67f00d70ad6a1b88b50400d3c3edcbd8c703d00cfb8700e4c0c4fb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨440,69229,0xd76758f226daafa00d76c4d09d19343a00d76f8de29cba72900d5ab0240eed4b8000d5ce8b74624228900d5e2caea66d6a2b00cfc83c42683331200d30a3fe79341b2600d35cd9f1c163df800dd204505b94d66400d7f8239f205c1f100dd0962bfe3b619f00d7c8d35ed27c0d000dbc5503867f242800d771c54c55d782200db55f032e3ee0a200d5efa427742bfc700d9820df6fd03be600d38f677f26b2bf100d3b4282bdec3eda00c9e27d17daf6c6300d7671fff878980000d76c1417324213f00d76f54effd6943000d5aaace5de80e1b00d5ce361951ee52400d5e2758f5682cc700cfc6baf3881844f00d309df93db3af7400d35c799e095d24700db354e5ed0be60500d7f7db951ae0f3b00db1da1194cc289500d7c890da3afd12300d9e95229f4b1be800d7718c59b68652700d972a3e8b73c7bb00d5ef4ecc63d826200d7a34de1506ae8e00d38f072b6eac04000d1b75166f0a262100c9df3fe58b48515⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨639,76584,0xd55b2ad5115c6a500d5604460fd5eeb90000000000000000000d3666c32e71f28600d38364586343afa0000000000000000000cd51af3e501623b00cf5aff91925b12400db717c49daaa10000d737b366f3a0abd00db31c163777055a00d5f908cd2a7cda100d9cdf93297ebc5900d563c87525861a400d92fc8e669cec3500d3966d10cb680b300d72044dad8647c900cfea62e7a85be0a00cf4727c882bfd7700c71fea80cde4c970000000000000000000d55a86ffbefdc3800d55f9fe31a6aba10000000000000000000d3654754c2ace3f00d3823c0e571ad7e0000000000000000000cd4aa5fe3db877900cf575d45ec5da9c00d98f300abd82c1d00d7374ef4d59305200d94ba38c0a9144c00d5f851e668d61e900d7f69b165c9d45800d56323846b00de100d74c0576bede73900d395429aedd79f900d53c1f87c5361d000cfe6ae736e614d400cd5a857eba1f41a00c5f1f27541db27f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨542,81802,0xd31af0e883f6242000000000000000000000000000000000000d10b103dd0461b8000000000000000000000000000000000000cb1b611e540040d00d96a54f9ca9420500d52a3d95bb4980200d917aa756b8cbfd00d3c0d0dc4bce50200d784770ee29902b00d31eb052ce3483f00d5ccaa6d7fb260900d11e946af2bbcad00d37795900a7a56900cd021bc53b07e1000cb8a99280265ddf00c31d0454314cef5000000000000000000000000000000000000d319920685f32c4000000000000000000000000000000000000d108b4668cfd149000000000000000000000000000000000000cb0e5b18b0c41ac00d7893eb837ad21200d5296b4aa41368700d730eb53583d7f600d3bf4a9c884e80d00d5a900a5a9bf27900d31d5004f15e1a300d3fad617410381000d11c2fe62aa16e000d19f92d1e596d3e00cbf666443cc740400c9a5b831bcc28ba00c1ef4d1955e3f1f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨499,85935,0xd544e1a60534c9600d1df0be2f2c901500d3de0ba866f319000d153a67a98d42ae00d337300d690bded00cf8ddeac4f5a46d00d152c3156cecb3100cd5ac4aee7d2cbc00cddeddbe909bbd800c7b0c64e819813600c5d651fd660906b00bdbdbf18b9a6d99⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨388,89654,0xcbd0aa70ef9633300cbdebead301230800cbe7fdd5d03e58600c92ce9a7c5ab93500c95df2aa18e783f00c979e332a064b3e68c15b4deb67632c100c3959df693f3b4500c50dcaf18df277600d3aa82f4ebd67c000cf529c3c6c69be000d32941236ba4f7300cdc777078d3121d00d1687bbc41ee34a00cbee4a9087dcb9600cf62f1b5fbcfbde00c98b9df05d5fc0000cba959e1f76f6b800c536c9a396929c300c37af4b4b63217100bb359b2f0c8651800cbd46b4865be3bf00cbe27f84a63a39500cbebbead466661200c93068d01684bde00c96171d269c0ae700c97d625af13dde568c16fe92a84b031c00c39c976ac96666000c51147aba8abd0400d36200aa8fc964100cf54e86f9bb9ab100d1f07596b4cebbb00cdca9c1f84d231800d12e95d3a1bbf1100cbf20b67fe04c2300cf2cfb7ee6157ec00c98f1d18ae38ea800cb71163e8c3b99700c53a465db14bf5100c3455d0bfd550d300bb40068456b32f1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨462,92404,0xc91941d8fe3f1a600c92150bdde0fc600000000000000000000c5795eda157ca3300c5b2347a37f50e80000000000000000000bf1cb478d95f39200c114fdd1734bba700d11276c778c3ab100cbae78f82ae8d5700cf73492b398481800cb18ac9853e1b7e00cdb523c2c05415500c926ec5bb8944b600cbaa424ad0ec13700c5d81132b07bbba00c91442e7079e70000c186cca82fe61e200bffadcfd30897af00b78de7e0ba487600000000000000000000c91ddaf60b9a9f800c925f4f700752930000000000000000000c58160ce318177d00c5ba7e32386d4160000000000000000000bf2bb72ef37897f00c11d9ef17c76cf600cfc894f3d93de8300cbb48c3259e75f100cf36be2a5620e6000cb1cc2cf656a5b200cd6f7d67be80e4000c92b9826826f8df00cb692ac7209aefc00c5e08874d5d90f200c7da241f520970000c1901611b45870800bfb4c8c3f20808a00b78deb5be366a50⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨553,93572,0xc5599e43fd99a7e000000000000000000000000000000000000c1f5e63c8c0b2e4000000000000000000000000000000000000bbe0ff632d29b0d00cd4f9b72240dc7200c905d1fc81b8d4e00cbc11e5269a8b9000c7520ce40d019d800cb068400bc55b6f00c561401db1bc05000c900838db5b915500c318f36a04be28600c5518bd65e0820500bda33e59b8a4dd800bd32e287d2128cb00b3b1ca24f50a2e7000000000000000000000000000000000000c56ad9c0fbd7f49000000000000000000000000000000000000c30ab4f34c8775b000000000000000000000000000000000000bd11ccf88425c2600cfeab5f9545765500c91138f2b6ec08a00cf485752f00ec1700c7612cb40c3d2b200cd7fd6e2536014200c572929010f7ef000cb77105a23c52ef00c3290326ef3316800c7ed8bc6e05d41a00bdc73a80fe940cc00bfc0b6d93758bf600b3e66b674bff152⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1223,94027,0xcd26d744eb1f8db00c55220ef4ffab8700cb88859664b425800c3b3dafa538579f00c9c7475b6ab912d00c1c6efd16f492c700c7b509cd8eddf4100bf6260d399ddb1400c511171226b3efd00b9e298d6a34359600bbe669fcd130ed200b11dc23b054bb0b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨705,106557,0xbf7b272dea04ce200bf882bf5c9a3a0600bf90b8d5ce8e3cf00bbae280a13588f500bbf3340f8842f8600bd0d45cee87009d68b50e6d2662c4ea700b7139a085a0bb9300b76b48145527bac00c93263ac38efaea00c38dfedbf524ee800c767d252fc9c1c200c1c1bbcf90e933f00c56db8c55c91d9e00bf968c19e2759d800c3327fd235ff02000bd19c155127ab6000bf4b3a95e4ea16d00b7a0f13f333e45900b730a53fe2ed8dd00ad9e0981fb520d7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,105443,0xbbbdca89974236300bbcb8688eb777690000000000000000000b90f79c1474268500b937bf8f7b2348d0000000000000000000b192661f480f1ee00b371e9448fd41bc00c559c28576f7da200bfbb8f41a1f285600c39a8c0af2d0fd400bdfb9c85498213f00c1a8e40186931ac00bbd519c68df907b00bf715560779d76700b95291b1a1e409b00bbb65246522da9c00b5046557d85703500b37e55c8d9d4efe00a9db37ce5228586⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨338,104547,0xb910efc8228f21b000000000000000000000000000000000000b569aec0a8600e7000000000000000000000000000000000000af42d84d17eb0ea00c190f4916d9fde400bd0059b9aca607a00bfe0eaba55fa26700bb28dca6045eb6500bdf934390f956f500b9172d20b43adcc00bbbefff345c47a300b594683e150af3800b90cca129ae1e8f00b113902c528d46400afb79654a25998400a5f85e3b43f601c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨422,104266,0xbddf813534cdacc00b9306f1cb98e43900bd20093c5f8428300b760edb0310fa2200bb2dfcda6c5e00f00b549f4b018a52b200b906b9ff682d0ec00b1c7bacb7191e8800b529ed4fcc45d2400ad004aa37a1258600abd0d23525d451700a1d6a814ed240e3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,105214,0xb162305f7a7bd1800b16ddd63081ac5e00b175887c549632400ad8cb8b53084a6100adcd2a1e18aaa1900adf1e21dd90c3b768a5ae63a697bb6e400a7e061ec6001ad500a93f87330e8b48900bb21d066fab80a100b56aee7f0a651ca00b957f1a9fb0c07700b39e8450532961200b7611b0f9e6696f00b17ac1ee86eb77600b5283929a17730000af0497826b95c8800b13877e21609ec300a970153be6ca40300a903a020219ee3f009f4521c14bdb07f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,106096,0xada2f3d427a7a3800adaf98e55e4f4910000000000000000000a9f133df767eabc00ab1dff87209831a0000000000000000000a35bdfd353a536400a544ebbba4a11c500b75623427e7810d00b1a7e7f16777cc000b593510967faa5200afe17171fd5dbc000b39da9c46b1535f00adb86858a78eaff00b161d5b414b8c8f00ab36e8e393296d700ad979326d2824c800a5cbb685547bdcf00a551ffab28d5620009b957ac7886b64c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨300,106184,0xa9fff8dbcb05ca4000000000000000000000000000000000000a74a13b5c079880000000000000000000000000000000000000a11d173d7f3191e00b3952308bf8895000adf293ffa185f2000b1de0c83574157000ad1bd8fe897273d00afed25000ee531c00ab05cc4008240d400adaab69cae3fc9100a77192bb3364f0500a9f2ee05c86fbfb00a1e83b1905df13400a19756aef2c24b00097bf49530b1110e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106313,0xafe633f6186fc5e00ab28de359a721e400af1e4e7f3ca8d5900a9513d649dabfe400ad25e9de2b5947d00a73472ea588a2fe00a9f3d833742368d00a39fad5ba59d50c00a714a1225b9966e009dc97326be94535009db019c69af27ee009385afaf129524a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107057,0xa34da6fdc1955cb00a3581a09411dbbc00a35f133a0543686009f76538880a97f1009faf05109facb86009fcf11dd4593c9900978fccb40a384a10099cf76c7709f769009b29c1d250f47af00ad211fd192dad0e00a76011dc2d818ba00ab5130b1696fdd100a58b0800f551f1800a95470e51d9382d00a363b16f8a0a57a00a718f0a1b69b680009fe3362e8e2f4c200a32561d2b7ef62c009b53a21c82d0a8a0099baf69d85113e200911a614d1b0aa63⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107397,0x9f8bc710e088c69009f974905d4337d800000000000000000009bd9ad4b9ab5f28009d0e6dc20828d0c00000000000000000009543c4b5779d1c900973fb65db96b1c800a94e9e46ef7bda200a396ec732c2fd1800a785d80478443d200a1c8d3b16b5a0b700a58c0268fac70aa009f9f2f47d5e09e900a350175f6808e88009d24721ff3de9c7009f831438c2508da0097b66920668ef90009729489f320c2db008d6bb5dca2ddd72⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106852,0x9bd6141d79c065c000000000000000000000000000000000000992d8aefcc0c26700000000000000000000000000000000000091ba42bbb9ad64f00a57cc575250f3a5009fcf4dc41c1210700a3bdefb9c419fda009f05d33a167e9fa00a1c92778ea18b75009be090f96b9f53e009f8942bec071e5900995164ba72f6e1a009bc87a650b3ae9a0093b1df1bb8a75d40091e6c2b487ebc0a008523e56681cffe3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106664,0xa1a90201fd8ea79009d02739ba3388d7009ff19777a72fa5c009b23b4766030139009dfaae81ca98c91009907d821a1e870a009ba87e52eaabc85009558bf89b15e8e70097be525efa94d1d008f0fdc49fb1ece90089ad6213849e80e007d58803b8c3cae0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107868,0x93e8045956109c5009500351d670399c0095071d557540a95008fbb3dd8f5ef1f800911859db4d49a0000913543d604baf4b00855c1c5f98ef3d000899dd45c84fa445008b1ab2da24d6369009dd1f3048abf6cc009919ff7342f6b5e009d0c15312c775110097373f102886565009b0717d9dec8dfe00950bd22990041f00097998216f216b15009147880ccb666e2009365c317de54e2f008b47806797ca4ea00814a3312595bd0400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109775,0x8fe8e6949b891c9008ffee60b6d6ef8c00000000000000000008bbd6f326e097ce008d18b05d8fe8b4000000000000000000008106363b09462970085aaba64175797d0099e48a43f2132530095231463792866a00991184de057d6aa00933a940418d3cbe00970676632631afb009106c01156def4c009394583d6886764008d3c7180b66b502008f7d8840eab78bb008751f5b1383872e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111013,0x8bedd5f22c9754e00000000000000000000000000000000000087e9df748928a910000000000000000000000000000000000007d0e6278cebe8d60095e568b910ec599009122354ad9f1b0100950f06fce78acaf008f3622a3af353b30093014afab760ebd008bff456cdd88103008f8a4f2a9b91d5600892ab1e71bccc28008b79378cd6d365c0081fe24c53edac8c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111945,0x91db2312ebff8f9008d1b0c3d8042702009106a18b95f7346008b2ae7fc148c5a4008dea00b680dd2210087df90820b01f6c008b68f23de939d5f0083f2cfdef43730d008731e89edbac2160079433d1815bf44e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10788330470150869730188473343562251055596941627759571998052675744

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
