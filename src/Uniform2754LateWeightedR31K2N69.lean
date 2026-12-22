import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,31⟩
def factors := Factors.ofNum 4259 5102 4413

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34078fafb9968f00d34078fafb9968f00d34078fafb9968f00d54078fafb9968f00d54078fafb9968f00d54078fafb9968f00d74078fafb9968f00d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨44,65538,0xd5d5507d9affef800d5d60ee10f6c0920000000000000000000d72fdc5b18b7c4d00d73270671dae7df0000000000000000000d752d577fabe66200d766a54d7784a9200d9114e87e2af13700d5099642c62564e00d96ccfd7635198700d562a71d4c897a700d9e67d5d812f4e300d5d69096eca22c400db439dbe7c49bb800d734133eb34c52100dba704f599acfef00d772c54ea39e39400dbc6e2d20a5fe2700d315e59a980423d0000000000000000000d71f5fd7e74270f00d71fd66af8148420000000000000000000d773d636668155800d7770c5edf302750000000000000000000d79d0c906f12fb400d7b5ba117ade6ff00d57369fac0c9c0100d5457428fac8ebd00d5efb8eb2bf0d6b00d5b27ecca9f864200d74a641d08b2e9200d7202733ac09eba00d7b6f915339d77400d779161527ad1ef00d91d06fe91910ea00d7c4d46ef0acc7600d91f356497813e700d3296bcd128610e⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨56,65538,0xd73a2d1f0a40b27000000000000000000000000000000000000d71b56a0f2f8945000000000000000000000000000000000000d520ce8ac8a196c00db368683e66657a00d71d834f59b9da700db51fbb57f4d60900d734cfb21d2237400db6212099aa064d00d73b232eb7b1f3200db5911482c9719700d71faa6fbad812600db13b37c428ee7300d54beb87c22644100d7537c1db7ed40b00cfa43711c8ea44d000000000000000000000000000000000000d780b653ce952d8000000000000000000000000000000000000d75a7f0d03a4b48000000000000000000000000000000000000d55d77bb6d4e5cd00d7ab0bd33943c7500d75de36fd1c2d4600d7d16aa47b8f9d500d77a5b7f0ee239800d7e84c0c3abeb0700d781e8d295bf9ee00d7dcf530e077db500d75fe2f134db36a00d77c520071e770700d5932b77089b80200d3be181a5317aa200cff11b0ef14d782⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨162,68748,0xd7ca05706f54d8000d76517d490a092f00d7ab8b8e6506e9b00d747a6a4f4e7a9200d7751cb3c7f8a6200d70f629f45b31a300d724beadb0c7a4b00d57cd8e817b541300d565202a258626200d34443b171d204a00d1315a123d0200f00cbc572b9bc0ba5f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨350,75601,0xd50d3c62f58ce8000d512099a622987300d51530ead4271bc00d31a1648cafa74300d335039e5bebfed00d3445b58ad825d900cd1638211f8086e00cf440da085a905300cfa86e7c062876d00db14c2df0c4aa8000d5d50c97907d3dc00d9d0ebe1567cdc200d5824d4c8deb24200d96688274aa16e800d51756ef61aa7c400d7e5c413e48a14d00d34e17bddaf28bd00d5e9bf61505ab3500cfe5dd2cd212bab00cfea8f12f4b2efe00c747acfccce255000d50b4760821d2b500d5101497eeb9ca700d5133be860b75f000d31778d8d9b6d4600d332662e6aa85f100d341bde8bc3ebdd00cd0bcf95621a55600cf3ed95aa6f5ec600cfa33a3627755e100d782c037bb0c23600d5d1ffd19d3c8b700d74609cfe5ff57b00d57fc1990438e0000d5f847934ef4dfa00d51561ecee3abf800d557157dbad6a8200d34b7a4de9aeec100d35ae41b9e4d52b00cfe0a8e6f35fa1f00cd446796ef381ac00c734be0ad24d6a1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨514,80492,0xd1d9ecec91c859100d1e1fbba4f389990000000000000000000cfcb9a0b36d75a900cff42dde9d98a570000000000000000000c9c638c64a2f0fd00cbbbc356b098ff300d92015d6db2c04600d3dd0f2b591c88800d7c586a5cd20f0200d36f0f782f2f67c00d7449b77e2ac66400d1e78db03023aa200d594aa35ce09a4100d107751f024356700d36db2a8ccf606800cd350d613b397b400cbcd368a14f816a00c39dbd09f4e73fd0000000000000000000d1d20e97eb0edff00d1da11cfb0e4feb0000000000000000000cfc13775477006300cfe9959d6393a7b0000000000000000000c99e7f15b0e668a00cba64c2189abb5c00d5945125f12c7f000d3d67b6b89c45c200d53f91edbfb626700d369bd1984bb62100d3cac307e76149f00d1df9be0e04136500d31f3f0a30c419800d10217f72a27f6000d1048e211c0e27100cd29d4340b94f2d00c93db4ec9262a0d00c3511790ced189d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨486,84027,0xcf767a9ea099622000000000000000000000000000000000000cd59966f2d30a41000000000000000000000000000000000000c78e44d4b11551b00d5ffd8cb4b430a400d1a105e6c37d0f200d58117e1db0728d00d131b4229fca7dd00d50484017f7487300cf7bd010df3604100d32dfbdeda4d31000cd73d83924e7d9d00cfe70f3f97166e800c956c32f339ae2400c923289b57f797600bfb88f89923c3e0000000000000000000000000000000000000cf6b21c3cc11f26000000000000000000000000000000000000cd4b0f755782726000000000000000000000000000000000000c75c75f5b83d84300d3683bf1580927900d1973a172d3c30000d310479bf931d9600d129e1b9049dbf600d17197352da4db600cf70650acafba8200cfaebeae54ff60500cd64fa5b1f5c7cd00cd5d4f1883f344700c93b14fa66b711500c593c82e84317ee00bf5af9d00848d05⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨414,87115,0xd11d9ac5ff943dc00cf3943539c3d9e800cf9fa9161af118300cdb6401d6a5939500cf0c04d6fb56f9c00cbfa3f17e9f6d6000cd22b848a6fd54f00c9b561881e0377b00c9a1bd28c5c352100c51bec17bd2c0dc00c1e013cf610190e00bb326283abc8838⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨280,90179,0xc92a7179b2af81300c9336679d43525e00c9394873fac11eb00c5888810ce1f20f00c5c66140d59821400c5e99ec99d1459b88bde940c4363c25300c1132253fe1422200c16b063424c851f00d1146ce08df8a6000cbb5c8eabbff3ec00cf7f515ef0c333600cb24fc15d5ebf3f00cdcf31a759609af00c93d4a7716ca29c00cbc8c7f0e3e6a4300c5fffb879b9df0500c917372b4b7e25100c1a0d0509711f8400c10f592b5bd444d00b7d3eb371e3665400c92b2f02b12d4b000c9342402d2b2efb00c93a05fcf93ee8800c589e89add609b500c5c7c1cae4d99bc00c5eaff53ac55d4288bdf1ba0436f639000c1148b5ceeb871900c16c6f3d156ca1600cf60817cb823aef00cbb6b53c72cb6fe00cdebc7d573701dd00cb259c2d1db125f00cd2a9ef4aabb28a00c93e08001547f3800cb2965d3138fbb900c700ae08d56fb5500c77376b1fc973da00c1a2395987b647a00bf65b06bf8ed95d00b7d8636228a430c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨382,92456,0xc5712520540396c00c57b76a8a4e1d720000000000000000000c1fc093a24cd07800c32261aa2f07bda0000000000000000000bbae271580bcb8000bd87f49482cf5b100cd6536e1db7640c00c9180307d9f850d00cbe38309c3c5a4600c76d9fae1eea3b000cb1da91590cf71100c582a4b807f965b00c9193012051f64100c33a96fc9eae4d400c57552485933a0500bf0f7e155fab28400bd8b9b94ae0223000b54820f5c40967e0000000000000000000c57aeed1b492a7700c58544bc10cecf70000000000000000000c306c5079f3c99b00c32b30366ddb3f00000000000000000000bbcbc52fbbc68d000bd9b29aee90de1000cf9114cf37d996100c91e93e25e61c8d00cf0f71b8a3601cf00c776403bd0c642a00cd40bd8926c7ea700c58c75c7e4e1c3000cb3bb7e93ba06f000c3436e8086639df00c7a32a931ba7e7500bf193aaa09cdee800bfbc307fc02086600b540ea6433e3696⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨797,93278,0xc1d2108b57ecc93000000000000000000000000000000000000bf5c5e12b720889000000000000000000000000000000000000b976d1adfb6a61500c9bbfc16974650300c55ac103df229f400c92a68b85af299400c3c22e73f6adfe700c75fbbf45f86ac300c1dbfaba6423b4500c55ca81b5ebc82e00bf8365b689a95fe00c1d876487498f6700bb337737bef613800b9f976a3568109800b15eb1625d6b8d0000000000000000000000000000000000000c1ebe3f78529b5b000000000000000000000000000000000000bf75ec31e4423ca000000000000000000000000000000000000b9b3f21c6f34d2900cbf281db9d7a02c00c56af2effb5b6fa00cb4f0df47e9dc3c00c3d81e1744f621700c98aed993201c5d00c1f5f75e5cc0a7800c78779003b2ec8f00bf9d6ff53ebdc0000c5093da77d353fa00bb55e8018f42bfe00bd1bc49282b841000b1ca71a3d166b39⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨880,93488,0xc932f975cffa8a400c1cadc5160c9ff200c79ba86a44fa74000c12a9b8256626d200c5e32c7147300de00bf3d444e741270600c3d8e3bf5f3474100bbffbc6bb2e2bcc00c13346c7003f8b900b77fab55313a62100b938881c0df76f600af017583349cc80⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨535,98528,0xbba356d195548d800bbaff5d727e481e00bbb83fe2151a64700b9100513457a4f600b937235b92ff2fc00b94d6d5bf5cd9ad00b19bc41f1a9237100b398648ab9f4ddf00b509f17cf32410100c507610ab17cc5a00bf6a10eea825da600c34f197e5ab676e00bdbcdc1ccce20e400c17554f5bcb706600bbbde59dd99860f00bf5ae0798f03e0300b95b922ee41b30100bbae443aa6bd8d800b52fbba2f38da3c00b3ea826bf12819a00ab8308224e34114⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨329,99446,0xb9101b4b3503a6100b9175cd53cd2cdf0000000000000000000b575f23dffa1ec400b5a5d95bdef0bd20000000000000000000af4b06bf8ef6bbf00b124607fff2b27600c156a730022b68200bbcf332c30ddab600bfb0bf7ad34dcab00bb1af27c3fef8ca00bde1e85be4fa9db00b91c696ae22366d00bbc7ee4bff3b5dc00b5c5ae1a2acba6a00b92ead957f266bb00b19089953a053ce00b14ec5afd54609100a7e5f41dd53f356⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨384,99575,0xb56a910ffbb1584000000000000000000000000000000000000b30a31385e78abf000000000000000000000000000000000000ad1dea56fb4bad000bdbe343564b9a6b00b92b0a0df0eadcf00bd19d39dcdf00a600b76de5e5c27d60100bb3b041a162028100b571bc6e299e5cb00b92bb6759e4d37700b324e66b98a158c00b58d15a2f036e7100adcc40e827c44fd00ada973b000a31ef00a5185b09eacacfb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,99921,0xbb265c3a2cebfd600b5865b727fdfb5400b972205a12172e400b3db0b508e3a2e700b79a1a6b934fde400b1d9e51563b9e7a00b57da252fb5e73e00af6628373bc14b000b1dcf4ed777757800a9dec315892ad6900a9f28f045df30d100a1243d8d2247f1e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,101171,0xaf14f44a645289400af1d56c1dc1779b00af22d87ec42180300ab571f2d048edfa00ab89c475981210c00aba69fe6a876a2c88a3d6898eba2fe7800a5e2348add389a500a73b346810dc4d500b7844ad2f741b4800b1faa9504b6a30400b5e0d35878ef95400b12edec3eaac54300b50444bdcb9300200af2698f0afaafdd00b1d360915e9fb7600abb8efb4e284c1500af12f961600fa6700a7688e4984ecb1b00a7288d3e9d7a6cb009db3e61130ee391⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102182,0xab6207fb0a3f30c00ab6ba265c90594a0000000000000000000a7d161fd495916400a90756755696db20000000000000000000a18c946a9ff35cb00a35d08e6ff2987e00b3f1c7b592efa6d00af40de954c33a8100b331aa282c7058000ad7cdf86019431a00b14a0dce7d6f98f00ab72513f8f22d7200af2d5676897426400a91bb67ce55bd4c00ab7eb719068a49900a3de17aa2d5a17900a39da32319280e1009b1fe421e8c9cf4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,102366,0xa7d2122b746e82f000000000000000000000000000000000000a549eb3ae2c3a090000000000000000000000000000000000009f5b345a6967b7500b13fa549fe4d4e700ab98cb78f21fb1a00af8886a2aa37a2000a9e5e4a802f8f9200ada99f9787b34c900a7db76a77a7e67900ab87f8c5ae59e4a00a56bc25732cc11d00a7f5c5696baf85500a115553b66d42c600a10a9f47369b2d700975264216f22015⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,102617,0xada044192218d1000a9079d8b14e6b2200abfd8d133c94f7c00a73830f452b4e5d00ab12910caaf589c00a52eaaaef5b01ad00a7f0f4005a06a2600a1bcbb56a4cebc000a52ebbbd7535fd6009d252882dc41d8f009d3cd12e0b44b380093688368b7df278⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,103695,0xa161b338a65ad7e00a16c69072bb26d700a17371c4ab99934009dadf3f29718549009decd73c01a5523009f085631b618ba68897286e6199b696e00992b0e0137a28ad009985cdcd8573b6200ab102ab62edcbb000a553b2c32752efd00a948e019307305a00a38c4703d64e5f600a75b7796d8861cb00a1783c99ba9c27600a530e828abe62f4009f13b4abe59805d00a160978a9875cc80099bd57db48df9610099811e6869ac3f5009110b4232c48171⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,104503,0x9dc638405ec3ecd009dd27c1e2835d6900000000000000000009b26015e77ecda3009b4c372fa8fdd6f000000000000000000093f942ba2d9c85f0095b5c4d8ec969ab00a75bbdf50436e6e00a1ad76c5874b5d900a5a1bdf644662ed009ff2bb7d756b07900a3b990e8670c1e7009ddb0534ac7d37000a18b5a3d1683e3f009b659d6273af59b009dee8076a616c1200972a444e7dd8feb00970ef0fcaa072fd008d6c5907a2688f0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,104509,0x9b2cf1434aba8e000000000000000000000000000000000000097a42cc7d7969a700000000000000000000000000000000000091bd049cd0b290a00a3bf25045c757f2009f123dad83aa7a900a30d09a8d9e2fb0009d3f824e0689ec500a11e2798cc6f046009b32f4e5f2eb963009f02f308d457f460097ce909eaaa3c85009b4707e6d3b88ae00935ec3ab79f4d8400936064622d61e4a0089b19d037d3b99d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104636,0xa1244e114013b23009b63757c3346e0b009f5f11b7298f02500999d2a0201b9450009d73a4a84c84d24009789e2ce795a910009b4b065bc90016200951dad48935e4c200978ef02eb8a76fe008f79b1517562b00008fa706263f7c8210085b155747bb71a6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105306,0x93d4da488d51efa0093e2324994c1c6d0093eb19f4ef3a67100911ff938ec4d7ad009146efbe31811a100915cf68ba97fe18008987866fa125b16008b9d5fb634948c4008d053351defa64d009d7ab7064b19c470097cb5d7b40afde5009bc2e204c3ccee80097081317f0591760099d68d9c378ab030093f0ffa00e516cd00979907245bf6d3400916ace42436e84b0093d97d23751eec2008d27c682385feaf008be6ca3dc7381df008348f97ddcccf35⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105538,0x913056e43ef5d420091382a538c176c900000000000000000008d8f920b9e0f337008dc0154f72c89e100000000000000000008757364abc458a60089324d386fd66620099dea4085516f0600952204975119f0200991ceb234b8806400934df9516adb00d00972b703506d23c800913d869f413ec5300950b5e06b48b6ca008ddfd16fed9a96200915049201fe3ed400899715fba1594cf00895b9bc07d99377007fc1e71d985b735⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104962,0x8d863572ce0db430000000000000000000000000000000000008b0f0e4311f718000000000000000000000000000000000000083ef430591068f00097279ca082b8d4200916675b9ad3b65e009561ba7fda8d12e008f9f69c3c919383009376a4cadc26522008d8ddcb6511ecc60091519a3f2025b25008b2a52a0f3dda26008da6855b428c5410085b33f9626e6d700085397214cc3b76b0077ff370d5b41eb4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104907,0x9361f540228e8c2008daccce62da18e20091a6b411a152d70008bef383979cf90e008fbb60a2163064a0089d1aec7c9cdd8b008d83acb5592dcfe008744ff6335b674a0089b658bf6c7cd5800813840f1d361eba007d784f379f714d4007177ff11ae46115⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106283,0x85cb6c9b229dbff0085e0f491461cb450085ed25753bf53230081c3056da5f2797008318e04c1f847c60083342237d629c6000779c9f6ff6a31b8007bde8390c4faa5a007d464d044def18b008f9dda1bca6741c0089f29d6f97340be008de4b3ed0ae71b3008918f3a7a1b2779008be8f2ce80b7feb0085f573f82aa31fe00898cf86fd3848610083455a8843a9ed000857b6a6d673c00c007d79c2b8ce386e100756d5dd44d5f85e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108344,0x81e5794ea1f73a70081f9a328592c28700000000000000000007ddfd78c7f91abb007f27f55f5765ddd00000000000000000007336ce13b199ad80077ed6db9947f7ef008bc81a789318eb50087108f25dfaf4f7008b0594a6048ad1a00852c30b0a5b8caf00890175a3e99c0b10083038473d40d2a900859c568b4ffbccb007f4a8a6f74d81610081a2223b5c7aa8d00798615cdcc19d780000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109704,0x7f00a21da9a9bfa0000000000000000000000000000000000007b0ff5053577cf20000000000000000000000000000000000006f407e0d83da2a50087e2096604273d500831e8af09f0b540008711092e531790e00813788dd15cd568008509341d37f9fc3007f08f4c17e9d37e0081a415e8b832929007b45392a6e03e52007da67a725548dda007526f0f858d15970000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110836,0x83ef470d8c59b20007f25215ce934f32008315088cecc8ba8007d39fdaef1850d90081074906077dd9e007b0271bf3eb15d1007d8dc9ff932de6e007718cd986bc97b500795b32f2368afeb006b7f242c2beedc20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 162608865049071324181042111415288139675005857398582148673097622

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
