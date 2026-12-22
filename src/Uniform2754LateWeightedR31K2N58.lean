import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,31⟩
def factors := Factors.ofNum 4285 5267 4462

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨58,65538,0xd5cea958bef0b9a00d5cf67bc335cd340000000000000000000d72b2cd0b1031ff00d72dc0dcb5f9d910000000000000000000d74b911905c3c9900d75f60ee828a0ca00d90d897d03c872200d505ef6895a69ad00d967c2d47938c1200d55dc14c97708bd00d9dfa22560309c000d5cfe9721092f6600db3ecb9ee91074500d72f63b44b97ad200db9f92df7bb7fa800d76b80efaea39cc00dbb8d1607dd833000d1bd1eef289f1c40000000000000000000d7253c8c6ed466600d725b6f53076c700000000000000000000d77af6eb056c1c700d77e47aa3a0e1e90000000000000000000d7a290f3a4e7ffa00d7bc0ac3fa4a31000d57a22f338bbf1700d54c3c1af21474800d5f8ab36914ad9b00d5bb848f0c46d5800d750445b319a1a400d7260a5ab628cda00d7be682c7ced28f00d780623fd1c201d00d92105d9423541a00d7cba22b7c2f50000d91ea13162cd9fd00d1e7ce3e515af68⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨75,65538,0xd72e45d43339946000000000000000000000000000000000000d70d8b980c72df8000000000000000000000000000000000000d5020aa151f574100db2ceeca2a5b7ae00d71498f3543c44800db46e745feb66e900d72a80bcc37fa0c00db553299efcc51400d72f38893a72eba00db49ec08f9a209000d711d02541322ec00db018f09429c1d000d52c7845215ac9b00d70547e315bf31600cf26d21d9b7854d000000000000000000000000000000000000d77f1de3e48f416000000000000000000000000000000000000d755383be47dcd6000000000000000000000000000000000000d54359a733b64b500d7ab45a6d5b92fe00d75ed81d2ebd40d00d7d0c7a3031f0b200d77a8ada3eb0c0500d7e5de0f4d57bc000d78055fc0cc94d300d7d6f56cbd2840a00d75ab52237c18e000d76f0b88f14b54800d579e88347f669300d36207bebc56d4e00cf68d145cafa282⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨191,69073,0xd7bf5590472030f00d75c8ecd4849eb500d79edf50934af5f00d73d688a45008a400d7662801ef0d7f100d7034804230ccaa00d7138345f9c2bbb00d56194f92c41d2c00d5411d5c2ed2e6400d313af46dc897aa00cfb0764db6b2cb500cb1c3b38e64cb4e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨332,76309,0xd3e5d46cfc1a49400d3ef013615f66df00d3f507d391ac66a00d1e4bc8deabae0300d30b5e1bc396e0000d3199ca51ebf12100cb86a893d22c93c00cdfdcd3d82eb6dc00cf543db2633e0b700db041db3eda7aed00d5b7566ab0d087b00d9afec93dd19ce700d5651d4fb29e8bf00d94749d99741e4a00d3f922ccc14d08600d7af2947779881600d322a69b38b9af700d59bd389077a7ca00cf88784a222c96800cf3d04493cb935100c5ac0cf99a0952300d3e2fc2c564ff1000d3ec28f5702c15c00d3f22f92ebe20e600d1e10b0001bf4e400d3098554cf1917200d317c3de2a4149100cb78d3ffde08c6600cdf6e2f388d987100cf50c88d663518100d7777d4637d8de300d5b50ff9f25cb9f00d738fae66d26a1f00d5633be9ccb207900d5dbd087ccd2f2200d3f64a8c1b82b0200d53af5c9659908a00d320cdd4443be6700d32e3758b0ab70000cf8503252523a3100cbb3a4e3ed1840500c597a38aa84fa11⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨469,81454,0xd194af08d540fdb00d19c0d1a90aa32c0000000000000000000cf769c116fa030f00cf9ab7842d5e86a0000000000000000000c9374f6a360b45d00cb4d80c4f52754800d901c36f1fb7a5100d3a8e8f33e84bcc00d7901fceeb5f4c900d341db2e1db201800d718c9e52c2110700d1a125bcf4fb27d00d554704d56f705600cfb28b9f2fc26ec00d32627cc57b785f00cbddd765a67e85600cb2f6787d56a0b900c304c9f2dac206d0000000000000000000d18f49e61e9a48a00d1969f8c3b241080000000000000000000cf6fc0b436acd0b00cf93b63fd8566190000000000000000000c91ef99438b854500cb4045363d38c9b00d575c629833ed6000d3a43a3ab46b64d00d523612c36a6ea900d33e1f190e06c8100d39a36cd7a1fee300d19bb27203543ae00d1f3d114bd276e800cfab724d9be2ff500cfb1e7646f19d8100cbcff4fb5e3b45d00c7b0dd6461bba2c00c1b6f9d6fe9ee28⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨474,85027,0xcf30c06a0da0a3e000000000000000000000000000000000000cd0de9ede352b01000000000000000000000000000000000000c709d9741e94a4300d5b37be19753b5600d1612077b7d27b800d5431ff739d5bc700cffddbf4dd5995100d3ad04981e220f100cf35671f6fa468500d1e4adf2dff057f00cd2467774ae509e00cf7680a40999ae900c7efda7b54df68c00c7704c55003f73a00bf06ecceaac2fd7000000000000000000000000000000000000cf2967df3615c2a000000000000000000000000000000000000cd04da508d9ce7a000000000000000000000000000000000000c5d991b50a4240000d33cac90b64f75100d15a840698b83ac00d1d837b4a64881800cff37980ee18cfe00d13a8e08d4bce0200cf2e0207367863c00cf656950cd9885b00cd1b1d983d4c98600cd15f8865ab48c900c7cf4b14376263100c50954ed27720d100bdacf924a95401e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,88070,0xcfdedd82d1d65b000cdfe14c3228300e00cf57eab720d6f2b00cd5fe01d764d37400cdb359db0ed614500cb8d9ca2b3564ef00cbcba88a6eaefbe00c94ad55a549e8b100c939d0c065efa2c00c3795ea229ddbed00c12748d01eb36f000b95574fa7f3a4d3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨312,91172,0xc7bda8bd8d7f8d500c7cbbaa394ed40b00c7d4f8434fce91600c514a0abb4727ad00c54368d64ec42c500c55e10b18113a5c72bd2213848c4612000bf5eb790f4202aa00bfd388d56d022c800cfb0d9824d0f87d00cb5538278e9530000cf283fed175cc5c00c9c207ae2c5d0fe00cd5f24f487ba0aa00c7db43f25a1092a00cb4fe4dc3cc956500c56efade2b7a4fe00c77f91d96cbe45c00c10d838d9a6f9a400bf33e5ea124171e00b5ebbce1dace01200c7bec1edd31d78900c7ccd3d3da8b2bf00c7d61173956c7cb00c5159dac846aa1d00c54465d71ebc53600c55f0db2510bccd72bd27adb60c47eec00bf608c27570f69600bfd55d6bcff16b300cf1929f66af387300cb55eca5727abce00cd834d3a7f74e9300c9c2f979ed25ae800cbcd83e5489f1d900c7dc5d229fae7de00c9be3789152a01300c56ff7defb7276f00c705528ab941fc100c10e6dd8cbe739900bd9e8ceee824ea800b5f0bb20c51fec7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,93589,0xc505abda69f1d7000c50d820ac09c6bb0000000000000000000c151cf91557f62300c18731fa290fe470000000000000000000b9f621cdfa9511b00bbdd11f1915f95900cd0b45443088a4f00c7a0e32baa262f700cb648346c461e6100c70ba460cdb319000c99c14902b9087100c512f70193fc55200c7884b80bc7d39900c1aac9199edee3700c3e9eaa970d1c5200bd517e2edf1501800bbb6942fce3644300b34f3943a39abd30000000000000000000c50bea185821a6700c513c388ff8fc140000000000000000000c15ca773a0f573900c1921e25007d28d0000000000000000000bb0b897537318a400bbf379014661a4f00cf3179b2e7d8ad500c7a9829cd9dbb4f00cd97796aaa0444800c7113e9cd529a6d00cbd6fc20a74ab7b00c5193ab6dffbacd00c9c05f0bab6ec0500c1b5c223775006100c717f9464ca520d00bd5cdde157310c300bdf5456e839856100b34e1fc6b0ccf04⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94562,0xc139acbb316e3db000000000000000000000000000000000000bdba439018aa96d000000000000000000000000000000000000b7a25f69191fb3a00c93c3718176f1ab00c3eb1bbaac72b1b00c7a23e0f05547fa00c338f774e97bb6b00c5e1748876475ef00c140e90fa27a33300c3cd666cdb3bb0500bdf1c6d7b12f5f100c127bc02d6faa6900b9685916d543fcd00b9047ae15fc12a000af55c31dc77f7ba000000000000000000000000000000000000c1492c00f9d7ce7000000000000000000000000000000000000bdd7c2435db4d00000000000000000000000000000000000000b7e34d49f982c6e00cb696a983108a4700c3ff560601b190700c9de071dfaff8bb00c346761b0bdf9a700c91323646bf7d1700c15082ce25f936a00c707ad647d5920400bf07f0a96d843db00c352020adee58ac00b98db61ae0735a000bb29b6d207092e900afbc3b508a50bd3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨919,94847,0xc7a68dc7863702800c131cf35450ddac00c71695d96f157a700bf864fff9210c8e00c53f2617b7d64ed00bd91891f50e484b00c32dc9583f3ad6800bb32e10ce40a83500bf72377ca4074fc00b5992df92137c9100b736d50f32d5d1b00abc8f12db77e2bf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨525,100457,0xb9f9824e8a47a1500bb04e36ea5a027300bb0a3b036d10d2a00b7321ae9e5711a700b76198c8e4ac10000b77ca82c7f1f2af72af97228d3b6fa4300b19eb8266e47cb100b3119d3c2002f0a00c357496eed7d98c00bdd2dbf1743d3eb00c1ab2a8b550509e00bd17c7a4250d09100bfcd739e908a1c200bb0ddebcbdf587700bd9aa3999cd847200b78dd40be8893eb00b9d88a9994d986300b33a299b1748cff00b1d13f70b95a8a100a94a5e92e810ce7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨311,101358,0xb734b4b82b26a6300b73da7632900b970000000000000000000b38c78092543fd200b3c4b0a44bf4f190000000000000000000ad350b40946450a00af1b2a812ca8e7f00bfa353d61d17c7d00bb187f3e971925c00bf03180f5d2436500b94e77e2320749300bd18031f98477ff00b743e2e072b77d200b9fcd32527f6b8a00b3ea1b3e010935800b73cecf7582ec1100af8d02359d8edc300af280b51b1cdfa900a58d8d87e547aea⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨366,101419,0xb384c376224d769000000000000000000000000000000000000b10d08385f29aa9000000000000000000000000000000000000a9fcb2195ee2ee700bd007891eb225c600b754774352cf5c600bb3d4dbd710d92800b59712cac484ea500b958cf179f3be4500b38d2e803f1d90700b73c1ddb7e4a20300b12b4c83be6e82700b38bc9595dc70dd00abac9f6a399e7fe00ab5d2627b2eb58900a1aea466f5af4b1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨449,101652,0xb93e8189011f4c800b3a2b561a0a8bcd00b788c06d58deb1000b1f2a2ace92662a00b5a7c0c59b1f9c400afe110fc548399e00b37c589b6e5a9d900ad58d137fdeb81300afbff2e73a2bf0d00a79a31133d6332900a7800c2fe9492d9009d9c5beeaf334a3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102856,0xad085611ec5e62600ad10d904f458e2e00ad16701748f779400a9337f0fdfcff6700a964417196bbfbb00a98009bc08666ac72a16ca6d3850879400a387833ff8bb03200a5033ec6be7219e00b58c5a49479d0a600b1007998d66be5600b3e18afe614fce400af2c23e51663d3c00b1fb8227573223800ad1a3f12096a9ce00afb69941a66345600a991aaf06fe833a00abe16eada6bc9b200a52a19d71bcf49700a3b7e3f38d81e1c009b2675e4bf3324e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,103860,0xa93f16bfe10f15700a94872dc12ec9ae0000000000000000000a589540d56ec87500a5c281af0834f0600000000000000000009f2aee5235ac15a00a10dab21c9d9e9100b1df4a4f944c98e00ad329c22b9aef9900b120cfbf6e4217700ab644edfd5974bc00af2faa32311e11c00a94ef7ce1bc021000ad0b2f0ff7b934500a5e893a952de5d400a93f4b649bf924d00a17a340d0e192d500a125725df2f18a400977742c063d83d7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨342,104019,0xa58d905168958ef000000000000000000000000000000000000a309ac43821e47b0000000000000000000000000000000000009bef85e5a37ae5900af22183b4e9074700a9707a38e503b9600ad5db70b47e958500a7acfd7903245de00ab718aa9d0e864d00a5964f1ee1e6bc600a948a05dab7a3d000a3283410b99148b00a58e0486c4f062a009d9b8f31ce964be009d5e82cbd4846c400939e4b05e632907⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104214,0xab6448ace81061600a5c07e91ae6790900a9ac6b95dff917d00a5044eff403290200a7c24513d51c2d100a1e8cfa87074ac800a589788bc17190f009f54ceaf133c67700a1c4071c4c0ae89009991ca169ffb657009984435f938a2d4008f968a051a0b8bd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,105284,0x9f0c5d60748b894009f150367d538b90009f1ab18432b9d51009b32cf5de689db6009b6300971043f2d009b7e762beea7c3072936c84ab63cb1d20095837f5da859c770095ffdfd0c1f85f700a7b7a568571356a00a310c8ffaa9ac1f00a704efde5b67a6400a137dc9a2dba4b600a50cb1a53f1016a009f1e90313dcf93a00a1c66af5ddcb994009b8fe2e4584de8d009deb47113ce6383009725ff37c24575a0095c49433f32c362008d249be9ae99cb8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨253,106097,0x9b45597e9ac7cdb009b4edad6047d0dd0000000000000000000978b9c757f2e2700097c45b2c672c2ce0000000000000000000912e589762efa7500930d544532caecf00a508deda948163f009f4562e5c59398600a33899453f6e674009d725ba74eae19700a1421d96b16061c009b5579bc011535a009f164a3b420ba300097ea21728002356009b48073aa16807600937804ac5f71fd500933090ef3129e45008978ce45a35ae9b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,106075,0x9797d11295dc20a000000000000000000000000000000000000950d1534b7eaab00000000000000000000000000000000000008df827c2ae60fc400a140e041ff6ebb0009b87d18bdb7fa44009f7b7c7bfe2faa00099bfa37eb76a0e7009d89c955ba9a6f40097a0b7ea893e5fa009b5879e7fac3f3800952b840e7838dda00979bef218c592bf008f9de3511b083db008f6fac5a3beee460085a54e5c975f24d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106147,0x9d8b62bbcce3ee30097defb9065c6a99009bd2fa7ce6f1aa100971124b7a5b6de70099e294d527f70d70093f8d665b85220900979f6467dbd213f00915bb7ac30b5bb50093d821ccf5436f6008b9aab9cef06f80008b9a7603a703995008182de34ca838fc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106823,0x911a231befc6741009122b03a88119c800912865230eed093008d4666f6593f276008d75d3a7767c99f008d90a309c3d306800857b3e5cb420deb0087aa3bc907ffdae00891063dbd4d53280099e35e54874e8e400952408c219a9ac700991ae68403537e50093495216ef92e8200971ffade555bf5300912c2c989f852880093e2bac3da9a82e008da17c575ec2ced0091056265711f7e1008935fbe0808c82b0087b77a935b5866c007f1c7bbba4c8468⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107077,0x8d599a00f6da4bc008d6338e11ad9d2a000000000000000000089ab0f0b021271c0089e444ad7674cfa0000000000000000000833b9efd504be1000852cf3341918a7e009720228ae508aee00915bd045740b2c900955137f9720331a008f88cf6185dfc8c009359b8ea7a7f391008d69d243a4e3dc100912a1391a1f39d3008b04dea5cb14e0f008d61df03ebb143e0085986e2c5744ec400852d3e5b0678a86007b75792f60d1687⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106485,0x89a5f30aa09a1c800000000000000000000000000000000000087160638a486eaa0000000000000000000000000000000000007fb742ec2f08bcd0093517801aedee9b008d97a79dce671f700918d2160d30c95f008bcf986521ce9a8008f9acc4616e22bb0089aeef743cb0647008d6670e2cd749960087351f237e9e6950089aa75466ca460800819e903114c4981007ffdc05bfc827020073529caaf757c08⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106335,0x8f825fc961f9f7e0089d274bfd22c8c8008dc649c14487b8c008908ab18096f7d2008bd23b5fb1ce8370085e4338984ba2c900898b83e5af6d5d10083430d5fa0be1410085a95b032754ad6007d102a53e93eecb0077f4fa2cbfff225006bb00dbae619c39⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107615,0x81ca1a8023e98580081e07da74eb3adc0081ed2aa6a58297b007daa1fe1c87d458007f0c18af2143887007f2730d62482d2700735fab5ad7da0d500779f15eaad5305700791b696245fa9a2008bb18c6c393f475008704614aa4bb3050089f48f2b3a80143008520adcb8e01fa80087ee9d4cb86b6c00081f5cdb9f3aab4c0085858ab3bccce43007f384ec36fe7d0b00815dffaa4e883de00794843cc1c0394f006fa2b0f946f1a8d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109600,0x7dd36b634a15c95007de7df9c101064a000000000000000000079b4d2658374823007b112f58f46ce6400000000000000000006f08e46ba238c660073ac05f800eb23e0087cc3acc16c58e100831247c640489dc00870474485adc6ea0081297e64b89b1e40083f6c78934665fb007df5748e1cac0dc0081875bc27766b18007b32f953abfe1b5007d79982b945b94b007552cfe7a028dc20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110895,0x79dfa54406e0abd00000000000000000000000000000000000075e59f93daa1d320000000000000000000000000000000000006b11260ca70bc8b0083d5bcc80f9e45a007f168cf08cb2fa5008306c857e491643007d2a8d1eca82812007ff5663ca8b69c70079f015e62479103007d8380a7fe94ef200772606be6d614fa0079783d584d7fc9f006fffb12a039b6c60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111900,0x7fd39f25ea8ecbe007b143a2ea90295a007f02c24b54ff91e00792444e48c6c7a9007be47918570f7b60075d7c649a12e027007966ff810285c200071f0f74710f59730075329137028d5820067468afc9c6ddb80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 25307178205863708006423846721889421379221688792400910773904921

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
