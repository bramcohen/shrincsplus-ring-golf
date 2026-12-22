import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,60,26⟩
def factors := Factors.ofNum 4280 5233 4452

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨55,65538,0xd5d09cfe97c6d62000000000000000000000000000000000000d72e99d7982002b000000000000000000000000000000000000d760ae4bc3197d300d90e390be4a123100d5069979bc5ab0000d968adf1be49acb00d55ea5486b06f3300d9e0e0dd994ffe200d5d11eb474fcf9400db3faadb4ec3c9200d7303caf2dbdd6d00dba0e8668f5b9ca00d76cce4cef330d500dbbb4b7a9d451ec00d1d09d9628bb888000000000000000000000000000000000000d72470044a31dba000000000000000000000000000000000000d77cb0fc2103cda000000000000000000000000000000000000d7ba9153b939bab00d578a6c908288b200d54ac45744d8b7400d5f6b0e9576820900d5b9903809e4dad00d74ef6c308b5ac000d724c2dffea8d8c00d7bcbd97ef6f21e00d77ec817ae99c1700d9201638d211b3c00d7ca0ef738a123600d91e8168008dfc200d1faaa6246aaeec⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨156,65538,0xd7a07e1c143435e00d757d054f8d48b800d7c503b82211fbc00d772fceafb5368700d7d99a0941ed8db00d778b727713666d00d7cb5324d666c5b00d754011dea75baf00d76678b1bd81e1f00d5727fb4a12d0cb00d35bfbdf88f1a3300cf65ae01b9aeedd⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69066,0xd5eaf073dadb86700d5f19ac0d877a3000d5f5fb671fbb38300d528178b1466e5e00d540219ee61f2d700d54dd4214b2ecf400cf58945f70efc1b00d17f9a65660783400d1f24b2ccb913b100db85c0148ab2a3300d7550178a23963e00db67df9e227f99a00d7360d004ff895000db34d59d9d29fc300d5f8f6e4d2f18a400d9d5e7f1a6560c800d556853c32ed02b00d90e5bcad2d2fab00d31c3e1ba69a05700d358faead7174fb00c9654348ae2ef3500d5e80012c3d988a00d5eeaa5fc175a5200d5f30b0608b93a400d525df55038868000d53de968d540af900d54b9beb3a5051500cf4e588f231f39400d17a7c7d3f1f3f100d1ed2d44a4a8f6e00d91599e994f61fa00d753277f280ecd800d9011713c708ec500d73456f4885663300d7ba7e8c138881200d5f60683bbef8c600d751f5a3034579c00d5544d06220e84d00d58564768ee4de100d319af279325e3500cfcb33aed76ad2d00c94fdb97fa8490b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨608,76316,0xd3e2701950fe8d100d3e962bde6052cb0000000000000000000d1f9792b91ce58200d3109fa4decd5290000000000000000000cbf151b4243d20800cdf4502d66c190800d9fa3e4ba3a6f8400d5ab8d59767871a00d9a4bd22d6433f700d55c0d80404e62100d93fd5dbf4ac8a100d3ee2cceab9f57e00d7a87cf07a6833700d31daf043d6b30c00d598b66586374a800cf5f03a541680d000cddf68ef1315da800c5a6221e37f2e230000000000000000000d3dbd16fc3f4eb800d3e2bb614fe63230000000000000000000d1f0309de39694700d30be49725f50bb0000000000000000000cbcbbcb15efa49400cddff232c82949b00d76b079bd963f5400d5a69e7b7931b1900d72ee0c49861a9b00d557d63fb71428e00d5cdd5d8b6a215600d3e77f84d1d35f600d533d4b7d1eefcd00d318e582730a36b00d329462d4b8c1e700cf545931029f68900cb50773f2747faf00c5570adb87e6498⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,81547,0xd18e35762e93495000000000000000000000000000000000000cf7bca05833a8d6000000000000000000000000000000000000c99e245fb3636b200d7f78b039d482b800d39ef9e787396de00d78646e8584462100d339ab90b0f8b8600d7108b198aa5f1e00d19363a238b1dc900d545805c302307700cf96ecac2811de300d30c1ae862ed01500cb7479cc44f903f00cb1fd0d15b38d1c00c1a083d1dad1f12000000000000000000000000000000000000d18426da87c33b3000000000000000000000000000000000000cf6e8558e2ed49d000000000000000000000000000000000000c96f8d793714acc00d56abcc2c94bb2b00d396cdf098f06aa00d51a6a7c6595c9000d332f3b806530dd00d38bc7ff649db0a00d18945f2bd3979e00d1db4f8388e84c100cf895b31a7c6fe900cf89a15aaf13bc400cb5a8552372db6e00c7980216153f13400c14fcecfd9d075c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨440,85782,0xd32f42f87cf1b0c00d148910786b681c00d1bfb3055fd9c8400cfd2a5dbf1e74f700d124b3468e357ee00cf11a59f99c6d8400cf40716d499f74c00cbdc916bd93486c00cbc8f660719ec5e00c722ddca051d34d00c3c8367d7275b4f00bd12bff4e8d6434⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨304,89626,0xcb3ef04338b3cf000cb489f2f250a76700cb4efb44d9aac6000c799f741dd3ce8c00c7dd5b04346ab9200c901e06aad96fa976bfc31962e16dd2200c30f14bb7ccf5e000c3691ee80eca34100d3255930f72500600cdd1ba367678dbf00d198db409f6b18900cd39226bb0afa4300cfef6479a22be7800cb535078e29eca700cde64b264f7a5e600c90e0f3dcca5c2100cb202a5b8a5877800c3a039ce0b8d3cf00c1e60c464baff0b00b98c8137f91bb0e00cb3fb934206c9f400cb4968200cc346d00cb4fc435c16396400c79b6b3d429fad400c7deceff99cd7d900c9029a6860485ce76bfcbc274ccd159600c3107fd2f0d274a00c36a89ff82cd4a900d17b40fa6957be400cdd2b1cfbb3b35400d109eb6e7e6a7e100cd39cb6819beb3900cf43e412257494500cb541969ca579ad00cd414121a6b32fd00c90ec93b7f5724400c985f5ed64c2ba300c3a1a4e57f9053800c14535c3324986d00b99086e7a2078cd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨416,92490,0xc7804f92513cc6e00c78b615cc69d4340000000000000000000c3ff1af3d9a2dbf00c52676951ef71040000000000000000000bd7afbabd66f9bb00bf731266ea5c0f300cf794a3e00ea43500cb27b09081c0f4400cdfdae233e3ac6500c980ed25225d0c500cd2b4d1046ebbb200c7931585420810500cb228437f3c678400c54063ab68c355c00c774ffd781fc48f00c105e1a4104ec5b00bf4ff5c9547bccf00b705aa32b7639300000000000000000000c781f8ee2f54b4100c78d0f5e35e48d60000000000000000000c500b37d04028b000c527ab816caf3160000000000000000000bd797017d5dac3600bf74310e208805800cde8dcd72c5387b00cb28edc929cd47f00cd4c450ec00bdfd00c98288bb00c056a00cb880363bedd36d00c794c6b123010fe00c97f93714db327800c541a20dfab41a000c5f312135a1f93e00c1069330c2b89bc00bdc4bea3e1c4c6f00b5f47070d5b2d8b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨459,93731,0xc3d616580a6d606000000000000000000000000000000000000c152f6308ac13a9000000000000000000000000000000000000bb425852f5f381d00cbcbdbf137bc2f600c7666bf058e00ff00cb330f325df93e200c5cda995b07222800c965de3f7429f9300c3e08a1187c913600c75c24ff736741a00c17be5f52a00d2800c3c71f5799068d800bd1978283ffc4ec00bb9b2bb4a611e5500b32afe01a1f5939000000000000000000000000000000000000c3e1d0b63e9942c000000000000000000000000000000000000c15d10113d62df7000000000000000000000000000000000000bb54490ac63523400cf05d7a8054042d00c76eab7f3fc55b800cd5dad6653943e100c5d84d0dc7ddb2800cb9789c032c16c800c3ec4cfbdba80de00c98c770207e3ae800c186197f829cb3300c70325349cbddf100bd236f2a89e334600bdd43d1d90be91300b325c374866dfa5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨976,94195,0xcb3960bed8bc20200c3beba3c738688500c9a0556ff46d7ee00c31e97079112c1b00c7e19923093088f00c128a8a559b7f5900c5cccdd0a307ef300bdc72134e302b9e00c31f045d117191200b9276d3d0d0d8fb00bb03ffe6a55542b00af57a95430171e6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨588,100024,0xbd74ed598a789d400bd80e7693037b9400bd88c51cb542bf000b9c27932c53153900bb045f3007c843100bb18642e70f3d8900b32bc7788877c3d00b531847bd00c86b00b59113bdcd2116b00c5f3fd22e40257b00c155e1d5655b01800c5385ff5a65e96a00bf9b6c28c5cab6a00c352ad173e251a200bd8e210887544e700c12dc98936fda3a00bb25185196299e900bd5945d3457677a00b5cb8f757180b0a00b5577dbdf214fe800abfc2d21e30fce8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨313,101146,0xb9c78a9a9d2624100b9d4bbfe5c3d7f80000000000000000000b7243c332b9f86600b74dbaf1b8e2ba10000000000000000000afcff5b770ea62600b1a653ae034b9a300c333a556579887200bd9cdf98700a04100c17ce3663c5334100bbed2338da96d7200bf9c27d542b315f00b9ddec55c11003700bd767c4c7c5abde00b769596550f8b2200b9d232599292cae00b325de60e38c27400b1c2c63f5f6287300a931fc24045cd7f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101295,0xb71f71b6e0f7e11000000000000000000000000000000000000b38f06a12357fd3000000000000000000000000000000000000ad82964b91ca22b00bf794a15d9f7d7900b9f638f43ef8a9d00bdd3591804b049000b92c953cf8c8cc900bbfc76f0224864400b725a731417563400b9d2dff26f80b7d00b3bbaf28222fca900b72593223b18e2d00af428a6bd65c93100af0d6fa9681a35400a552795e94bba67⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨444,101499,0xbbd5f9f624acb5500b735c9e80242bb400bb2249024e3b59b00b571a430f3faa0300b939fcfb91a0df800b365c8aacf0907e00b71b068df505b0200b10248b4742aebd00b350b98d289064800ab3b2109169b80500ab2e9e22e45da7b00a14cddc915f7de4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,102600,0xaf8da14097fff1400af9a4a5b12147b200afa29b050fb7aff00abd504de90df05b00ad0f085032dee0300ad23d7bf1cac00c76a5241166393106b00a7326567b38feb700a793f25081beba500b9262b0e2cbf85100b37dfef1c07e24d00b7667b6099c406900b1c08e6feba3e0400b57b8094d80142800afa84543aa30edf00b34a57cf11af40400ad310c583a700b900af70567134bd05400a7cfa5f15fe890500a763da5864dbfc7009dea7cc3b6ce159⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,103481,0xabe645792511cc600abf44be11aae2940000000000000000000a930c6e0366f49e00a95bf0efd9cc5a10000000000000000000a1e14b4b176c80d00a3adbc8f55b62dd00b566d2774bf797700afccfdd832eb2cf00b3b252bbe87d5da00af0d2952ff0ce0000b1cb7b14e31d1c700abfe1047649093100af97f210928683e00a978ab91b83a19e00abef675e34f187e00a52ac7884d2753100a3dfe758301f8c9009b3ba39018a6031⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,103544,0xa9333e616f8cf7a000000000000000000000000000000000000a5a1a742b75547f0000000000000000000000000000000000009f960689814bc1300b1b78b333280cee00ad18669b8ca0b0400b10a58e8061112d00ab485fcd25256fe00af1b80395a026e800a939dc23999a63400abfd57193c64e6200a5d025eac3fab0300a939a5d03d7b7ef00a14c5e127b53f0100a124a2ac2dc801d0097636578d598d25⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103671,0xaf1196b6c28396700a95a0c9237b3c6700ad4af460edb863900a7945c9ed1d246e00ab5eabdd1414f8f00a57f8c0938f1c6900a935f20be25e58f00a30ffd7e23d709900a56b109dd36e4c4009d4d300472abb1a009d4c5ede08538e500934aa8332a00aeb⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104348,0xa1b0bb788f6147600a1bdb9cf489df5900a1c665a4166bb34009f01e5f6c0fb601009f26fe9bcbb40a5009f3bf7421101127009739af2c88d104100995ccfb8245287d0099bcfdc99b71a9000ab517cb7611e11e00a5a9c06e39de48a00a99490bb4c4b8c000a3ebdc31f36021400a7a63ee77983c7700a1cc23aec9289d900a56b6d51fefa241009f492531796808600a195d22907cc9a40099f9fe389c683c6009967d4bc9da0127008fe94043fc66686⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104603,0x9f002c838e015c5009f078732e151eba00000000000000000009b3e15eeaa80124009b6b0860f58e1a60000000000000000000937fde302513dcb0095a90e26e4d7e8f00a78a4485284794000a1f012c6c36635900a5d7792b027bb2f00a11e32b68c6fe1f00a3ed665d0294d44009f0c925592a1ff500a1b17afe45670c9009b88778cba81390009f0399ebd6e16aa00972c0028a64278600954003007f4cb3a0087c4ee16156cebd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104411,0x9b2a65d2849b4820000000000000000000000000000000000009782f8643e997da0000000000000000000000000000000000008fa5b99d753392400a3be7ed63b0821b009f18c7c41a2b55a00a30b8cbd3caf691009d44f28b521adc200a118d15bfd5a920009b3125f0815e66b009dedb51e894fe520097b2ff8f2bd5824009b1f5a607745fdf0093024661c2c2d40008d44bc584a1121400812bb3a9703f50d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104753,0x9ff7980c367fbdb009b3c3ba076db0a3009f2bc0a0aa006cd00996aa14a0b8ddad009d3539119b99ef900974b324a1ad4d51009b0394eb08a49f90093a9f118f155fe6009706597833e8abf008bef535e3b34161008515a0e2614230900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106664,0x932688a9bfa8679009335d8cddf5f38500933e84669afa76f008def42593a648c6008f403111abdc55d008f63ea548ecfa0100833205c493baae80087763836b9d350400890025f82790063009d1245f39da076c009755da30d7b4174009b3e60a5487f1ec00957bca38055765f0099389c5ee472fd10093446cc9f5c48dd0095dce3899047ea1008f7a7bdda549be9009175dd44f952714008928f6a4bcf09bc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109326,0x8f17097ac046efe008f2489643955959000000000000000000089c831c7c845e77008b29885510856d900000000000000000007dcd04ae8c6f692008381e2300237e37009915d1a33b34ac4009356a7f8dc0d6a5009739d46cc1581fe0091713f769b9c9e3009529ca4e175e832008f2d7dff3ce0a9a0091bb4bd41f52125008b54530b13f9d3c008d7a3b69cabb428008532382cc990b2f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111214,0x8b097995e626b0500000000000000000000000000000000000085dc846664c9eb500000000000000000000000000000000000079db633d70bfca800950a739b8ed75f7008f4638726642025009327db1695219dc008d593af14a7fa91009113b5b72c7eec5008b13cd295f8ce57008d969a26eb1ebfd00872c9aee32c62e9008968344565619ca007fcd509e8b8dabd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112482,0x8fee45a4020abe6008b2d160f2b35f16008f0ef9f8fde706e00893a21740815f2c008befb9488a01db90085e83d97fca5421008960e8ac623f72e0081d9595025d04c200851d5e8af9ad4aa00771c2852e1d41bc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 35074446585049720852755809595578909221505702524920698904297932151

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
