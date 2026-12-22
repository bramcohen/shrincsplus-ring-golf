import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,32⟩
def factors := Factors.ofNum 5213 9606 5879

private def p32 : Recipe := ⟨0,65537,0xd1791d43f17375400d12db103278f91000d3791d43f17375400d32db103278f91000d5791d43f17375400d52db103278f91000d7791d43f17375400d72db103278f91000d9791d43f17375400d92db103278f91000db791d43f17375400d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨497,65538,0xd7b21804434cd2600d7b36da35ca8dba00d7b44e015e9d78100d7e6947a5b03de600d7f13ec8f0fee5a00d7f7527a02047a000d72456eab1ae77300d77a5fc4a26077300d7a911c7f1d135c00db1d51e59c462eb00d7134b63ac819f600db6ecbab7ce4ddc00d7609758250700600dbcc9cf0259a95e00d7b4e6dd7fdf9d000dd152e196b14c4f00d7fb2da9a952a9e00dd2b716dd59511e00d7c5a5bc870e0af00db9ecd396e43c3a00cf9c16226b46f4800d7b324d199b9bce00d7b47a70b315c6100d7b55aceb50a62800d7e7e28fd8e319000d7f28cde6ede20600d7f8a08f7fe3b4b00d725d5d49439e2c00d77bdeae84ebe2d00d7aa90b1d45ca1400d96d9d0643d4aa200d713e6d60e9713400d9d667207feb99600d761666c21bedc800db27a689e2ca5ad00d7b5f3aad64c87600db641caa7e859dc00d7fc7bbf2731e4900db7e908a8aa1d1300d7c724a6699976900d9e9f28b09b6a7800cfb2e76f273daab⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨648,65538,0xd7a3734c985204500d7a6165651ad78b0000000000000000000d740c5451bebcfc00d74c4d32cbc8c9b0000000000000000000d320beb092c0e0c00d3cba497880b8ef00dbecd28cfba79c700d7be0a91e1076e100dbf9e7f19b4149800d7c52b3f41f929d00dbeb4d20eebec6a00d7a7e3aa9657a8a00dbafa5827a5a1d500d753b766df28cf900db212f2a34d9f0c00d523d3db727467700d3c6b422b750dd400cb751511b36147f0000000000000000000d7a5bbebadb51e800d7a860833a7a92d0000000000000000000d742c0917c23e3100d74e4f3153a99280000000000000000000d324aa50385341800d3d00628d11ad6a00db401213e17794d00d7c031ff2f5c8b200db49426331fe3db00d7c77677a7de24300db407a6db62ddf400d7aa2ee6886127200db1a7abe7c7ff5a00d755bda524cbc5800d97a526aeccbc6f00d52628bb780660600d31abaa6549428000cb367d370d8c5e1⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨337,72065,0xd5d2220745116a2000000000000000000000000000000000000d50f83d6adad16e000000000000000000000000000000000000cf8b8c63f4598b300dba06dd2eaba08200d767645f26752c900db6eb9150762e1b00d7367a35791dede00db27f86e3cd3dc300d5d5f5fa7b2dd3800d99d97331e3808800d51bd04b27246c400d795e4affe1045300d141665c22f028100cfb50ea3c4ff13000c5fe20127d41270000000000000000000000000000000000000d5d5bcd704ccdd9000000000000000000000000000000000000d5114f65047ee96000000000000000000000000000000000000cf8602a8c449ea600db11052dbeecf8f00d76a21ba606f0f900d9e2a10c2c2724300d738e25bb862f1600d986d9a0e5890d800d5d995b4351007600d9127d3bbab03b500d51dab283f247d800d70e366fda6693a00d13f42a083914f300cf1667680b4539d00c5d94a60183296a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,79569,0xd92c5bf1089d7b200d57da6c3eb05d4d00d7dde362980c61500d52629d5549218700d75464489632a7800d37e44be7cae85500d59914f592bddfa00d178db2089f31a100d342e3e2ce8085300cd11574856e257000c9c27e6512317c700c1713937b51a8e8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨560,85513,0xcfdef01e08e870c00cfec7705f5a86d500cff5595c619c0ff00cd49617b8db2e5600cd7eabaa46eb85600cd9d08cb6c7732e38c50c84d54a19b4600c7b711456f812e400c93025fad6eeec600d77f3bd2c0c310c00d3360e31cccb51d00d718603c23cf38c00d1b716930215dda00d567993e01562ff00cffb66da11702a100d3781280431195700cdb04d58072a5d200cfdfeb05666f69c00c963eee71d0c85a00c7124581988870800bd9888ff5ac8a3b00cfdfc4ae8827f2300cfed4b9674e7eee00cff62dece0db91600cd4a39d84ba501c00cd7f840704dda1b00cd9de1282a694f438c512857b5a5f8d100c7b8f7b668c212500c9311933538f5e600d5fc816ba75bab300d3367e0a625c03f00d57629f167d13fe00d1b7bb32a08e78300d3e2476a03eded000cffc3b6a90afaba00d1fd3215a8a5ff700cdb125b4c51c79900cf4bb8c4e21f8fe00c964e21f99acf7b00c5739c9a0b0642900bd9b23791bb9a84⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨652,89846,0xcd2559c5d89624b00cd2d77f45f569520000000000000000000c98f06aa839349f00c9ccfb1ee879b340000000000000000000c184a507e4bb4ca00c505100843b4f4c00d509c46957b034400cfa5a3c8be9859d00d371aeb01c5a9c200cf1b127986ecc5800d1c0949bc82a7f300cd331ccd9bbfa7b00cfc1749328a9aac00c9f63f902aa28ac00cd262ee1ccc31f000c58dea585ab631b00c33a2014540ad1e00b9c50a6713261f30000000000000000000cd265e32494ddb200cd2e7ed6005f4920000000000000000000c990c5becae653600c9cecb8bba8d3360000000000000000000c18b1c1ef7bf79a00c5069fae5679f8b00d361df68d7c877400cfa6e6461d3b6c800d1ef38b7bcdaf5100cf1bf3968903ead00d12dcb96e0c3cb000cd34255be645e4500cf30be614fc5dfe00c9f81afecbbe73300cb93febe39a7f9300c58fa7d7d77594000c1ae638fc816feb00b9c5a7f7d92d7ec⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨693,92283,0xc95fe1f02841651000000000000000000000000000000000000c5f13ba7406a227000000000000000000000000000000000000bf313dda25deead00d14dae923acdec800cd05d0aa10cab2800cfc409fb683d41c00cb561cb03f246fc00cf0aae31300499600c967baa3278a38c00cd043277e54d99d00c71901b148dc8ad00c94920ae5b0806700c163dcdd444382a00bf55dbf8adc7f6300b593ab7c24189c5000000000000000000000000000000000000c961aff510e0a41000000000000000000000000000000000000c5f42d7a999b8fd000000000000000000000000000000000000bf3593323b9dfed00cfbd254aef552df00cd0707ef937b2cd00cf2f5cb7cc7396d00cb57bfedc79d6ab00cd676d8f2e26fcd00c9698dbc5b2b2fb00cb613d44d12bfd000c71a8c34483d15100c7c4067658a3cdc00c1664599c2f634f00bdd6e5c936c340900b594d08485c3113⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,93896,0xcd08be5d330120300c936c5c522463ba00cb620823c5c0bdf00c78d760fa11eaff00c9981568b5ce3db00c592d43d1cb154400c77ebb82fab9bfa00c31edc3fb4bd48a00c3b70e4ad8cead000bbd462d9d2e3ef100b9b11d9460cff8300b104ed9db7f303b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨554,95863,0xc182328598df8b200c19073aea11c87f00c199d058a3789e400bd987b299724b8700bde99bd8abccd2f00bf0beac7914187a38b5143a682477a2400b789f9d2372cc8500b90d7beaff663ef00c9c315cc5d074c200c55c60784e2eca700c92416d7359897900c3b01b2486429f800c7416c183e8abbc00c1a0312d6ce99c300c5166d1671b2c4c00bf1a956789cd4e200c10970d7ae2444d00b939da2f580493900b5fea5709bc13d900ad58bbbd97eb20800c187f64078107b600c1963769804d78300c19f941382a98e700bda1ec3c484669900bdf30ceb5cee84000bf10a350e9d260438b53ef1ccfc4bccc00b79776edaabb74c00b9143a78b92d95200cd12a1d977f35d600c5607417785a38200cb63a9afdccae5d00c3b55be7b08f67600c987615725677db00c1a5f4e84c1a8c700c75306a4ac41e5600bf1f4df0e25e26c00c34336df1f9339b00b94098bd11cbe9b00b936e5015b13da700ad683670d73ab5e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨779,97616,0xbd8d70ba2e32d8c00bd9bcf1f3ef0f570000000000000000000b9afc8f556a7aa800bb0353603325bbe0000000000000000000b18ca651ac124b900b3e15124d5b7e6800c5df160cbeabfcf00c16f2eadeee7c7200c530ab2cfe0aea600bfbeeb605c44d3b00c3497c4259404d900bda5d64d35f9ac300c11dfe3e079766d00bb205f99a9ad9d800bd2f80c97801dac00b567969190e314700b32590e7b2ecedc00a98ffa61535a3b40000000000000000000bd9a3df11d11fe700bda8be7678f1bd80000000000000000000b9c4cdba5bc9a7e00bb0e36a648058270000000000000000038b30a47c68f7f1bf00b504d6cca0ac88400c923ae10aa65fe300c1786a06df42b6c00c772faeeb0f5dac00bfcae2292b1fda000c59132c5ea1d44700bdb2dce46a6847600c35c3d6c17ce62d00bb2b805b338fbad00bf718f99519882000b57d0a444f5f55200b5657609a0e66f200a9e05afe6eabc31⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨914,98332,0xb9a3bcde4759008000000000000000000000000000000000000b5f849e75916432000000000000000000000000000000000000af330e32635ffd500c1ee440bdef7f5500bd79a2c1cc14f9000c13883d86ac6c8d00bbc96f5a0b4229400bf5165e4855252b00b9afb50f990f86000bd27b9cc21f999900b7264f6fe86c27700b947394f6f9b82c00b14bde10864e4bd00af4093855230d9500a5724de0576b8f0000000000000000000000000000000000000b9b9ff9b40e2d2c000000000000000000000000000000000000b70f43fbb8426d6000000000000000000000000000000000000af98b47f578906a00c52cebf5aa33bee00bd894a539c432a900c37c88caad443cc00bbdde9ae84f43e700c19ad549da36d5a00b9c638fcd068d2700bf68174487fea4e00b73a3ce60c6813b00bb8e71d0b1ae23b00b17587c27bf568f00b18659a0feac6b200a5dd8772f8505ee⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1146,98542,0xc1340ff84e3a57600b99a2f45bd279b000bf84abae91aa66d00b7f25898c3fa3c300bda1d2018097ac100b5d82e07b90336900bb68f9dc27c5dde00b339a5162ef78bf00b77b89065d2c77300ad354376773505000ad668d7648b4b5b00a18ecf2f54de933⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨690,118573,0xb3a010dda0c47ac00b3b149cae69eed600b3bc99731ae0aec00af7171e0287ce8000afb948be1bdd5ac00afe2379b93cc2e938a5da26d7064117200a947d224db71c8700a9c1a9b5ed4726800bdfb03375b27f0a00b927200db3b889900bd0990a9b227a3300b726fb44ded155e00b9d4f623f0bf66100b3c44e3dcb30f4600b74a3c51c63ee4400affc311ea922d4f00b312ae9180be45200ab061d9ac24751500a7e6c1ba77f2086009dda56df1a06129⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,116257,0xaf9fa5f89a14eff00afafd7078aaf7e60000000000000000000ab8b5446216fc4600abd8deb7cd679ee0000000000000000000a33ebf7a6f1a5f000a58592f15b0b6dd00b9d984216e9942200b511838624c1a0800b7fa2d40cc7efaf00b31785897980f5700b5cbecc0598f1c400afbb28de2c608e700b3549680ffa1c1c00ad065a8c6e351ff00af3f8f87d6de83b00a7266bde38379c300a503efc3fdb135d009b040c2e0f664cd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,114683,0xabb59d03c10af8c000000000000000000000000000000000000a7ce7efb6a962fc0000000000000000000000000000000000009fdac1fc945fe5b00b5cd72e4de2410a00b10a3336d44a29000b3f4fa36dcad58100af14f6ca4a6ba2e00b1d1755b6dce87d00abc2980610bc0b500af6277fcbf89ed300a90d239653fd68300ab58e135984e8f200a3079367e81af2b00a115e2eda4b1d3f0095d08045598c587⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,113928,0xb1d3bd9ebcf3f3700ad0c7822634416500affecd142a3686600ab18f19c84c06ea00addc227261e911900a7c8b2434a90c7800ab65c617e9ee90c00a500ff004405f8e00a745df40e83bcea009d5e6c9bbdaa465009bf82ef27d51e1900913779a4f99aa68⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,114708,0xa39c2c98253f45c00a3ac55baac61c4a00a3b6f2e18c433a1009f68a6bd4e0fad1009fb1554095404d2009fdabefd4b3ccd838958a28e9d57a98a0099228ccf00b4c5400998f06be5a151c700ade10b6e432a70700a910e89d95e165a00ad03d4e7b3c964e00a71989b39a3af9e00a9d989c6accc35c00a3be2e0ef3b82cb00a753184badbcf9a009ff50678bf0309300a30dd6cf0e48b300099d16a2cc48cb7c00979da269faffc3e008d95a4030b76b20⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,115767,0x9f9d3bd233ddd88009facee27b8fb78600000000000000000009b77c4c9155327d009bc52a9b57ddac70000000000000000000931c8caa0f8492900955d34b092b1dd000a9e4dacaf4d730000a50fd9f7671c00e00a903c6ea435e7f600a316615a9f44fe400a5d7ce994365af8009fb7e51af8b34a100a3580a639646017009bf8f1a64c6e2b1009f32dd83e1932b70097072f277ebcc4f0093e2ece3f33b7fe0089cd61e9b8a90d0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨300,116062,0x9bae18711856a8900000000000000000000000000000000000097b1e8e817e51980000000000000000000000000000000000008faf165f424e9c900a5e7c085875802b00a10f6890f88a28d00a505260ec489692009f162fe65bd247600a1dc92665d4233b009bbad75f1bd0a0b009f60d4e4990bead0097fc980ee7c9e48009b489522f4c08840091dbd6da87457ce00910562fef9ffbe20085a2e8e0d41df8c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨333,116221,0xa1eff4b856a336d009d11d86ffa20f7000a1091f4f30d359d009b183b5113b1de4009de23981f201c6b0097bb22663194dc6009b5fb6b0693a0870093e07e892f42d690097360e1f5017232008d409dcb04253bc008bde29da84159cb00811c76ae9e88523⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,117298,0x938bf6c3b0123e300939ba50b30a9fd20093a5f181ee3cf7e008f51ea6cbfb7950008f95dc503a8628b008fbc931d22cc71e38857104e59937e4e00890bf22dd5eac7100896f31f0eac6ba5009df9c1d581af8ca009913f61b6e523f5009d0af8ed0be98e80097160014e9c50470099da8610b0209600093acf5b672f0eb700974ae7919cc4bdd008fd5242701e8f7800930163dd151a89e0089abefb3f1c25e600878c2d95c6adbb4007d799b568d1557b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨237,118299,0x8f8bbd57017617e008f9ae0d765ab12100000000000000000008b60f11832eff2d008ba95b630f9396a0000000000000000000830d10379e7160500854434cff2582b00099f89dae74a70c40095106f8290e22600099088b4cb8ae817009310e237b0514690095d5d0a8e03563c008fa5746c58d895800934f2aad7272c90008bd9cc957a1efe8008f2556816aca7b60085e6b26a3bf215d0083d28a4f6299a010079b036324f432a7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,118399,0x8b9bd2aebc0d3f00000000000000000000000000000000000008798b509be02b580000000000000000000000000000000000007f98dc212f0d7d70095f7e237b4def7200910e6789b2694440095087d69e44204a008f0fb3de73ad55f0091d9360f1d40689008ba81250ad779cd008f57d1c1f5f75840087dea7234313014008b3b16eee9028a40081bbcbbaca2cf50007ffad0f16f36d4e00758b6a93057d061⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118369,0x91fe2b12dc6042c008d10111f869c73900910bd3f69c00afe008b117105b6b56bb008dde999cf16c6c90087a8f9d8cc92a0e008b57639aec95d220083c64d551e85cda00872ae3a3a95d58f007d30a71aec03ad0007bc1c09c7293e6c00710c4c866a2b80f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119030,0x8381eb9cebc8ca7008390513f4b12870008399ecdab0c874e007f4ee7ce590e7d9007f8cddf0f9daaa6007fafe52259034bf0075967f68c56744b00791527302f49a5c00796d1893727f356008f016603c0264fb008911e545ae46033008d0be1c0053c26b0087100773f50cd300089d6804706d28520083a049aedd57bb800874512f4e09533d007fc5e89432eee2f0081fc886918d76390079a4df96b32d8c2007775c7b2433ac7d006d73148b4a90ebf⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119378,0x7f855e544253409007f9392da5993bba00000000000000000007b640730ac74ffa007ba7cac1e093c940000000000000000000731ded73f859334007558307885d362f0089fa9770328748d00850d30b43400e21008907650a34cb2ce00830b92355f20f330085d1a5df3117163007f9d5d61c0130be00834bed6490be16d007bd45c82371767e007f265d4bc2c88520075f095e5c360d320073c77100e39dbe00069b8e020b0edc72⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118789,0x7b91e6b4a296a5b0000000000000000000000000000000000007793d7147b0316b0000000000000000000000000000000000006f64f2f3dd2315c0085efa9ff2b7ddd300810788d24caddfd0085033585c816c2c007f07fb28e892f810081cf9b25080dcfc007b9d60ea4ffc28d007f51ab1c8c1f0ee0077d6541492a71f4007b3818cf5b7a6bb0071b6399a1320b64006f3cabd293220dc005f66b063e5cef23⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118327,0x81e3cbba7d1bbb6007d0154c779cff70007ffb5f166e5bb96007b0262c99721345007dc5654a1278b8f00779204636cd96ca007b44d2163cc02830073aa8f952dab40e00771553e1784d775006ba9e5084eb226a006530922c7b11fa700570c673b8bff4fe⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119187,0x7349f6ba10ff6a500735c8d1f83f3b350073671357af63683006de568aabfb9f5e006f3b5f3a3058a8f006f5f25c7dced099006309a3d3aa632850067426484e3d3ca70067b91d77bb66ab0007dd4db501da77b80077f13318726b88d007be59dae994b4450075eac37b91f2d560079a4c13de6043c100736e3f21044926d00771986d013f817a006f75bfb6ab0721a0071855fcf8b863150067ff4d9582299cd005b205480e2fd9d600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120724,0x6f2d3ab8974b87f006f3ce5884e6c029000000000000000000069b62365ddbd62a006b2029d786d037b00000000000000000005d902ebb18f862700634c70f48da876c0079b55e607ea434b0073cd3cedc2aa63c0077bed2e769e60920071c06ad647c2ebb00757d29e10caffb7006f4746f03c73d380071fd667a729b364006b4abd007a3a145006d8501d1082a654006507abe6eea225a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121684,0x6b18329e277869000000000000000000000000000000000000065c3c678a9ef1c9000000000000000000000000000000000000599ca7de48d137200758da165a4a5521006fa1e24b450e06c0073933472613f96a006d933e5cc9fec96007155ca665090ab6006b23c7b74e989dd006dc9db825b4e19400671f82a313089a800696efc503381d67005f8d6d052f34eff0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122363,0x71641d6a9a1588e006b75580e1272b07006f66b6bab1cd7cc0069656f09afcdb17006d2c84ae5e041ad0065faf4c7dc94cbc0069874839701620f0061bdfc58285b80d0065211b5b6bb63fc0055ed52098e5564d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22125370933958225659969413316887445916809177013906158381882

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
