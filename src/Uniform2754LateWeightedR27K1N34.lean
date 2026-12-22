import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,27⟩
def factors := Factors.ofNum 5280 9807 5956

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨523,65538,0xd5c12925e006fd800d5c1e78954731710000000000000000000d721cdafb8bb8f700d72461bbbdb24890000000000000000000d73d7e3649b154400d7514e0bc67797500d905c541c31ee6e00d3fce44c7d920ea00d95d64dea1cb62d00d553bfb3c92753700d9d1a80460f825e00d5c2693f31a93a300db351ce68437ced00d726049353501ca00db911be4fe5ee4200d75d6e0cf29127700db9f160a55417aa00cfe57a075c89f0a0000000000000000000d90aa2c2b445bda00d90b14b8c429a240000000000000000000d957e1cc705f09600d95af7f833f04650000000000000000000d977e29106ead9d00d98f9a47a22252e00d755e5200b8f88b00d72e45d50f4bddf00d7c84cd06c9613700d79381bc0da42fe00d92feecdd8de73800d90b625cdbfed5f00d992f4065f3068f00d95ced6239d50fd00db03a1781b237fa00d99e1e3809658d200d9f4174ad4195aa00d1e8e07ba789962⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨667,65538,0xd7179b61b07cdee000000000000000000000000000000000000d5e7e70509aba72000000000000000000000000000000000000d3970bd66fc0fe200db1a15950249b5600d70326a3cba1a6100db315ae4cf3665d00d7168c7c63f926900db3c8aa0da36cd000d7188748419ac6e00db2d96eafded38800d5f03318d77b37100d9c1cc0bffafc6700d3e93ff0efb9fc500d504832520730f200cbc5edc1da8a6db000000000000000000000000000000000000d94befbc69520d5000000000000000000000000000000000000d9215862dfcf1e8000000000000000000000000000000000000d5df06fc42a6a8200d974ec9da87ab5e00d933ddbaf4bd68800d994485587117b100d94ad3bdc9a99b000d9a3d2036644e2b00d94d0a2496dbd2900d9911bcfa8da8c200d9264fcc8a7468300d92ace378f79bb400d720b7e62e0522500d347ae54e80286b00cf04d299e0b5366⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨503,69691,0xd975e56b5d3144600d923072d0b46e7b00d956965f8fcf39200d905421875fbd0c00d921bd012c1826a00d79f968bc93de0500d7acfdf3e1719f500d70ba096d478f1600d5c7cfcb67274d200d3581deabdec24b00cf376df2e66f87200c94fcb4554df31d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨365,77677,0xd55dc839a6a3ebb00d5652298a136d1500d569f6e236dcb0a00d33ba8e23a34af400d36180fd55169d100d3771123e00157c42cb5ea165c5ad0d000cf182981ce5361200cf82af9a54ae1f800db95516e728902800d75432a47eef2af00db493250f1abe9b00d70daec51a863d300d9e23f4ca97216e00d56d412872d6dc900d92c72d3de4ff1100d384c0079cd284700d700b76e5a833fe00cfc3e120e19949b00cdab29ab8b91add00c53cd535d8de0ae00d55e9696ab7f31c00d565f0f5a61217500d56ac53f3bb7f6a00d33ca7acecfee9300d3627fc807e0d7000d3780fee92cb91c42cb699b1a7f482f100cf19ced1f76d72600cf8454ea7dc830e00db10b1fadbfe9b400d754dd475974a2000d9bcf1bf0e509b500d70e3a6b0db654f00d9472805741b4b100d56e0f8577b222800d79a3c891bd98da00d385bed24f9cbe700d56196ab812edcc00cfc586710ab35af00cd196476906e8cd00c54014fd8ca9058⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨594,83328,0xd306f74ee7891e800d30c69b634d468a0000000000000000000cfbb33428ffe72100cfedc07110b708a0000000000000000000c90740aa690d77200cb535cfa1cb99de00d96ee81fd64eecc00d52be042e5a3f8e00d915327a1fb2f6400d3b8c4a4af22aa400d776655f16298ca00d3102f78ce9169600d5adc5c17f8cca900d1079bc0df25e3d00d353e32ca16e90500cd002eab1b8729300c9cfccca77d526800c1618bced2e65bf0000000000000000000d30835e12ddfcdf00d30daaab509087f0000000000000000000cfbdc3ea35ba89f00cff06585f7e785a0000000000000000000c90d1e106ed29ef00cb56480f2baf3c900d7f01fb5e978ecb00d52d1eeb906b12200d778ab00d4682ac00d3baaa56d5fb75100d5fe90e14ba03b000d311720e12734eb00d526c164772e6e700d108f4c678e7b1700d1d57b756f906fe00cd01cbeb9037fd100c941db9c007a01100c161d76c0b1854d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨633,86953,0xcf6af47d6e54b75000000000000000000000000000000000000cd28b2e1348d86a000000000000000000000000000000000000c5aa4e8d86ed2a200d71a733a3bf8a8f00d1c60d6459864dc00d59830314dd475d00d13e4db84dd7d6c00d5055796f3de7a800cf7143039645d2300d319192193d0aa100cd461e745fc722b00cf90ec3cc2eaf3000c7d859d1280803500c703954f779961000bd464871f2c7bd1000000000000000000000000000000000000cf6d8aa105fa0b3000000000000000000000000000000000000cd2b1953a4e2350000000000000000000000000000000000000c5b26103ab2c82600d57f113add95ea400d1c8fe8dd316d3300d516437e14cc14800d1406dfb7871f6700d365a5aff424c3000cf73df1eb480e3700d18326008695b6200cd489ceff9bf15b00cf16746293c10fc00c7dcec7af6758e300c56bc5ae737ec8d00bd447b6d78ecc8d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨690,89820,0xd309a3934d0c1a100cf38d559d25c25c00d1745bb68a27c7600cda55a165d4006c00cfc75bbb23de05e00cbcac04489359d200cdc9762249d76b400c967135145de24200cb1c603ea2635e400c350447c11eda3200c15d9179affc3fa00b7d4438e904967f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨570,92818,0xc7dbda882fe108c00c7ec1647b43664e00c7f6bfa8164667d00c50ece9081cd38700c5419517c36585600c55e837a18bee1c42bbb07c63817fd9d00bf245bfa0f65a5d00bf8c7409e1729bc00cff1d3d3f72102100cb85b66f0db8e6f00cf4dc5a09ece13b00c9f623dccb7f90500cd7fe81f5f7dc2d00c7fe03299ab5d2800cb5ec4ce3132a0500c570df4d7ef29e100c7698994d3235e400bfcc28dfcb76e3600bda7cdacaa0279700b52ed751ef2f3eb00c7dff185e528d3c00c7f02d45697e2fe00c7fad6a5cb8e32e00c512575501d998700c5451ddc4371e5700c5620c3e98cb41d42bbd27f5d3472f3300bf29ffd689be7d100bf9217e65bcb73100cfe0ca9f093e49d00cb88682bbec23b400cf44847a502553300c9f9b89c1db277a00cd776896920053700c9010d13a7fecec00cb5b1cd471ee92b00c5746811fefefdf00c7713e19495ecb400bfd1ccbc45cfbab00bdaab64e34534eb00b536c2c28f25afd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨551,95327,0xc502a95c6ae61bc00c50b4291a75ce6a0000000000000000000c12dd9b360bd61500c1656ea3cf25f5c0000000000000000000b94b1b2fd60b21600bb7067eb4c02b7e00cd1e83c454a254900c7bba458123b4a300cb75f31abd9ba8e00c715c9911c8ee2900c9a243f32fd611500c51141093e9684300c77abf6330641c400c18a90312b1c53e00c3addb8a04d971000bd0e7b88729dce600bb087551fb7593000b16749bea295ac20000000000000000000c50ca53f034556500c5154a8f55227510000000000000000000c13ebde99ea386600c1769b632d717020000000000000000042b9a6a831dfe42f200bb914cfd664ae1700cfe641b09b82df800c7c99aac9078d4900cf3d52b6a4fd62800c71edf7511cf8a100cd62eda1108baae00c51b51464ee498d00cb4164ffef4433600c19beaf7d6ada9b00c76cc3d7727573c00bd1f7628a3d5f0500bdc0d2dbfabb32400b19ee02133d9739⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1230,96496,0xc11e980a39f0725000000000000000000000000000000000000bd6eefb17e713f2000000000000000000000000000000000000b70531ef542e55900c93ac922e249ad000c3e4ec3794a26fb00c79681be175b59f00c32ca5d9beb1e2b00c5c3837a9b2205b00c12615b36f30c9a00c39aab1fc39f82500bda63281e54d42600bfe1177461f950d00b904a382892f49800b71e6a37446094400ad5c6e0b2a649a7000000000000000000000000000000000000c133e5fade134ac000000000000000000000000000000000000bd9549a7db62aca000000000000000000000000000000000000b76464c102c1f5700cd0b1e45b5fd7ce00c500f1c587dbe6100cb58f3408a59e8a00c33fc1051311aeb00c97f2445be3c32d00c13b90b7ac7e67a00c75c7b4e08440ed00bdcd9c8899da3b700c3983da326534bf00b931493b82fa69900b9e616537bd3c8900adeb804ae9469ae⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1389,96947,0xc920a713424e0c000c11e5610598fdec00c772f4dc839916600bf63d9d1ea8cbc200c5991c6d56f438700bd5e2ad01856ce500c36de05442b3af800b9f08ed8511800300bf9678bf90b5e4400b51da6092ae78a400b5d4aed0ab92ac900a9ccc66721a476a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨809,117071,0xbb4ffc7ce7b14e400bb5d41d518b048700bb65f91c712bcfb00b73f75fc10decb800b779ccae3febd1100b79b0a4447212f042af054e836d4c7b600b14018c0cf10d6a00b1b214d9ef6046700c57e26f4efa538600bfc2ab6ebcd5f0c00c396c77cc4f1bcf00bdcb0fab79ee59800c17057200e2d5b300bb6be9442e572d200bf0df372ffc336000b7b02225169806300b9e5efed2e6168600b1f7d750716875f00b114c335d970ecc00a71504626023aa5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,114358,0xb76041964e74e7300b76d16ab1e8f2300000000000000000000b36881f5638a2ed00b3a909062afcde00000000000000000000ab5e704d68cbd6100ad8637ec073110100c174944782445bb00bbb371a73a4f73300bf96076afec991c00b9c6fa838104c5900bd7b7c9dbf0499a00b7760dab3c6f21600bb24af7edade69200b3d41ec421d159300b72683e13320ee900af21953bb270c5600ad26b0d340c940e00a32fea4726258d0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,112627,0xb3845c5aecc47c0000000000000000000000000000000000000afb6414d1139d5b000000000000000000000000000000000000a907fb2baccbf2000bd7c19847cc01a000b7bc17fb17acb0b00bba5449404294d400b5d8f09608af39600b992d12fd8c78ee00b38f021161d2b1c00b73ede95de5346300aff6ec3c0d3e81600b3491994c7418b300ab0dcb85e9dd4b500a941ceceaf11dd0009f1aa258e1d3e6f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,111870,0xb993f789ba4b3b600b3d5ce79c35580500b7c24700507b13500b1f6fbbb221493400b5af7f542fff5b100afa7611650414c400b35053cd878f0d900abf79c82f94b1d500af44121aeca432b00a58bfd2a11313cc00a531ee923a5a31c0099b13307a0d4c37⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,112675,0xab919323477298300aba08e75728214000abaa65634ce39d600a776ac2fcb5c1b300a7bde2e9f12717100a7e676888faaf5f429df28c212b4938700a15364d03c2d60100a1cdf99822376f400b5b3014ac433cf800aff44873d38b3e900b3df811ba00a1d500af07f1999eb097f00b1c13bb69e6eab800abb1198476115f700af4e7522b3ba1e000a9001b127a6b96500ab1ec0f2d74923300a30c7f725873d0e00a1143dc91879d6100971c6165f43db94⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,113713,0xa7a5723045c4bfb00a7b472a2b1872510000000000000000000a39bb56667636b000a3e9404fcffff9c00000000000000000009b74cc5642ebe6d009da525c6e41b5f800b1ca5e18bd74a6500ad04a8a8f91fbf100aff536780e4fae700ab1108e0094e00c00add40660309fc1c00a7beeb567c1998c00ab62d0ca54ade6300a50e888f34fad3400a752fa305a7f184009f37b745e02656d009d4b42ae4d01b0a00934b95fdd069e61⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,113955,0xa3caa87136d54170000000000000000000000000000000000009feecd19f5b4cde000000000000000000000000000000000000992104df6d3813500ade234a3731b99600a9104c46da5771f00ad0794044e2d95400a71da0b31f6386f00a9eed146733a88a00a3d741d47824e9000a77cae340ec0e8600a11db579501ccd800a378b53d7183b5f009b268252ee657910099724c2f13d406d008f3a6c606dd9851⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114070,0xab006f2fbd979ed00a51f8fa5cb8e62400a917f869f5dcf2400a32d357ed44ef7200a705ed279dca70b009fedaf451a5d48900a38ce90b9d7d02f009d1bc5eaf087760009f7367732de735a0095b657370d67587009554f9dd6b61c640089d05393e29b98d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114825,0x9bd582aa6464cf7009be63c2e4957945009bf16572e573fed0097b74e5ff1b2bd30099025b3cacf192a0099183c7653d1a64008f394d429c3d20a00919934854d429e100930bde9fd2095ef00a70ee1f3977608300a12eee3c2eacbf700a524db028d362a8009f3943b550e68d600a30d0df9a36e2dd009bf8c99f05903f1009f88d3ecf666d2f009925fc8f576dd64009b4e1450b4f79a8009333ff17fc2da7e00912e03d0e688b6f008745245050cbdaf⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115244,0x97e03decb3372030097f137ba577e979000000000000000000093d0fb7ffe71e020095139ddb2509e4900000000000000000008b4a13f0abf6dad008dc98b805d0850200a311da28fba1e29009d314a609aff11a00a127118356dc5c9009b3b003a209b015009f0fa8b0c16f7d90097fce7dbb0969e1009b9611493604f3600952ff51f0ab845700977e4bb42e76bc3008f535a3767dc14b008bc4b7c35d98544007d3c36147bbbcdf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115025,0x93f09484c7c3f7000000000000000000000000000000000000091029326a8cafdc000000000000000000000000000000000000875726a15205d6b009f0ffde337db7ca00992f15b7cb4322a009d25e50c9e51c9500973a0a7948393f0009b104a1e3c8b9340093fe8467dea911800979b92559fcc01f00912d2bf924e6955009387836fcd6af13008b0eb43b6b82c7200830514880656f0c0075104afe65462a6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115020,0x9b0ed0cf728b0e600952dc4c7c1f84500099241d97535a7d7009337b46fcc7cb8700970c6443dde1e78008ff276f24e98cbf009389339d556b3cb008d0bbf5889a4bce008f4d6fc080d96d70083900c27344ced800791731c2ba9c7c600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116450,0x8b9206d7d60f38f008ba912d22fcc776008bb61f685e1e3cb00871b322a35558870087766bd163722420087a355425a106db0079ee50bb725ecbc007f2e3c995eac8aa007f9dc106862e211009708a34ee28153b0091255237bd221590095182e48b76e5ed008f27a65cedd8e360091ee1867d3f224e008bbf039d9bafd3c008f4b8442229ddb40087bfb4c9e74a61f0089a978d3d854927007fdfaeac0e3adfa0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118688,0x8761c64492526ad00877503e1408b18a000000000000000000081d936ca16d0fff0083418cabec6307a0000000000000000000757456db748c765007b37a834fce49990091e9d6e5f1e9fcf008d0d3b27e067e39008ffbc43f4a3ed3f008b08f52c0c1289a008db3cf87a986db0008781c28116db53d008b1f4f2fd95ba6f008375dc9d0a22b51008594397d8e74af9007beea2277f875b50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120372,0x833a0dbb22d64ca0000000000000000000000000000000000007dce5f4e7725654000000000000000000000000000000000000717ff1d3e59febf008db27f3bedf85290087daafeaf9325cb008bbbf7edc7a6fa20085cc041fe3acf1f0089771922e616bbf008347fd8b878dedd0085ead6b16580923007f31371aff88ba800816e65a818e1690007774943014173ca0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121607,0x89768e694d3be260083975d482e1f5e500877a5fb4be30540008185a59b40aad6400853a45abed9f00f007f0e8d62f32e3d800818ebc79637e1620079bbd6cba1041ae007d1934b9a9f898d006dcaff3b88e61fa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 649229089814801710030166385535173319762480110607284678307736523

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
