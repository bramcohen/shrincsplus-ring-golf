import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,31⟩
def factors := Factors.ofNum 5432 10352 6137

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨649,65538,0xd5bec27b21fbd6800d5bf80de9667f020000000000000000000d720294614f8f5500d722bd5219efae70000000000000000000d73b1f5256e707700d74eef27d3ad4a700d90461ad1e3835800d3fa3603642c07300d95b8ae2d8c790e00d551f5e74fdf98800d9cf2c103d01edc00d5c00294739e13400db336abddc7ac6600d7246029af8d82900db8eac564758fb400d75b0f28ffc6da900db9b1a8a9633b3e00cfa6bfd6dd4cc4a0000000000000000000d9183d152a6b24200d918b560813a7140000000000000000000d96951f7ad8094c00d96c940cddc65bc0000000000000000000d98a50c58b93f6a00d9a359e7d2c080600d766fadb27973d600d73db791562484700d7df1afb1d677a100d7a81fcfd4c5e3300d93f1c61190a10d00d919075529bf66000d9a702287c1617900d96ea5544b574d400db10615264cd19a00d9b2ac594dface000db0532388711e5e00d1c03dda4199b19⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨812,65538,0xd713cc6f948a75d000000000000000000000000000000000000d5df8e073fe15bb000000000000000000000000000000000000d386440782f91d100db16d2dae68d16600d700231fde9e79800db2da9ad553bab600d713233eedb47db00db3861d37e2701100d714b7204268d8400db28ef78cf6e3eb00d5e7cf696ac970e00d9b791326295a2a00d3d805ba83adeb000d3be1f9bc47824300cb6f33341f017db000000000000000000000000000000000000d959f898c435cfc000000000000000000000000000000000000d92c88282dbb700000000000000000000000000000000000000d5e5a0a8c1450c300d9851b79d2f5ccc00d941869dae9e26300d9a59b33a8d877300d95949f29e790e000d9b55b378a1b59600d95b212b07ec55100d9a0ea907d9654800d931bf77f45793600d9344ec616c0a6500d72678773a54c3500d327f7d1ddc679d00cdbe5c9fe1bb08d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨536,69790,0xd982fbe78f4a9e300d92d3778cb85c5400d961e4f8b896cb300d90dc90789265c200d92a50623cef11b00d7ab498790b651e00d7b6f4a4f4be99f00d7108d678f45c3c00d5cb44465b345bb00d35288d85c66bea00cf0b35473ecba1f00c91901f277e60ff⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨415,77899,0xd560e550deb46a100d56874ad5f8b68000d56d6bc4680033100d338c4726edbed500d35f4ed70ad1e8400d37544937dc80173acb3aa1b18c5241600cf0cf08de995c3a00cf75bc4556711f100db9e609099a88a900d75b73f9696bf1300db4f59ac8b7cdb700d7124e49f835d8c00d9e880d92e7460100d570cdc0968e70900d92d7abcec47c8700d38333eda50399200d5f906ee558050d00cfb5df0e7f241cb00cd6d7101f92734000c5140ff5224df9c00d561e04762f430100d5696fa3e3cb2e100d56e66baec3ff9100d339f8639d7a97700d36082c8397092500d3767884ac66ab83acb47a1f1764f41000cf0ee383d2ae76200cf77af3b3f89d1b00db2657aee03b2f400d75c437ecad584300d9de96ef49056bc00d712f85605b372600d95df56938096a900d571c8b71ace36800d7b2cd68675792300d38467ded3a243500d56fa7214cb944400cfb7d204683ccf500cbfd40bbd9a3fe100c51753334938e36⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨647,83649,0xd304560460d5cf300d309dbbe9be400d0000000000000000000cfaee69ecc07b0700cfe1af5f27aa9820000000000000000000c7d1781d677e3b300cb3f6a79ff67e2d00d9712059c1a34af00d52d4193b23ba9400d91597d2e0aa41d00d3b87fd6a683a4d00d7746a5fab9439f00d30daf1d1cc062700d5a74b66598d25a00d101a962c530a7e00d3492a5b5ec405300cbe85a21fc1619e00c9936f6acb048d100c1305c12719a1bf0000000000000000000d305daa3d60ffbb00d30b6344ea32f510000000000000000000cfb21728b807a4d00cfe4f8992bbb3e00000000000000000000c7e1f7c8857ee4b00cb4351a50a4321b00d90780f44a32c1900d52ec272ba0a88200d78e50cccb5e65c00d3bacc5e83a9fe700d70c2aefe737b0100d30f389d83fb34800d532a3d0c65263500d10355d507ddb4400d1e075f4c4bf88000cbec9f5c03b052100c92677c3763ef9100c1327eafca0467e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨688,87316,0xcf612e333f81e45000000000000000000000000000000000000cd1bf310b292343000000000000000000000000000000000000c57511258bf5bb000d71750d8de71c3d00d1c04aff73bd77d00d591b63e290f17e00d1389211dfcafd900d3fee5a8558b58c00cf6779cafe40b0200d31023a88b49a8300cd3923eee90085100cf7dc9cc8e2647d00c7b590964a6e46b00c5bbfcfd33805e600bd0ea24da7df5f5000000000000000000000000000000000000cf6464756810480000000000000000000000000000000000000cd1f0c4defb1aca000000000000000000000000000000000000c581553c1b961de00d58ffcde6dc056f00d1c3dadf74862ca00d5212dd058ec34900d13b2abb82940e200d3712d3e904e38600cf6ab753a768b0900d18bdf6f5859b0800cd3c5ace0612b1300cf182fcbfef92ee00c7bc39a706294b100c54800c66e6600600bd126c459966d6f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,90197,0xd310b537b62a9b800cf305b954c2d47800d17c7066460f58900cd97ccc1b19877d00cfcdfddcc6e8ce000cbb8251feb808fb00cdcb45c3a356c5500c95309dbb0ff5db00cb1774833b1b08700c32776ca35c2d1500c1313f8f320f1a600b77363f1019003d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨635,93217,0xc7bf3222938e55c00c7cec555961f64a00c7d9000343a88b500c3ef2c6001a61e400c5278760e11d4ca00c542d879a58a90700bb65d537014b9ad00bdf86b13b1a96cb00bf57ac0fbd41c4500cfdd2c4f5dc7fd100cb74e61170754cd00cf3e48dff74b7b800c9dda25d9936b5e00cd6b2f5fa7a6ab500c7dff819cfc32d000cb476dfe854451700c5542e0b2a784ad00c74600d0184d38200bf8fa5f1c6a89a000bd54dab37f9880900b3dc7d20441629200c7c2fef2050509e00c7d29225079618c00c7dcccd2b51f3f700c3f5aa19fd2603600c52ac63ddedd3f300c5461756a34a82e3abb838b3d73d2b3700bf011b14cc821eb00bf5c919ab0ef2c900cfdf0ede20cf52200cb7769c03595a8400cf41ba569dd3ad400c9e0f976b45c9dd00cd7147a0a6bc45700c7e3c4e94139e1200cb510f766108d7f00c5576ce828383d500c75b3a420556b1300bf948b7cba5602600bd6568cd5cc56cb00b3e8fa56b3f7a99⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨583,95814,0xc3db5168319a03500c3eb99dea9c13340000000000000000000c10c1eac764e4ba00c13ff331da9f4ad0000000000000000000b90cf559e03806500bb37f17ffaa4afc00cd0db4331135df900c7a0bc955da715b00cb5dd5e078e0f5200c7030f2534afffe00c9837c8217b856800c3f6f497334211100c7595d274df793800c16298b7aa0d06400c37b624688f8e3000bbceaebe1f55f9a00b9a2c221e3b19a000b11619bd3fb91900000000000000000000c3ed00e5a00d27a00c3fd5fdb1cfebb20000000000000000000c11ad9c3028c98800c14ef0e4be04b89000000000000000003ab95c594d32176fa00bb537b45e7e6df700cfdbab5010da83e00c7ad3591a83086700cf347f5ab29860400c70b28ff6c4e8f900cd55b30bb86ace700c50464f39d9a06a00cb308de5690112500c171c0af5b3699200c74e8de9b3497a200bbeb24d1e2f857d00bd7146b16289dd900b13f76323175607⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1292,97088,0xc1012f47f032f39000000000000000000000000000000000000bd3ed9acf0a9c80000000000000000000000000000000000000b5a21e3d064427400c9223cc7c1a571f00c3bdf7bf08e59fc00c7741066cb7072100c31225ae80fa41500c598a426ac0adf900c10829c3eb1e32000c36d74de5fef23b00bd71b3aa9e9598700bf9fca49fb0a0b900b7b2a3652689e6b00b5bb89b178a315900ad069639adbd509000000000000000000000000000000000000c113856b5a076c6000000000000000000000000000000000000bd5f303156d27b1000000000000000000000000000000000000b71fae5dec73a6100cbffe2324e074a600c3d74cc9222047c00cb481976a5e668700c322c5b320c51ee00c9685ac11a3696c00c11aa8096eeca7400c74245cf191921a00bd92f9dabdbc82a00c36ea8a2bd201ba00b7fb06d75db37af00b98720ac4021d0400ad6f5f2131b1d66⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1486,97613,0xc90e4ae26ddf00400c1002d2b12c0e5700c758935ffd1055f00bf3b634e771f46400c5777f691b3274800bd31578730e81c300c34a0262a9e4a7e00b9a4b7632a6784e00bf63f3148e18a1c00b3c5d14dd92b7e100b56ec8ace70004200a949e76d3b31a9e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨873,120426,0xbb32e985c625f1200bb3f8340a41403100bb47c9d1d5ecf1a00b713ed64a5ead3800b7483e12b523ea300b7660d0a14e7e1e3aad8a143eb560fa200afff260ccebd96c00b15cb9ebbe12f2700c583ec65a320aaa00bfbb8e6c31b1f0e00c390e4401db559300bdb5dd4d7aa123900c15e7c35c9ce4e400bb4d6d2f6f5042000bdecbdbfc2ec95200b778f76080be47900b9a1e662597ca8c00b195bc6b6ae821100af9a18b1ff8ad4800a585f3a01896db6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨283,117302,0xb737840b258fa5a00b7436b89aca176a0000000000000000000b32d850c4fa997c00b3668a0179870a10000000000000000000ab0341dc9daedf400ad31480718d55c600c16bf928aec5b1000bb9c63f3336e81500bf821fb3756f28500b9a2baeb1ac582a00bd5d77b21b0c2c400b74bbdcc35409a500bb03768e3420c0700b38ca388ccca55500b5ef560187ca5b500adca8f812cd8e5000abaabd6067a67b600a1a55190bf7245a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨314,115343,0xb34d7511d3e0409000000000000000000000000000000000000af65b79bdc43805000000000000000000000000000000000000a780aea663932b600bd6624fbcb959fc00b79601ee2c1b78300bb830b4e7838db300b5a4f415fc1052e00b9672c31c391f0900b3571816211e86200b712810bc480c3000af9dfe55ab6dd1000b30e66df83410da00a99ef64ed53585700a7c7eac09ea3304009d7b849f61bdc3f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨348,114431,0xb9702d99512b7be00b39fad6ff72839400b790ac6b38ec40d00b1b1e3c204f358700b5753e7822b405e00af616e0058eea8900b3194b26082828600ab91c9ad319db6c00af02add4be1ad0e00a51c4fc25dcb10000a3a2381107135770099068ed54c6a600⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,115178,0xab444708efe917600ab50c8b1d83383700ab58ff740a5cf5600a71ecf241e5ac1900a7579fdb12d1f5900a777ff3c59ada173a9d46535181fbef3009fda377b60eaf8100a1451e7812f660d00b5804f7850937aa00afad1c739907cb600b39dce1a17ea77500adb99f2167a04b500b178da5a9aae14800ab5e980c724d71c00af0eb67fc27402d00a78c8a1c232570500a9b4e73a340012700a17afb764e21a04009f5ebba9dd6cd19009556bf92a40c357⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨258,116244,0xa749b2400afe78800a755f75d337676a0000000000000000000a32f77779aa8ecd00a36c5c40dd3b5c6000000000000000000099dc00c80b36526009d1edd076ce8ddb00b188e90589c8a9300abb1c16cf27c9d200afa39c82aeaabe400a9bb082bfd6dded00ad7cb34bff0f70900a75e8900d7cafd300ab1647affdd34cb00a3951561984169400a5f60e42c02e615009daedc5e7a0a12f009b9cd79996de336009188029114542dc⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨284,116543,0xa35ba72598e08410000000000000000000000000000000000009f624d83291f2f1000000000000000000000000000000000000976ad8b42736cca00ad90b3c46bb1a8200a7b728438fdb0fb00abab9d11617396700a5c0ec062b7af5c00a985bcca595a12b00a365b8ae0a0db5300a7210ebcaab835e009f9d75ad17bd84f00a30f581b5ee3f32009989405f05510470097c2ef66518e49f008d6806ea3e07b6b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨313,116705,0xa99cd1198bec92000a3c11dd4c72846e00a7b7d0c6eb867c300a1ca4ceddabe69200a58f6d2618a8dca009f6aa3b3ab2800500a323ae6a95eba55009b8bee9fc042e54009f02cd7d0e9859a00950f7a6dfbcb8d90093a21fa6a2350440087f867e3d947001⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨268,117785,0x9b48925a93f9c8c009b5567717ec1029009b5dd4ff055e42900971ab68919e195a009752b3465e68b2600977299dfcc1c7cd3a8d4310f9d6061aa008fca8a9052317450091394f034d12ad600a5aa395d284b8c9009fca7684fb0e31300a3c06b4e630942c009dcc91ac4021c8900a18dfc7602a921d009b6392ec2723d9c009f15ff7464f80af009786d81af51302a0099b506b2d08458500916cbd986767171008f633db2b0292dc0085525c90619f882⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨217,118778,0x974c6b9abb6e308009758e9f7adca9670000000000000000000932b8bb80f66b900093678f08d2be32f000000000000000003a89dd4cf136ead7e008d183be289b61f200a1ae34f3e421467009bca2450a838d03009fc18bb6ec9cd1e0099c9a58f29e1b6a009d8ea7b2f4d311c009761a401e6dd253009b1cd6c00b150b500938fb1516f8ec350095f74c9e70b6cfc008da245890f95491008ba6e10398bdbf3008186bfa04005826⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨246,118852,0x935e103d0e551240000000000000000000000000000000000008f5ec85b2bdd259000000000000000000000000000000000000876d62a3d13df00009db2771f780f5260097cc282dbd44605009bc6aac9cfe0a220095cd360f63e09550099964885b1c836d00936843800443203009727ad06fe4a627008f991b9460deb7c0093112452f8dd443008982bc73e3a86830087cffea741f9985007d6aaf09c4601ca⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118786,0x99bcda18036aa340093d481e803e76710097d1be7f2b0cd4e0091d5d65a6fd0cc000959fcc22cd19617008f6d951c76df63700932aef756047ec5008b89f4515b885ae008f067341fea8947008511f6c0a9a541a0083a2059dbf1fdaa0077fcb57e1fca8fa⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119423,0x8b50cd367524f59008b5d2fc0adb5908008b65739c920f1270087277c25dad5be900875d373813b8fab00877b973ebae00d8007d76b980b6f26e8007ff70e6517397f300814a9cb8fa6b5d30095c67567c171d03008fdd8ede502ab930093d7c0d2534d1a2008dd96e859416f9900919e2c4508d7261008b6aecccb74c2e6008f1f1c2c2bc7fe100878eae196c24b590089c7add753c89d200817cc55a94f93e9007f63d64e97c4b3e0075617b0c398e419⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119745,0x87500177becd5fb00875c555551c29ae00000000000000000008330bf5fccbf2fb00836be57c0c04887000000000000000000079813b939e26829007d15eb1dd558b350091be7b7b67744c5008bd3e1c9092dea1008fce6db099a2b9d0089cf6403bde5b43008d977bb572b66ff008764d3d0da5130f008b21d81a772a241008392c9c78626c880085ffe6e35c0d9fa007d9f60e7a637a49007b02f0bd10c217c006b31dcb5c9e5e35⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119426,0x83546f212ba9d950000000000000000000000000000000000007f4dae5966cf99b000000000000000000000000000000000000758db2f4e8773a7008db0cf4febeccc60087c57d77d66cbb4008bc1e9a51cb56d10085c375ae9a9400700898f790ef393f7100835e5dc92b241b700871ff5dec32444f007f876d9415a1dbf008302c5f0486517e007947edff0f9ca6800710d5afe9f0f8820061e5034a7921731⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119322,0x89a5793aa68143d0083b9c37ad6500aa0087b5d383aacfc160081b6f5564cd2d2400858228ab12b2913007f4fcf72a68b8f900830e850b3978791007b56112a8e2f4b5007db3ed400f77b3a0071cf56bcb161fde00670776a167f824700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120678,0x7b0a43aad53b3bf007b19ca6b810b9da007b2294f011714a1007564cc1426b24c70075d958169cd28cb0077095c7527a47a600691e42a923acfa5006d5e0daf87947d6006ddf36bf248ce98008593fc3164adca2007fa55ed9727e6a400839c68ce100795d007d991c9dfd854ed00815da1c08ffe6da007b2892651c0dd26007dc188e192c794800771b7c4de33ce49007911704eb1e3a58006f15c94ca1550de0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122859,0x75cefbde6be71b50075e8ab5f433ee5a000000000000000000071255ab1f02cb7600719174b6f6f4338000000000000000000063af3f36bc27e67006968f6d540d6e5500816ffa3cc76f439007b7cd4893889dae007f7044113152d0f00796987cd4cc7eb2007d3068d356b8ffd0075f9adb0423c79600798143e87f3ba700071d406333188d3c007500fde8c24d4c3006b1e71d00785f5c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124511,0x71966a8e0bdb9370000000000000000000000000000000000006d1b308e06b23aa0000000000000000000000000000000000005fbcb038645565f007d4213cc5eb502700774b603631b3227007b3df3f584ef18c007535ff893bbdd29007902e147bac231f0071a8db25cc345e900754545598ecd5ca006d78fe0d0675296006fcdacfdbc08ab80065af863f58e41830000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125754,0x791246bfd824fcf007318f50df546ae900770bc03c80b3306007103789cbcfdfde0073acb61de28b267006d5a49b01c21a510071053673a98c7fd00690e0e4b40818d5006b602b9bce8f6a4005d09ceaf57b225e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1204728353844719769813804463079298315516146446307934654186966

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
