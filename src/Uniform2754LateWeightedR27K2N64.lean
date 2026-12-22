import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,27⟩
def factors := Factors.ofNum 4270 5170 4433

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨50,65538,0xd5d24973ffc797b00d5d307d77433b140000000000000000000d72db91acecd77b00d7304d26d3c430d0000000000000000000d74f7f8324998e300d7634f58a15fd1400d90f97ebb2653ca00d507ed5ec5e51d600d96a83fd753f15d00d5606d129eed95f00d9e35ea4d8085da00d5d3898d5169d4700db416ab86d6a61000d731effe696204f00dba399f9bc4555e00d76f6f59cd7961700dbc05b08059976400d1f86f0b55528420000000000000000000d721abd81a0cda700d72223ffbe365340000000000000000000d77698fc855d63800d779da1a31214df0000000000000000000d79f03c431b086c00d7b8057888ce46200d576012e496964e00d5481efe1cbeb7800d5f32addf443e2700d5b60ab2feb1e8200d74ca581593619c00d72275dc14a1cde00d7b9cb99701792000d77beac48dda24500d91e7919b50e2b600d7c7535e03980a300d91e8a5c0d31e1800d3108cc025e570f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨64,65538,0xd734b2ee8425c0a000000000000000000000000000000000000d714f653d364e34000000000000000000000000000000000000d51277c27bccedf00db322229c4bf0de00d7196dfedf3623500db4ce6dead7843c00d73014de3c0e1d500db5c26ba0f5f65600d735a777744f1dc00db5212f86fd129800d719432cd0e405000db0b4422157496600d53d444237eed5300d72eaaabedc06e900cf67eb1bbb8b9da000000000000000000000000000000000000d77f7fe25b6c480000000000000000000000000000000000000d757a2831c0d9ed000000000000000000000000000000000000d551017518e3a8400d7aaa20e315dbce00d75de52d54a470c00d7d08ed1939fe5000d779f91cf5dd81300d7e694fba9de2af00d780b489b38e7d900d7d99b251cf056700d75d10027f04b6600d775b843f863d8700d58706d3d339f3500d392cfd6d7e6c2100cfafd7a44a07872⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨174,68897,0xd7c48cce3794db500d760babbc616c8300d7a52e7481b15be00d742863a500b37700d76dbd19747759900d70973013ebde7200d71c612d607841d00d56fb1c1e6a106f00d553d21be94428700d32cff2127fcd9300d1062b4ba8df75600cb70b26011445ae⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,75925,0xd500907e843fef200d50542d2f67f18600d508587add75d2500d306f802d0bd02700d320f746ff21fca00d32fc75b7767d9500cbda91f169358b500cf2250bbb8cc0f300cf7f7db1bb8ec6600db0caf7329dfff200d5c6a6fa82e2eff00d9c0f7e35ab7cca00d57434e1a95bc7e00d9577854ab7370f00d50a72779a2631200d7cb7961afb3b0200d3392dacdd8cf8400d5c41e9b2c1eccd00cfb883e7a7f0fdc00cf93ee1c36fa24f00c70ec097ec08a9100d3fdb9d750b222f00d5038f401a983ac00d506a4e8018ef4b00d304b997173683100d31eb8db459b7d300d32d88efbde159f00cbc93109ead8aaf00cf1df881d934d7400cf7b2577dbf78e400d77c952a93e8b7a00d5c3f7dbeb9779d00d73f2e30adb20ec00d571fa032ce5fd700d5e9cfa146a7c3700d508bee4be3f53800d5491ee5358bd7700d336ef41240678e00d34506f2396df6500cfb42badc859c5a00cd0f6c3621de0c800c7004bbeeb7a6fa⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨495,80929,0xd1b8788047218c700d1c03208751e4c70000000000000000000cfa25a5899a9f8200cfc8c6fc8832a6c0000000000000000000c97f5de8f05d7ee00cb858f5718a6cc100d911785499cef0500d3c3ec00ac046eb00d7abc6243a3cf1800d359419c526191800d72f7363dc0e6ff00d1c58972bb2758f00d57592aef96f7fe00cfe21cdf2b92c6a00d34add6cdad00db00cd12b51a1bb253800cb7e3e2192845dc00c3506e367f068c50000000000000000000d1b1cefa57272ad00d1b97e6feea53ac0000000000000000000cf99b54469f9af000cfbff3db2372a640000000000000000000c95f61c5668f7e800cb743aafafd3bfb00d585119b6e70af000d3be41a9665c02f00d531981602fb28f00d354b3d5b0b22a000d3b2d6fb052c81400d1becefd6e5f0fa00d30cec13e7e622700cfd92c84c4b9e4400cfde571e3d4b7c600cd09a1f1562909d00c90b310acc0ea0400c316044213303fd⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨481,84478,0xcf548d7c594cbb1000000000000000000000000000000000000cd3490e71f59edc000000000000000000000000000000000000c74c2f8e153e7fd00d5dae4007a41e8c00d18215b39b1b4a000d5630def67892fb00d11912f5d1ccd2e00d3dc526cb9085fa00cf598e87908dd0400d310e5933b86ab000cd4d003a1c7e3a200cfafcac8111fbb300c927ca24c62cb4600c7da31230991d7a00bf5dc239cb22bd4000000000000000000000000000000000000cf4b30f4d756008000000000000000000000000000000000000cd28c74acdd8732000000000000000000000000000000000000c724f0c7cf26d1f00d352cf88592eaf100d179d97b26acf2e00d1fd05876b143d300d1128c31f5b16be00d156925517cd74600cf5022907f7e8ff00cf8ab9055da014c00cd40edcaae1cbac00cd3a26cfa94e9a400c911e79b601459e00c54d9bbea7faa0a00bf17afa0bb23a7e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨431,87544,0xd106e9a785759cb00cf1ceb45f2581ce00cf7c610b8d7550200cd8c1e547729c0f00cde67607962daf500cbc516ba164a4d500cd04a9e3c8ac4c400c980f5c9165f33b00c96e249fc814d1400c3d89c41271046700c181beaaee6373c00b9d85922802a7e3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨293,90623,0xc9051ed30207a8c00c90d230d31a245000c91266e54e200de00c54ed48c92f8a5700c5854419e99e05d00c5a44863812e7987ebd8354a3b46aebd00bfc177148ce325200c129e1ecf3ccd9900cfee0d71963b2ba00cb866fda7eeb85500cf54916bf4a23c900cb0394806f83c4900cd9802cf155191f00c915fd2c45bfa7300cb8cf687c96b90300c5b7f702a9086ef00c7d71116300451e00c156a6a11ce9b9a00bfa58366436ae1000b75f48e6999e7fe00c905c43588fb0f100c90dc86fb895ab500c9130c47d51374200c55003ade42dcc000c586733b3ad32c400c5a57784d2639ff7ebd8a5e1fb7e4fdd00bfc3c9a9e8a7d9100c12b0b37a1af33800cf3d74cd307780800cb8740d017966db00cdb85f321315a8100cb042153e1edbee00cd09265865404be00c916a28eccb30d900cb049e07fa9850c00c5b92623fa3d95600c73c7fb257ce6c600c157cfebcacc13a00bf184817dfae50300b762bbe75327d4a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨375,92959,0xc53b9ab67eba49a00c544b3714577e6a0000000000000000000c1a67074616c84100c1e59873b58b1620000000000000000000bb53c0599d73e8900bd3994f8bf4186900cd38ca20a34be4800c7e944a00d7ded500cba4a1ce07d6c0900c73d0e3e7b6c08200c9ec322a1dfcb8d00c54b085c180a09c00c7dd6af0130961400c307d566998ce3300c5349af755cfca700bdb67ab9f9bcd8f00bd316fb867ea4d100b3e8902c5adf39a0000000000000000000c543993ee07ae4700c54cb5ccba800b40000000000000000000c1b48e01cab144c00c1f3ce4e7485ac00000000000000000000bb66b81c87ab8ef00bd48ae730965c7400cf61cc208ab487d00c7f422428973cc100cddbc7449abdd8600c7442887760d85100cd165cbee1c595800c5530d5296a89c400cb0e0122964426000c30ef809e40b98500c75d108862ffd8500bdc5cc3f0e7696e00bf597aee0509f4d00b3e1ebc3a99abe1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨808,93844,0xc1856c7872384ca000000000000000000000000000000000000bf1bcc8cae2d3e9000000000000000000000000000000000000b921b4ffb31b13b00c97c4ffe1eaa0ba00c52846764b7a5ce00c7fb95ce95d15c400c37d875b0f374a500c7280c80a7af43c00c18e0273e5a090500c5212845d79dfaa00bf3d3746f8af36400c17e7deec57211200b9e3ded9b56585600b9790006ffa61e800affde3e04b663d9000000000000000000000000000000000000c199f5a23fcb307000000000000000000000000000000000000bf2fc703dd0f572000000000000000000000000000000000000b94e03a860281c200cbae2c3adf8f36c00c53561c1219767400cb1f10d13daacf700c38f29cdaed499400c94edca445ab2e300c1a2ad60cbd715500c747111d7fb2a0f00bf519662202644a00c3b0a3516334d5900bb0c2698cc7097c00bbaa6d17ea8a55d00b14caad0488b13f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨899,94083,0xc902dbb64c9e18d00c17da8a7b41d7e600c758920bcb71c3e00bfec7f409eefbcd00c59029d11d6822300bf01faf743b755400c381cfda414933b00bb968a2ff5c7f7b00bfe90598a501c1800b721435e8ea72ad00b7ca40166cd916500ad66bf0d63f5b48⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨532,99364,0xbb4d9f1cfb0a69800bb57f6c67048daf00bb5ec1af0caa9d100b7a3e36e45dfb8800b7e25d12b356f8900b902fb0420277027eb12cb6df4ed524b00b32d5f4340a2d6000b38ab82c702e92700c3b198435d204fd00bf28a4d5ca5819f00c3112b6ffce740d00bd688d8cb8c53f200c12c4343c688e5100bb636263fe01e8800bf11bf7f4f927fc00b90e4665097e92700bb487bb9c1003bd00b3c3d9482c9e23f00b35fd458d9937ee00ab09259684e9b1e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨321,100282,0xb7a576c48f8f44b00b7b11fdab833e160000000000000000000b519259e6c4abca00b53ed0eb56c3a500000000000000000000add502e86bbd87d00afa6bcba09a11f100c11256604969a8300bb712a995c8294200bf572bb38b5831400b9be39c0172877600bd7926e00a3d44900b7b93dea4b6403900bb5e855cae5e24100b557dd48bb24fd900b7c4937834e427900b1246f610f5019b00afd05f2bc4e9c4600a7471e8828c1cf9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100383,0xb511e891920528d000000000000000000000000000000000000b18807ff8f4d63b000000000000000000000000000000000000ab8de038b0ec0d000bd5b883daebdf5900b7cfdaecc20e6bc00bbb3016058bfb4400b718ea28b311dba00b9e0414354ab0f900b5178b67c2ec21700b7c192a28107a1500b1b160ed66fcbcd00b52296df677b9cc00ad473ad20e5ff3b00ad1efbb646cae3100a36fe55342d7ca3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100675,0xb9be8ab595bea3200b526fa34516dae500b9165c7e29878b300b3639ac77cfac3700b730e323ef0d78800b15da76031eedde00b5175501e69592900af0258a94d027c100b15454158a74ce700a948650ff814a5a00a94807ad8f9ff21009f72c1322d66df0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,101895,0xad8e466a878c81100ad9aa5def06b71200ada2c62a1e2a12400a9e07f06807deae00ab14c7a5ca1b4ac00ab29985dd30762d7ea338c1a5409f76200a54455fefd95e4100a5a9fe2b6c44ddb00b71f46dcb67769600b175932f67d917000b560d60c46eda9d00afba8c2ef01eb6e00b3799d6f029190c00ada84f7464f11ea00b14d90903e704e800ab36cdc7ca12ba000ad7d1900b832e3700a5e8352e30b4ab600a5835b7d24f1140009d125065cd4e604⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨288,102888,0xa9f11fa608c7c0d00a9ff0dc725162270000000000000000000a73e48445b5b1a700a769e99c25121a60000000000000000000a1043c70c88b4c300a1cd42f8e7690fa00b3672d2b0abcbc300adcdb48349f962f00b1b59f1649a0aff00ad0f96e30d63c5c00afd34b4d314ccb500ab046033c57556a00ada41e40ad5a01300a786f004541308200ab043cf22b71e6d00a33e8cab5856ef100a30906d38f1304b009964fd086c14931⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨350,103044,0xa73ff46ed958a8f000000000000000000000000000000000000a3baccdae1600370000000000000000000000000000000000009dbdfea40d2db5000afc1edc66a1439f00ab1efee5cf585f100af122c937cf1a0100a9523e905220f4b00ad262f4f7b0993f00a746a341232d3ac00ab0b244ba0499c100a3ea5109e1437fa00a74e9f863d29454009f68ee95158adac009f4ae07222d45840095993c233d44859⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103248,0xad1de3e1e59ed3d00a7695c0e57c275600ab5b7fe09b166f300a5a894860cd888000a972d17711a478200a3967c38ed3630400a74b0d2874ed0e500a124b266db2b4b300a38a69093e04490009b724cd8092a3c7009b7ed6ed9268005009184bfca7e4815e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103967,0x9fd3635c236b72c009fe128a1d0c62c1009fea5938b53fbe8009d1b45039a21805009d4330a3f641222009d59c201a8349c90095682b7f13eeb800097896fdfd785e690097f4548253de7ac00a96758f85b8dca800a3c4f0e1c2799a100a7b0ad65f4cf67500a306fc60b97450700a5c6a93e036520b009ff06f2e0ef9d9700a38b4a7d20e8e32009d67f0ccd3f7936009fc1b53073caeaf00991c103391e329a0097a654a7cfbb56c008f21e07f69d6f04⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104246,0x9d259ff91763e65009d2d845f6d68b210000000000000000000997c37fc2ae8ff70099ad066f778aa7400000000000000000009332c01cc8b7e2000951bbe4888f7cb700a5b7fb734d7af7c00a114fa1be72b25b00a508c0236675bdd009f41fdf0aad287200a3180afad717be7009d32ed5c4b26b89009ff46508ef514170099ccf9a830d4235009d36d8fc1cfd0d500957d7b77004aae8009526aca0a74fa1a008b835ec8e3ce93d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103695,0x996e2fdb6ff6a1700000000000000000000000000000000000095f7fb9aea443b10000000000000000000000000000000000008fb1ad4dd2e755700a307cdc5457b07e009d4c570f1bfeaf000a13f1ae4e9ab8d8009b84dcacfb528ea009f545331c92cdc7009975b5528ca5968009d334ecef708cc8009716e6de3971d0e00997d7186daeae6300918c20078e1d1b30091004d7eca9ce0b008384cf335618a65⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103597,0x9f3401526a88a89009983bb12b2924c3009d740c3194b94670097c46d06a9b296e009b89588b8d94aa30095ab6e1dd9692470099590629bd0aafe009328d029274824d009583094cae11c69008d0eb015027b175008913bd51b10f2af007d0881ac08a6a41⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104894,0x919bdc2482d92a20091af9f55b94b7140091bacfddac9bbd4008d90578c2a03671008df5786341419c2008f13a0f97d987f8008360edb5e74473b00879d9fd19d760cd00891a44e52581be1009b5fde6773a7c4f0095b8a00499de8580099a1221158ddc8e0093f60acb32dccbc0097a868015ac5b280091c26fb3031354b009559a714f182d8f008f235afd8c16b51009145b89833ffd13008946e0f9220cb30007fecfcbffc3976b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106871,0x8daac0e6707497c008dbd01165da4d0d000000000000000000089a148cb63ec24e008b03561fcbb827b00000000000000000007f09d73b80520630083aa8435f056d1900977bb0ea4012c450091d7beef97511360095b913783efc78e009106cf88c7a27ee0093b62780cae4ee0008dc9205ebce0b5d00916067e099c25cc008b229d39d87564c008d62ca253e7fbf3008551723dbd4de480000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108165,0x89bbc3c521c653000000000000000000000000000000000000085d404e148e351e0000000000000000000000000000000000007b12206df74d0310093898295ba7acd5008de66d0a6b2267f0091c3b90d3db2228008d0bacd7c8b184b008fbb42577d8e38f0089ca9b251fdcc7a008d61687f1c89097008719c0bc63ab4eb008963c3f71015336007ffde3ffcbfba020000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109200,0x8f8d43470791a960089e9127b24be37f008dc2c6a9d02ca3b00890977a1debcf6a008bb1854f027384a0085b92281e562c1f00894aa9a6b12e5100081e0e690f88c43100852302a8615ca51007747b64f7a52a430000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7506887126494423973614047417233056531572554138610804261268243358

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
