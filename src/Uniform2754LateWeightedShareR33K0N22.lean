import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K0N22

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,22,33⟩
def factors := Factors.ofNum 5745 11402 6482

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d56618ff2918273000000000000000000000000000000000000d76618ff2918273000000000000000000000000000000000000d96618ff291827300d1bf9f3ef35e31100d16618ff291827300d3bf9f3ef35e31100d36618ff291827300d5bf9f3ef35e31100d56618ff291827300d7bf9f3ef35e31100d76618ff291827300d9bf9f3ef35e31100d96618ff291827300dbbf9f3ef35e31100d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨988,65538,0xd787158ef6ff1cd00d75ae0f5df77c0000d904fb9bce094ae00d7cf0ef86f18c7800d95bab3cbecb78600d932df890ed7bb700d9cccc9b3492fd000d99058dce7af40100db2864677286f5700d9d9b992b38288900db19e2d9bd0350b00d15f19aaa12dd17⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨603,65538,0xd97027c03fb6ad000d972debaa24dbac00d974a72bb69f4c300d92b936f09efdbf00d939ba9303dac0b00d941cafd85d100b00d1bee24585c6e3300d57de8b89d9c9d000d70846e83fd27c200dd7ac6403a5e11200d95be14edad756900dd993614ac745a100d9750f91cd1420400dda68d5e86d334600d975de24356394b00dd8f30785126bae00d946e8fea5e777500dd223c5581ffd8000d73526a35363bd900d56155592b17a2e00cb9b9b38f86477100d971ad03e16b9c500d97463fe4402aa200d9762c6f58543b800d92d0fcfbf6171c00d93b36f3b94c56700d943475e3b4296700d1d0f33a01094f300d5826cf5bc6d38000d70a8906cf3ac9b00dd231f02780b80100d95d1fc9c5da44900dd3aff1e6bda96100d9767897465d06700dd45dd26498458e00d9776367d71883f00dd34ca1b8ddbe0e00d948655f5b590d200dbc10abf28d2a8500d73768c1e2cc0b100d50272f0cc2942000cbaa97bb813fb6b⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨410,69958,0xd7ba861a7c4e26100d7bf4c671bf7a4a0000000000000000000d5ff8d581663d0a00d7108151ef9d73d0000000000000000000cf374246764c92800d1bbf4984652af300dd6ffdfa335d2ab00d940f019ec16ebb00dd4e49a9c11614c00d91e6746e11d0de00dd174d61a0ec91200d7c292f7751997c00db94c19d2408da300d71b61538f1fae600d99b82fb2c04ed100d354b3ceb05a57b00d10f5f586ccaea800c77b3c8fd0398110000000000000000000d7bea2d6102569700d7c36da2e7b1e9a0000000000000000000d702af4edbe28b400d71379341eb21970000000000000000000cf47438a6b6dbb700d1c5595e65b90b100dd1dcbfbc9b13b800d9437b36752c68200dd0483e4cf9ba5c00d920cf49d9f729d00dbb4d338333218e00d7c6b744407929700db3e2433551c7f800d71e62e2ae491bb00d944a121373069a00d359d32cce3dcb300cfa1e51a6079e1c00c77b55b116c45b8⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨462,78204,0xd57666a2d6630d1000000000000000000000000000000000000d3686958f9faddb000000000000000000000000000000000000cbe67c886793da400dbb0478611041f600d76a34c19b2fc0900db5c52dfbb3934800d71c8d610036cbf00d9f80aea751ef7800d57ad5d089ccf5b00d933663e8367bb400d3816f2f5c801b900d5edc60ca14742300cf2af2361b01f9a00cd11c33383e4c5400c33f8eedc892818000000000000000000000000000000000000d57c0193385e18e000000000000000000000000000000000000d36ec034e6d8a7f000000000000000000000000000000000000cbfeb0e2c82bcc500db524c4c9986c5a00d76ee4c27db46f100db11ddfc8f6036c00d72070f2f803cbe00d98de5946becb2100d58079f0bd8bd2000d7e87a954c425cc00d387f6df85812bd00d58b0580b599c2a00cf32894e2990fd800cbae54146ed820500c344803a083329e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨738,84542,0xd9254f754b0f5ae00d53446d1d03dc7b00d7b4f203e56644900d3bad2c627c196600d71dc75de654e5900d3040baebe7605300d53241b34d1ffc600cfb6b39aa49a0ab00d18bd4edd89b7ad00c97a277f0a9b72600c770415a03571e800bd8dd908c4a69d1⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨778,89812,0xcf15121ef5685e400cf1e45d4919a55b00cf2450fe2f6fd2300cb3819de2a041e500cb7622dc68eed9700cb997ba25ba467400c173d1554498a8800c53046a9ca4222e00c5a5561bf58a3f700d70af3e1fa7d94100d1a7acedd9ebe8100d571b2cfcad3c6a00d11a3032e32597f00d3b776912f47d6400cf286f107cd0c9a00d19aadf3ba0e0a200cbafe9a9467143c00cd9a7b410cc47de00c5ecfa6f80b8b6c00c35453cfff2e61d00b9cdb1c076ea19200cf171ffd653895a00cf2053b3016a8d100cf265edc9f4009b00cb3bcc39979e2ef00cb79d537d688ea100cb9d2dfdc93e77e2ac196c9ad3db9fb800c535dd1a2beaf1600c5aaec8c57330e000d71ebb41784f06800d1aa19145cbba6900d58fbbf7b44448800d11be484518291a00d3de0c39e3d8b4900cf2a7ceeeca101200d1c46c90f5bd91d00cbb39c04b40b54600cdd548d99bf18e600c5f290dfe26185500c37c094bcfb5c8900b9d9cff3089afa4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨805,94016,0xcb26b2ca311859c00cb309db86a56cba0000000000000000000c747f661c8e6a1b00c78a5da5f46e57c0000000000000000000bf03983b0cb6a7f00c16505a749b7c4900d3403e9d2e4570600cdf2cdd1ce1df1500d1a6ef6224a6fee00cd3bc75323e651c00cfdc846a73b31fa00cb3786edbe4122d00cdac8a6bd05a14e00c7b6c6c9f73263400c9cfd98808f6a4500c3113a886b972a900bf7b2438e13852200b5ff8f9944127f80000000000000000000cb2b56960e2973300cb354dad69af0630000000000000000000c74f941302710bf00c7924735e01ce4f0000000000000000000bf23d6d75a9879500c172ba25ba6ed6100d35916d97c4f6b000cdf8ffa8ad2831400d1caf65f37e5bf800cd3ff75dcff80bf00d103ff5f16db9f500cb3c3f2bb2a94eb00cdd88c9eecab9f000c7bee07ed52387300cb056e4fba50a0400c3189b9ae9f2d1800bfa69ebceacb44500b70ac19c6ce023a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨853,96403,0xc73967b30f05388000000000000000000000000000000000000c379bfc0f8e3f1c000000000000000000000000000000000000bb8aa7c787c8a2400cf5f3d09bdeb16e00cb0eae20c2732ea00cdc4cecab2dfc9d00c94e6dad1590e9400cbf27da72387ba400c741fcdd282de5b00c9baf8e30d7ce4900c3ba1b97820e30000c5e9c3d5ecdc70500bdde2b050e5c06b00bb8fb616c195f6e00b1bf72e90114278000000000000000000000000000000000000c74152547063273000000000000000000000000000000000000c386e6f948d636e000000000000000000000000000000000000bbbd4ac0bd77bd300cf7b29e99498ab300cb142c1bef30bd900cdec3e6c48e3eeb00c955b588a992f4400cd104f1fc4be6c500c749ff09e1be4ec00c9e8454fc60bb0500c3c7dc7843b633900c7127e70f4819c700bdf7cc59a056ca600bbbde70be5d5f1e00b1e070e11ae7af5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1098,97667,0xcf5ce78004a33bf00c72683005b2645400cdbbb9f4bbd23c600c567a77d105de6800cbdfe5ca635a49800c35498466dc961100c99e17c3fb3cb9400bfb96953992373d00c5a9255fe71b67100b959b444f3344f000bb49a033adf286200ad5fe97f50fd2b9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1709,98765,0xbf31099f4e7c99000bf3d1703603478500bf450168e09bdea00bb343eccedcb7d200bb72a9e3ec133ed00bb963a8ec56bdb000b1af0ecd29664d500b52150c2e4704ae00b58c54a5776d4ec00c78a2443ddb6a9900c32ca7952df807800c5ee604fc1d660200c1680606821c0d200c50530a843f206200bf4a65fae38b67b00c1b0bb3afd5d6ea00bbaccc0d9a928b100bd8dddb46f8216500b5cdd327f06e45600b372e7aa1ab455900a9c19c3b4cedaaf00bf31099f4e7c99000bf3d1703603478500bf450168e09bdea00bb343eccedcb7d200bb72a9e3ec133ed00bb963a8ec56bdb000b1af0ecd29664d500b52150c2e4704ae00b58c54a5776d4ec00c78a2443ddb6a9900c32ca7952df807800c5ee604fc1d660200c1680606821c0d200c50530a843f206200bf4a65fae38b67b00c1b0bb3afd5d6ea00bbaccc0d9a928b100bd8dddb46f8216500b5cdd327f06e45600b372e7aa1ab455900a9c19c3b4cedaaf⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨695,99644,0xbb2ee046a64e08500bb3a8722817d3260000000000000000000b73e2cf75e02cb600b780868968f5d770000000000000000000af11c27a0dec66b00b154b05c0cea6e700c385f9da0111a4f00bf285434ca5df3600c1e569131119f6000bd605c6510a22d800bfff728426508e900bb42ab02395090700bdb057df5628dd800b7acea94e79a56400b9be65d72bc028600b301fc2f36e444a00af7aacdca04efca00a5e421e8493e8ce0000000000000000000bb2ee046a64e08500bb3a8722817d3260000000000000000000b73e2cf75e02cb600b780868968f5d770000000000000000000af11c27a0dec66b00b154b05c0cea6e700c385f9da0111a4f00bf285434ca5df3600c1e569131119f6000bd605c6510a22d800bfff728426508e900bb42ab02395090700bdb057df5628dd800b7acea94e79a56400b9be65d72bc028600b301fc2f36e444a00af7aacdca04efca00a5e421e8493e8ce⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨743,99666,0xb7379817557976c000000000000000000000000000000000000b36b43eaa72cc20000000000000000000000000000000000000ab91b53309f1bd200bf7f2b2156bef9400bb232060e18d19000bdddbb129bfde5800b95b4cd5223febc00bbfadf7f753858400b740fe95fa7010300b9b3db74ba0c70a00b3ab167684e753e00b5d5a65705d7a7d00adc89c28aef72c900ab8a11e5a3d7c5000a1ab210f9dd706d000000000000000000000000000000000000b7379817557976c000000000000000000000000000000000000b36b43eaa72cc20000000000000000000000000000000000000ab91b53309f1bd200bf7f2b2156bef9400bb232060e18d19000bdddbb129bfde5800b95b4cd5223febc00bbfadf7f753858400b740fe95fa7010300b9b3db74ba0c70a00b3ab167684e753e00b5d5a65705d7a7d00adc89c28aef72c900ab8a11e5a3d7c5000a1ab210f9dd706d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨825,99487,0xbb7a91a321dc26400b71fdaa66a8a81200b9d8aea742119bb00b557d358efe7fa900b7f514a0aa2dc6c00b33c387614cf3ba00b5a8ffa47f1157b00af8c69dfde63a6c00b1b044da2e10d8700a925411b396ce6700a75b2cec91869e7009d1f9b5b7d060a0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨371,129080,0xb1537437f5a881800b162e444ec5528700b16d07dcf10657d00abf88228e64ddd700ad3364489b3ea9d00ad52ceef23a37872aa19d4a618941d7c00a54aadede5da33800a5ca013f26bc93800bd1c25f639a52fb00b72afa96e5c63c400bb10a5a7eb3f7ef00b510727c43da03800b7b2b12e99ce8ac00b173f03946fe2be00b50e8265e2299e300ad66be8302b74b500af6e69f9f65b46100a70bf6ed153075000a3975323118ccb6009961a11b0cffbe9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨248,125167,0xad3473865f16bf600ad4230bfc36a2f90000000000000000000a7e54feeee24e1500a92ba90b3627f5100000000000000000009f199f7dd68761900a17f3ef26b76de500b7d71c03124314a00b1f23cceec74acb00b5d1b8d349a163400afd4412a9eec59e00b380a358973daa400ad4bcf3260ec90100aff999997ee48b600a951da96e50b8ad00ab89f3cf189ff2b00a3269ec0f64b4e3009fbc07eb8ae951000958598e3175c437⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨289,123008,0xa928d1385015c18000000000000000000000000000000000000a507ef78f848edb0000000000000000000000000000000000009b9c3add391142f00b39dd0bfc235d6d00adb671be14a10b100b1a0dcbd0bc6ef900aba4e463eb67ec100af614e805ee6ee200a93322795a5cb7b00abe0bd83243aed500a53d34cc5aa746200a790152f15e8fab009dfa3137854110b009bcae5813b57a2500914f4672f28e0a4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨330,121870,0xaf7ba384c2f59a700a9911da91b4b9fb00ad81e7fc4ba63e300a784bb2b486ce0f00ab49d397d3ca28000a51d3b6bd6303ad00a7bec1185c3de4c00a1167c1685d92f600a3642254617fd3900992a3bd7abae34000978aaec939b912a008b83de14de2100b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨267,122288,0x9fd8a9ed61af06b009fecd9aa8c88757009ffa1bb077ea7f3009b6af51d16dfb6a009bb9b766f641a76009be6979961e17c42a91250583bd0c3800093ddc2509e7178e00954b332c378f8bb00ab63ca728e01dd500a5746e4339a9c7a00a9671f6e132a55f00a3654a748b52f6700a72d8c38990649d00a1019201dcd7adf00a3874d352a6a972009d0188cc6a226e6009f0e5bee4c4f359009583b36302c140100932376905eddfd20087fe3898b961565⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨211,122908,0x9bbaa61492601a9009bcd47acee0ad600000000000000000000976009a0d3809ef0097b1ac9977ea7f6000000000000000002a8d979f2bd76e97c0091158e333a9d98900a7495cb74e7cb6a00a155d5463fa67d400a54b53b882df53e009f474a6dca3180f00a3171a624437f43009bda4fb6f9a7ee4009f7431965c6b4cf0097e85d41a9212d9009b23a925831b7190091aabfd390d5a5d008f4b1a97a8571d700851c31f8260d610⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨247,122789,0x97b0deccab2ad9300000000000000000000000000000000000093815d0a922ffe70000000000000000000000000000000000008b2ce381d61dad500a332aeaf66da9d3009d3cd72b5b736a400a1357209a59b1a9009b30e1a788e5bbe009f071c029b43a610097bf3ecd1424c56009b663740598552b0093cde23615390940097297a6b66b05c8008d6fd6159bf1759008b59e358f302322007fee9a39b6195b3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨276,122635,0x9f223ecabf3e42700992a4710794aee2009d2537be37917c200971f6ca607a6e350099f2b20438ebb120093a458de0663d2c00974fc41042be861008f98b7e4968cf5900930a147e706f92a0087b6a21892ec34700872dd005361b731007b255ce588734e6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨190,123509,0x8f5fbaed944f90d008f6e9ac81a5e030008f785fabc5e55d2008b0cd1ae8798940008b469d481a009aa008b678b9cd416d762a7fc163a21e52c6f008363ff51002c48d0083ebc782c177624009b14a072f09b50d0095199428648b72f00991489589a1766c00930ba67c725c8ac0095cc73fe61ed08e008f7f078298c30e700932862cadd94162008b7c7132c69dca2008d97b7d8404bae900851f7084fe212ff0081cbc8157d4f2240077900795acb5a2b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨144,124283,0x8b4bd9ec02d2ec2008b59a8cfbcee8230000000000000000000870740c9a69bd640087435bb616d5118000000000000000002a7d3e25196aacd58007fa284f149f1f080097023c2b6c15bdb009104f622f194949009500ff5fe6dbebb008dee8e90b686b5c0091acd0c209f43a1008b6350e12b98bdc008f1b88cafc3177a00876b9df06045f460089bad47d7dc3c7700813f69f10092e28007f095ba583669620073c1a04bd977ed0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨185,124154,0x8746c71e1947d5500000000000000000000000000000000000083228a069ea7b3300000000000000000000000000000000000079d86f97687fce60091e35d591efccc8008be7034e688f410008fe291db1f32b7e0089cfdcbcc26d4fa008d96796c961218c0087517dc4566340d008b129d398dc9a9100835b1589cd211f10085c70efa575abd5007d17775791dedc7007b16678ff136224006f8aa0e287c6a53⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,123910,0x8dcb3887bcc1cde0087cd0ba6a585ff2008bcb5fbff3c90000085b81b93f8fab2a0089835d2b92385ca00833f9b941c371550087033da2262b96a007f3689f92c2798700819b155d1b2de97007758f5142eef09d0075dacdcd33fe74c0069df02d4a7b40dc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,124458,0x7f0c2a98bb40582007f16fe6ad8056a9007f1e3830f12a81800799e0216a9882ed0079f2b7447c37e85007b114d2c7567c59006f0a2bb9566a24b0073094b116ce0db200736cdee7aca218e0089b0c72a0c50d1a0083b0fbffbb742a10087acf115901962b0081981a95cc6c0ae008562e0094e4e877007f23012b59dbd440081c6b88de413858007b20594a9e9c2ed007d394fe009ba3d80073ac06fc41c072d006f746e0e59d2ce5005f6c8980a793a81⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,124967,0x79eb6f411837f290079ffd059bfccc510000000000000000000757ea72d60d75c60075d7f322803e9040000000000000000000698c7453bf15721006f078c621f697a100858861aa22ffbcf007f8755b01acc34b008383a7fb45f7ec8007d70153368bcb710081415345d5e24cc007b06f19266e98e6007da5079b6e1fb0e00770963c1eaad928007940d83b36ed724006fab517d597062c0065550eb8cab0e0e00559092b41a802f1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,124836,0x75d0956a30c6a8a0000000000000000000000000000000000007187cbc5d25ef5c0000000000000000000000000000000000006585eaa99a018ce0081630a5fa577f5a007b623f56959dcd0007f5f8b15005345700794e4dfe2750e4a007d24fc441752dec0075e00e0b4f421c8007983e6dc8bc30f10071db43fb1ae92c500752f5ce66950fd9006b32694040ca2420059c3fc2e44b5e6600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,124873,0x7d41fb148207b0500774138727cceddf007b3e42205bdc69200752e3b946d453c800790732dbddff50b0071ab00d42ba53bc00755237dbcac845a006d7bb84cf1088dc006fda231c58a842b0061c52774bd020d70000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,126355,0x6d36d372e67515e006d4a91968ca65a6006d55bf42147ba910067614d6103223a80067e2ad92b90937a0069112fa20301392005917f7d3f981338005d565be11852d51005dd4ae225c785d800791f11cb51cf5b400731ce9a6d753ef7007716aa074f47205007105a70dec07b400073ba16b80806a4f006d5d5d245c9ba20007102b6c7b2dd1a70069254e35586034a0069fc8f1904443eb005f0fae26ce656950000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128683,0x67f320ac904c86d0069092b86e885cc9000000000000000000061f2bd9d9d9810b00636dcb7ea2035bd000000000000000000053a5c484d5809c900596107a155c9eb70073e6a3c8a93f709006ddf1995013a66b0071ced61848af39f006badc882f371350006f6534fcb28a6ca0069137d98fecd651006b98ae639e4a1820063b56e6bc0e1f770065ac3c3b0ee5687005b1825f18889b630000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,130699,0x6390877617d304b0000000000000000000000000000000000005da4d52f0a390a70000000000000000000000000000000000004fb2e9e366bad7a006f8b4476ec92c6f0069827372be5306a006d71a28eded1c990067541e0f45b710e006b16faf441ddf100063a5ceccbfd680300673839848f39355005f33ecaa296782f00615ac108de7e91a0055a609fdba89ab00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,132606,0x6b357a7822df2ab00652c9bf95ffab1f00691c925128bb08c0063035386d89d7f90065a249c1498716d005f3438ea83112b20061bfb7de81af2330059718c19da0c51f005be9be59fb0ff62004d03f6f1d83ac3b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling21 : ℕ := 19433687429856138956428928439851496778122401646906762577031
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 22141607516359837720226122138061739397603609203114454309477
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

#print axioms bound21
end Fast.ShareR33K0N22
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
