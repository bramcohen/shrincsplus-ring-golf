import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,71,28⟩
def factors := Factors.ofNum 4255 5077 4405

private def p28 : Recipe := ⟨0,65537,0xcf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨33,65538,0xd7133b7c1a680c600d713f00a3536e9a00d714669f906e82200d7530b382c2971300d758ae4072a2bcc00d75be478cd3532400d731e53bc4d0e6000d75f5de477f857d00d7780bdf8e430aa00d94d6b1f16e4deb00d5433bb8aa6442b00d9b7b8a94e68d2400d5a9f03e16ea1a600db1fc1ba617be4c00d714b769d3e5f9600db7389552d6067c00d75dee3929c371900dbccc793d1c970c00d7872687b4bc71c00dbbf39db79e0f2400d1d35ffe2c1a53d00d70f99ccbab6b9b00d7104e5ad58597000d710c4f030bd2f700d74e479a46cb06b00d753eaa28d4452400d75720dae7d6c7c00d72bc1008bea4f000d75939a93f11c0e00d771e7a4555c73b00d5c31ea11cae3b500d53f2256b358c3c00d729875e6fee2f000d5a476689f1720c00d7856642305cd8a00d71115ba7434a6b00d7f660e400a463f00d7592a9b446507100d93586e12c17c8e00d781024c7bd5dad00d918ab53dd1d1de00d195d787734a196⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨53,65538,0xd756403219e858100d757e8c21bef0160000000000000000000d72530c532a458f00d72ced06d22a3120000000000000000000d3b8719d48cd19b00d520b2da2ef391d00db630d151555dcd00d744fb95a1495a400db7c49fb98895d800d759962c280033100db86ad447655acf00d7590ac40bab8a700db7386da1e4cd5600d731e2d8fb0987900db1e7edb86a551800d54fbd3f7d2930d00d736f3a09fcd17a00cfa616e683e5b5d0000000000000000000d74b28f6546b0b100d74ccc26687f3c90000000000000000000d71898fe875000300d7203cce682c7390000000000000000000d37f75c6748958000d50342cbb33fe5700d7e6575caef914800d73c33d32301f3900d904d82b6e979d900d74fb10d83eb58900d90c6aa84fcd93f00d74dea7eeee112f00d7ffcaf1647bd5500d725231da04b20800d78a172cc967c3d00d531b900675fae800d39a4a9d5cec29600cda7b733f1ce63d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨42,69774,0xd5dbfa6342ba785000000000000000000000000000000000000d540d2f5640c06c000000000000000000000000000000000000d1bba92dd2025bc00db71cf368dfa21e00d7433e69502422c00db546c66bc3066b00d72522b039e4cdc00db2482cf03dde8a00d5df00e7cbab71300d9c2a587ae6016300d54b0f0345bda4100d90ec6c6db3cc6d00d31937ba073de0500d3f4c844bccf28c00cbb81bee4dd18cc000000000000000000000000000000000000d5b785f70ae8789000000000000000000000000000000000000d51c1c22777d036000000000000000000000000000000000000d13de0aadecbc7b00d7ff4788ea5aa4200d732335a18c11c900d7d807483a789c600d7135e45444269400d796a9fd56cad8e00d5ba750ca0c2ee600d73a597b7461f6f00d525fd697244a5000d57987b2fadeffd00d1ae36c66b7705f00d14c0d1e85d8ac500c9d1d4c21e294de⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨166,77010,0xd753d95140ab05100d57571a3ca2574200d71d7726e3ed73400d52c852771374ba00d5b9290fd04d41f00d3a2fbb63ebabb400d52e0b9719b262b00d1d4bf0032f675c00d33754c2149bc0000cf0578d36d1f49700cd8566c90f51b0c00c70523b333ee3c7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨398,82306,0xd13f96e744e85d600d14700a70faa66100d14bdf0a3b6959500cf0f16ccd261f9c00cf303b1a30a66d500cf431d578ab42a700c7afd608513025a00cb0116cce0545b400cb52079198e242c00d7b148dae9731fb00d363afb81d0ad5700d74bdce59ca8dbf00d3094ee3fca82e900d5c806e5472245500d14f3032024e2d300d50a9c5987c93e700cf4f18fa230e8be00d1b132ccde9819d00cb8390d9fa4f4d000cb486801a69629f00c306c422680495e00d13d21ed9dac75e00d1448bad686e7e700d1496a10942d71d00cf0c4e046b2842c00cf2d7251c96cb6400cf40548f237a73600c79ed53bc98137300c9f9ad337cd13f400cb4dc75e76f687300d52f08954bcbcad00d3614b08bf40a3b00d3d2685932660b500d30780377a96f9900d341a89e45404de00d14cbb385b1245b00d17a8be9f35f97e00cf4c5031bbd4d4d00cf365502d4b2f4a00cb7f50a6d86391800c7baed822eb2cc000c1f83adc68106f2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨455,85891,0xcddd5145657965f00cde78934695ea650000000000000000000cb92d475fa29b9100cbbeabdcf53e1bd0000000000000000000c57877d898dcb6800c769a288017251100d564f7836666ecf00d120414d394c48300d5060765f65ffa600cf9b82c989be31b00d3584202619ba9600cdee9f3481fe37b00d1840cecd66035600cbdbb4c4f58832c00cf374937488cf1f00c7f56bf87c824f700c77ea393757a4ff00bf4d2fd44bc8e200000000000000000000cdd4f21be68078400cddf1b7f64effc70000000000000000000cb88edde9acb1ca00cbb48c20af75db40000000000000000000c5579cc27e6935300c757e5cdd8adde900d1f4cc70d04888300d11c23e5eb3cf0800d1716acd1eb7d6e00cf955042b9a50b100cfe6f1dc92de94d00cde62796ae2a0ee00cf13ed544b8ef4300cbd170c5b60bf7400cbbd51147473ab600c7e2e21ba9c340900c507fb7a78b7a1e00bf139be68ff2827⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨486,87969,0xcb5839e4abb1c7b000000000000000000000000000000000000c926417b150aec8000000000000000000000000000000000000c34e68f4a99a55e00d30d639358005f300cdaf1f31ea234bd00d1825d22135363c00cd2c5897265915f00cfee3a7ad1d65de00cb5e040b259a0eb00cf0dc585b1c67fb00c9403d88cecb7e500cb99bf34717c18000c51ac4d96a8c83e00c3e47624cb4f4d200bb71fd5e1dd7f32000000000000000000000000000000000000cb4d68e552e201e000000000000000000000000000000000000c91955e196cc90c000000000000000000000000000000000000c32503c9ca65ee600cf7a8b7bbf7f03e00cda4ae953aeb5cc00cf10d363440e6b400cd246adf6435c5900cd5e239669853f100cb531f4647b4a7900cb805e38a2e194d00c932fcf334ad0f800c925c899b928a6200c503c8c8bae729700c14fdf2a10af18000bb22e137ee7d516⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨411,89666,0xcd0e87f0ffcef3400cb25eb7b50eb0c800cb7e5d30755c72e00c98ea61cb3cbc2c00c9dd0a70a44c64200c7bba311a923a0000c7f4c526a2cdf0500c5713fce3b9829500c55ec6ec4c2b79100bfe0b377834904700bd990f83549f61300b708dae167dbeb6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨297,91686,0xc3ff8b09289747500c5079eef211f14300c50cc6a943ebf5000c14d6c5dfdfffc300c181a32fb1e05d800c19f636ae14233d8cb99efe31fc0464f00bbd62f37f06215000bd357e92ed9116f00cbef37e6347b51100c7858313456995d00cb51b85b7ee745a00c7003aa578065f000c990ec7e588bac800c51049c84cd9aeb00c78578c2e7f515e00c1b244679af3dc900c3da520cc68533600bd6307798f4df0600bbd2234dc46195600b391a293ff5fc3a00c5057e4d4953c3100c50d57b7d62733900c5127f71f8f414700c157e86e1b7d70a00c18c1f3fcf5dd1e00c1a9df7afebfa848cb9de006607a835200bbebb4f99c4810500bd404173c38414a00cf00f2ecfdb30bf00c78ce7fb6f3ad7200cd5e7577b268aee00c705265050cd6f600cba00be9fc92b1400c516029101e1ce200c99429990204ec400c1bcc077b87150f00c5ec363511e229a00bd6dca5a6540ee200bde3b872ab51e3a00b3b386ed5650ecc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨624,93226,0xc13b3a3053d403f00c14422ebdb929810000000000000000000bdb1e568469ddcd00bdef752420ad60a0000000000000000000b76c0465e0d1eb100b95165cc1d00da200c936ed09ee79de700c3e5cbcb45a3c0d00c7a18ef2873ff2100c33aa9b3ddd82f400c5e9b3ff054da6100c14a566beab151900c3dfc5dc41c679b00bf0c37c9fc498db00c13eceb6e815b6b00b9d1a93167075f800b94ead7d429848d00b109bbae19222b00000000000000000000c14aadf5c4971ec00c153b890cab44920000000000000000000bdcfdfd5ee3801100bf07236044050600000000000000000000b7bc2cc1e26058b00b979a35b162d14300cb42a76ad660a7200c3f935b39b46dcd00c9b14efedd29f3a00c347db4151badfc00c7fc2cb11bd8dc000c15a0324ae70dd800c5f1deaad8a19e300bf1be4de39a636300c34ad532fe46c8400b9fbee121a9ec2e00bb5b4d38842357500b152d557a99270a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨704,93590,0xbd8ed99aa7703f4000000000000000000000000000000000000bb2af79e7d84e48000000000000000000000000000000000000b5406cbeacdbd7e00c57e25a2446abfd00c12a0ca46b0c2f400c5001a78dac208200bf81e552f0d721b00c32d37ad5df10c300bd975affc4e5c2100c12a7fdf26cf81400bb4c1a652c2bab500bd9574b548b18f400b7090747e0adcea00b5abcfb75c9c02900ad32ff3f5bd4f17000000000000000000000000000000000000bdafc06aed37618000000000000000000000000000000000000bb4c7333f4466f7000000000000000000000000000000000000b5987968399a5aa00c78c8fbdab4f66700c13da56bdd4781e00c709c37879c269c00bf9d23d0b0d7db100c538944f00042bd00bdb88d97537902800c335c241e99e45000bb6ea66f9418db900bfa4bfe43f3781c00b738ec05f16042700b7bbf2c51f3245000ada8533713486e0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨776,93561,0xc3e771012c12b7f00bd92a1ca4e55c9300c346b20d3a0765e00bd06c4e6d3793d600c17f9290e7d43da00bb18da02a7aeebc00bf78081d20dd6a000b7ca8fbfeee514100bbea7a9b21eaa6c00b3616f53e52e6ac00b3fd8770e8e8eaf00a9dfe9989d41323⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨481,98263,0xb777ed3155721d700b78311503db683e00b78a628137fff3700b3ee3b66dde553500b51a1a8d136a18d00b52e0a0ac77084200ad7c44e56cd372a00af7827d7a6f4c6d00afe9cf9a887547400bfd2ec16b388f6c00bb40aa6e82ef74a00bf2a099ba5afdb100b98b96c1b0832e300bd4dd8cb372db3000b78f5eb28cca84900bb38bc1ffd7b1b500b53ab088d598a5500b7897075a55c10300b117af39d0c927c00afca53ab58a2ac400a76b2df3622b622⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨329,99138,0xb3edd03636b114500b3fac1bdea303390000000000000000000b1574dbb8f2009e00b182745881d98c80000000000000000000ab360852a94dcff00ad0fb4f6d275e9000bd3323eb5066e2600b79f752f7bd9b5400bb85529d5a843b600b5fdb11b36c11c500b9b3d7330bd10ac00b501e17f21a35f900b79f4796827b85400b19f1e62d8854f100b516975366dbd2900ad7347502b6610000ad3c675855804f500a3d1432fecbd80d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99287,0xb14c7bcc94e96fd000000000000000000000000000000000000adecdff705655c3000000000000000000000000000000000000a90e79bb3ad709400b994f4dd33729e600b50f8ba07f3bd6e00b900a09fd545ac400b34d7f6b3f3eaad00b7202b8056a2eab00b152f1c5f2e150400b513ce502937e8600af0ea8f376d6b3400b170a51b25ebd7600a9af5b5675cf3f400a99872b60d1f9aa00a1100a90bc36aff⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨456,99670,0xb70e466669654a400b1668fcaaa04eff00b554d56e9ab951400afb5c753238a93800b37b327a0b06ff600adb7056b539a6fe00b162dd3cef893eb00ab4e9a654e168d600adbfc3cffe8299300a5c8bea7021c32000a5e597cf753be07009d21b0345ac0589⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨328,100930,0xab03c1c30128d7c00ab0b86455f4060100ab10a04458fc2df00a745965236bc0d400a774e6f35c1525400a78fdc8fc842a2a8c9fcc1f8d90a76c400a1d2a5d613b9b5c00a33004a79c3828b00b36887eb0ae22e100add6a842d3962d300b1bfbbc13855ee400ad1a45e4eea2a7800afe6cd0202e21a500ab141a0886f849600adb7edd63b5aa1000a7a0f813972fd9400ab0628ee764f64f00a35b489ec246bec00a324cffdc1d23c30099b6bed0c700be7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨300,101923,0xa7501b0fa25264600a759136930de81e0000000000000000000a3bf6bb8734029d00a3f915fd67df75800000000000000000009d8760a7d9895fa009f5641e048d67d700afd3744c1271af400ab2d7f306e5742600af1fee75af22d5e00a967260bb30fc6f00ad385a7965264a900a75f513371986ed00ab1f20be2c08ac300a50fb4c0efd100c00a7710bd52bbaaf8009fd200f18c8deda009f9da27725920f90097252c798b571be⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨358,102084,0xa3bfd8d724dae85000000000000000000000000000000000000a140cd21d0390e00000000000000000000000000000000000009b5b3dac2a98b8700ad2fbe52a6cf82900a784b9a10cbb8cc00ab763c8accbeb0f00a5cfc995b2e723b00a997c64764aaed600a3c8b4a59ef5b3100a77a26cc6339ee100a160e1e9f05bd0000a3e9ca37eebb5ff009d12bffbbe4f839009d0fffa50ede5ac00935d98e24a9a118⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102319,0xa99055ff6f1e1dd00a3fb7471ed550a100a7ebc1c3814e4ae00a32dabca07d1c1d00a70a54f77a264ea00a12669723085e8300a3e5a6e1cd47a75009db5875bde2a2d700a12bc3cb8b94a04009927d166a1cf6770099476a1b47f7b16008f5dbd133636896⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103039,0x9d5fc1250e4aabb009d69ba73ef7b63d009d70626700844bb0099ba0a2791195270099f5b6a46bec8f0009b0bb960d3e4276009334c47d8268e26009544d27a631c97f00959a36fd0d4869b00a704bee6e35c28d00a1499682f7b443d00a53d4a7f2abe551009f835acf72e2fa200a3528f67652df06009d74cacfa1f062500a12cf242c9bc054009b16531132883e9009d644ee3321bbf80095d05feaaf7fe530095795ca3ba19b62008d09fc9096455aa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103313,0x99c9cff7cd97ac20099d58a694519862000000000000000000097335fd7b5f79790097588fe90b61de50000000000000000000910f591dfa2c0a10091e2a4d18f64dea00a34ad861ab67f26009da1bb79d9b645400a192639f8181d0e009beb7897a461663009fb02165b240faf0099dd92d4361b6b3009d8a58b311b8fb3009770e3434f61a1b0099fb36c289b99020093405ab5194c84600930dfac20f1fdd400896c934fa11607f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102775,0x9726101454aadd200000000000000000000000000000000000093a1c408fb970270000000000000000000000000000000000008d883a7b6d12420009f99c0ce5567451009b02d21effa3070009df4c50e2798a530099325cc65ed27a7009d0ee890780daaa00972bcf73f5bb0de0099f2e9612aa791a0093cb9efd4fcb01600973f42d5ef6fdf6008f5777452d04ffe008de854c741ee0e40081a2ca5dac31366⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102734,0x9beb83dc923bbfa00973629536376d48009b2bb8b308628be00956dd698a0aaa7b00994122e88bcf03400935f7dac50dcf3500971eee5537e2583008ff5a5a0a72eeeb00934bdd40932d52e0089ef0ce115514bd00872808089add721007b361dbc3252970⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104084,0x8f5b68834f0e91b008f6ba8dd8fec701008f74dc78787c5d4008b5cfa9b89a20e9008bb2701b9aceb14008bdc82cfb7f62b500814780af783c8a200857b6c9377fcbce008702b65364562f500991fd20cd790754009369419550835480097583ef4052d78600919fc85d78313bc009562bad789c0b0d008f7b2188394bfca00932656760a5c673008bf7173918dc901008f1ffa7b0f71ba800872b81310b5a492007f21553b37e12aa00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106102,0x8b6fb92fc44735f008b7ef590735305200000000000000000008773f306802f0e20087ca852dc03ced600000000000000000007bed60b7ad3551f0081874013f08865e00953db7ef7064769008f8b96f3fb21e8e0093742a0f335f106008dbcfb280c3fc860091762fc39f84baa008b89153597933fd008f323a991c736ae0087fff25530c978d008b3db0a3ce476c600833548d57e008e70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107434,0x87855657c63ef6200000000000000000000000000000000000083a6008580d822800000000000000000000000000000000000077fcc17a9084a2700915052848f98c9b008ba08d97ddd9507008f8514df2a1a8c60089ce87fdb545654008d8209f45ba6aea008791ee4b2c9850a008b3869796c2829c0083f85c4252847d800874133a9b152318007dd3bb12ddb493e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108548,0x8d5a13eac5acab20087aac258ce0e91c008b8b5764157d1b10085d2d3802c5a54200897fbdfe5a1e2c9008388871116946b2008728235063c028b007fb3e95697015e200830813530216fb00075301a595342add0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4186807659262333294869644929830118843522203738447348588363745332

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
