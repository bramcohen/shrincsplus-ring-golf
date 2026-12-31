import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K0N26

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,26,32⟩
def factors := Factors.ofNum 5492 10585 6209

private def p32 : Recipe := ⟨0,65537,0xd19f8c5054b48d300d14c704043c3a4300d39f8c5054b48d300d34c704043c3a4300d59f8c5054b48d300d54c704043c3a4300d79f8c5054b48d300d74c704043c3a4300d99f8c5054b48d300d94c704043c3a4300db9f8c5054b48d300d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨680,65538,0xd7d5ba90ebeb65100d7d733010c5069300d7d82a3ce093dd700d9042fd6710f82300d90a101f14aed4100d90d693de459c1f00d7245bdce0737ad00d78329631f0e94700d7b69db2ef4a9d500db379e6ebf1745c00d72c84f5a34299e00db8f79d2d9735f600d77faea588e30eb00dbf3481620f64d000d7d8d2ad2d3356000dd29e4cb3c4e74000d90f8923bd65bf800dd3bd7df40659ba00d7d61b436de54ca00db9ccf5dc77ed3700cf7bb8e756c69eb00d7d76fc1dbb6e0300d7d8e831fc1be4500d7d9df6dd05f58900d9053e37e91c9aa00d90b1e808cbbec700d90e779f5c66da400d726be493b77f5c00d7858bcf7a130f700d7b9001f4a4f18400d9b8102140fa92900d72d812ebde7f5800db1a51a7f7c896500d780ff7d093ca6b00db613f0acb810c900d7da87de1cfed1100dba5f6fd2faaa2500d91097853572d7d00dbbcfec21ba0b4600d7d87dafc8e9c7900db0c8f12777707900cf9e57d9a9c5ffd⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨835,65538,0xd7b93137aae6aef00d7bc0c50c6d56ec0000000000000000000d74c902cab00ef600d758f3e6996c0950000000000000000000d318fca5536693c00d3cc218aed4748e00dd074702fc1acf000d7dbe96381ad16a00dd0cd93df8d0a4e00d7e0c437b86206600dd034081299557200d7bdfffbdd6823d00dbc31605a0318cb00d760ec2125d2cd700db2972840d20aaf00d52795a889fd29500d39e9ede87b807b00cb44f032139c2990000000000000000000d7bce9c725dbdca00d7bfc7674c3f8b30000000000000000000d74fec8931bc96400d75c5b19b974f650000000000000000000d3213dbb108fde600d3d51ea5f9a9c7600db78f14499814c100d7df5e4e86054e300db81c300d80e78300d7e476182635a5a00db74ddfac0994fe00d7c1bccb35eaee900db4578ee2a9388b00d7645a34ef0e52a00d9ad17ec173034500d52c4dbf0e6341f00d31c1b389a4892a00cb1f58f719f87bd⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨404,72373,0xd5e0026242b97ff000000000000000000000000000000000000d513c4c2ab04dd9000000000000000000000000000000000000cf7713f46af30ea00dbb33cdfb1d92a600d7771432fb11fee00db7d6c34386c09f00d74250c7195d0b400db31d696fa8f33f00d5e40d5052719d000d9a77385eb127fe00d520ace8723422500d7987823fbc9f9c00d13b15d76fa39c100cf7fb5d368ce72c00c5bd3f4cff2b379000000000000000000000000000000000000d5e6b341ce2a51f000000000000000000000000000000000000d5180b46f98b6a6000000000000000000000000000000000000cf7c647fa791d7500db3a867b99f637000d77ba299337a1fc00db14ab00496d9d300d7467485c4357ce00d9bd3ba4717ed3900d5eac631565a35b00d935d8a0eb8191800d5250d33400146d00d72be56d7f455e500d13eef59d64e60b00cf0de2186d2d50400c5afe98685f8dc2⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨569,79873,0xd9541d1d55229c600d58a751a1dff1e200d90d48a72d0c02100d52ebcd636f3f2f00d77cfe8fa3afa6400d386c9bf6dc941000d5c50f06ee7aca500d17cd15b3093f1800d35de1aefd2c60000cd08b8cfdbd6b5d00c9b3def2a51551a00c149b11cd09deed⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨636,85810,0xcfe1fc4a55c4e6b00cfefd05f9a6aa2100cff8e5661537ab300cd4567b5f6923df00cd7b414fc56484100cd99f028ac0240532c3f4013f00c76d600c7a4cc49c2bf9e700c9245875adc330100d78745c98762ec500d33c2a3be8d671c00d71d1b4a535e3f500d1bdb4b56dc6af600d56b7d2cee26f0600cfff156c45684f300d378810655e414b00cdad689033ba3fa00cfd60ac05dbec6b00c9567f5d0a1acae00c5f09abec3d0dad00bd723d7f184b6fc00cfe34f1bd146d8900cff1233115ec94000cffa383790b99d000cd46be465ca349a00cd7c97e02b758fc00cd9b46b912134c032c5033668c3f385f00c7a7b9083a7aa4100c925ced4e9a0b2f00d71e1cd67d8796100d33cdc8fc66162d00d5a36432bd5589f00d1bebb7b34876b100d50cb4c7d48114000d100341ee07520900d31911680328e6f00cdaebf2099cb4b400cf66b9bd722f8ae00c957f5bc45f84da00c573ef6c4d724f400bd75f4ca700bf20⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨711,90189,0xcd22b3d890c0a6f00cd2ae9c4ffcf5050000000000000000000c983de5a092fced00c9c1e0e1c3d3acb0000000000000000000c165c49955bdaa700c3ef5de2f2bd42900d50ba78a5b97fbc00cfa8075f59708e100d372a5f999016f500cf1b39fbd5671ad00d1bec49ebd9664300cd309f7083bc0ea00cfbb2affc9f510300c9eb3383204ff1800cd1ceb37049e9e900c57bcdc8c487b3400c31c93452c3485200b997c70c459f98e0000000000000000000cd245b6fd71c76000cd2c95472c4bb420000000000000000000c986d3da573253600c9c4f1d8bb6484c0000000000000000000c1721b3bd7abd5100c3f560153341b9300d388d060240641400cfaa087b946682400d311a8feeb7da0200cf1ca2a6282777c00d14b5dc8face0f000cd324d9df4e98b800cf4b569bd7789e100c9ee55e77fddd7c00cbafc5332f015ed00c57f157472d0e0f00c1ad05816fffeee00b99bab6f87ec4a6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨756,92658,0xc957d5250117130000000000000000000000000000000000000c5dde73f9a44a4a000000000000000000000000000000000000bf16d7552d3f63300d14b4b9ed79644400cd038a1feea854300cfbeb7af1a458f300cb5159591ea8dbc00cf05c81a383b05800c95fac982ae182100cbfa1582fa7e75000c70f13e3433edec00c93b61aebc905fb00c14ed23d313ae8600bf32887078d79ce00b5663f66f4351f8000000000000000000000000000000000000c95ae078a52785b000000000000000000000000000000000000c5e336f636ae39e000000000000000000000000000000000000bf205e956117a5800cfe72588f17ca5900cd057fecd3abfa000cf4a78905dd2d6400cb54079f51b796900cd84f6bd48c078e00c962c026a61f5e200cb7ac50391b13b600c711d8df142ce2f00c7ddd1d73ac864a00c154138630dbe9a00bdd0e9b4ed9bc8800b56c2e42314780a⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨822,94269,0xcd1daed92eb19a000c9311c41954e79000cb7c5a4e60bae0400c784693863f0f2900c9b3ab87352359c00c586c2f7f80b7de00c7950a1a427900200c312eebbb9d214b00c3c9ef8d6b80a2d00bbb22d8b1309bec00b9a56183c3a303400afcf2e0d45cc1ea⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨626,96189,0xc171f550d2598aa00c17fc928adc260d00c188de06d34d03a00bd81c09ae09b90c00bdcf81b77ceca1900bdfbcf60bc16bd832b3f07b9d8b25ad100b769af2706af4d200b7f01647d725aae00c9b61841752073e00c551e68d315247500c91a96f5b4fd36400c3a149e3be22d5600c7353fc28459e0300c18f0df188f5f5e00c509ba2208964d000bf0bf631d55677100bff23816335a06c00b9212bdd5df71fc00b5c4115e90cf9a500ad2caacf443c4dc00c1776ae4af5a66400c1853ebc8ac33c500c18e539ab04ddf300bd8aa6cf20850bc00bdd867ebbcd61c800bf025aca7e001c432b51f7926e6b943b00b77618cd89000f200b7fc7fee59766ce00cd138c198baf3d500c555c25f39ac8d900cb637ab5c55426300c3a644767eac4a100c98503dca88d2ec00c194838565f6d1700c74e446c9fdd51a00bf10694bf54b34700c3395d0ed6a46ba00b92760b09f1f80d00b91c55fcbe8cd3400ad3a36836822803⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨832,97932,0xbd785c007fa0a9800bd86308ef3895930000000000000000000b9920cfbbf0151f00b9e4d83b86d25610000000000000000000b15f66776dfd94600b3b52f96f42c6df00c5cbf5c191afa8b00c16014a6ef4174500c5236b9eb89e19200bfaab70887872c100c3396bf778e449400bd8fd7ffb49ba2f00c10dd3aeb2f4b6800bb0e1dbc601ea1800bd19cc3fabc7f5000b548814e4ebc06000b1ff0885489e57e00a959210a40cf29f0000000000000000000bd8457d279906f600bd924cb28f7e1900000000000000000000b9a58c0051e8bfa00b9f90de525c3d9c0000000000000000032b1dc9856f9c078300b3d9cd8719b6bd300c9214cbe93a5bfd00c168c1f5ecf39c300c76e9679012ca0700bfb5f44d3341ea600c58a4398a5caeb400bd9c0a2815db50800c3536cb05a8d65500bb1872845bcdd8c00bf627bb6780ee0800b55bfbc860781d800b5416c57f4c0b7c00a99d5b57274e83b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨976,98658,0xb988de835533fee000000000000000000000000000000000000b5d05211a40c46e000000000000000000000000000000000000af0d9eb1a4a242000c1d520fec46f31700bd65f76766b138e00c1277becce848c500bbafb1261c9dea100bf3d2d06f83bf6e00b9944aecf63d06d00bd13a8c82b9c34300b7101ba66d1414a00b92c8823338feba00b12ae276599ac4600af13efa450aa21200a53acaaca0cb03c000000000000000000000000000000000000b99d74c06eda52c000000000000000000000000000000000000b5f353e9db8bfb0000000000000000000000000000000000000af69ec5eb078d0200c5271114bd84fff00bd748bfd66de5f100c373b31bbb292ca00bbc2ba4b595b05a00c18efc8c2c732e600b9a91e55f9e07ab00bf5ac2e90d1bd6900b7225d178a0581a00bb7a0ca087f4a2f00b15047a3a0de17700b15b1c0c2a9883000a594e40610e592d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1238,98884,0xc12a82ae90e11e700b97fd9b61183bd900bf771a51af4946f00b7d032df1fceb1100bd90cd8431beef000b5b445e66026c3200bb5733deec9426900b31d8ebc058afdf00b76342bca43533100ad0fbdd382ac91f00ad3a10f441b3ca500a14a28e0a80642d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨729,123316,0xb3b0cffba73089000b3c36b54a59ac9400b3cfa3c2d9a652f00af6ac4b2408b83000afb35cdefa5d42800afdcb9e155f8b9632a59ef45f66c7ff200a92b10daa9393fc00a99bdae016c918200bf2dfbb13aaa76c00b950e33009b1cb500bd3007b856e6e3a00b7431f32591b33e00bb00d5ad92463a400b3d7f723ce66a5700b758ce45604b85300aff6f949277102900b30e57732df320700a9e0e20441eb82400a7a5687e1017031009d855598dc78776⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨282,120005,0xafa42527d80746000afb5408f9280a800000000000000000000ab7a3cb2d3d702900abc7bf114fc3cde0000000000000000000a312ec629ab239e00a55e66e73158d6b00bb0d6b5a3da0f3d00b52b04c8afbd39100b916bb477b73d2c00b3274d2302d367000b5e80f6b5c1c13b00afc137fe67f9d5800b35ae20573ec20000abfb97683a21fbe00af34f2b07d1a86200a70b0498eeccf6400a3bab44fb6b5c900099a65aad68e121b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,117929,0xabaf9a066e25cf5000000000000000000000000000000000000a7b2104a64721b10000000000000000000000000000000000009f94ea93b2eb67800b5fa339e38afe1100b1192a2bead32b400b50af13a609ba3a00af1bce77ca8b0b100b1dff90a1a914f200abbd044380fa23f00af6057bde45e1f600a7fcf415e534cfb00ab4781f338f8a2200a1d4a05fd867f1d009fd1eeaa821d977009571d6b780539cb⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨352,116882,0xb1f1a9a38bdffdb00ad1368ca323286500b1089bf04d4c13c00ab184f1f1514abf00addea0ea942d75900a7b86e0a7dc243f00ab5b8e2bc1716ee00a3da7c466aad7be00a72f128423da1fa009d2821bcae1ad85009b9d8bf531523be008fcc2eb8f18f45c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨306,117514,0xa383b8c68b9fb6e00a3934e8e178088800a39d8aed9750c35009f43cb951cff135009f86e3f390c9a93009fad1ecfe76b66532953a396c9b25aa00097e3bfa454671be00994d8b430a2614000adf25a9e3e9a8b900a910dba844c904000ad0679ef544e1a200a71222d9579ed2000a9d0ab757caba1400a3a4842bb2ae25d00a7417f18837a2e0009fc56133f6a22f800a1e5bbf47f256b7009985a587f141ab9009743b659fdca4b8008d304a8339d8df6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨246,118496,0x9f7c0da6e804f3c009f8af70385d8ab400000000000000000009b48a2575de7032009b8f59ba65e9b1b000000000000000000091c088b1cff24cd00951ed17b1dcc2aa00a9e9f936ca850a800a5095e69578afd000a90032408d119a900a308ded710cd25300a5c459fbe8ba2e9009f95629337c4c7600a33ef124df81cda009bbeaefa4fb4764009f0edba004d5afe0095b3d7b0300f70200937864218cb50e2008957e0d687e3119⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨274,118743,0x9b82fdca6143db8000000000000000000000000000000000000977434ee62412470000000000000000000000000000000000008f511b128b3403d00a5e10d9805657fc00a102c8ef03b7fdc00a3f6eeed2ac5fb8009f02a6156051d3c00a1be4f5d72781a0009b8ee70f9744280009f3fbb00e8ad6200097b7b238110e411009b1cd7620d321b0009182c8a87a50bed008f931258b0eaf7e0085342e88125ed0b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨301,118858,0xa1dd78d6b772a99009bfe2df4a4515a1009ff2a18336400ab0099fd56ccdfbce3e009db94cb183e562c009786665dd4209f0009b37b9fa4450e45009395c8b8d23ab75009707847e4345cbe008bf2c95f6fdd1bd008b6be75674a924f007f8cd757bd47621⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨236,119894,0x9354e9d4b928558009362ba65b6a712f00936bcd1cea97bda008f16c56b4354d41008f5026cc73ed14e008f70d89b54d74f03285160082025642900879e2ade2d70a5b00891c49023ab8e52009ddb8bb2e38dc030097f6a794f57b423009beaad68c3b5c010095ee484d3ae871e0099a891f08c36442009371fb90458de2b00971eb7719118a2d008f8597c9702f08e0091a94940796ce8500894b887b1f99aa90087269390395d4cf007d1160f7151c79e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨184,120812,0x8f4de7562715632008f5b0eb2a877b6500000000000000000008b1cf3996aa8b3c008b5993eb576ba620000000000000000032819452bf76488d10083f2273c97326d70099cf2a1db7486a30093e5383ec62dcea0097db12d6e099aa50091dae5afbe9f5fa00959b331eaaa31dd008f64401637848ac00931c93b9545978b008b8226e71b126a4008ddd146ef3b1b7b00857737e7f6dd10600835c81994f3d940007938be052ddf2b6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨217,120803,0x8b54ee119dd1caa000000000000000000000000000000000000874503d331cfd3c0000000000000000000000000000000000007f31f20656775550095c39d6cf9547bf008fd70f1a183111a0093d0408e26b85aa008dcef7072c672620091954b786f9e9b7008b5f6a724db1439008f1e331f1f2aa8e00877f09b36992e900089f980d145f9b2700815301f0bc5f446007f7758a3c1d944600751bada0f5131fe⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120647,0x91bebc51985c5ff008bcfd21c50598ff008fcbd3544a37c3f0089c887dab322721008d918a6faa7b5b8008759a61513ae4cd008b189c0c47e69cc008365322f3b691710085d8e4cf41a052e007bc5c9328abaf48007b4ae9296bb3b72006f76ec528749e1f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121221,0x832d2e47a343b1b008338e3f17a65fd3008340b46ee2f9340007deef5462a4b6fa007f283246cf87f8e007f43bcc08ea2f010073742401baed1ba0077627d048f7dfa70077e57b2058baa66008db47b92c592ff00087c389c9375d1ef008bbcfbde5df3feb0085b6b8439378e0000897d2a6cfef119d008345e1385f407da0085fe7f652f327de007f550ba21edc9ab008179d6adcc73e4500791c47fd83696c800751e3953f18598800655468ecc8ef019⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121776,0x7f1c4c1e5eb909d007f27911eda1a137000000000000000000079d8d82b68e7cb8007b207e5f30073bc00000000000000000006f19ae0cf06e1a30073617e20e3bc6ad008998b0c8d0328b80083a5627f864048700879f1042b7a6f0f008198442ad6a3e54008563cd753cd97c7007f2f579e114bb0b0081e637b6dfcc9bc007b42c6f2f87b594007d8b6f2823553a800751cf671de7b67a006b3040eda99b6d4005badf9ec158252d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121717,0x7b140766e8a03d000000000000000000000000000000000000075ee8e732fb17fc0000000000000000000000000000000000006b155e63d6d6edf00857d516cf6f0f69007f893b82e2ce75f008383d6f4233efb4007d7de9b798f5d9d00814ddc5c332f396007b1cc52046dd452007dcbc6e891ddaaf00772896a6854663d00797ba7a1757890d006f9b13a7a36add8005fd7b7cb64fa03700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121857,0x8163e096cc1f883007b6ed05315ef7d3007f68f0418c0b582007962b6f5ecba6c9007d33b5a557df57f00770396e8772dc32007999d7d8842abbb0071e501752b9b7f700752c06ca129a2920067425a59c108b070000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123466,0x71823a963726eb900719a3bbeee9deac0071a7d327a2155dd006bc7a392228fede006d36718964551aa006d5f1ef0bf55a98005d8e500fd0cb95d0061e7139f432e53600634d65c0d571c9a007d456e01e78fa5400774d84581034e99007b43a09c633a21000753a39c3d085fca0079080271b7adee40071b115f419aca6400753f0cd23ac82ea006d78d1a09225268006f45cea3370c64400638285894f66fde0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125970,0x6d3a0bd8fdbb8bb006d4d3cf6a50569500000000000000000006746514f8ebffaf0067db63adab5607f0000000000000000000592c06aac9352f9005df6421aefa6ec9007919870b90a92a800731dfbf6a0667b7007711b4a1a2a086d007106847760bed7c0073b10e7bfe669ff006d59ef2f1ae2f53006ffd3fb79891c7600691b8f53da7c3c6006b156661be0223a005f8e91abacc87a30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,128147,0x67fd47087303b90000000000000000000000000000000000000631764d17eb1d30000000000000000000000000000000000000553560a2b7e6f7d0073d087fa4f25587006dd44d418a7597b0071bb515d3810099006ba4fb92661bc2f006f56521a568fa6700690bd97dd29cfeb006b894d4e68f61d80063949d9134eb7470065c66db4f2d34e1005b2c381623a823f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130119,0x6f7062212d92ad4006970d5d922380fc006d59700ec77bd9e006744c8defe29b14006b03a10eb6cb16300638c298ce35314e00671d739bccd0a89005def8bc1a696295006143e4b261cb216005171da8aa8b4f030000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling25 : ℕ := 159651671582368422323259563216572580454492803441092411309968
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 178353638171389920746355467123682875191246370874102580529588
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

#print axioms bound25
end Fast.ShareR32K0N26
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
