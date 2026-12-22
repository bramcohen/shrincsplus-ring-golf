import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,27⟩
def factors := Factors.ofNum 4272 5185 4438

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨51,65538,0xd5d1ae718d718e700d5d26cd501dda800000000000000000000d72d4bef456e3a300d72fdffb4a64f350000000000000000000d74ed639434c00200d762a60ec01243300d90f4017d4c92b700d5079849675faa500d96a0e5014dd7b200d55ffaf5482dbcb00d9e2bee6aad7e2f00d5d2ee8adf13cb200db40fa682d2db1100d73182d2e002c7700dba2ec88119f86000d76ec60fec2bd3500dbbf1367dbd5d7000d1ee5d9ad51c0800000000000000000000d722344379bf11200d722acc45c871ca0000000000000000000d7773edc1c5766d00d77a8264935ff890000000000000000000d79f842b7156b2c00d7b89872a0996c000d5769da9c70a44b00d548bccc937231600d5f3fb1d1acc58800d5b6dcaa840cc2000d74d2e476db1afe00d722fedd803248a00d7ba78a46a2579000d77c94979a3512e00d91ed61e63fe50200d7c7f1b61c7c88000d91e7cf8330cc2400d30baf9146bfeaf⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨65,65538,0xd7339d9f0650400000000000000000000000000000000000000d713b507cc2631c000000000000000000000000000000000000d50fab4465ea5a500db3142ab397675f00d7189e46c941c8700db4be4bc134c0eb00d72f24b3dd4ad8200db5afad5d007d5400d73491d9d05aa1700db50b22ac451b5700d718007d577c9eb00db099d98befcf2a00d53a67cf57f1f6400d7278e091cbe77900cf5c85730d7b359000000000000000000000000000000000000d77f5ac56e457de000000000000000000000000000000000000d75727c1128991c000000000000000000000000000000000000d54ea1d59e8f8b300d7aaa75b236afc900d75dfb6c4b216e100d7d0800d3df316800d779fd6cd8d026200d7e65c81350c07400d7808fef19a741e00d7d90f9ff02722a00d75c97868e3ba9100d77483798206d0900d584bb2141904d000d38a72790b91ebc00cfa37650a3f8902⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,68927,0xd7c393d69c1ab4c00d75ff3eea6fa63d00d7a40750099a78700d74197ba4bb0df900d76c60e485e6fee00d708593e45b889500d71ad01b369554100d56d3740cdacb4400d5508c4d92faf5300d3289517c195abf00cffc27cba4debc100cb615d567495b5c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨341,75989,0xd3fc57d07d780ae00d502d94079d777100d505eba2324612200d3035bf21be76a500d31d2e59c3f911500d32be4de8284aa900cbcb86417c66ec200cf1c094c13efdc700cf77d87281a2db100db0b2bdbaa49cb500d5c3f3266f920b700d9bdf7ad80f9bb400d5718d67770eff700d954a11fd7766d200d5080363e2c574100d7c682cec63722c00d3353af77ecb20000d5bd0a5eb1a3bfb00cfb008921db994800cf8432948e1207b00c70487cb720d88900d3f9099c3efda0000d50132265a9a41900d50444881308dcc00d3012f6dd1fc7f200d31b01d57a0e26100d329b85a3899bf500cbbac7ecabef06f00cf17d9b6dfd1e3300cf73a8dd4d84e1a00d77b8efa27ae29b00d5c1561d7bbb78500d73dfe5191e056400d56f620f185a90b00d5e7398374a6c5500d5065c49c3883eb00d54690f56e31a0800d3330e7334e034e00d340f89ed3375fb00cfabd8fce99b9b400cd05c2b9a65b60900c5edb816814bb12⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨491,81016,0xd1b22dab72985a800d1b9d722430fefc0000000000000000000cf9aa214b41290700cfc0a6b668ab9d20000000000000000000c9726ad17161c9800cb7b8f811b2d91400d90eb68a9f3a2af00d3bf2e3687bd49f00d7a6eb5ff9f8b9300d35525ae7cde75400d72b77e34826e0700d1bf2384c109af500d56fbce610ccac500cfd9b8f41b6a21e00d3445eaa4ed280800cd0c585591e1f9900cb6fff58f7d19ac00c3428cfb9ddd75b0000000000000000000d1abbdc0706106c00d1b35d6e7f4b2cf0000000000000000000cf924f153d8377a00cfb8271931da3040000000000000000000c953d3cdc5d6cf000cb6af9ee722947700d5824b16c947c8500d3b9b00b81ad01a00d52f08720231a7700d350bce4550c96000d3ae6e2a7da7d3400d1b8a326840b96500d3098833efa74c200cfd11d070f3027000cfd66d6bd77bc8d00cd03a88bdc103bf00c9020c918ca28b800c30b5e53f6a427f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,84569,0xcf4e384d4e6d6c2000000000000000000000000000000000000cd2db26f1cfc5cd000000000000000000000000000000000000c7402e62127e84e00d5d3f36f55563b700d17c4743deed50800d55d6c8df6cde5700d114760d098c53700d3d3f6c974ea24900cf532977149ca9c00d30b7b2eadc58fa00cd45ca26f5ffcd100cfa5942502fdb6600c91f304f67f707c00c7c6c931921909200bf4da9741c4a0d8000000000000000000000000000000000000cf4538d101a4a15000000000000000000000000000000000000cd2267d708abaf1000000000000000000000000000000000000c71ad1a05f5cb3500d34edab60935cb700d17455311dc9b1400d1f673d8137758900d10e2c796fe708000d1519346c1274dc00cf4a1b0e0dd939900cf8411538ce64c600cd3a39562b6590800cd33ae624b9316a00c90a56accedfb9b00c540f7a2cd8ae8e00bf0bb1e75c2a4a5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨434,87631,0xd102b8acbf07bbd00cf17a1a160616c700cf75de1cee46f3400cd84469523586e500cddd532a4b8ec2700cbbb3a5f8bce20700cbfe47c802ad9a400c9774b29791772300c964b8741f680e100c3c759c8062bdad00c17136f945f2c8c00b9bfd668a4125fc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨296,90713,0xc7fc85ca15cc85000c9061a7561d085900c90b40f811f073d00c54452ccfa259fb00c579646cf7b740800c597a154546b1ed7cbd71458ce3beece00bfaf65d9a854ce400c11e2d6cfd80b8800cfe328ec13399cf00cb7dac0cd14bfa200cf4caa91d78685c00c9fad2fdfd18ebf00cd8dd84648af5e200c90ec342eae481b00cb81ffddbdeebb400c5aad16deaa6e1a00c7c7387714a693d00c1494f9617149cc00bf904283231dd5900b74b4694386957300c7fdc7b0719623500c906bb688fb554b00c90be1eb3fd542f00c54578ea0d05f5b00c57a8a8a0a9796600c598c771674b74d7cbd780c467875a2500bfb1a17de495abe00c11f4b3f1ba127500cf36fb657a01b4d00cb7e77f2dcf954e00cdaee4641c9627700c9fbe58a1395ed100cd02fe6e691404200c90f643618c950e00c9fbc308cac505f00c5abf78afd8737900c73284a881e8c2900c14a6d6835350ba00bf0aa9740a4a8b200b74e8bdf1a2c8b2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨373,93063,0xc531dcb475c909a00c53abbca484844d0000000000000000000c197056932333fc00c1d46c5798fea350000000000000000000bb43df8f355fdc400bd2bb548a9b87fa00cd30a15e199e3f600c7dc48d1acd5f8600cb991d284bf234300c7342b8950e408b00c9ddc2156fe8c5100c540e8afcddac5200c7ce0113f8c5d5c00c1fd54e7fa16f2a00c528fb7e4e62c6b00bda3e37a8aee28800bd21cbe88d84e6a00b3cc1a68716e92e0000000000000000000c539891471fd0d800c5426be31686e7f0000000000000000000c1a488b204c5ea500c1e20734b3b69bd0000000000000000000bb56790019329fd00bd3a1579e5f154200cf592051a3f610b00c7e6bddec70361700cdcf7fd08f4abec00c73affafaa2deb400cd0ea2652cb897500c5489b51c28d6dd00cb05b5d45437f1100c3057f5dbea083200c750762cf0be58400bdb2798d004845e00bf48520bcf94f9700b3c6a3f48460e3f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨810,93961,0xc1779f42cea2c1c000000000000000000000000000000000000bf10498bb9857bd000000000000000000000000000000000000b912ee621b5f6f700c970bb07b11c0c300c51f1a3d9c4410500c7eb66e2600d12800c371185dafcf3e400c71dfe256b368ea00c17ff70d35d814c00c5167a6207ae57700bf30aeabb5b865800c16e836b06d90e800b9cce6ed850efec00b9631e88fbe754000afddb2019520765000000000000000000000000000000000000c18b39597ae422b000000000000000000000000000000000000bf234a187366ce7000000000000000000000000000000000000b93d0a4e62a10cf00cba1bf648edf4eb00c52ba8a195d254b00cb165cf3d3f0e7c00c381f74d9f6cea200c94402d6549f27300c193b1912ffe42800c73b7f56dfc3bc700bf440fad6b177ae00c39f3c53591a19400b9fe7dcd3ac478d00bb9253b021a3ec700b1379d401dd23b9⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨902,94207,0xc7f4624edd9cab600c16fcd2562c80fe00c74c860108da69e00bfd9c584288a70300c581525414e6dc000bdeee388111418000c37257b5292b66200bb840a1dd1da7ea00bfd2facdebcf57f00b711757f390e5ab00b7ae160535e3cdb00ad4d8b1e57aff14⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨530,99532,0xbb3e8bbbd1260b300bb487ad5c0e8ac200bb4f011238d28f500b78e92ce00e5f1100b7ca42eeecf8dfd00b7ec455795057047cb11a6a29184d62d00b31b904aefe0f9b00b373da271dfbbfb00c3a0cea6233e64e00bf1ce9029fca6c800c30615b11dd1ba000bd598ab974e3c7700c11f4ddf41d991d00bb5372fdee6f8a800bf04f5be323b81500b900ed0ef85372700bb372b737442cd800b3a9e2ade50071000b34932b7b16c3de00a9eb87dae5ca87c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100445,0xb7904b88aa6cdb300b79b737bdc69a180000000000000000000b5097ddc1f56b6600b52d60724ecd1fc0000000000000000000adb589edf4fc6ef00af8c0ba6575499a00c10639cb866d48600bb6096633bb5e2a00bf4769b0706329100b9a94e21c9206ae00bd66ea6ff156deb00b7a337d04cd1a5900bb4c6dc856ecca100b5453dec290b12900b7aae6114dc11ca00b1128e8cacef81100afaf9b9f38ad10a00a72dc55789d9ed6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100538,0xb502df02209987c000000000000000000000000000000000000b170a0aca6b6c22000000000000000000000000000000000000ab71aa91529c91900bd4a5fb5f7be21200b7b8a0f9a6ea36800bb9ccdb0a92c88400b70a5425ba3c24100b9c6a7b3a8dc04800b5083d818aa74c200b7a843d4263936100b197e5d18cd904c00b510e43dcf0086500ad31761d7200be400ad08cb2c0d231a200a3515889a4154db⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,100820,0xb9a6426e3731b9100b516bfc7951856f00b906ca33ca29a2c00b34f6c5ad1a66ac00b71f2d4878fca9d00b148dc303bed05600b5064837568a3e800ade3b640a4ea1fe00b13dde97fd8579c00a9301923f49fc6b00a92cdf062878cac009f516185037338d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,102039,0xad74812c84e147200ad8024431339c7a00ad87c8d785044c100a9bed332ab617bf00ab019cc8578d9aa00ab15195de490fc87ca31f4a1408ae6eb00a52ae0e9e07cbcf00a58903aa909602200b70e41bc4a5464d00b15f37ea8f4b99000b54b631dd61cba200af9f4af9239d7fb00b361d382ad13d0a00ad8cfdd8bcaaa6400b1377be3e3fac1900ab2176f1833ccae00ad619939f32fcd400a5c2a04db0b2ddc00a5625f511436358009bf1b1b2a879fa7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨286,103034,0xa9ce80445bd5f3300a9db8df9d2b632b0000000000000000000a7266001c038b2900a74f199c4c0b04d00000000000000000009fdc6f46b041e2700a1a72955f76fe5900b3501afc1570b4200adafcd883febc0400b198d584b25d67f00abfb0c8bb2d307e00afb384b960d243b00a9e4a48d35c9c4f00ad863dac8a60c7d00a76a3230997cc1100a9e0c64141f946e00a324db6214420bc00a1e28359b92f6cc00994285608acf2b4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,103189,0xa72829266cc346b000000000000000000000000000000000000a397b996d6440260000000000000000000000000000000000009d9635b2b16eb0400afa2c292659ca6d00ab0af9ca901475100adfd86036bf57ba00a93a114cbfcc8aa00ad10b8bb1632a9500a72e65937972d3800a9edbc420521a9900a3c3f072ce6c17500a733acc77cfff8f009f49e45a6b70ec6009f2aea4ee09951400956fbc9f307692a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103389,0xad08a6455fb109300a74e5c9fbc001b500ab412c06666505200a58828805289d4000a955f41ed706b3e00a3765c7cdce2dd400a73051f2dbaaf3d00a10c4aad8fc4b5d00a368a4d8d0fd5eb009b5006efe1659cf009b57ec782d9e58500915a8ad66e0e9e4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104107,0x9fac079481a0d1f009fb8b64142a27e1009fc12cec27759e9009d0204842777651009d269c06c996cef009d3b4bac74e5fb9009543723d7ea38ae0097635413040eb320097c453fac4ab6e000a94ae7063148e2f00a3a0e6db35dd45b00a78dcbcfc21ce1000a1e33fe130953f600a5a10c68413e14c009fc6c7c1f190c3500a3696372a1530f7009d484bbafcad8f6009f98af4dac01da9009900ecc02ca1e77009778e3178b9b6ea008f01ac6f1e29f6a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104387,0x9d0b830f4ea8939009d12c0dbec553d700000000000000000009958844f09fe4530099852116b51c18f00000000000000000009312312d0ab25ec0093fe4fe89dac1a600a59308fc6cd524a009ffb35d2ef13ed600a3e4453b61900a9009f264b368cad3cc00a1ff152424e41dc009d17b7cd9e24af9009fc72af6e840a190099a2564a267e185009d1948d81e341b5009557b2090ee406600950602941123918008b57139a8514d47⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103833,0x994c2bf77720c2500000000000000000000000000000000000095c6fd482c5938a0000000000000000000000000000000000008f8265fdaa3dc7e00a1e103141fd2e56009d2edb9a82c230f00a12279fe1584f35009b61c0ad19b7fcf009f35203a816c6340099530b740eff274009d16520003a23fd0095f80a44d47194f009957e2fca9f05ab0091633bcca2e1132008fc531af9b27f230083516614ebe84c1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103726,0x9f17af4e44bca2300995ff044948984a009d515a9efcf7be1009799ffde87c7143009b63f4aecf1ff740095825fcacad6c5d0099375eb6e8281d300930b36184f6afe700955bb49c85e282e008be19db568cc0900087ded2f2e40dbc4007bc532d89c9cb72⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105015,0x9172e8f0e26d305009184c62eb9324dc00918ee39114815ee008d66c7fec2df491008dc1d2e28c9ef71008deea54dc59ad420083395c9aaf9e7da00876fd073f1f9d330087f611d31de1c08009b3e5874d99139500958e802b1bcdb77009978e47e5349b410093c55cf56daeede00977ebcf4d3e72bc009195c7ebab9f264009536daada7a9d4b008f057b24f8960ee0091234ae8041d049008922b863703c6eb007fa6458856e425100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106986,0x8d7f1eb820326f7008d8f94d80095e1e00000000000000000008974b6f366398460089cfdad6625053300000000000000000007dd8131ec7d355500837b47513e922ee0097565e96486c1820091a93bab0c573de00958d3a7d40da4b3008fd92014813baad009389e37265d5af8008d9a83b85d46b3800913bfb7a228b548008b040ae85576a55008d3cadfa636557400852c1b3a32f87d70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108274,0x898d5319141e57d00000000000000000000000000000000000085a14bac87298c900000000000000000000000000000000000079e6c9e6501e61f009361b9c2b959c1d008db51c62fe7b90f00919594d9e04057d008be06faca563285008f8d52427fa43d200899aadcfaa4c9bf008d3c118e44442090085f701158d9dbae00893d266e5324c64007fc56b390c434c40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109299,0x8f6416423a29d0c0089b64344141cc06008d93a47846fab3e0087db3a09bbdb233008b83a523eb5128900858a216588a069e0089272471b8637db0081ac6f4a039ec030085033921b80d17f007722f8eb47f399c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6480205179625879860129688093617816426014265728790149747125967828

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
