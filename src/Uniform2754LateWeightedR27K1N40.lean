import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,27⟩
def factors := Factors.ofNum 5109 9152 5740

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d51f6ed0d9a1c7600d51f6ed0d9a1c7600d51f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨396,65538,0xd5c4c3d0b6c9c0900d5c582342b35da20000000000000000000d72447e630530f700d726dbf23549c890000000000000000000d7411d13726357800d754ece8ef299a800d907d8ce9a9119900d50073a2159100e00d9602a24f9538c300d5566d7a496675100d9d561a32e0815300d5c603ea086bfd500db37ab2df195e8500d7287ec9cae79cb00db94d36371a2d9e00d7610cea1b432ab00dba5541026c9a7f00d123e75a4fb9e750000000000000000000d7f4e137ac0e6a100d7f5b5eac81f2eb0000000000000000000d94325d35c9f38a00d9460738ca2adb80000000000000000000d9621cbf5d65e2400d9783eefdecb61300d7419756d7e682300d71bdfcb56641e700d7ad337096c82f000d77af2cd24cf43100d91de7468fff33900d7f646d3f541a9f00d97b27bc9d628f400d947db25a3512e800d9e91c3e4e3137900d985cab12e0ff0300d9da4c54ca6d59f00d313704ff010993⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨513,65538,0xd71d70bad985914000000000000000000000000000000000000d5f4d0955e482c6000000000000000000000000000000000000d3b18136880071d00db1f06ab66570e600d707b940ffb8a0000db36f8512df6dff00d71bbe4cf392e1b00db42e685aece52100d71e5e72959538300db34c47f1986c7500d5fd2ccb0756ffe00d9d1d2c2a6363c500d5023204f39043600d541075950968c800cd2e43d57f83508000000000000000000000000000000000000d93bbdec32d145b000000000000000000000000000000000000d914b6d79d022bc000000000000000000000000000000000000d5daf4ac25a876f00d96219e15a782cc00d923edd071920f700d98031cfe27eade00d93a032bbab109200d98f9c61798dc0000d93cc77f76eac2300d97f27ce24eda7a00d9196259967173e00d920ae9a88ab1ee00d71bc70a24f727300d3792a86af7a5e000cf435058c99cf66⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,69537,0xd96768666e3853400d917c4c5fef560400d94a4f0b90e18d700d7f8194dc27e8ba00d918cb4a6ee5c5100d793a72cbd65f5300d7a3c5cbc4bca9700d707c630191054b00d5c8b49ca0794a700d3653626dbbe50200cf82194d4e9765200c9b552af13e3197⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨328,77332,0xd55dbbef9e40a5200d564e03f8d1e26b00d56991080be071d00d3445909009e2c600d369a5a863b269b00d37ee655295a1c74ecb99e394b96f31100cf2dfe7b3e9f71a00cf9c924906621c900db8d0da237e2e6100d74dca25e8bf23e00db4449ee49758f900d70a4bedfb6fca800d9df37a9a7bdacd00d56cc31df1e779f00d92eeec72cb381800d38c62ca33e23f700d70ac129c382d2800cfe03ee59424aed00cf0d62c72d591e500c58f806ebf308fa00d55e485ef39d15500d5656caee27a96d00d56a1d77613ce2000d345086f7f807df00d36a550ee294bb400d37f95bba83c6de4ecba19ac0673834d00cf2f2a021eab8db00cf9dbdcfe66e38a00d9f26e1a015deae00d74e3db559e5a8e00d998da4972d150500d70aaa8f61a3e0200d92f32bd2d8573600d56d4f8d4743e9f00d7819e5a32501f800d38d1230b2c490f00d556249bfa3304300cfe16a6c7430cae00cd46f9878a2405400c59424f3b8d4a30⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨530,82832,0xd30ea0f66c982e100d31408e9a1381f70000000000000000000cfd4a76e60eb0b800d103c4f06b86dce0000000000000000000c93d8612cea798000cb78f0fdd77e8c100d970693280043e200d52dc861334f6bf00d91851fa1d0cfdc00d3bf23fc16ee3fd00d77e8b5550cedc900d317c71923d6fb400d5bdcc36d8c753100d11498f80f761cc00d369b70c1dc8c5500cd1750df5806d0d00cb2203ffb07b92d00c1c99068c62e7b40000000000000000000d30f73659e03a1b00d314dcf8823ee950000000000000000000cfd63b80361103f00d1049601437d7c30000000000000000000c93ea310a3c4a5100cb7a444eb8c11ae00d7d0b086c07822000d52ea1f1167fe0900d76344d862cf2e000d3c06c826480b9f00d5e67dfad1af13800d3189c43391b42100d51d0cf03be6abf00d1156e7f12c57e000d1d17ee369a9f9800cd1816c31c8c90a00c977904d24c130400c1b80a1f203e9e0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨563,86398,0xcf7f7a265fd80d1000000000000000000000000000000000000cd4168d46c283df000000000000000000000000000000000000c7058f8d0cb782300d72328df2213d6600d1d537df3a91a4d00d5a7e8be0f17bc500d14bac352b113dc00d5123fb94c8c18400cf85e36d4c3af7500d32b544ee9ef25300cd5f98c32a0b8ea00cfb5e58f673e2d500c90cd3ebb8ce14b00c74da30d1b4c74d00bdbe0ad5b9a3a0f000000000000000000000000000000000000cf810a9055c2bda000000000000000000000000000000000000cd429946d038d91000000000000000000000000000000000000c7049d8ca16d56500d5705650de6268200d1d72d9595154f100d50d854937e7dd400d14d0c1b6a0d3f900d35e000f00c914900cf8777cd1eb575100d1805fd0a62f83800cd60d8890641d9f00cf1b5fa97ebdd7500c90cd762779b78f00c5b3cb1aa46bab000bda1c4de59d5bb0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨610,89254,0xd3061d3b7e9bf7b00cf4a8f4931c348500d172218890a040e00cdc0ca39900792c00cfc98390e20213300cbef179486ba5ef00cdd313d289aea3400c98cd5d17181b3600cb2bf92bb83437200c3993b3834f2cd600c1b69d86a67fc2800b94ba0b4cecdb9e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨496,92219,0xc908c37057aba6d00c91185eaaaf2a5b00c91746b643c54dc00c53951ac458fdc200c5716f1ac39d69c00c5916854dcda30a4ebd1ea4c0c3357ce00bf6dabeca41aced00bfec5a1eef1792500d10cffe497e6ebd00cba644733b451fa00cf6b80f9495a54400cb1278c9c964cb500cda716354eaee5200c91b321e177d9df00cb8a29efdb7cfd800c5a5b2620cbbaa400c7aa4356acdc37700c11cf0d5e25f21900bf248d38de4b2a900b5af3d2255616a900c90b10972728f4c00c913d3117a6ff3b00c91993dd13429bc00c53d5ee9ea817f900c5757c58688f0d200c595759281cbd414ebd33805d4e419da00bf74a50df678d5b00bff35340417599400cfeee0ab5bdbd8900cba94476c5ca6b300cf508f2d2644cbb00cb1478b7e2f97c200cd89e52901601c000c91d7f44e6faec000cb7322ee9bac07d00c5a9bf9fb1ad4da00c79ce11fca83f0700c1206d668b8e24f00bf17a79d49e66a200b5c00607f425475⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨523,94613,0xc52962b9266478200c532d99912193430000000000000000000c16b84e2d43312600c1aa12280de4d300000000000000000000b9bf23488fad14600bbd97095b207cca00cd3e168e27ba3db00c7ee1060ce0435500cba2f4087f7c97800c738a607b8dd96e00c9db48885a014b900c53971d781eabc300c7b8276cdfafd3600c1d3d21389ee54b00c5052abfb1d877000bd56a6c0b74846000bb71ff3d8d933d200b3077667ac1184d0000000000000000000c5356d31a2544ad00c53ef1b152381180000000000000000000c1805e6d07ad8ad00c1bf3eda3705a5e000000000000000004ebb17fac123371a900bd024ed754b956700d101343cf21f97f00c7fea4dbeacba4b00cf52c352df15be700c7437c56460b20500cd804fa640c70bf00c5459337f326b1500cb63e7e108df2c100c1e9338a46762ee00c7a65b22019c10700bd6ce58ede469f100bf2b2d62c57a0e600b32e6e68a52a499⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1159,95647,0xc154be79f6f2703000000000000000000000000000000000000bdc7ad100fb5035000000000000000000000000000000000000b76928cc9c76fe500c96839705cb27c900c5167b983ec096f00c7d61c7bb58321b00c35d8b0b5bd4c7b00c7094326b06bbd000c15d30606fc111f00c3edfd891a71f9100bf038a0a607e95a00c12d24331d1d8db00b9569d21a65258900b7a11f869f0abd500af068c65a9c8301000000000000000000000000000000000000c16f85c464f1979000000000000000000000000000000000000bdf954f0e4733a9000000000000000000000000000000000000b7e742770149d4e00cd234671daf452d00c5283c36083a08e00cb7c210807c508400c375296eba4318900c9acfa98914e3b900c1782da4b6bcbed00c78f7001dc6228800bf1d039986f9eaa00c3e7008aa915cb300b99383cb6b9c64900bb51487dda99af000af7584538dd6da6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1285,96015,0xc9455187acabb2900c1560a7cf469ed300c7a6d846d0a6a8800bfaebe6160433db00c5da2d193284bfd00bdb1870cc81ac7900c3b266e3d04f82900bb3f9d9dde3b37a00bff6a66d86da19f00b58fdd2d48b8ec500b7505d4c1860b2b00ab729fb1f020c20⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨732,113139,0xbb8d379ab3e8e3500bb9c1a255a812ac00bba5e0ccf73c7dd00b7956c045f96e4100b7dbbcadae7eedf00b901e69ad7b643b4eaf8aa710fc9034500b1c05fd939de79f00b32d624a5e4440700c58dba6561e669800bfe5dc227821a0300c3b6e0abbca821000bf011ff461c1bd600c19efd3a055ccfe00bbac89d7b1d4f2000bf4063c5f0ce80500b90e9cd17e4161e00bb36dc7c134ab4800b35ca105ea7389b00b1ac4024099cd1700a7d863030ade07b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨286,110897,0xb7b32e734ef590100b7c20ba5cfb11320000000000000000000b3ddae340a1018a00b5168b5dbb706c10000000000000000000ad10f59bf88fe5100af19d20b8ab3d6700c198515e4c030f100bbee684e78e1feb00bfcbc40b8d2152a00bb0b79784e05b4500bdbf0914571a90400b7cc6beb6e31b3700bb697b0006a7f9200b5310717dfc711c00b784a6515d9632c00af9b2e5a9de385a00adde02f6b43103400a5008ed1574d0e9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,109433,0xb3f347e2e6f778f000000000000000000000000000000000000b12c155d0536b07000000000000000000000000000000000000a9a25bef353428600bdb517f2d395d1400b9084ffabc03dc900bbf37dc49be995600b722ce5690694ed00b9ef79c92ae1f0f00b5000555b39dbb300b799a90e67a693400b154bd556010a3e00b3c05835546ede000ab8ee44e64cf29d00ab085d214274a2e009ff6bee14c4466c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨349,108864,0xb9e5962ecceda5100b52415772e3881500b916928b58a8bab00b34278f6391efb800b7145a2c1bac45d00b11a9e115ccaf0500b3c12300d5b336a00ad63b04a79ba4d600afcb39855ed588800a73f61d5103dab400a705f4ea58c51cf009bac995b2832ec1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,109752,0xad180ddd8c07b8300ad220e0c924331c00ad289f8128a22bb00a9176201ec78d1900a949adeed39e95100a9665675a4e4a804e9fbe82c70c44c2300a31a66db0b2b3c800a37d44cf4e4071900b71095d1aecab8900b14419ad1d200e400b5350eb007f2dcf00af6073531bc90be00b32bb99393d8f6700ad2d19119fa26f200afd287d5580d7df00a97885f4ce2f87100abafa3a914c970500a3b9c6b65df7dea00a30065ee928bd32009915d88c5b1546b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,110771,0xa93272ea059808700a93cbd82c9a1b750000000000000000000a541d6ab2f583b600a579c9d50c5c74800000000000000000009d563ffaeac3191009f6897ff110044e00b32b22beaf5ac0500ad5fb7b7046595200b150787aa73e71700ab7bc36ca038d1400af455ef49b1367200a943eb52016988200ad01eefc5df490a00a59f22aebcf1fb500a90831387cdcf5c00a106b06d7d9bab4009f3874933e8148d00954af46b10b6281⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,110974,0xa55b62a1fe6fbf6000000000000000000000000000000000000a190b7e20a3d9190000000000000000000000000000000000009b0e74be6f1512f00af4820527d17efb00a97f13e47499a3500ad711b5874524e000a79e560bbe6d9c000ab66dca631730a300a5644d314d7136500a9206b9ef886b2b00a1c942a990f128600a52faa5ca13e934009d023e70c8dcadd009b679d23bd4a819009147e9c97238ed7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111090,0xab6c1adf161e24c00a5a602bbdd88d8400a998fb6487cbd1400a3c7b00cc1a05e600a78c20b052ca2e300a18511941115cb700a53949decba34b4009ddaa24e0bec43400a137b2447a9c7350097a1c815afe4643009758cc75c8bea3b008d0747c54f9ab19⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,111839,0x9d831fe06e82e53009d904e1a33af284009d9919e413c52d200998308e35735a1a0099c3c4eb9ec0e470099e85d6ec7ce8e3009140df9daf9ccaa009391254b72a9284009504df5e1f2f09700a791062d6b40d9000a1cf832a9c5553200a5be0b08639141b009fee2e8ed02449300a3a87018a922d24009d9eed18898287800a1442c0eb65fe6e0099ff5d16563c67c009d2930f6d64a09500952b1e095c9c18c009345b3babde8ec8008975f8cb04b068f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112241,0x999b6507946640d0099a927daa66a0a6000000000000000000095aae96f9ff1ce50095f48a80c38800700000000000000000008d5fc242644117d008fc9d853f9dd52200a3a55840b579cc2009de57c3cf932be000a1d30b5e3a70a33009d023627b9a5e7a009fbd4517fec07a40099b29ec809cbe2b009d5bd5ddbe31ad8009712714bf163dfc00995e4f22cdccac900914f52f7b014a0d008dffde09fd3c46d007fb45cdc231b45d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112038,0x95b7243aa088f9800000000000000000000000000000000000091e6956080f95fd00000000000000000000000000000000000089724bbdb87447e009fb15ae7135ac250099f317fe11e2011009de19ee628ff6db00990a7a8f85ab45d009bcdb34bbb732690095c2c43a36aeee200996bca83c3aeb7f0093185f9dec8e5e900956e3492529627a008d1058d05e2247900855a680158db0390077aa1dd3a6eafcc⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112119,0x9bbe29a334b1f0d009700d4e19f931a30099ee6c3ed82a2e40095110318ecbc2aa0097d502a56a570880091c50476d2a8fd5009564cc635339b8c008dffffae1882a5900913d891b18514c60085b0454cf676116007ba8ffabb76505000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113677,0x8d773f506a486c2008d8c315d84f7991008d980d6047424b0008915325d1b5763a00896c6b5188135ed0089975c48158256d007d0b10dc93fbb3500814694d8f8a3af20081bf14ceb5863230097c1161104c013e009300fe6ac4264440095e7a4e944c65ee00910a1329c1b449e0093baeeb47da5ee7008da0220d5fa9b88009133da301380b620089b27d1b27aa73f008ba0c616338e00300830328f636974cc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116049,0x8950aeaf3cf90f70089626d308f02ca6000000000000000000083db5f94f4812e900853f70837b14b800000000000000000000779254a6768455b007d50c2b4f5ced7e0093aa0299fcc490a008de33f757c90a8b0091c419191e6e010008be786b83dd3c69008f8ecdc756363fa00896e2f4e3b9b5ee008d0fb136c7f800e008571cbc364112b7008792d402e494e48007f0b3cda151fe790000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117812,0x85305dbeb7d59060000000000000000000000000000000000007fd952b828edc7f000000000000000000000000000000000000739edeed916539e008f81e7c67ad89930089b2e2df3fb6c58008d934fbb2cf98db0087afa215dc2cb33008b5ded2edf500cf00853d678480622db0087d900b783d30050081346fec6d074260083724ef28fa89df00799296ebbf86ca00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119060,0x8b5337ba30f1d3900857c819035eac2200895e6211baed7f3008374a753ba9255000872ac7129a0b7d300810ade45a80585c008387500ea41078b007bcaed8982243cc007f1edda0292fd6a006feff7f1b5f3e870000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1887865309939901727722701288077024915236828489714894287016813671

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
