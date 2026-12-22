import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,55,26⟩
def factors := Factors.ofNum 4294 5322 4478

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨64,65538,0xd5cd98bb8a37b01000000000000000000000000000000000000d72c7cb2c9a2ae7000000000000000000000000000000000000d75d717710f1e6200d90c825d90b142000d504f086f95e50100d966628a6fdf69b00d55c6bb6b8060d900d9ddc4f4369187600d5ce1a71676dd3400db3d7e189a0e23b00d72e1f8a5f4082900db9d9747dae839600d76991783d0b76400dbb52c2a41d5db700d1a06c61c41804c000000000000000000000000000000000000d727d701b4f7979000000000000000000000000000000000000d780eff6827e858000000000000000000000000000000000000d7be941cc83611a00d57ca0c6847eeee00d54eac356d9f13700d5fbfcf6ea83ca800d5bec3de992605800d752751640b030500d7282b462b3dd3500d7c138c7d46043b00d783102bdf44b7300d922a2bd1e8820700d7ce55324e22c8800d91f0a0a89219be00d1cc084affeb806⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,65538,0xd7a289a0076718300d759a7e699916e400d7c6dbaad7a36bc00d7749ba1567e35a00d7dac62f733a80900d7799af966b482300d7cae85c97442f800d7533406ad32fff00d762841211a6eef00d5695d0cb2f5cd200d3376831c43225c00cf3274c9cb5f33d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69207,0xd5e3a292e697be400d5ea50e7c8950de00d5eeb433c77480700d51f8785211a10700d5378318ce6ddd300d5452d5812bba6d00cf30d6eeaeb062400d16685d3ed23f7f00d1d662a8c21ab4500db83bed7f8075b700d75303a69cd051c00db650e5670b007c00d7334a75a4aae5e00db31140d776550f00d5f1b17f341048400d9cc9b8d2783ca700d54dd934cb47d5f00d904732b6eb068d00d30d6c51b551b3b00d328a6dd95e6ec100c9304200a67d2d500d5e10ce23045aeb00d5e7bb371242fe500d5ec1e83112270f00d51d9750e74c3fc00d53592e494a00c900d5433d23d8edd6300cf2810f2f00666800d16222d60dcefa000d1d1ffaae2c5b6700d918e8dab3050e400d75160f9035f0c900d90378627733edc00d731c8012ebd69f00d7bcaf7f0d91dfb00d5ef1bce7dbe38b00d75114082bd0eb300d54be900917a05600d57de6b1975823800d30b3ad2c5a734b00cf921ed800ef17800c91f2b3ba0d9b93⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨586,76579,0xd3d19bcd2ba33ae00d3d87997c1c3dd00000000000000000000d1dfe3fab00ed9200d303785823b97e80000000000000000000cbb2194cf71df0800cdc9afac198290400d9efb3707473c3900d5a21db1552314500d99a3bf36b6203f00d552c15485a857300d935e9aa7b6426a00d3dd357c6dc5b5f00d7977291f8c6ff900d3104c9fd39e54d00d581c37b6f9adc100cf45bdd1b0bdc0100cd99362a979cbf300c561dd29e7a28650000000000000000000d3cbe8240b5a09000d3d2be4808a76ef0000000000000000000d1d7ff661d34a3d00d1fee453caac6170000000000000000000cb930ec5c5bbc0900cdb8d081f7e57e800d7699a4d9848b6500d59dd1d78cfb44d00d72c701fd09f89f00d54f191111c3aa600d5c74fb8d9f053e00d3d774f653a31f800d52cacc5462053500d30c39d268e110700d31d9fd751edd2400cf3ce463cae774f00cb2477b239d196800c523cc84cf9f987⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,81871,0xd178e0e7c981a28000000000000000000000000000000000000cf61ba3ec82cd82000000000000000000000000000000000000c964f2a7f7a674600d7e426fc16ad16400d38e5edd547027f00d77572e756cc63200d32b8366ac5755900d703080da0424d800d17de8ff60c1b5a00d53258f6c47ac6100cf7bf3bff2e8ffa00d1efc21e425b2ac00cb4eaf2be48be9700c9e303ed929939500c153d8ec6dc0b44000000000000000000000000000000000000d17069620a9238c000000000000000000000000000000000000cf56b7391916b61000000000000000000000000000000000000c93f593f50e843300d562cd90925937f00d38763aae6128d600d512f01d791cc2600d325ce59708dce900d37ebac0a64f2d200d17564750753c1300d1c738d52f6020c00cf70af0ceb70ade00cf727dd3bf7c1f900cb39a8d55775d8600c75c9a1f62a81c600c116cfdc91411dd⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨462,86131,0xd3232db13cd266200d136b07f31c64ac00d1abb25a01b350400cfb6e78355150b800d1158fd6042c6e400cdfe37ddda2656c00cf2c72740821d7200cbb52bb147102d300cba29ef06ef51cd00c5f44668ab1b34300c37a044f1b88f7c00bbb1066890d1651⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨320,90030,0xcb229dc41cc50d900cb2ba4c1a1aabc800cb31928c78254bb00c76b6dd2e63e0dd00c7a93f65f30b8d700c7cc78983a1548c6cbf6f4727399104d00c1c9458614430f100c332115016b95ac00d310d7c24a9e6dc00cdb05ffc468d7b400d17a36df7ad414e00cd20e68c11ead1000cfc6741fa6bd46f00cb359c9c472a29700cdb7fb4c9f7607800c7e2d295895db9900c9f871df3d5080000c36174e1074c8d500c1830d4e397219400b9307a0d0e2f67b00cb2353fc0a293a200cb2c5af98f0ee9200cb3248c4658978300c76cba26b3e15a200c7aa8bb9c0aed9c00c7cdc4ec07b89506cbf76b4dc7bb3e2b00c1cbae87289c68000c33345d0a0e607500d164395aa4c74c900cdb1432d6eb3e1b00cff0e524772392800cd2180ef5cc35ec00cf2c2377c96e87b00cb3652d4348e56000cd25bb91a18a28000c7e41ee9570105e00c959a38250d369300c362a961917939d00c105e01dd4a5c4d00b933a6631acab20⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨436,92992,0xc755c26422757b800c75fec736eea6130000000000000000000c3b8901aa7b544c00c3feefd6a96c6650000000000000000000bd2ce52236e64b100bf325f2130e061c00cf57f348107a4bf00cb0cf415eab086e00cdcd97da2bf93e700c95b77a72eb831800cd0c54ecc31915f00c766ffeb77c7fcf00cb005f5db050bc100c516edfb2f7ee4500c73f7c92d59362800bfb4d606513756600bf043c9071c785800b58619e04650f8f0000000000000000000c75745618ffa65b00c76173a7974814e0000000000000000000c3bab44568dd9f600c5009752fdfc8420000000000000000000bd2d9f59f87b72400bf33a0c40b1266000cdc21752f39b76c00cb0e137df3d2ba300cd2ff4e270cda1200c95cec953b450e300cb630ea7d52e47700c76889fe8e9846f00c9561a3223c355a00c51815d6e4037a700c5b09299b84691b00bfb651d0f4921d700bd626b4b8d3d20100b57eb301168bb4f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨451,94324,0xc397e60c42de9d5000000000000000000000000000000000000c11dcf1f91515eb000000000000000000000000000000000000b9f8243f8db7a9600cb99d99a88d5c8000c73e9853a314e9d00cb0f9b3183bdf0f00c596d337d7b672d00c93906ffcd9f39e00c3a15219274014000c72ba0fe4da6dda00c14247287cf224400c37d408dc9c994f00bbc85b643f2915600bb3c7b5a32a2d8000b1b8ac4a9dcf42d000000000000000000000000000000000000c3a1b294d49658f000000000000000000000000000000000000c12633d1a415254000000000000000000000000000000000000bb0bdf37a74cce600cdd72ffb797046900c7458db768e607200cd38411b5cc54e500c59fc43494c5d5c00cb67dfdbf6151e400c3ab266710d9d4100c95878865ca5e6b00c14ac35c83bc94400c5b64f47020c90200bbd93be0f0d3ce400bd6bd8902256d6e00b1b6a159a605d98⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1005,94842,0xcb1332cbac7ef1900c382a525b6aa41700c96ab1122a0ce8200c1eba0525f45d2600c79eb404db0dffa00bff54e3324cca2300c5863f2e40d1bef00bd76e53df88b87900c1d871cd6b3e11e00b7c96baf17da2fa00b98414e4d2dbaec00ade65832777ba5b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨579,100965,0xbd347c3a6a1fea700bd3eb44eaa1a3a000bd456a7924552c300b96809363f0200d00b9a24c32a114cdd00b9c37e8da1053296cb1c0e351f72d8d100b3cedb3126c0a6300b531a64024af38600c5adb3eb633f57500c124252e661777a00c5099b1e8b7fa3400bf5b6531b1178cb00c31bb95faceaa8c00bd49fd0c538aee400bfef19472307b3300b9d88f4e0ca9d3900bd108d955e71ecd00b55f12cf2d5cba300b3f7f066b7b44a200ab6107f5eac1e56⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102091,0xb96e1f46ea3197700b9792782427ba7a0000000000000000000b5c5a909879053800b704b1da0f96eb80000000000000000000af5490fcf18beee00b1394131512439300c300c9b61d7c89300bd56bd21284c96000c13a8f5c75b342c00bb9485fc27f1d5300bf4f63cac8e56df00b980d773942067e00bd2a9a1ba32871f00b71b4068033486e00b967a9741c6ce5700b1b89f838652b9f00b1408676b15b8be00a7a22898b3dc980⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨354,102227,0xb5c1c5c7fcf89c7000000000000000000000000000000000000b32eda72685f688000000000000000000000000000000000000ad1533493bd5b1b00bf31cd06cec8f7200b994fcb05bba51300bd76e09500385c900b7df30d7d38145200bb921c901d4876400b5cbec5968721ce00b96a570d17e538600b352b4b81c443d600b5bad85224b56dc00add69c937cb569200ad769269b88f41000a3c36c58cb753e2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102381,0xbb722ca61bce03a00b5e5cc4c15b0b4700b9c4d6eab78bcf900b51eb3051c8f38c00b7e35adca407a4f00b310e9a2593988e00b5abfb05f3cc4d400af7fe095aa3916b00b1ef02bf4a5af7200a9bd168e224b37100a9970bd0ff7b9a5009fb0969b99b86df⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,103435,0xaf27641f55c596a00af310c644b97c0c00af37641b8b2256600ab5315127bf62c600ab895d6d275c3b100aba84b6120daed76ca388225afcefe1900a5a98b1d69d631b00a719a96b7b6ec4d00b7c326ca46bde0400b323c616a8ea21300b71061a870521bd00b1531bced16f15f00b51cb5ee9d4fc5600af3bb65594b982f00b1e70e3d0062d7100abbbebd416c869e00af078823453089200a743d2b6e435cdc00a5d576fbb6058ed009d38df2c380feb9⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨256,104266,0xab61222ca2cb54800ab6ba606f513f380000000000000000000a7af1bd401cae9600a7ee80f1ea8d7520000000000000000000a14317e06c4aa2600a325ae585725dd900b50c5695fff3ffd00af5781a8ae787f900b342095f5c0c08400ad8d50c28c7aef100b150b43aca3cee000ab72f95f5a3aa6400af263dc29ff8c3300a90c5c52346486a00ab5c6b4c372b80b00a39b847a1b3929c00a33a9fbc89709d200999183d45e637bc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨313,104263,0xa7b4fd7b029e8f3000000000000000000000000000000000000a522551200759000000000000000000000000000000000000009f0cfaa2c1447fc00b140b824a8c29ae00ab98093e99683b300af81a9c91319baf00a9d9b270c30289e00ad962098c8ff48500a7bebb13482b72f00ab67b2e97edae7200a5440e3117c981600a7b184ba7675bb2009fc08425708e711009f7c2875a31bd2f0095bf05edce918a8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104308,0xad85d857128869a00a7ec2b31ee3a5f000abd45216c1db65900a71d525003fd5a200a9eb733d497261300a50b5441a4c444b00a7acb4d3027d82900a173de8e6177c8000a3eb9335fc9cc9a009bb4b9b9e0101e8009ba405d94a5303c00919720e7f007c85⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104939,0xa11b110f4836f8000a1241f7d94ea67800a12a2ab1db56428009d40a6e9eb42523009d735ee0d645bca009d900afb529e03d0093fdc482772734200977b10c845c919f0097f922266372d2e00a9c9fcfcdcac9aa00a51febf6e388b0600a9101c60348455c00a34948b18d0d61300a7181cd306b4fa200a12e2b4d44ed9a700a3d7deea953ffcd009da20fe13ff4887009ff556bcf8f42300099248bb1496a0250097115d9fec972dc008994fd16d6356a5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105558,0x9d38315dd7a9f4d009d4207a38c8857900000000000000000009967ea3131467f20099a2ee3258f3bdd00000000000000000008fb174f7ebb81650093879e06d865c5e00a5f8bb8414c074800a13c24f0b1a400f00a52a4685f99290b009f67d9ab3aae91d00a3323f8ad244460009d48c9288f03e2600a104d99ec1020830099c9a461198be8c009d234e009a99bfd00952f637c81ab875008f1c58d12fc39dd0081cb692f2bf2123⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105767,0x995aacdf1351f82000000000000000000000000000000000000959debbc6ca71e50000000000000000000000000000000000008bb13c06302e3a500a3137ba509354e0009d58ca9e0d7d35300a144d5a855cf80a009b8780cc1ef57d6009f4c4c0f55a783300996340e6fd5a459009d1825299672daa0095da36f9116913c00992bc25e973e7a6008fc91fcf3ae26940085a940140e901ee00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106515,0x9f28b0019e6e35b0099723af0e42c570009d5a3016493032200979ebdffcc45a73009b5a409fa1f60cb00956b63bd91e56a5009914713fae131640091acdbbdfb4777a0093f556dde843e360087f77f5019134860000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108805,0x912a8807d79837e00913b553844e1042009144d8912ae16ea008badcca360ba327008d1ff568ed0ef18008d43ed4ac8bfb66007f3712370cf964500837c64aeb8943400085045fc7754430c009b3202a73102ab200957a6cfcb78fdfc00995ace689c5aea8009398b38abf75d09009747b3bd64feb8900914b53f6996d8060093d2fa1a50d71bf008d5aa66377b2487008f27fff2d78f81500852ddcd4af767fc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111988,0x8d02aa8db72a32c008d10d5ce52a4d4900000000000000000008750876b64005f70087d697e06ae722b000000000000000000079d49fbbdbe823d007f883feae22b6b7009722d9df8b82f520091633c5e00e59a800953f14fe4b63a80008f71ac15149ba8a009320959be09aba9008d1a391d6ffa369008f8a779aaca3aa4008914901ab43f7e8008b0cf74f0fea9ca008137457426191700000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114589,0x87bccd0206ba42a000000000000000000000000000000000000833872374500cd600000000000000000000000000000000000075e33afaac2bcd600930257742226839008d38602e1e4080c009114a078d6abd4a008b3c852f9a770ea008de5f2f71d452630087d142d58f4bf90008b44652201d1f1a0083ab5615aba65a70085d51eb1024a146007bd4ecec915f8c10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116560,0x8db555bab7a01860089066a5cb6fee45008bcb982732271880087044eb926334570089893947c9e22650083705548e2fd01b0085f8b3837e7b38c007f2372409aed6e700815e8f973528ec7007320d86d4387b0e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 73744960301450320355093161166367226496697703706045777783894801305

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
