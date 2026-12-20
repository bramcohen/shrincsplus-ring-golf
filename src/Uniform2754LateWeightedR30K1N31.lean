import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,30⟩
def factors := Factors.ofNum 5390 10206 6088

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨613,65538,0xd5c01a726b1fa1b000000000000000000000000000000000000d72326334c1710e000000000000000000000000000000000000d74f85fc139bf2100d904baa7146081200d3fae1aaad33c9100d95c01724a2cb5900d552685d60f062900d9cfcb07a377c1600d5c09c284855c4e00db33d718faa649200d724c90ae1b4e4f00db8f475e036ad3d00d75ba5fd3fb582300db9c15e5a7b050300cfb636801ae26ae000000000000000000000000000000000000d9150c78c706e9d000000000000000000000000000000000000d967d8f8dfe4400000000000000000000000000000000000000d99e09d6dccb26700d76263b3fb74bcf00d73991eb373115f00d7d8fa4df97841500d7a29680465858800d93b0840ad5e04000d9155d4588ab3b100d9a19e264198c9b00d969e2c955da91800db0cf33df2de93800d9ad24f652ac3f800db022dfab1d54c000d1ca5c1019dcc81⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨886,65538,0xd97d90a1c6ba92200d93bbea8031a91e00d99d598ca0721db00d9530cc20c2807e00d9acbb84edf5b7e00d954d676ccc027300d998b75be9c463000d92c3cf0ec5f18200d92e5da6492952300d7212652c21c37500d3240e6a3ee28b400cdbee258bebc8be⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69789,0xd7975f71c23649300d79d673d790b72d00d7a15d293903c8700d5c79693c2ae21c00d5f20b3121196cc00d7051dfd7a87f7100cf2d1237176757300d1e05e1790af4fb00d349b12e2be777b00dd53e6394f3192300d92875c634ecb7d00dd359a83852983900d9096119ea7ff8a00dd03d4c2c535cb600d7a40ff044601ce00db7bccd0ddb425100d70ccad9d2fa7a300d98e9fd9e5d422100d38078d23efc6b300d1d2bff342ff2b400c90d4f43db45e2700d7986d4e0045cd500d79e7519b71af6f00d7a26b0577134ca00d5c922e974758d200d5f39786d2e0d8200d705e428536bacc0acf339c6f68237a200d1e39fa6c6679d600d34b51f5c6c39e800dbd87f963df859600d929202c8ab25b900dbafd57c1c8585400d909ff3bce7ec6200db6b9f96ce43a8e00d7a51dcc826fa1000db0b16b9b4bc0e100d70d9104abde2fd00d91992695affa0000d3821999d9d892000d133f3c0186fda300c915573953c7f0d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨623,77655,0xd569701c91ccb1f00d56f4c66d6deef50000000000000000000d35b8498a11a4c000d37bf0da2de17730000000000000000000cba6cca73e58d4800cf1bddc7d8dbb9c00db982bcbb04ce7900d756a51dad9103a00db4c0c1b47e067e00d710497bc317da400d9e90d2e640b8a600d573577771c4e7c00d93521a5a5c3c0000d3914b0e885fe9700d710d0bd14cc8e600cfae221f837e38200cd7374db21e2c9b00c5227f840de69a40000000000000000000d56b742369a1a7e00d571538c77681410000000000000000000d35def7edd2ae6400d37e6ba387bac8f0000000000000000000cbb30d46fb9856e00cf1f6d30ba38b1500db1dc85d61f951400d7584c260a4e1cf00d9d2fab36d0b1a500d711a90474f813500d95913600f1dc1f00d57560bd4716d9000d7b6905f1b83c8400d393cfecbad93e700d585017daf8a1f400cfb2001978d790700cd08e50eeb96e8800c51b20df281c7f8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨656,83168,0xd30f17f1675a122000000000000000000000000000000000000cfdc877681f46f3000000000000000000000000000000000000c94f7831325373b00d97312e0f03725a00d52f846c1ffa5b300d918c1ed889532900d3beadc9e6196ab00d77afb14ec7bace00d3131ad1234dc6300d5aed8a0750321600d102be45746136f00d34493918c12dcb00cb84ae62d7b20ac00c99757ee140ed2900bff5c98e8f8e4a2000000000000000000000000000000000000d3117d1aa65eccc000000000000000000000000000000000000cfe1803a1132d89000000000000000000000000000000000000c957b75e98a2ce500d9050d63f0654b600d531dd3e193f13300d78cfe20274572b00d3c24b50cb1043300d70cf45d6105d2600d31584a9abb4d4900d533b22e5f028ce00d10550195cf912000d1d3210f11a91ab00cb89f15f619569100c926900c3b313c700bff843987a589ca⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨732,87457,0xd58eb005f2b70e100d1c9cffce53c37200d51f10d07ca144000d13d46cff511f5600d369e4c5715e8b100cf65993b3b0018700d1769491003465200cd21e91227b7be900cddb3bf7af066f600c7073fbe03f17c300c51096257eca1fa00bb582f5aa25fbad⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨614,91428,0xcb794591d7483f900cb85ecfe9abdccf00cb8e3c8e5f2d3b300c7ad94d27d61b4c00c7ff925512eb2c600c91724ef35614f53cbf41b2ebc22a49c00c1c2891fc6f22c000c332c22730bebe400d37b5eaac2b1e0a00cf2ad6952959fbf00d30231efbaa9b1900cd8719dcf8fab5200d12db61be38791c00cb93e60cb2c0afd00cf16fb3ae1fbe9c00c925f77b1d29f4900cb1d2ddab3c7e4800c364a19ed3985c800c136567a011d38000b7b5555a05685e100cb7c79454d62d5d00cb8920b210d863400cb917041d547d1700c7b331f0d2afd6100c90297b9b41ca6d00c919f37e60086013cbf5c414d64694b700c1cb4a3cc3e97b000c33722b5af3a65c00d37880416a874e800cf2cde13999134700d301f3e49de248700cd89d9fc2c0356c00d12f33172b65ac400cb9719c028db46000cf1bcd3433c67ea00c928c60a47d105400cb2c0fd1776e95500c369022d521404000c14174f3ccf042100b7c0ec8cf7f5a65⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨649,94666,0xc798c49f632fe0600c7a651de5a7f7930000000000000000000c3d72328d3bcaae00c51822a8313a8a40000000000000000000bbdaa9c38dd8eb500bf178e8c4b91ecb00cfbee78d2ab6c0900cb5b03bc02f16b500cf257c79fe3e2c000c9b53d473a3409d00cd49ec24e212fc400c7afc3b1c6950d600cb2ac41f0989a7600c535eb10f1bd5f600c74ea8438d2517500bf9df73c3c944a900bd7183b6b98bb0300b3ff3af7e31fea90000000000000000000c7a003661f3d83300c7ada399b3def400000000000000000000c3e2fd3439f7aa300c51e4949585e3600000000000000000000bd063a54d74c37900bf2291db67ed23b00cfbc9f11ff730ae00cb60079fb24a44900cf26028fe1a891200c9bbe2b56294eb900cd4c43b489c8a4300c7b722572db900900cb2fdc3cf3594b800c53c36404d5b75900c75b197b8d4bf8600bfa9cdc77fd24b000bd7d9a3fafb608700b50ad512db84239⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨684,96336,0xc3c04d965b28e51000000000000000000000000000000000000c11a82fbd844f79000000000000000000000000000000000000b975c8505ecafe100cbed918363ad27500c77c7186ab5530c00cb3ef4b51338b3800c5d7e0a43b4bbaf00c961d4b90fa8e5e00c3cc2062665a83e00c74003cf814ba1a00c1467e0ecbfe04d00c3715074a8aee5a00bb86ca586f71bf400b999d3e4744e21100afe458b2fab2367000000000000000000000000000000000000c3d5849f26eded8000000000000000000000000000000000000c12ca7deaceb233000000000000000000000000000000000000b9bedcdfd52a83000cfaed91da96a8e700c78b53f787fa93b00cf166cac709f66e00c5eb40ebb189b7d00cd34de28eb6377500c3e17c2ba16b39700cb1759538ae57d300c159197a94c2f8800c7426233559f6bf00bbac0ece25bda6d00bd65bfaf546693900b12211017d891be⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1627,97087,0xcbcf2cb4501fee000c3b35fdb1c476f700cb28f10ebe2379800c30cf7196e7103e00c945f4f30fa772100c10559761885bde00c720f01853ec3c300bd67fa7e2a143ac00c33afd48e04e9e200b76d110ca4e2baf00b94e251eda55a6600ad1158e54697b42⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨957,118927,0xbdfdaed6fa6776400bf0960d99c3f7a900bf104c71eca86f700b9c82f1181f599b00bb102a3957ee93d00bb2946f25c4ad643cb14d7884b5cd50100b39f386c680f43b00b519f7282a1a84d00c932ed1e93c351c00c368f93c31be92f00c741116c2dda8a400c168897f6c4f1e300c51bad55725944800bf15036bba33eeb00c1914186431dc0a00bb393662360873800bd502aa0f4f437800b54778b3a5f811600b354c152906311e00a947073ef3c065d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨297,116013,0xbb000842c778cbd00bb09f1f4fed8eff0000000000000000000b5ec53be1f6d81200b725d98cf6d9a660000000000000000000adb3e6cf671a2cf00aff386e8b25481b00c51f6cdf0b2a59e00bf4e18d421ccaca00c334150b3c0b65800bd56802d190b4a400c1190ae5df430d800bb10e00c1900c1200bda2bb1d872b7bd00b745b999ca34c6900b98d0ba62f66ecc00b174cb0da4bdd9900af602adbbb84c9000a56168511e23c0d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨328,114227,0xb70f73cd08a9a14000000000000000000000000000000000000b322bad05577724000000000000000000000000000000000000ab430959449144700c118d472e0cc1c800bb46510138dc39d00bf323ed4c7aaaac00b95526166c2807300bd1e2793eb7665a00b7176c866c4ebee00b9b73d4899fcfc800b3517d39e8782fe00b5b13615e8dd15600ad54e8b582301d100ab7863a84c138cf00a141b87fa351a8f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,113354,0xbd1e51ba3d7465700b74b310cc5ea55e00bb3a6d78b33921800b55cae4464bf4b500b92733ddbcc924600b31deaf981839e400b5c026ccf5eb8a100af46e760db2672500b1a030888bd4e9d00a7ddc65b055f72000a75c2957c01a09d009bcb45cc8059f55⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨327,114009,0xaf05cbe1bd3946500af0fe9f6a1a07cf00af168f0e0f6b3cc00a9d6729ba375e5d00ab197338276a6ed00ab33ca05db9565a3ca115f01243b06d000a38fc48d46105c200a511d54b5434db800b928f18231f0bbd00b353b2f94666b0e00b742fdb95cba10c00b16119dc991716d00b529148abcdde8600af1b15ff474cdec00b1af9ce1d8fcb9800ab4480c3a3aad0400ad631839f37fbd600a53f173c2aa927000a3293eab1414bc600992a82cc336c7b3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,114918,0xab0afa7cb9268c500ab14e4677593ad20000000000000000000a5f540600ebb75600a72c51f2d9f691900000000000000000009d962af8bda49f9009fe53ba121bbf0700b52ed5c6880e25e00af56941fe6e4dbe00b34738228c43c9300ad621130b3a390900b12c90774eb3b4f00ab1bd0d8d46dc2600adbdc0204aeb2ac00a74d8c6b0eeefa400a99a3194b47af5300a16bbb4bf27090e009f5e76dd8f12e50009556330afc234fe⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨298,115082,0xa71ae5ed170c8c8000000000000000000000000000000000000a32617ccb2f2dd40000000000000000000000000000000000009b3671d15e713c800b13552ec2908a0e00ab5b6c7aaa207c400af4e6508710795f00a967df0cec1ecb500ad350a540f4970700a7230ae2fe10d6b00a9d1a38d2b28c9500a3568568db4c0e900a5bd8e401d2eab9009d4d88f197be413009b8074685785d6300913bbfea962be5b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨328,115169,0xad400c5ac555a5e00a764cf709d6257d00ab59a24a5976b3600a571309f02fea7d00a93e7d7f4dd8c9300a328b16ab6364b000a5d8a5c7e7e9616009f4a0d109555c2000a1ab4a745f925eb0097d1a3e9b7f33350097664e008e781d5008bc3b5956eb5384⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,116213,0x9f0e8b346c9432f009f190ae593e0f85009f1ff01894f31b60099da9dc366026d7009b1bfab9e0243aa009b369271e0c32903c91198ba8bf11d3b00938ae39c986364f00950d8403769b09800a94c5cccd24ca3000a36e4045902391500a76281719a1a03100a175248c0f8c54e00a53f4fbd8810726009f24a2b6e57e93900a1c56397ff7fddc009b477261093543f009d6bb9cb0b8edc70095399fb1b5df55f00933494018dcec1300892d0184ff76565⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨233,117200,0x9b1351d2435cdf0009b1d94c27d9f673000000000000000000095fa2b5cb4aefd000972f3e37f0e26f500000000000000000008da09d91c86c1eb008fe473be57a9f2200a551a42b0f5f1b5009f70371f2c21f0500a365ab2f6dbeb48009d74fd92cc1843100a141db1c51eec49009b24bf7cad3ccf0009dd35754868c978009750c83c13d9b400099a50a67da92af8009168c325e85789d008f6f6e24c24839700855c7f20993bda0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨260,117292,0x97239b61bd9970b0000000000000000000000000000000000009329dde38d329480000000000000000000000000000000000008b3fcd749dcb78000a1574b9a32dc449009b742cdb212b3f5009f6c237a30341f000997a36850077fae009d4a20f0bd35ae900972c0558f24aa0a0099e81a64faa90f800935ac0cc734748a0095cb462c4b1310c008d4f519fc59c51e008b94ef7f1d238be0081452c71f0f07e1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117249,0x9d61ea211a2677700977d5eaf1b6cc6e009b777e5c0facf92009583afadfa443d8009954078490796400093324730d55b66a0095f0855a5f55a81008f500504217a7a00091bbd9c75b021600087e0c13dd36157700876e98a8b7494b9007bcdd042dbce4e6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117890,0x8f1bfa1fc778c04008f265a57b73b95e008f2d46f82619c2f0089fb9f896452a37008b2ba406346ed47008b458c82cd20c4400814c09353a8cf860083bb0273d1bdc00008522e4c31f8639700996bc97739d9f670093871e30fb3442100977ea66e0f51b99009189043ea955af3009554bf00d92b3c2008f31dcdbb6018730091dfdb71a601b1f008b55d4b4d494962008d846f38556ef8500854ee73408e453800833aff9a20c2bef0079417a3f4e8d5e6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118214,0x8b1ccf53e623985008b272d9ea7d2009000000000000000000087074b2ec3fe320008739e14350c4fd100000000000000000007d57383d773bb1f007feac3fc0a3f92e00956761311049be4008f814f24cb9423100937922e1828c9c3008d82c6716da44e40091510982af3730c008b2e5239d06f6db008de6ea0bf2cd12a00875b233c54920f50089b629d4e0b068600816e23618421fab007dcd7a92c2fb5d7006f1d99e8211721c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117904,0x8721d9b5b02893900000000000000000000000000000000000083214e92d02f23d0000000000000000000000000000000000007962dd5698a881700915e181df34dd0e008b774c60f63eaf7008f70b89abcb05f300897aa600d896d71008d4bfbb830c458100872a3c9e3f153270089e5e3309dd72dd008352d264ef178450085bc45a844fd522007d21b69e571be950073eb703a62675340065cd7bc1325f523⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117814,0x8d5689e2beb540400876f4ec61c065ef008b6875acf928fca008571d1ba437cfb90089424be1e4ceeb600831f06c2295f9350085ca2db124e0a0a007f293eb4a36426000817721f3d9330cd00759d7d7c0548f4d0069ea6afca288ee200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119176,0x7dc8e8fad7b1336007de373a463172fa007df27acd4d7964c007936ffda043512700799c465b20b64590079ce2275cd35148006bfeecfc200752500713864883f29b700071aba843bd21386008949b732311d96a00835fceb3a6ef4a1008754e4bfa03ea2600815a04619e7b314008524e2d73374b7f007dfcb82dba4af0b00817df0611cdbc1e0079eda234cebc80a007bd86317a2379600071efcd0bf93545c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121358,0x798e5047e98d2210079a4503147731e9000000000000000000075009e0cdc2b5de00755ea249fc57d0000000000000000000006780d9d58f6fa8a006d42212d41c805200852d6464360cea2007f3f0e50bfc314d00833166ac9a79438007d32bbe1d6f85b2007fff7d12a9519e50079b2e1e21a81791007d4825d12343b8d00759887aef447c900077bd0d0c77055d9006dff4124981f9270000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123010,0x755e85d110908920000000000000000000000000000000000006ff0cdecfdb3c65000000000000000000000000000000000000638cd8a333ff945008108958fdb9a17b007b166ecd3e44aac007f086be84aae74d007907bc9eb8afc3c007bb426eedae1d8c00756e590cf0bb05c007915c5611929af000714a0fb76bc220300739094430a616cb0069811939c49082f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124246,0x7bc3dcbd2ecc1420075d96aa53a6d7780079be8935d8c8e5b0073baacd65942a5800776a17d92f9542000712b6683e943d920073bf4a015f85d99006bda78f380c19c1006f31fd96e42b5ff005fda6baa744c14e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4503223977032118533359499099134430339537721929006878352751592

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
