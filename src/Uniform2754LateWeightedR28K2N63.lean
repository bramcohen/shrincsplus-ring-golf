import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,28⟩
def factors := Factors.ofNum 4272 5185 4438

private def p28 : Recipe := ⟨0,65537,0xcf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨41,65538,0xd714c01c7791b1800d7157881d3bddae00d715f19cf518d2000d75385ded06d3a600d75947997649c3f00d75c8f4f68cbfa400d72d61574f3f8f800d75bd19ff613f0a00d77506011a0e09800d9506a9f62fdab800d546148c229b3a800d9bb3341d69105700d5ad2e19cfede4400db218867f542e6800d716441f2eb435400db74c0c5901f02a00d75ea4291757e7e00dbcbbc5e1bf158000d78472ea0b0a9a200dbb7e7ee14c3d9f00d19a6ed35e8aff300d7119bab06182e100d7125410624457700d712cd2b839f4ea00d74f6795bff37ac00d755295065d004500d758710658523a900d72816220551f9400d756866aac265a500d76fbacbd02073400d5d0e160399f7ff00d54289768fcc7f000d73248b5bdd17e200d5a8714cea8495000d7902e112f23bfe00d7131fadbd3ab1d00d901691464384f100d75a85e006de28300d93b6c46a0d7ff600d77f27b4c11d03e00d919952764fdaa100d165b9e6e206e2d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨65,65538,0xd750bd32669d48e00d752685f5967d7c0000000000000000000d71dbbe96b6c8f000d7257fbee29454e0000000000000000000d39366c914214ce00d50defc6847ad9000db5ffdb30a263de00d742023d312f0f600db78215c1d8a0cf00d7558d00bdf1dd200db8104280e7a49c00d7538c2d25a9ad400db6bd45d302bac300d72a7aa7ffa7ec500db1418f7f749b0000d53cf061df9e69400d707436cb1454a300cf4e066bd16c6350000000000000000000d7475910ec9928700d748ff974cf2a7d0000000000000000000d71330c610b162300d71adf7a161e0660000000000000000000d364e03dbec1f3200d3ebb7945a1f0bf00d7ec76a7e54e65800d73a85085dc00c100d9078593d09a5bb00d74d2101864831900d90e35f2aefe65b00d74a2039f83e5f300d90000a03d12f8500d71fccfa8f84e1e00d78408c71fe380400d5245ca983b036c00d36253f6611eb0000cd59e49ff38e58a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨49,69969,0xd5c58dcc74a5b60000000000000000000000000000000000000d52b2d138778106000000000000000000000000000000000000d17a6c68fc7a02200db665928e3fc4ed00d738d80939d412300db4848a3e61292e00d71a2a10b61b3ef00db17dec9f118bec00d5c889b867e6c7d00d9a91b2e53adbda00d5353b4bb0ae10a00d7ee67e8f8f0dff00d1ed6f50296991d00d385ddda245c4ca00cb3a951e7c76f8c000000000000000000000000000000000000d5a7e4df19a71f7000000000000000000000000000000000000d50dd9c7a421978000000000000000000000000000000000000d1195c77388cb8700d7fa1899e73c94700d72ab4703dd8d7f00d7d10b3fbcb145000d70b88ff8ca7eaa00d78d9161ffb8c0700d5aaccee5abf0a400d72f15d64cc5f7500d5179bc1bf3f93400d5607d924c902a900d1871142887343700d10843bfd863eb100c95f9cce7407a69⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨179,77361,0xd74703dd6e3e92f00d5645fb498c160800d7105be8522003900d51ce375fc6d37100d59f5569288f33d00d38896ef1c13c7d00d51626804202af000d1ad84e0c62825300d3121338aff5aae00cdbd1459b17d21100cd1b6452254993600c56cd6234ca916f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨374,82860,0xd12040c0539aef900d12732f3dd6262000d12bc2d3097feac00cdd6a10e12e859500cf09aed2076c0d300cf1afc81a897d0500c7482b726617f3600c9a1ef6311efa7600cb15db36f27a52600d792cfa743ad68200d349d0489935ebf00d731fc159e414fe00d1e7663ffba5bef00d59f298b409591600d12ede7cd1d3e3e00d3db70afc27a5f100cf25f76d28fb99500d171bce3a98c3fa00cb40044ce3afb4800c9d77d2c826b31000c1766bcbb6b4d7f00d11e55ec74c540f00d125481ffe8cb3400d129d7ff2aaa3c000cdd260f840a715100cf078ec71e4b6b100cf18dc76bf772e300c73be0c1f7a5d9f00c99bca0adab69ab00cb12c88ad6ddcbf00d51fd9affb082ae00d347e8e1bf1841e00d3b77a802534f5900d1e48b6fc97fa4e00d32b55d2663a9b100d12cf3a8f2fe35400d15935e45f59f2100cf23d7623fdaf7300cf0f66f7ac1f0b600cb3cf1a0c8132e300c74672169de457100c168ba36b18eb0b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨431,86626,0xcd9e040a0ecd4a800cda754dae77c73f0000000000000000000cb50210667b3e0c00cb7740931b3588c0000000000000000000c517826b8542db800c71c4e29802acde00d540fc56ed07efb00d10251bac1c316100d3d26b11a96eb7e00cf6c823381dbe9200d32dd193cb94dff00cdadcb64f1fe6ca00d14ccac8f5f817f00cb91310004d0a9100cf013dbcd69bc3000c7916c53aec1d5900c712ec529d9289a00bdd0cda4c931bc10000000000000000000cd97c067e77deb100cda105df0f7b2980000000000000000000cb48f0281fca23100cb6fe41716c9b650000000000000000000c500ee436c4b68200c71011c67de9abe00d1cc2de6ee904af00cffe4c6b2c5988400d1500e8642e547a00cf67c943132dd3800cfb472e138d1dba00cda774ad79678a400cde40965f1ac89000cb89b8d6a0294ab00cb78c360eb3816800c7849ba535c4bf500c38a151ae66369600bd884fb40d1e0d3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨477,88780,0xcb1fedee0afe1dc000000000000000000000000000000000000c7dbb91db22ba1e000000000000000000000000000000000000c1e691c3e87511500d1d333b489b64c800cd7470658333a4800d14b67d0a17a5a300cd005281cefda5c00cfa184d586ca8cd00cb250a850102dce00cdbe558ed6e5cad00c90474ae80e253d00cb479e46ae90f9600c3b0b90807ae3b000c352c5230bdbdd900b9f0bb377873bf6000000000000000000000000000000000000cb182b1878b607f000000000000000000000000000000000000c7c9b54a9835fa8000000000000000000000000000000000000c1af9e7f736dc8b00cf4f766709a76b900cd6cb35d0de84b200cdde679e0e89ab500cbf50a70f69eff800cd2e64caf36f39900cb1d38cc608650200cb45281f147f81400c7f66892cf3780600c7e0d16c1c8f15300c3920d3376f365800bfe0b6c914c9da700b98f978c69a034d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨437,90463,0xcbce7417ef896d800c9ec97d4121bc4300cb436091d905eba00c94a4b55deab99d00c98d7530f0ed2df00c7690a237e9f84900c798778a9e8a88300c523b80b59e2dd600c513903b596c4c100bf5c30dba8d59bc00bd182dd396e00b100b553b5d0f66c42d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92490,0xc390f23f256b19600c39db8d7e653a4600c3a61ce0b23d4d800bff5b5f5a9119e100c1241b33c184cf500c13b9c45d68e3837cb91b245e22b40a300bb4a6b2a1a06f6400bbb6341c2cbcb9500cb92b6a246893d300c73b9b7f048189800cb0fd6ece30f57800c59a6f3a438063a00c93decac937f42900c3abd451b3689d200c72dea6d170ad1900c14a867d7501d2400c35ebecdfb4f92100bbf82b38efc5f9900bb31b66fafa6a1700b1f82241ff7d1de00c3990eaf0a9535000c3a5d547cb7dc0000c3ae3950976769000c1021b27e44b88f00c12b5b60d14789300c142dc72e650f217cb94549aa6ff35f400bb58550f2620ce000bbc41e0138d691200cda386a22cdb18200c740f920d80edc100cd1b3035e6ca0b600c5a18268552940a00cb4b327e07e7a2800c3b3f0c19892b8b00c93a852684f115500c151c6aa84c48c300c56d636534bd74900bd030a8efdefe8a00bd3e79bd794be6300b310403db1641f1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94090,0xbfdc31d06c009da00bfea571ac1fbb940000000000000000000bd399c98269265d00bd693d85ce5383b0000000000000000000b5dcb88581e506100b7cb70854021a8c00c7e8b3223d6fa6100c37c4d843bf185500c744939627d0df600c1e68c50b8c529b00c5768e8afd48ea700bff4310a0e0ef5b00c366594a185ff8a00bd88f9bc24f936000bfc8bf3f534e21e00b941ab37ccf930000b7a5bcdfe11697200af4472ebfe74f960000000000000000000bff13b21de2de0c00bfff9070ac0a0870000000000000000000bd4d5aa43d6b42d00bd7d90616383da60000000000000000000b7209d02f935ab400b7fd748d395a96400c9fd1a1cbb603f500c389f058e5cd6e400c952207f7c9a67f00c1f8ddfad9a633c00c786319e6abbe5d00c104c58b5f6cbcb00c5754f2460447a500bd9dab05c2e758100c1dbd0bb481874d00b95bfcf545434d800b9b7583279cc38b00af98ee2ac31ec4a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94520,0xbd228270efd786c000000000000000000000000000000000000b9a287063a439c6000000000000000000000000000000000000b398da7f097127600c521b93216ff3f700bfc20ef43a9ee6900c37fd7d4892477a00bf1f8a0e3d8179700c1bbf7f2a92f87400bd291203489737300bfadcaa82143d6900b9d4ad42fcbe4ac00bd191f530978f8b00b55f9ccd002c96500b50516b72effc3d00ab66ff912c144df000000000000000000000000000000000000bd3803d6df146be000000000000000000000000000000000000b9ccf0d1c934ec1000000000000000000000000000000000000b501c413d318a7c00c72dd19d5e5507700bfdc94beba7da3900c58fde27389e2d400bf31babbaea7df200c3ce80dc9a9fb3200bd3ec75eeb9261400c1bfbc0e06275bb00bb0041816fbfd6400bf24dbd1d0ee35900b5998defac5718f00b70ffd19f4c611600abe95ef6d8a091e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨802,94514,0xc365826b7ada77a00bd22242fc39c6d900c1d99a949bd956000bb7567013f5015900c11165d40c62cfd00b9860382b41d4f000bf05c6eb3e6171c00b7329e3ec7b124f00bb483de0d8da9bd00b1b3044320fa7d200b32b0fc18bae04000a90466f13baccf8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨475,99590,0xb5f777eae628b1b00b70390229418e6200b708b46bb51939f00b33b60f1516919900b36a8ae131b266000b3856a71baa762f7cabbba322536c82600adbf4c75fdc343a00af25dfac0e4832600bf49d2c481a86a300b9c212c59fb526000bd9e9d0c0965d5000b910dfc6300020b00bbc6902942df2f700b70c353284a29ce00b99d2f28d102e5e00b39677f820f578e00b5ed47fecc6b71100af50da04185768e00af0399e05bd670800a57f6ebdec12056⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100440,0xb33c9381498ea8d00b34562566e1d4b30000000000000000000afa409fbb317ee400afdcc8ed0c953860000000000000000000a9592ba132b680f00ab384d2c627c83500bb9e96a1176682e00b716a80a9551aaf00bb02dbaebf656e500b5503130b01c74400b91bd8dbd512ee500b34b841ac90dae000b706fbabdd711f100b10142d9090f13800b351a5fd885173900abb1b1a3116413a00ab542ce717cf27c00a1dc37cb0c51a81⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,100533,0xaf997968f30f708000000000000000000000000000000000000ad236be220ce61d000000000000000000000000000000000000a723d02dd078cdf00b905525a29e5a0400b35c763684c17b800b74689b9786542500b1a5432270e47c800b567a706ee92bb600afa1f5f4edfef4c00b34f8f1b1aec64300ad4279e2750a66900afaf58fd6f8c99400a7e1fc52b75358900a7a22f5faf86d30009f0a32c5059fdde⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,100830,0xb54e11a445ee35500afb8f5037781ca900b39fc16093467f400af0943823fa5df900b1c63be830e561100ad03fe54480a97300af9eab3cc0eab4000a97e242ef11048d00abf6137704f5fe900a3e0289241a8f6700a3db1d165c7062f009b0a4cec751f3c7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,102061,0xa9265e3f5a9f50200a92f917bff8b18a00a9359c562af514e00a560eed56d5041600a596f858c65d4cb00a5b5c27e69bce0f7c9dc5aaf0ad567dd009fd7f68ebbfb48400a1364cbed34daf400b1ab8cdada5766600ad15bc92137d6a700b10610d34a31ae400ab48510eca3d85f00af17b8895cc4c1d00a939ba3257e827000abec4a92f46eaf300a5c94c38becbba800a9174c1b489e39c00a163c87d44ecdaa00a117d17db515391009788dcb29d03611⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨286,103058,0xa56d6746eb410b000a577b86d6bb74f40000000000000000000a1d0fc18dfe4c4a00a308a9c7a2fed3a00000000000000000009b7830eaab2fb24009d4e20cbc7927f200af09c77d09b81e400a9555a30af5ca5d00ad4335e0f1d167700a790bb5d361235700ab58355e44971f600a57ee744fed0cec00a93454203ac0bd200a31e115e6df4c0900a57bbc070697fb9009dce76da8a73803009d7d04a0d7a2ae40093fd353b7b3fa35⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,103211,0xa1d3e86df7411710000000000000000000000000000000000009f42009bfe589360000000000000000000000000000000000009940c223780da9500ab4b0d829b136a300a5a5ff693d73c1900a992b85b87344bf00a3f05308eb8042600a7af02d5a59226200a1ddc35eeb14b6900a5860f3d4833bde009f64ed51f6953fb00a1e60653f0cfc96009b047d979b296210099d81ec7d9881f700912250ea2f6d5db⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103408,0xa7a25dd2e41365d00a3083683aee32ee00a5fba09baaa38fc00a135d3ad23246a900a50e2fb23cbc4a6009f27b579c36b36100a1e0d0734317bc8009ba7c52f29186bf009f1cdae96c2633f00970958d90b2c06100970f9da949df825008d11a3e4ac5667d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104124,0x9b5217a6d37ca79009b5c1c3541864ab009b62cba9fd519e70097978d0521c8ecb0097d1591fe0cf5040097f205ab0bbc6d1008ffedf8e2648ce700931899c1cc09051009365328321d70b100a505864e7acf9fc009f496811fac71be00a33a5829043b079009d7dc52a6d0924b00a149819e1cd20a3009b67390b354b095009f1d7cb41f7300a009903473045fced3009b42cf00691f322009395c7466d8c8d4009329af6116cf4b3008996f55945ac53c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104402,0x97a69b3867330e20097b20bcefdb8f3b0000000000000000000951018a67669038009533545eaf7c3a200000000000000000008db1182a5edf2de008f930150b70781000a13e84eed3cf41f009b90bf100a7ebfc009f7eaaab1f62a460099d0fa7157a28f8009d93cc5cfbb23090097b9e39e0355c1c009b679302e84ced200954a659749e4a830097bc5e45d64ba0c00910f6b6dbfcecf4008f9dea7e8c4b0e400870eee948e2460b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103846,0x95066134e02df5800000000000000000000000000000000000091675a6aadb886e0000000000000000000000000000000000008b312bb095f6705009d7c237bd998d940097de91e07fba763009bcb0fdd1fca85900971775f2218d3630099e8793d456299d00950bceffc55717c0097b7be2099122f400918e17960d8c6c200950fa3ac338bb01008d188abe7ae61ed008b65fcd9824c7ef007f0a7dbcf534256⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103739,0x99ba103f13268080095161046e6e10ac00990a9306ac5d18b009343e5c43c9b39f0097193d58d4818ca00913132ab251e74e0093ebf81595b8580008da618f060daa49009112a9abea4c02400877c6059fcc67c800837a49aa36e22d7007765fdc41ec032f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105028,0x8d24fd1aaae0932008d331984da2de7b008d3b16e142ab2ae00891b61ceae8a1180089634a0b4391123008986b0c39886ed4007deefcfd5b160bd0083227f60d89c8a600838c88061f02d6f0095f72cbf42f5cac00913adafbf45d6af009529d23aa3cd8ea008f6628e38d9bb9400932e67c0759e23d008d40888c2212da5008feb2a2a8e1e35200899d0e276aca6be008bcc37ab3f7a15d0083cb37c3aab520c007b4da518b4d2ef600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106999,0x892ea3dabc04c0200893ba4a45bc8f1e00000000000000000008526650cf6809a400856e613c92ae61d00000000000000000007974d89bdeb31c0007f2b8d51331901400930e93e2aea622c008d4ffb719716004009139e56b3a25b9e008b75c76256b9450008f3738acb9a6ceb008944478242aaf81008bf34726d38b9a400859acacd28225270087f4557fcead388007fda0b4b4bead490000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108287,0x8539ddea30b7ba500000000000000000000000000000000000081499cb1a82d0b90000000000000000000000000000000000007580779fa044471008f178eca1b81c050089595fa5651e648008d4080c9fa8efd900877b8feb1d0f9ab008b39f0a8742ddbe0085446a7033ce1730087f36c706275bdb00818d4ed54f89d6e0083f51506f572f79007b661b894420cea0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109312,0x8b196deaf9f3d3300855a4a55b2e03b500893efa114c4b20f0083777414cd2ca930087324cc3c91b1e1008137593994ec6380083d25d5bc4bb0c5007d5269a57a11ba6007f99900ca4c02aa0071cb9f2eb0c6bb10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1279799244498981760714191129520548130117812914822248102478327232

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
