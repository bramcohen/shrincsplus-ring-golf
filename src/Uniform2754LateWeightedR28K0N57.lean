import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,28⟩
def factors := Factors.ofNum 4288 5284 4467

private def p28 : Recipe := ⟨0,65537,0xcf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨49,65538,0xd7168b76c4ca63e00d71747617236bd900d717c2cc893220d00d754834f905b86200d75a612db85308700d75db8ec20c65a200d72a087a84c4fb200d7595bc075a28cd00d7730b547b7d6df00d953a0ad1a8f68000d5492379a20ea2c00d9bf01e197010c200d5b0c03e0e25ae200db239385e1312d100d71816e20f191c500db766f9ddecaa3900d75fd7f25a7ad2400dbcb9824175934d00d782c3a37b723a100dbb2857abcd6a2300d170906de351c6c00d713c54507fbf7800d714812fb56851400d714fc9acc63b4700d750e1443b713d200d756bf226368bf700d75a16e0cbdc11100d7255ff573e015a00d754b33b64bda7500d76e62cf6a9888700d5de4c633a619d400d5460397873678100d73ad55b9b3daea00d5ac91cded80e4a00d79abceeeb7464400d71550b0524aaff00d9078b82f5edc1900d75c35e7059089300d941605341d3b1c00d77e1b1e6a8d54900d91b2aeb54a5b1400d1427277d9e1a20⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨77,65538,0xd74d22af89bb1fc00d74ed0da49739420000000000000000000d718900a4fead8900d7205da57a692520000000000000000000d378d8e8e16376600d5008f8839973ec00db5e62bda825dbb00d74064bca0bb53400db75b0abded168c00d7531f1a3428dc700db7d683fe98b62100d74ff6b597ddbe700db66a0deaa07ec300d7255f0414ae94a00db0cd2a669b5a2700d52f9a4592d774000d5cbb454234a0e500cf13800dce4a9a60000000000000000000d744fbb51c0577000d746a5c4c630c880000000000000000000d70f7d1634f248500d717380d66151060000000000000000000d35196d950400bc00d3d86dafe4dc1a300d7f3a07e38709c000d739db74bde428c00d90ad8adfe0ab2300d74bc84978e29a200d910d5db77cc77d00d747c8d3fbdf27300d9013912a3768f600d71c2d97e0b509400d78128033130bf700d51ad12ecf4829f00d33af61b51a7cd700cd25285b3ea030c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,70122,0xd5b5f33d4838fc2000000000000000000000000000000000000d51c2953cbe5f35000000000000000000000000000000000000d14e4e57cb8193b00db5e789968e4ea300d731ad7dc35e89300db3fe2a733eadfc00d7128ef249fd81000db0f175824fb7c900d5b8e87cfb1e55f00d997657c8e4af7f00d52619613d02c1900d7ce2391680902f00d1beb3f6d41867e00d33e2e0fb41848200c9dfda30ebae5f5000000000000000000000000000000000000d59cfb577837ce6000000000000000000000000000000000000d503d50bf7f1d2c000000000000000000000000000000000000d1000365d3ebd0900d7f88458d6183e700d725988ff23b1cf00d7cdeccc9e813ca00d706210149c18f200d78899bc77cb74900d59fdf55c12662f00d7282f73cc7814500d50d8351d2c38b300d550246e6c1b37d00d16be689d9099da00cfb80441aeee88000c918ff9558fa756⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,77629,0xd73f228f003d43a00d5587b05e9445ea00d7081c322ed7c2300d51200c89da9a3d00d58ebe934df93b600d37644f09fe69ce00d5069d2360be73b00d1928f893e2b56000d1f3dae6f1dabca00cd895a1b30c988800cbb8bc3b12855da00c512ed4f487c820⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,83278,0xd10b0489c48762300d111a3c25fd9cc600d115fd21cc04e3300cda7277396c15db00cde014250eef6dd00cf0041bbb81650700c70c7b22cab3a9a00c9650092fb5883500c9dec462cfc78db00d77dce07ef943f600d33800b756b1b9300d7203b3efc911b200d1c9cff0d5a4bd500d58356d0c53ed6300d118f3aa588591d00d3b4976e3f6f0ff00cf0a8c3a793161a00d148219428a642f00cb14a4e5aa339d300c96b9bf4fa6e6db00c11f13abc7ce5ee00d10973c1888e8ce00d11012fa23e0f7200d1146c59900c0de00cda3bda31714ac500cddcaa548f42bc600cdfd19a6f07fef600c5ffb4da2e7d35d00c96046300ca1dd900c9da09ffe110e7e00d51625e4e2d529e00d3366d39501f78600d3a618b0e2ee69600d1c775fd74bde6f00d31ccd67e8b49c400d11762e21c8cbc700d1436b32085e20800cf08d752395b08e00cdec39b8cd49d4300cb1247b432d84a500c701a9ec05a97a600c1158dfcc7776ab⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87186,0xcd744f4ffdcc6b900cd7d02c29e5c1af0000000000000000000cb252b60e604aea00cb491e404b7b1bc0000000000000000000c3c1a1d0c9dadc700c5d941ed6177ff300d528bbc7560731100cfdc5f38549bbc100d3abd6082ac38ec00cf4d23e287d973f00d311b04f795c28900cd830cb22a4892b00d128aecb16a972400cb60f9192fdaff000cdbd84aa9f2630c00c752f8565c7483000c5aaefed171211f00bd5e38cf6f818160000000000000000000cd6f5afae75cced00cd780528e87a8ea0000000000000000000cb1f9cbabf8bf9800cb436c93377fbb90000000000000000000c399bb62753aa9400c5c71aa9315f5a200d1b1bb95879aa2000cfd73f2b25eadfc00d13a573aca9345800cf495a6f9c2410b00cf93a5ef94384f200cd7e08c800adcc500cdb8402ccd0489e00cb5b3132049f38200cb4d26d40dbc29000c749729eac824ea00c34094ce489db9900bd2cb88bf3813ff⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,89405,0xc9f7ad2a17f8c82000000000000000000000000000000000000c794f3756718e4f000000000000000000000000000000000000c17e9765a7b125700d1a436fbfc68ff500cd4e030696e177400d127986d1d1cac500cbc775f2680342900cf700b1d4e7e8f100cb007fcf5db1dd300cd83109c45e6aec00c7bdacc24ffb51200cb14a0917c7596500c360a417536133f00c1ffe021b30a6e800b96b1a47821ddea000000000000000000000000000000000000c9ebc9d3e60feb5000000000000000000000000000000000000c787770689b4c02000000000000000000000000000000000000c154054b9a7ced200cf33a4963d6c47400cd47ef62fe11c2b00cdb325d3017dc5300cbbe6feaf4a74a400cd0fdd66e3bcf9700c9f5049e88cf3d500cb1fa88a55236a700c7afcecdb08e00200c79e720de8a3fd100c34a7d23209421100bf79bed6220c5c900b929de3b72b1514⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨461,91085,0xcb9c915f7bf804800c9af91593daa94a00cb1e24fc9ea19aa00c91ed52074ce4c400c95b9f15396d1cc00c7352521965673f00c75f5ca34433a8a00c3e7e62cfa623ab00c3cc58ea7d31b6000bf0ecf637af95ee00bba15e7b9b0904500b3de4fb399ca72f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,93124,0xc34d6cc58fc148300c3585d43ae1cfe100c35f8c8c3fbfe6f00bf93ab1c7cfc06500bfd8a90e1cb30a000bffff896fb21a5e70b7a327bb0bf3de100b9f6367de06e51500bb4ef007a820aa100cb58c81f3db9b4900c70d707ae246cf400c9cdc16a9a0e54600c55b37307353b6b00c90adada5bda1d800c36471a3ad0581b00c5f1c58ae52bf6700c10c7546249d4f600c31633b34880dd900bb823e355727b8a00b9b95d393841d9700b15cccd7a626c5c00c3539f7de99215b00c35e8ffc07edcb800c365bf449990b4900bf9e893a041dd9a00bfe3872ba3d4dd400c1056b5a4121bc970b7e05cda55c849d00bb04f517332348300bb58c9dfeb0cc9a00cd68656f67ed55500c7119d21e381f6e00cbe2aae505f86a900c560ae6617de40300cb16f0b3af7306400c36aa45c06d64f200c904284a93be76000c111e454e82e39000c522cd1aaf1173b00bb8c180d9a13d8200bbcd5a4a07a614d00b17773b43dd0d62⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94776,0xbf80b160d731d0c00bf8c939a993cc8b0000000000000000000bbe8a5e1d641b8600bd1b843c6f51dfb0000000000000000000b555faad12d3b6300b754c55aaf30a3900c7977d51448fafd00c33c233d2e0fb2e00c70c50209b4d94400c1907a48a010b1300c531ad4a02ae74600bf94db2718087ed00c31ee8c8a587dc600bd35a6a5db1118600bf614aeaa65180f00b7e2b106333b23e00b72521a3f9bfbed00adb820cde249a100000000000000000000bf9045173b3843e00bf9c4c0257a6e6b0000000000000000000bd028e6b627ea4300bd2a2f3c78c76710000000000000000000b5a445329de1fac00b7771e86c3e8b6900c9a9f1a62ac291a00c3467c71a51ee8b00c91876e195561fa00c19e4157c5a18bf00c73f853b14bd8ac00bfa4ac8e775ae0600c52be7237bc6fb800bd44986a6d2e4ca00c1714ae736c9c1e00b90372cb1ae69ac00b9326821fed745e00af12ab73d7e1ba5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95267,0xbbc81ecd0e41601000000000000000000000000000000000000b93de4a28fd9e89000000000000000000000000000000000000b31f8771233da7000c3d5d5988f8671600bf6bb6bd246ccbd00c3345cdc33b8c9a00bdcbde7ea50501e00c15fe4dccce7e8f00bbd2e6ddaac115d00bf4e3dfa7b691ef00b96675fe65e597c00bba7f8df095afc800b3ff528b3533ec600b36258f2417c5e800a9d70f48c0a4e08000000000000000000000000000000000000bbe6f7dcb9c18b7000000000000000000000000000000000000b95b89544eaa644000000000000000000000000000000000000b36b84e059e0dc000c5eb1cbcf04670100bf7f455a2febda000c54253f0ccb070100bde669617cab2ed00c36fd4a22ccf89700bbf20d5433bae9200c15d61190b6fe9c00b985241c59f08cf00bdbb2c4c632f73500b526a3b9da1557b00b57265297a2398900ab3ce8730d3a88f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨817,95287,0xc31a8badd582d8700bbc434357ccc34400c172c360fdc7e8900bb1fb38a79dd77000bfa648fb59bcdbf00b926f0239e9e6c500bd8cac35014639300b5c19a24ada41ae00b9e1c40b6bd753d00b12bece1c1691e800b18a041c71176ba00a74396babdcbf2e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨463,100690,0xb572dc8cc97f8c300b57ed5f3b01aa9e00b586b338612ff0700b1bfa911e6b48eb00b302ab21718cf9400b31684d324d0a4970ab2451c2cb41bd200ad2c6b33269e58500ad8d9d64c06f97900bdfb66a77c78c9d00b95856bce39f53800bd3af20903ab2b500b79bba082f1c54c00bb535be4ebdd16c00b58c0ed8b1a12b400b92d35ab89defed00b3231d7c544dd4c00b5597aa4dbe94e000adc91980d33775800ad4e36301db053d00a3d3391af6e8347⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨304,101479,0xb1c36b0646315f000b1d08fef2927c2b0000000000000000000af20d2a137d52aa00af4a01d08f3198e0000000000000000000a7be4d3df72a62800a9990b306686ddb00bb33b00bac1f44c00b59ba1d7b9b226a00b97bbeef3efac3a00b3ea29a6580d1df00b799bd10f83852d00b1d9b7c31786d4900b57380d8bfd78b800af656afee288c6800b1cd0ad46b1bd3500ab1fab712f7c2a800a9a8a82fe53e1ad00a11c3be40450275⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨357,101498,0xaf1b66fc3796f88000000000000000000000000000000000000ab86eb58ef9e587000000000000000000000000000000000000a56f410efd01fa100b776de09a5c9b7900b1f1cff121ef66200b5cf5eec620ec2c00b1294c1a65d44f900b3f6de1dba0f58b00af2191ab5218e2800b1cc1f8db0e6e0b00abb32e50530284a00af1f0541535cb6600a7358781383359500a5f7accf630f744009d35120d9a59072⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,101711,0xb3d02fb12917e0900af31525d1a07dd300b31e0213eb4722800ad6b511114b657600b13440b4eedefc600ab5e034a004b8f000af14374f6c109ec00a7f4808c7e1db7200ab44668f9dcc31800a32915f820bd7ef00a3163c2307406c400992c872cd2ef642⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨288,102882,0xa78104f7677f5d400a78d67ac70e6af500a7958a1a7721f1e00a3c056f09b2faaf00a5038e8e741b7f300a517b84ce50efb3709d0d5c3b932c5a8009f1f0fc0c8b9e4e009f7b06cc3c2144c00b1207451bd0ccb700ab75cd76151537d00af5e62b54e1f11900a9b551e220fe34c00ad7125e2671674800a79b14d94dda93c00ab3ee92b9565eee00a52483c209f199900a75e471fb3a3260009fb34f564c9b0cb009f4594fb89473180095b9813fa5a8f04⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,103816,0xa3d219e4193b88a00a3dfbac9b061fe20000000000000000000a1206787c05899200a149fb671c7fc4b000000000000000000099bf257edba3a74009b905b41fcac21f00ad5ca8bf85a3eef00a7bf03d06c5695f00aba47450e3fa42900a703e7a13e1ed9700a9ba734dfe6bb1800a3e938d9d3aae4f00a785dc3ac12a9fa00a165a9a0107877d00a3d38f195b910ea009d171db68724c55009bb8f6f4b9f2a1500931deaa5c90ca3c⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨320,103883,0xa123b1073e9e1150000000000000000000000000000000000009d884d9951092ad00000000000000000000000000000000000097770a5b698aeb900a9a67de1a8427a800a50d1a1dad4138e00a7fe24becdb982200a339d7dd8aae61900a70e1eefac84d7600a12a11f2f4e717400a3e206daf0d7042009db4d367bd91b7800a125dc328f2309100993452bdfbd782b00990b0000c844741008f4066de47a5afc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103974,0xa70419f32a2bb2100a148ac83eedebb300a5399cf95aaf9a5009f7ea953861297400a34ad0cb63131b6009d68eea78558a8d00a122acc02ed17460099fb9940b5146c8009d517a74b4fbd4e009532652b2a18e6800952cd4a2764d791008b293fc49f1a4b5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104616,0x9982b57cceb578000998eefb2b5036cf00999718a4aa82a430095bbe282dd81d470097008ec228e5b7700971420595fa86e4008d6e1ce17d4354a00910c0f8f56aa3c800916481b6079e07100a334f34f43ff90e009d84ca893feafa800a170720b75bcf08009bbe7a8f707a176009f7d4a8eab57d9400999c800215032b9009d43b3cb35c46250097206ca21f9347900995d323f739676b00919c9a642f80c71008f907b5e0278d0d008334bb86a7446f8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105234,0x95ae900f4bdb5440095bbf202b35dc25000000000000000000091f6df09a4e2a68009323f32b24da3170000000000000000000893a1efa9037747008d15dba797f138d009f57c9002f42ad60099af0b0d7c9bc93009d97ca237c310fa0097eca85e965d034009ba4e1748e38e2d0095c52246bbbab520099692a9b936f5ff00933e84d9137ca370095984f7d8d17ba6008dad3135ddae86e0087b08ccca3e84b8007b697043a24ca90⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105456,0x91e1ea51c3d7b690000000000000000000000000000000000008f22ae098a250f8000000000000000000000000000000000000853a74d3bd8b5aa009b7ad0991897dfe0095da82263c35c7a0099c02daf63239e800950e6c26d2d8e660097cc9ee800959de0091edac0943d738a009586bc989aacd47008f4c47c109e851d0091a5d5843b4ae6b0089447d93a3401d2007f4ebdaf6ad3c0c00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106246,0x979b662fe4a8d39009300da9202238ab0095e163baf2d0aae009120a51e634c1440093e350b77f4b2a6008dfc418a860d0d6009183c3ec08d7b0e008b2e286355fe744008d62094e285938e00816d749d64bacbe0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108588,0x89a3e0eee3a5a270089bb60ce0ce12520089c8af02ced98780085305376caedded008597467a59b5a8a0085c9f58ba04d5460077c3927596ffd33007d141a3899ed76d007d79fa138c4c1fd0093ab36ebe079f30008f08456acf0c62f0091e53f434f8a22d008d1e22a56021b20008fcbef0b8ef99950089d1bfee4207bfd008d4912807fdd3070085e9fa9166c77ed0087a4b9284ec52bc007db63451cdf1bec0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111815,0x856d4619a9d58f800858126fb6631a9300000000000000000007fdf94af1f8283c00814e5f7db474dba0000000000000000000735424ac64a068f00791cb54c570ae8b008f98321002da8360089f2af006459c59008dc098e0340cbb4008903ff35bc7685b008b96c0b5866949d00858e5304489b9910089170b3eaedc9090081889a170bb7d4f00837ffe6afbbfb5d0079c3dcd743addb60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114436,0x813b52ecbccbf440000000000000000000000000000000000007bbf97c170536510000000000000000000000000000000000006f5ebebec867b32008b6c268810fde8f0085b863ee2e006bc008986889a4838ce70083bf0fd69d6cef9008757df8c816d514008149b7f78333ac50083ccf1008bc0a78007d30fa0a192ae2a007f5035a986206830075545cb363bdaab0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116404,0x873581760f876a50081737e7931f74ae008545c7ef1205dc8007f7139f6ed008f3008317784ee4a2e9f007d063b22cef272b007f683bdbc6257d00077a2c7b414c78b20079f7e83f844c154006ba34ec64a74d7e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 7272367905301216765699106498701043221379560725729222762116203423

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
