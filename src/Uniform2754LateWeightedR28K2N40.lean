import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,28⟩
def factors := Factors.ofNum 5109 9152 5740

private def p28 : Recipe := ⟨0,65537,0xd1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨343,65538,0xd7a72ae3db2457500d7a8705da4195e700d7a946210195bda00d7ddc9ac85c5bb200d7e7f2f0d69f93400d7edbd1b6db090600d72c7c1f69ce18200d77e74085ee6c2500d7aaf112d3a0d8700db14b36f630920300d70b0ac81a16e2f00db644180b2890e600d7569b1aba3509a00dbc08b18db2b9f100d7a9d7c3ab1af4600dd0f359bdac700500d7f169a30370cb800dd28368b7700bac00d7c62b42e62816900dbaa21770b21c5200d12159288b9911500d7a82430c8f935500d7a969aa91ee3c700d7aa3f6def6a9ba00d7defda641d42a600d7e926ea92ae02800d7eef11529beff900d72ddcfc946397d00d77fd4e5897c42100d7ac51effe3658200d951ca075359cb700d70b9ddb70f47b300d9b33f17b7bf0a000d7575ce5366bf9600db12401bab41b7b00d7aad11098efd2600db4be279a590c6900d7f29d9cbf7f3ac00db6877bc15d9b4300d7c78c2010bd96500d9e0c856315685000d12c083230eec7b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨481,65538,0xd7a7495f0c95dfd00d7a9dab2d5f99170000000000000000000d74925395c225ac00d7546a8549870ae0000000000000000000d353af8fead130700d3fd45800bbc38300dbeaed9532958dc00d7bcbce57e82cdb00dbf9ecf3bf4482900d7c5cae02bc44ab00dbee44d10a2af1f00d7ab9be4db7c3ad00dbb6bc40f9f9dfe00d75ba942749d01900db2d54a2455188700d53bc803fb4b55c00d550681549edf8d00cd427f2050c191a0000000000000000000d7a950bbcaf029800d7abe3808b0024c0000000000000000000d74ab276e71cbc200d755fdef06676650000000000000000000d35483ff92d031e00d3fe869fda45b1100db2fb5d60a7967f00d7bec50de07d39b00db399f50a2eee4d00d7c7ea84e356a5a00db330fe714f2a6f00d7ada5adefd8d9300db1167954e4274500d75d4096eda84b600d9774b115e4524e00d53c89d630dc74900d38f735ef3e813800cbfd2d27070d904⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨305,71695,0xd5ec9f87b581ee8000000000000000000000000000000000000d528672482454a4000000000000000000000000000000000000d105d75fe3280dc00dbad651133718b400d773468dd4ff73b00db7ccc682238fed00d7434b63f35060200db36c9a2a6fa1fa00d5f077b2d96fb8d00d9baf5783dde21600d534d236a7269b600d7c7a2067277a7a00d185872b6eaa0be00d17a07312bf491a00c7eded60b08e8a5000000000000000000000000000000000000d5eeb2f383fb7a2000000000000000000000000000000000000d5282cc31c298c6000000000000000000000000000000000000cff3fc49d367f0300db0c1db1b26dbe000d77597b9e08cbc300d9dd367bc1515ed00d745220346fc81800d986bbc3e84b3fb00d5f28f7f4c210d600d917c42e88c6cb600d534a4273f3950600d720624cecc77ac00d179ff4707f6aa800cfc8de03643985400c7ae8646a7b1334⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨412,78943,0xd9330bc3635e30000d599299e61064a300d7ee18756f2100100d53eff803cbc97600d7665c0c68c2f5300d3a73150e2304b900d5bc40b6d0babbc00d1b2c2b1b11187300d3783149052f50a00cd74f1a7603a7b500cb99edb291d2e2900c37d440263ff99a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨437,84537,0xd11b328fb58933600d122af606ae5d0900d1279a493c18a8000cda4e0d65ab69f700cde25b2a118af9300cf02b152fcf9eeb4ec5d66b7dbe2abaa00c9414c2823d736400c9b4beb3d03e6ee00d7ad2c88480abf800d35ccab8cd4e81500d73e80730ad026900d1f6271146c737400d5a1d19e6ba40e800d12af3f8ff3da8b00d3c62e05a28c09b00cf0dce8bcb4bbe200d13d68a8e918a4900c9fb66548cd2d4200c90d6287cdc0fa300bfa8ec10c43d1ce00d11ba7168b2c99a00d12323e7408936d00d1280ed011bc0e400cda5d66f446726b00cde350c2fb3b80700cf032c1f71d23264ec5ddef7dc7963e100c94282f930634ec00c9b5f584dcca87800d70f0d4050890e000d35d43506fa088a00d5947b108712a6600d1f6d9316fa58b800d50a80dba8a32e700d12b687fd4e10ef00d3241ea8997aa4000cf0e4958402401e00cf9ecadab1e8f0d00c9fc9d25995eecc00c7598099861400a00bfacb735e4d1868⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨530,88493,0xcd7427b27db458a00cd7d8f76f3e3a590000000000000000000cb132e75dfd4af500cb388ec2f3026630000000000000000000c36973752b7876100c597a818803d78400d53aef4fcb753a400cff6b84aa4f564100d3be3b252cc6c4400cf58bec0355a31e00d31671fd875ede400cd8417f64b4c98700d1235053463af4c00cb5166db1f40e1400cd9c7db6d2e806500c72b3d88cd564ed00c53efee61876fe400bbddc500c661e580000000000000000000cd7543228cd548000cd7ead98d8fe63c0000000000000000000cb14134560822e200cb397d6aba499f60000000000000000000c36a6d7fe9df6a600c598d0daec4740700d38f1623640e95e00cff81eb8460c1b700d31c5389833823800cf59b7a045a5a6700d1644052c4a141f00cd8537ee2b6bfd100cf7740f0581c3fa00cb525bc22d59ea600cd0c4068407fd4100c72bef35c0adee300c39f6d9584e4e4e00bbd1fbd3b03bb63⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨571,90679,0xc9dd7d2836e16fa000000000000000000000000000000000000c76bcaa39d3663e000000000000000000000000000000000000c1264fa64a1693400d1a582fc1a8cbbf00cd4d1eaf76a32b400d12379ce389d1fc00cbbda2146842f1300cf626016151e9d700c9e7169e921fac900cd68d34a04fefab00c794a007e8d5e7600c9e9e48246631b700c32435d61932f9600c1693ecbd969fa400b7df5a1a8e357ae000000000000000000000000000000000000c9df58d4fc96b5a000000000000000000000000000000000000c76d0cbd1485713000000000000000000000000000000000000c125861b991df4d00d10b881cfaaa59700cd4e7a20292fbd300cf741a47dfce64a00cbbf6b02d917d9a00cdc61e40343850900c9e8f7d48ca427900cbd169c1296e09800c795f4d6bbc561200c93eea60f1c8d8a00c3243dbbc5c8f7100bfd9fa95bc813fa00b7c1e593398c9ac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨612,92216,0xcd53fb750fc079b00c9a60f7f718ca1300cbd02dca419a1ce00c91451fc06cd39300cb13b0a0654efcc00c7231e8379f1c1e00c90e01f440450c100c3bbc01521b63b700c54ee66f06c435600bdcad66a58829f300bbe1f10c870862000b36d781de791bf6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨457,94114,0xc32d56d29e075df00c337a405b20fc7300c33e680f392500300bf5f117035ca18a00bf9dd1322a3006000bfc1921b1c7126e4eb747814c14c0bc900b9996b0147c8d0300bb13ba29ea3583500cb449c8508f568100c5f94c0c75025f400c9ad9fd6063c2df00c5414ac7bc2b1ba00c7e87303f22701300c3430415b6e018c00c5bd5a515f9564e00bfd84236df639da00c1dd8a4330f843100bb3f30e134d8e2200b94ca86de58dcc800afeb34bcbc068ec00c3334f8761de99b00c33d9cba75e702e00c34460c3fcfc3be00bf695c05fa3ac9300bfa81bc7eea0b6900bfcbdcb0e0e1d774eb77dc8df3e2122600b9ab2921a4ed42d00bb1c993a18c7bca00cd85c16e3ba1a7b00c700b8e6fba256100cd01ebe4ccde40b00c5469ab183c620700cb253c8c6e6fca800c348fcca7ab754800c90b5d28ba1200100bfe28ccca3d44e400c51eaff136760ab00bb480ff1636b1b700bb8f6abaf37f21500b10b171b5f47fd9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨818,95685,0xbf4f0b294ace8dc00bf59f1253c617880000000000000000000bb9773313bd42ce00bbdd741f5ddbfb50000000000000000000b3f2a9165048dfc00b70951921703ece00c771131e40b494200c31d47aecd4220d00c5e0bc8a11eae3400c164f0734e9735d00c50d8bdd28ab6c500bf618a1beee427b00c1eecb55e8063c200bd06166876c6b3200bf24a4bf244b81300b780094b22d707400b594bec3561c37a00ad24838372373d30000000000000000000bf5d72d654d819e00bf687c2c2fb34550000000000000000000bbb102172c6c81c00bbf7d63c969dbdf0000000000000000000b53ef6b97f043aa00b7266e6b7b961d100c9bb245472f0d1800c32711584fc7d2800c9209b3023a1b3600c171e0cb2f7406600c743a3ceaab4d3100bf702d38870e7f200c5290bb222bb3e500bd138a7aec50e3300c15f5f4f003428400b79ed2422ae1d4800b7e5f88bc98421600ad704f4eb321562⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨916,96176,0xbb7e997b862eb59000000000000000000000000000000000000b7febdd76623880000000000000000000000000000000000000b1932b70b3a891300c399d2d4876ef7900bf3c178bcbb003b00c30a03893e206f300bd8aa63bd3ff06900c12aa8a0712888700bb88351932a2d4500bf151ea530bec7400b922dd4c8b08b4b00bb5171e92162eb200b37fc80aa00202600b1d11a5792afaf500a9255171e3d407f000000000000000000000000000000000000bb99f5d22c082e0000000000000000000000000000000000000b918d5135dbe08e000000000000000000000000000000000000b3089d938ea377500c5ec1183ee1cdc300bf4df20646f941500c53f65fee8f831700bda2a3bc2dcfcc400c3669837a3de0b000bba3d994290b4f600c14cbbab976710800b93d45b4587b11b00bd952a254a7625000b3bef089fef5f3900b517388072dfd8a00a990776c5e42d40⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1073,96249,0xc31056eb695c6fa00bb7b666af9194f700c1612d92844506400b9dc7fe86ed010500bf8b369c42af49d00b7dd9aa6afeccf300bd69934d15d19cd00b55dc25f4cea00000b9a20ca7974d7a200afa6eead1b0df4000b1173b7e39d793500a57bf4f55fb3360⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨609,113460,0xb5b2a9cf374d6f200b5c30fc46a2cccf00b5cdd4dda918ebb00b1b50a5b65bf31e00b300fe590d4aca800b316ea452ac495e4ea9906d88e2e369f00abd5cba5742ae5d00ad3c8c4a563644400bfb95d853d9b85e00bb0c9604e89eaf400bde565caaa379df00b91b37073b71a2f00bbc8c8d7c9fedf600b5d52b423910b2900b95de2347b12dec00b324d3651552ace00b54d3fdb7e7447b00ad6e84c6376cd2200abb5cde5e7732b000a1e065506540e71⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,111221,0xb1d75710dc448bc00b1e7a5bd05807860000000000000000000adfd7e90d20f23600af29ee40063d9dc0000000000000000000a71b0e6f37a271800a9279afeaf226e200bbbfe76a9cf235400b70ef4e652f0b8600b9f696b7f43957500b523fba1615a9ae00b7e60a84332c56700b1f308383206e3600b585bb2cd2ac6d400af46be4b413899b00b19cc0c83ea702800a9b002868e9e60400a7f065f0c0c4e4a009f0b5cefe0036f4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,109785,0xaf0be06ca053973000000000000000000000000000000000000ab3e25c384f1e92000000000000000000000000000000000000a3b456bb7f9266900b7dafeeeef624d800b31ef08c45d59c600b70e63fd635238800b13a58f92f32e1f00b50ac43ed13591a00af12d41ebeb9d1400b1b5dd4958734e400ab6a1c60bd7519300adda286bb8351ce00a5a2b0c4f101e7500a514f985f8ae034009b05aaad242cc30⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,109196,0xb5055763147d91f00af3a137bfcba33d00b32ad4ac4d38a8900ad596c37b56d48e00b12713dadc1f0ec00ab2cf9753d3205400addcca1ad98a8e200a777b6168a104cc00a9e3f1893e835ab00a14d599b56268d900a11111bff67daef0095bbc1fe9958009⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨311,110034,0xa72829ffce4e22000a732d079cf7c90700a739cf25ccd2c0a00a3257cc075d6f8300a35a9d7f2c28d6200a378e30404dedaa4e99cf9a586442470009d25ff44d609f17009d8d30211d998c900b122f9d92df268e00ab599db3fb8b1e900af48f76c3f2b2df00a976a698bc48a0200ad3dd1c1b23015000a73e931ed18320000a9ec566bd17501c00a38c1895208fd8b00a5c45c3c8a7aa35009dcc5777c317bcb009d094e651f1125f00931d1e15bf0cd59⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,111006,0xa3426fdd846ea7f00a34d59456df0e5500000000000000000009f5081d6bedb9aa009f8b79fc91f2bc3000000000000000000097618c6cbb71b470099763154d85ba3400ad3d362f987daa100a7749795ec650b300ab63f79855f9c7700a5914256193125500a95729c539ea76d00a354f60fad92d5200a70efd15a234882009fb2d7e89c07a4700a313f5d7ce1292e009b1105546c07f800099415379cfd5100008f52616152a411e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨292,111176,0x9f6bef51607ae180000000000000000000000000000000000009ba18251472d5b0000000000000000000000000000000000000951678c06c85ea600a95a1cb27c9840e00a393a363c9b585e00a7848cc22518d3400a1b398df47f24d500a578c1e56b220d9009f7559728d90e6900a32dc83fcd3e203009bdcf71900c888f009f3c2957f8bf1e200970b44d7aef2d150095709dfcdfeae4d008b4da77401e6bb3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111275,0xa57e5a902c9d69c009fbaa02c2ebd78c00a3acada09b2d01f009ddcf6c8795872f00a19e2ed89b617d9009b95fbd265bbc81009f46848d6fbfc210097ece91c9743c93009b433f6e35b4d7c0091ad1f9c761f14c00915f48dc2792e3f008709d73aa78b949⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112017,0x9792248f28c37b200979fe57b461dc670097a9132b07de67a00938fe605e0ae99e0093d32030881c5c00093f92173d17aa2d008b46ee499245ac2008d9ab586889bfa4008f0b4a8ed1b5d0b00a1a34d340370e2f009be41167ca71ba5009fd188fb3fd2c50009b018857d4e3fd4009db9e842e6193cd0097af273440e80ef009b5060b4080564c00950881e919122ef009732808f4f41c2b008f329305e823d44008d49d682cdeb970008378ee1a5377e59⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112415,0x93b70ff6c8001c90093c5619242f88dd00000000000000000008fcfa5b61de80fb00910dfa62ede93cc000000000000000000087ede5e26e29808008b0c1863820adb0009dbf5a8263ee1b2009901d60905d48e8009befee71ac3ac3f0097125967b60fc910099d960fee79f5270093cf3af7821eba3009772f3ae54db11900912708333828d2f00937a8d484d1283f008b7943e98e014cb0089a6255c634605d007fd1a54fd29e0e0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,111883,0x8fe58cc07214b300000000000000000000000000000000000008d168dfb480cbf1000000000000000000000000000000000000854221e7b2cbd050099d79347d714e0700950feb54820f42e009906c72dd58b7e900932362354e5fdfd0095fade3e687f255008ff1cf0bffc30630093945c197090d31008d3d7e71e0c7a4d008fa6dc5604969ae00875f809470c69ab00853e70b3b4077b800770d6f81d8ded53⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111557,0x95ec02e4376e53f00911bb5dfc705e20009512884f95dce19008f303902a021f88009307d7f1ed9403e008d013d6f4b1ca42008f9c169dfa7d13a008931dbd3efab40a008b89a6788ce03510081855c67dc4bcaa007ba40d117348990006f00be984809ebf⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,112579,0x87c061f0f9e39d90087d82b7b40bf21e0087e5a3661a659fc00837138245324e860083d96df623055b90085065df9e324aab0077ea64bc905796d007d2752c980aa2ff007d93dc989ddd9720091fb3498c82ca2b008d23538dca350bd009116dd7cf265a0e008b3251c1405595f008f0317af2c990d00087eed0bd637e514008b78d73d0b2ef4f00851692affc224460087272cc057cc87d007dd407636676c3d007300fd8ad32692f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114306,0x83acaef7acbebef0083c16a4405d256d00000000000000000007f600b9c3fdc660007fc4e6ac79afdb700000000000000000007371629aec571a0007930873b6ed0780008df3b000f05687800891d2459fc8d765008d0e3cde722ca9400872663f543dbcbf0089ec919a37b30e70083cf29f4d6c4f0a00876409656903d1e0081018984588c38b008331135de862e900079e2ceb1737d6680000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115412,0x7f9fa1d52f4b2530000000000000000000000000000000000007b77a5db1b32dda0000000000000000000000000000000000006f7ce601139cb7f0089dcef8f347206a00850f0794112e2480087ff1ed82d05c92008315359d9c0be4f0085cde5418f3b829007faf7e59e6fbff400834d8cb60e24d46007bd34d62c005511007f271a5ce5bbcb900756c0e78e8b82940000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116203,0x85beb946281934e007ffa38562954d470083dad92d7083bd5007f0065cb56628a80081a70bb0bedfc5f007b85ff967f2127e007f2778b97e969b900777918b5e87dc560079d846db65bbff1006bc75af8b0ac31f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 72944981200634246295526232855562902884333540337604366613960443

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
