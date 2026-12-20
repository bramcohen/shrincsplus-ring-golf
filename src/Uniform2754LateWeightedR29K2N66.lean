import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,29⟩
def factors := Factors.ofNum 4265 5142 4425

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d342fc2fd453a9c000000000000000000000000000000000000d542fc2fd453a9c000000000000000000000000000000000000d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨48,65538,0xd574eac8794507b00d54702071e85e5500d5f1b889f48617700d5b48fb4e898dbd00d74bb2c870e8f7700d7217f0a78c405900d7b89ab33d9f39400d77abadf198434c00d91dda3ece4bc8e00d7c6422febad64300d91ec203b42664a00d31a6837e85633a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨40,65538,0xd77aed4d167caa000d77d7ceceee893400d77f2b8557d3a4b00d7410728b0ead2500d74e6aaa0eb7f3400d7560b9c2d665aa00d31cc8ad99794fa00d50fef4888c66ac00d5563e82403bd4200db7d7ef8b89da0d00d75ea5fa43b81ad00db9e6551a0813bb00d77a65af656ebab00dbb05e7f4d8808900d78050e1f21403e00dba18294d1b756800d75ae2e1225e09d00db448ad4acaa20000d581462f401921600d72dcee17e7207500cde542f47a8333d00d776492369994ee00d778d8c3420538200d77a875baaf049900d73c8ca96b69c4e00d749f02ac936e5d00d751911ce7e54d300d30eb7f6ba33fc900d508e6ed1923c1300d54f3626d0992a900d90866015a8268000d75a9bf17285e1200d91f973a0e8aac900d775f9915b5e00c00d92c8a1e0b686a500d77bacb84530a8c00d922f03066d9f8900d7566861dcdcfc600d7c3d72d49af4c800d57a3dd3d07677d00d38dd0e6317b39000cdc6861b959ee68⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨46,69068,0xd707741e145da4400d709e374b8b7c750000000000000000000d5519c1a12d310200d562f1a2a2f55db0000000000000000000d119a3fdb21505a00d1bf3d65111482c00db997a77764b84c00d766a6b3c68780e00db7adf5fcada20500d746d4d49f6aa0100db467ff9489ae9e00d70b8ee0933f38600d9f4cd2464dfa6e00d56e30576cdba3500d922ee73e5ab2f400d320ea4d8ca96a000d35b86a823e3d9f00cb5aefaac50633d0000000000000000000d5fec23340c022f00d701c991cb0c0950000000000000000000d542c4acc3ac46b00d553ec402daa0440000000000000000000cfd3a92ad3b238000d18d4372638c6d400d91e92540cdb25600d75dd58f72e9cd900d909f122f32d43700d73e40aa50bb9f200d7cbaaba147727f00d703704f9bfce4500d761f5413a1c5e400d55f0dcb39b1ff800d59be2ac269357c00d30743a3206f77d00cfdf862e7ec2d2300c9ba1cb219f1b3a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨44,76496,0xd50ea71391003dd000000000000000000000000000000000000d33032a8cc43dd6000000000000000000000000000000000000cf1b40bdd0ee4a800db1513ab35eb5e300d5d4ad7d400fe0c00d9cddab8f719d1400d57e9caa7470b7800d960aadacb8687800d511362bd8afa5c00d7d7c23b7b7f97700d33f020fb7eb33100d5d0fd45ddd919f00cf93383b9fda5df00cff9126cff46c5500c7b6a546975f557000000000000000000000000000000000000d3f8dbd29cc931e000000000000000000000000000000000000d311b0fa7151e5b000000000000000000000000000000000000cda08a93e111d8d00d78670c8b8946b400d5bed779bb10fb800d746abaf508d43d00d56a376c99eca9900d5f4705b573464d00d3fdd6b7d84dc6f00d550443e52745f600d3200f3cee3430100d34c53431525ff600cf428252da5ec0500cd5fc92db2f17a000c703026d26f26e7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨167,81978,0xd58d0671a05ca5900d3aa1be662ea93200d536f1884302d6f00d33f69771e367b800d3b89735d335ea700d194f5dfbadc5e900d30e8330276a11700cf8e5046165b4ea00cfdb7613ee326be00cb5a97114098ac500c9b817d40d9759400c313386347631fa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨369,86197,0xcf0d3b9239439cd00cf1465ce25fc31300cf191a7a4db029a00cb934ea7654aaa800cbcba199fa92f3600cbebb95233c262600c50e7618468bb8100c74ce85cd78869700c7b8327464d0e0500d5aab3f613db4f900d1580aaf4190c8000d536c805e2d871100cfe5fb550feee3f00d3906ca721485e000cf1c4f3689d898600d1ae7c1db0c724f00cd000b5c702409400cf31ecb6309c8d800c7f9dbee7a7a1e500c777600cc83afeb00bf2eea0bc0eaf3900cf0de3dc5921f4600cf150e1845da88b00cf19c2c46d8e81200cb94a9c764b030c00cbccfcb9f9f879a00cbed14723327e8800c511f0e3d3e3b9100c74ea5c29e3469e00c7b9efda2b7ce0d00d510639d5482ab800d158c3b6079a43a00d38eeaff24fc7c300cfe70435fe8616800d3021a31c3e17c600cf1cf780a9b6efe00d117b03a5990ca900cd00b8ec6fd6cc600cd931b48bc32aa900c7fb995441261ed00c5d2fdda7210cd600bf32a127e167e7e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨425,89091,0xcb6c663dc38e00f00cb755bd5610e4a90000000000000000000c9170106b53e25500c939f4f432f82850000000000000000000c1d528eaf0c5fa300c3ce00f45a1f8c700d33537f68e8d2be00cdec1fbee4eac3900d1b3fcda731587800cd501f76087f4fd00d10fe22e97af32700cb7b952940375e900cf1f24ad8e7a36200c9512b3476e446400cba5b7d6444896100c542e7ee475962800c3c94687e57e10500bb84924a910ec9c0000000000000000000cb6df45352aff2000cb76edcf358ccd40000000000000000000c91831736d88aa000c93b334b0dbaf0d0000000000000000000c1d68553f7d99d400c3cf385982c564200d18bb3e00e5d8ea00cdee33d2041028800d1187d3c4f1bf8700cd51882a090620900cf5f1f7d6fed8c400cb7d29c9d5683c200cd75271cc670b9000c952725fb8cc7dc00cb14441a60b7e4500c543ad9bebee2aa00c32640a915bc3fc00bb5f62ddc5fcc55⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,90471,0xc7ea244632074fe000000000000000000000000000000000000c5883d0d970ab7e000000000000000000000000000000000000bf9bddb0959ce4600cfa5de4d18b49af00cb4da0f9a33712800cf251e674f63f9400c9c130d2d52d46000cd686595d962cda00c7f37119c02e3bc00cb777fd80ba09e800c5af86d4e60025800c90d37d0f43c70b00c1645778bb6274900c11f8119f3f24a000b7ab5c11b91edd1000000000000000000000000000000000000c7eca264fa779bf000000000000000000000000000000000000c5898cd2a73770c000000000000000000000000000000000000bf962115fd90b8300cf0e38cfc5c4ce800cb4f9bf8ca0545100cd798a8e7a0dfc600c9c3b9beab97a6a00cbd1ceac11f48ec00c7f5f709ddd582000c9e8344d754299300c5b0f014161492c00c760b2c9bfcba3400c161d6fbc22633600bf6c134b6811c7000b77df7d879ee8f9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨514,91421,0xcf3a7721490628500c7c25531eb5c57c00cdafe92a84bef2700c72afcff598525e00cd04cc965f0527600c54488bdda1b9c000cb06fb3881d691200c307b8ab6763b5100c75dc998adc5d7700bd5e714a584a73d00bf67a3a44cf92c600b39b7ea18cafef7⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨774,92706,0xc1709392823297b00c17c0f78e430e4500c1839a507dcdb3b00bde365bf8238f8200bf16fd95c718f9700bf2c3d2bb79304900b7589d18567148c00b964b5a2701982400b9d13104d2c896d00c96e1033ab72d7000c51ea44184785c800c7ee352c4e249c100c37536497d5ff7400c72282e9c6683aa00c188bdc8c5f0ff500c51904d4f4cbaed00bf39b8efd22b7f900c15b6f8c47f8eb000bb09caab288656f00b974b500ac1775a00b1523905921ef7500c1709392823297b00c17c0f78e430e4500c1839a507dcdb3b00bde365bf8238f8200bf16fd95c718f9700bf2c3d2bb79304900b7589d18567148c00b964b5a2701982400b9d13104d2c896d00c96e1033ab72d7000c51ea44184785c800c7ee352c4e249c100c37536497d5ff7400c72282e9c6683aa00c188bdc8c5f0ff500c51904d4f4cbaed00bf39b8efd22b7f900c15b6f8c47f8eb000bb09caab288656f00b974b500ac1775a00b1523905921ef75⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨411,93580,0xbdc62ab25430d9200bdd312337d313400000000000000000000bb3c218e0543b8100bb6862777ff65620000000000000000000b513d85a5e4164500b5f636d8ca4a63700c5c1f593c58a68a00c15ef22fbb81c3a00c52d31385cd402300bfc56fbdb4bf6b500c360c59cea3def200bddc0e179b9b41900c15af3e72050ed900bb85d542f3f56ed00bdd42227b68668600b759ed6c174640f00b5fba144d7a19ef00ad9b22f32ed3fdb0000000000000000000bdc62ab25430d9200bdd312337d313400000000000000000000bb3c218e0543b8100bb6862777ff65620000000000000000000b513d85a5e4164500b5f636d8ca4a63700c5c1f593c58a68a00c15ef22fbb81c3a00c52d31385cd402300bfc56fbdb4bf6b500c360c59cea3def200bddc0e179b9b41900c15af3e72050ed900bb85d542f3f56ed00bdd42227b68668600b759ed6c174640f00b5fba144d7a19ef00ad9b22f32ed3fdb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨481,93566,0xbb1ff8efff3e1ae000000000000000000000000000000000000b7b346e5a0749b2000000000000000000000000000000000000b1d4aa1d65f92bf00c3128eebb0e4ae600bdac4d5b69a3bd900c1704a1df8723b500bd15a354aa4295f00bfb2329a33b1a4700bb261cf7dc3645200bdb085e9a8a550700b7e321a05c75eeb00bb286275e76fc5600b384090f65ee7a500b3363b96b82085700a9cfb8956f8183d000000000000000000000000000000000000bb1ff8efff3e1ae000000000000000000000000000000000000b7b346e5a0749b2000000000000000000000000000000000000b1d4aa1d65f92bf00c3128eebb0e4ae600bdac4d5b69a3bd900c1704a1df8723b500bd15a354aa4295f00bfb2329a33b1a4700bb261cf7dc3645200bdb085e9a8a550700b7e321a05c75eeb00bb286275e76fc5600b384090f65ee7a500b3363b96b82085700a9cfb8956f8183d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨576,93413,0xbf511ec9a34951c00bb072090df9165200bdc4adc6003ed7700b95559c87f8f28000bd0a5f6cb7b4c6800b767cb5d874ada200bb05dee33e9a90f00b51c58b2d1ca4c300b75611ad853b79100af81c93850a5de200af5dc03f95491ee00a5cd5303a116c28⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨339,99049,0xb3ce73e586c54ce00b3dcd3860f0071400b3e644328e6aaec00b11e1afe8233a6500b149b3423da9c9e00b1628a39aa39ac182a97a5155d83e33500ab8b37af53f020500ad03c8a95bb606f00bd2b970f0fdffaf00b79ad7a2807266000bb7a58f91c227c500b5f44deb476832400b9a0105d9dd656000b3ecb2a942a319c00b779515f7916e2900b1724d65ba3322d00b3ba056ce367f9c00ad29d5e327c21de00abc60c73375d1ad00a3544619718fa9e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨317,100210,0xb1205c218a84c6b00b12872dade82f7b0000000000000000000ad7a5d1043fdbf900adae61b9851c4ef0000000000000000000a73886a8719ceb500a918520ba7be7e000b977c06731b9a1700b3fca281bf75e1300b7d5f5ed8b8098400b33319fa046fde800b7017ebce5a47f600b12e146ff54952100b3dae88d201c50700add0fd02188f94f00b12d712da4e736d00a983b8e2074d3ed00a936761e1870903009fbae0fe5f75c54⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨379,100447,0xad72d5132813b98000000000000000000000000000000000000ab06d249f9b42d2000000000000000000000000000000000000a50caf1f28ef69300b5d76e24478c88300b13c549dccba9e100b526a91fd4c6ae400af7e5fc4d70136a00b34438ae494ac5c00ad7a96aeb24443600b12dcb30afb47a800ab231e72ddfcd4600ad83274cb69b9cb00a5b61cba027c26a00a5861fcc3848232009bfb01d0c372cc2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,100707,0xb32bece46a613e600ad8e6b48092fdab00b175b7165a5817a00abdfd9362a4f59000af98b90dddd9ef300a9d6c0404d031cf00ad75d2dc90b638400a75b11335daa48c00a9c7c2bd9ba617d00a1bee53641d6fad00a1c3a7eddc6daaf0099043a5c411dc8c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,101790,0xa70c0de099cf90700a714621aa603e4100a719da7d58e1dc900a345726f8d1fc7600a3768643ce7191d00a3927cf69aa0734829bb14fe2940dc3d009dbda879eaee248009f23ffb5b94537c00af7f7a6637fa16100a9f5a254fb4125b00add7861c0dc1ece00a92970e0285a47d00abf9439cacc112d00a71d94901c0e13c00a9bf7c293f6b91400a3a43b9ddace2e600a701b713c569a4a009f4e54d4768d412009f0cb1244fa132a0095848a57998cd54⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨295,102618,0xa35013e1265c7b100a359742d0b77ced00000000000000000009fb259ef5582749009fed2e4fb68203400000000000000000009969df79c4285b0009b3f976a48af21f00abded91f894290a00a735befc36e6ede00ab249324b2fec4d00a56d8a9fa768dc200a939912ce96157100a35ffb30e80dfb300a71b6c8a5a23a9100a10a27c431120d200a362671a1e68fb9009bb7a3b14e29582009b728bc523fb66b0091fd7a0cc7ecf66⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨356,102649,0x9fb350d32e40a830000000000000000000000000000000000009d303b98c4a80090000000000000000000000000000000000009738ffeba79d74a00a92cd0f5bb02afc00a3825af1cb372ef00a7702973ab9cbc700a1c962284ca8b4700a58d1120fdd8678009fbc55cf7b0aa1100a36afa3659861ed009d50664921a5592009fcb44a74087c9d0097f78c8cffa37c00097d57c468ca0bfe008f2710c3932e20b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102781,0xa5807762eeff59f009fe94f9e2d67c5100a3d59f0d4e66fee009f20f617b9d862300a1f8217d931d010009d1692443ee4ea6009fc58270310b0f8009995524dc60d4e0009d114f8e426522a009505a131487f919009512715f65c11b2008b1c3e9f87506e6⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103448,0x9943389d26504e500994ca88b3271fca009952f4d05a5dcc100958c94ab72263390095c3dca0f86a97f0095e31d0611d99e5008f033c853d1a4520091185bd2ac5b290009163e1de16c590200a1e6ace99f63db1009d34e4685f68cdd00a12695f05254486009b68c5d3020eaa9009f379b0dbeb1e630099572082794203f009d11373d01df1150095f6c0e2087ad2100993afacc54bdcef009193c8657e542140091324bfd2b91dee0087aa2016cdcd665⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103695,0x9599abeb42ab7600095a48dd1a04fb750000000000000000000930c958a8ade1f500932e8ab387dd37b00000000000000000008bbd37d0f18e4dc008d97821356e385b009f2c5846564bec600997ce0143d60ed2009d6b85b2b8446770097bd785d780eda2009b832d95c23f4b00095ac032ba13d34300995cdf09c1ebadf009344c46358829cb0095b6b9426ad088e008f110691acb02c3008dae384478a94e800851e9a887e871f9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103132,0x93015e79a4277620000000000000000000000000000000000008f664bb252f006c000000000000000000000000000000000000893c843b8d9839d009b6af307bf3f6800095cc919e452c64d0099b99605a6b8baf00950f1b29cfe2e130097da320b6ed58c80093069710a591fac0095afbb410493cf8008f8bef97d2d310500930ef25b189ff77008b1ddba281c637b008979f9c67e0af49007d2a1e43aa4cd67⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103040,0x97aa98ed5ec88cc00930e752f8fe872c0097031fad26e117200913d7d3382c7f04009513cb2642bf2f7008f2e3b5a523c00f0091e7b8bd132d30a008ba81bcd53acb7b008f14a1c429111aa00858c368767a55620081a3b93256a933e00759ed5a8b1bc20b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104343,0x8b25210cf202f35008b331a5ba3d809a008b3b03d74d579830087205344e0854dd008768933754cc21200878c251e2015cbf007d03371bab871fa00812ef2484b544fb00819d6512321da320093ea6a5e884220a008f3545fc5dbbfe10093244f39eb4ae77008d627566bf4699f00912b5d16e198ec1008b4067f6ce744a6008deb98ccdf0fd840087a29dc99f940860089d55c36ef3211a0081deb0f1e031e150079802840c382c9700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106322,0x87316817c9f656000873e5c7e5151beb0000000000000000000832e4b6354ceb7e008376ec4acf6af730000000000000000000778680fcb223f52007d38638d999f37e00910a231073b8e21008b4d082ac4f3a8c008f36d9656f0ba2c00897534c99fc9db2008d36c75a0ba6a97008746f77a1004eb30089f7d74a96ed6300083a3bc9ea9fed1a0087007baf6c6fa03007dee343993757440000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107619,0x833f142b888beab0000000000000000000000000000000000007f5416808e921e40000000000000000000000000000000000007392ace576d3aee008d1554afa6334f300875942a088c23c5008b400d9692e284a00857e1f56b7d19d400893c0176650bdb6008349a85dfcc5c7b0085fb8d21fbe6693007f98aacaae52ba0008301c0f3cc5836b0079757427e3aba5c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108670,0x89195ebaca8476100835cd73fa59fe0a008740e450c719e7700817cb656c68ccd5008536626ef4eebe8007f3e5e7dc0521b70081dc864feef76d7007b5df08ab967cb6007da63eafbe3bcc2006fe163a083e43fd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 723875910542185288359860681237251873011424108291175645493101436

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
