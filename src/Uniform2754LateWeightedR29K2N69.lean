import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,29⟩
def factors := Factors.ofNum 4259 5102 4413

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34078fafb9968f000000000000000000000000000000000000d54078fafb9968f000000000000000000000000000000000000d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨44,65538,0xd57369fac0c9c0100d5457428fac8ebd00d5efb8eb2bf0d6b00d5b27ecca9f864200d74a641d08b2e9200d7202733ac09eba00d7b6f915339d77400d779161527ad1ef00d91d06fe91910ea00d7c4d46ef0acc7600d91f356497813e700d3296bcd128610e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨37,65538,0xd77b997ef12c01800d77e261417ae3f800d77fd2ad13e7b8200d742970b32ab55000d74febac6d1dba100d7578424b88fe8a00d32a32623e6a6d800d5163bd528e06e300d55c5272800fe3600db7d7a602032a9900d75ea9e497ab89a00db9e92e0399fcd800d77a9eb11fb538c00dbb0ee731a031bb00d780f6ad400a24d00dba2cb32b003b3100d75c5608c8dd23a00db4731ba132361a00d587377a0b818c000d73f55622abb03700cf0675cf83edf9e00d776af6e893c5e500d7793c03afbe9c600d77ae89cabf814e00d73dd7bbb54b22800d74b2c5cefbd87900d752c4d53b2fb6200d31b392d503865600d50ebf3ab1c76a300d554d5d808f6df500d90652e5403b1cf00d75a62f7ca1717c00d91d7753855e7ba00d775f030291c37e00d92a92a193f8ee400d77c0c9cd81a81b00d9218894b42564100d75796b94b7cf1200d7c3e7a010201bb00d57fbadf946887f00d3a19d0f9fcc02d00cdeaa21dd99ac3b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨44,68997,0xd70ac6f397c7fb000d70d36fed102bd50000000000000000000d55869d978df47200d569ca736ca13360000000000000000000d12ce2414b79c4400d1d42a7527b3c8200db9c799fe5a7bb300d769679d68cc0d200db7e345a0bf12f100d749e2e1233efda00db4a2b992f77fd200d70ee2e27055acc00d9fca5e807b922800d5750fe8661375a00d92a6d00f0a51bd00d32bd8e35445ff700d37ab43035e6d2500cb8556acdc773ae0000000000000000000d7021e3e3100fb300d70487037c6fb1f0000000000000000000d5485e4c7f71ea800d5598e2f269328c0000000000000000000cff0b4b6a09fc8b00d19d54367dd429d00d91e67173afa15700d76001e7a96ddae00d90a2a53f59510f00d740b97f718a30e00d7cd260f25b599000d7062df296b880c00d7649fe9a296a2300d564b4ba4925a4f00d5a30c92197d6d400d30fb91dfddf02f00d1031955635d65f00c9e6fd3ede47a71⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨42,76363,0xd516131de0eacb5000000000000000000000000000000000000d33c00ed98ad79f000000000000000000000000000000000000cf343eff1619bf500db1a115f4f3367a00d5dd7953f71e8d400d9d76c2d0cb511800d586f6631440c0400d9697a7564f7c9900d518a90dd6215a800d7e6f365a75d52e00d34b009b83ce61400d5e72205efc3e4b00cfaef9d727982ff00d11b53ab5f97c4c00c7faff51e9cd44d000000000000000000000000000000000000d5022bc32d31f6e000000000000000000000000000000000000d31a5c275e417ac000000000000000000000000000000000000cdbfd3635e55fc500d78a5373cc7d6d700d5c5e050637f9d700d74ac7372d8450d00d570d4253128a9700d5fcd06ffeda18d00d504aecb0d4d1ba00d558416752b39e500d328e1dcede6e1900d3593428141f4f700cf5463f9f231dc600cd870232637499300c724a9c32f7f75f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,81781,0xd59600acdde208500d3b554a37c2b60d00d53f38809ca35ce00d348f1b46d3ca1300d3c7122d9b4171400d1a385024bc733800d31a2e9d81164b700cfa1468fa77bb8300cffa0828014692f00cb79069d7deaf0700c9f746a4aebabfa00c34119d75e217b5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,85919,0xcf1b98cd818e31200cf2304fb2c6fe6c00cf27e4f6c64551d00cbb09dc8fdf1e9c00cbeb9f28bbd800300cd069eff60a966700c5314621de094d900c76fac46a6017c700c7e4624bf8fb59700d5bafc49c9fc3d400d165a09930d6eb300d543e9882e96c2d00cffb74c0189c82600d3a3df33aab30f700cf2b3734cfe3ba100d1c7df4dbbcb12f00cd1149cad5c7d5d00cf4ada6d13c701400c915e7f273cae5100c7b0c93697a691500bf5f3a180f2ce6000cf1c4a4cd615e0900cf23b67a80f796200cf2896761acd01300cbb20ff0f403fad00cbed1150b1ea11200cd0758135bb26ef00c5351713adfccaa00c77194bf8dfb3af00c7e64ac4e0f517f00d5197e8389d6ac700d16661de3ce0df100d39dd70175d397800cffc8a74f3644e800d30d592acfa609c00cf2be8b4246b69800d126b0680a8c47500cd1202ded0d0de400cdb1515b85f1f4b00c916dc2ee7c7c4500c70b70048f1024b00bf637af0e5bdb9c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨433,88737,0xcb86648b6b1b0c000cb8fc8545ee90000000000000000000000c93063de69e29c900c9556982a400f940000000000000000000c30b4cf050b037f00c5023318a1f839500d345b676ce3e7c500cf039b10c15a24b00d1cd7082628cad500cd648e0c9e8b9a000d121c8fc101efdb00cb964dd5ccb3d7c00cf35399c7f22b6100c96dfc7a1ddf3db00cbce0dbea5cbf0100c566b21165cc72d00c50807a68705e2500bbc61b58e42c94f0000000000000000000cb8808eabe1b9df00cb9170ce79e31d40000000000000000000c931a0d2f1ebbd700c956b54da5d58da0000000000000000000c30bbf997ea971400c502b7a7d113d7000d19ee32128bb38c00cf04b3ebd74455900d12776c7f32eeb900cd660b4c6292e0e00cf7470582faa48600cb97f91bcb8f8b800cd8fd47a402860c00c96f51af8016cfd00cb2d01cb018b4b600c56764ab0069a6e00c34ca336c9671a300bb99535d5879119⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,90082,0xc90aaa643c53207000000000000000000000000000000000000c5b16e7fdac49f1000000000000000000000000000000000000bfd92185f79170100cfc3740ef89ca9600cb65a8449316cde00cf3b40e7f087ab000c9e443004065fb800cd86577ec9a59b600c90f9b1c3752fa300cb9a98e3b771d7700c5db7f33ed6ff7400c92ac4aaeadfeb800c192492d2049f1500c14f810a231fce800b7faa2f4082d245000000000000000000000000000000000000c90bf4d21f61543000000000000000000000000000000000000c5b2a480cc47cc2000000000000000000000000000000000000bfd18396a72abcd00cf1fd4c1419b23700cb67c15655b0f9000cd94218d291852a00c9e6ef0321942a000cbf616ac4fbec9d00c910e9aa8b0c35100cb0999f1478e28600c5dccffbde4641500c78555a711ac1e700c18ed9e5290843300bfa6a8143b589fa00b7c2cd9f9482eb7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨506,91044,0xcf54593967f8fdb00c7ea980fc3614c500cdd5b856802840e00c7476f44007667a00cd1d876d3d0728400c5665956130526d00cb229478a2702cf00c32707d112c32f200c78883b8c48ee7600bd94edd4967a92300bfa8608d7e794d100b3f2fd9e191548a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92339,0xc19d86564d1941a00c1aa348f4f6253800c1b2889605554c400bf13c5a4f40054400bf3d7dbf3af432f00bf55431fafac76300b794f5486ee9cef00b9a23c5bb2c802500bb0fcace510136900c99408557e27b9500c53ce56c820d31700c91201e016b6a0300c39ec6f327aaaa300c7444e501491ecb00c1b8351f06e918b00c53cd070863e0dc00bf6458af87eb34b00c18f32227acef7e00bb362640465b15d00b9c2e04076ce2b800b19dd5209ad66e300c19d86564d1941a00c1aa348f4f6253800c1b2889605554c400bf13c5a4f40054400bf3d7dbf3af432f00bf55431fafac76300b794f5486ee9cef00b9a23c5bb2c802500bb0fcace510136900c99408557e27b9500c53ce56c820d31700c91201e016b6a0300c39ec6f327aaaa300c7444e501491ecb00c1b8351f06e918b00c53cd070863e0dc00bf6458af87eb34b00c18f32227acef7e00bb362640465b15d00b9c2e04076ce2b800b19dd5209ad66e3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨415,93199,0xbf02ac209b2c48200bf09df5b03d65d90000000000000000000bb6e67044d53d1400bba0574b7e4a9be0000000000000000000b54ab991b4b8edd00b729ed30f7eacf600c5f7fd06d3368db00c189c174e54a15800c552f8fe25a5e8f00bfff8216316af8a00c38fc3f7ba73ea800bf0ee2513ed956100c18d0c1f9ecd6af00bbc18f2662b887400bf105068be8f65000b7980fa45a890d600b7361e39bcbcfbb00adfd23ca45032c00000000000000000000bf02ac209b2c48200bf09df5b03d65d90000000000000000000bb6e67044d53d1400bba0574b7e4a9be0000000000000000000b54ab991b4b8edd00b729ed30f7eacf600c5f7fd06d3368db00c189c174e54a15800c552f8fe25a5e8f00bfff8216316af8a00c38fc3f7ba73ea800bf0ee2513ed956100c18d0c1f9ecd6af00bbc18f2662b887400bf105068be8f65000b7980fa45a890d600b7361e39bcbcfbb00adfd23ca45032c0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨483,93176,0xbb4cd2b662f416b000000000000000000000000000000000000b7fed3e0589986d000000000000000000000000000000000000b31c38b5e569f6800c3382dcf508049b00bde7d6be9a9926000c1a4c9a6b6c32f700bd3df62bb959bbb00bff37d8d1f3e6c900bb53c2363854fd100bdf6382cfa2303900b91aa9190ebc53d00bb5d354e534e6cb00b3d0f679c57941400b37fe72674075c800ab239849a9b7a8e000000000000000000000000000000000000bb4cd2b662f416b000000000000000000000000000000000000b7fed3e0589986d000000000000000000000000000000000000b31c38b5e569f6800c3382dcf508049b00bde7d6be9a9926000c1a4c9a6b6c32f700bd3df62bb959bbb00bff37d8d1f3e6c900bb53c2363854fd100bdf6382cfa2303900b91aa9190ebc53d00bb5d354e534e6cb00b3d0f679c57941400b37fe72674075c800ab239849a9b7a8e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨574,93030,0xbf8519e868fc2a500bb303849e02145500bf067a97b5574d700b98cc2f2a0b49a800bd36f593c45e6f100b7a5bf45db6fd0200bb3484c5366fa0e00b551ddb34d26f1c00b79924ab73bfe6b00afd8437aac69c0200afb79dcba383b1200a7282d0250c2e7b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨344,98577,0xb51296a50dac11e00b51afa2a666995100b5207c988e1c93b00b159946b69da47a00b18d3bfa85b8e6b00b1aaaa95063523488a9d97e4c581ba7e00abe9dc872d5e7b100ad40ef93c3d01c100bd5d3832f2d76d500b7dfe33dc29d51600bbbb6df82606c4700b725f8dcc1e2b1200b9eb5299d41651b00b5243d833bc830100b7c245e4f93004e00b1bd57c576ba8bb00b50cb14680317d800ad6f739d646a7a400ad1f6a71026810500a3b9550044aaa6f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,99765,0xb15bce47dda074a00b1655b182799d860000000000000000000add02acb99eda4100af072a3ab290abd0000000000000000000a78a85a6884520e00a95ff37308a46fa00b9bd50508097e7700b52df1dbc36e58000b917e9dbb6fcc8c00b36eb7e04bafda500b734f230fb8234a00b16c00b1dfcc5f100b51fb9ba522e58700af1bd5a961d5f0800b173269f6958c4a00a9e3e09ee37a15600a98e0c95639531200a1222f8e43fb47f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,100022,0xadc5e7b3520d8e0000000000000000000000000000000000000ab468d86e1dba7f000000000000000000000000000000000000a5583515183593300b71be6b3596875d00b17d9b47f30a2c100b564a288782392400afcfcf79468b98f00b38b17a0ff3ee5e00adcf2dac2e4c0c900b17325b626c28d500ab68acad9f3697200ade3059b1fbe63300a715f683091925200a5ff682e3117a36009d51b4535e0ecb3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨459,100304,0xb36ef0f6c79e93500ade823f88270bf900b1cb57c4fe9362700ad277c6b0984e2c00aff9a7950b6ecc600ab244e7828ed69600add2b0a861659e800a7b4df412f5bb6600ab20d49c838416600a3215ab482044b500a32cf43c03401310099624105973223e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨327,101393,0xa7525c6deb2393b00a75cb4627b1b91b00a7637f7c6b0d6f300a3a1507522d63ec00a3df173922dd98f00a501252164a8e41889d1f7cab5ec2e24009f24df68ba5abd0009f7e71c2332723800afdc67cccd50d7700ab38041da144c5c00af263cf9f52451700a973f114aef3cdb00ad3d624a1682b5a00a7682052f777af100ab1bc6400a5593500a50c502bcffede600a74c87bb819a22c009fb54352c58c3d5009f68b644669e01600970b0d2006db117⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨300,102225,0xa3aea82a10da05600a3ba6d6baf4f0000000000000000000000a11ac534ecb9b2900a1401a6e148697a000000000000000000099e4c996375164e009ba9b135ce45ffa00ad2e177d07f487c00a787451231517c700ab72d25f028c5b900a5d01d8ee6f1ea700a99004cb8674ca400a3c29eada318bba00a76cdf60ab93d2c00a158ece5415265900a3cf304345bb4a4009d22fb4339437d6009bf85be07ddb8ca009362381e3233016⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨359,102264,0xa11af9a2f5acaf70000000000000000000000000000000000009d913cacb7fb96900000000000000000000000000000000000097a99f3a469df2a00a9817c65f5fa48800a3ef979b4576f4900a7d9dda0446611e00a326cfe4854bddb00a70124aa39bd30000a120b49b6a2547f00a3da341b77e480b009dba6cf2753e43900a130329743fe465009953103ade93d98009946bde43ac27c0008fa175b2233628d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102409,0xa5f4498ed97bd1100a13ea1df47fcba000a532d9746531b49009f7a264307bd3cb00a34b6c0f1381223009d6f73c1ebd167600a12cc0d984fb121009b0edbd3aa37efc009d6ff63ab3d6d92009567b904f8480600095849c7eb8ddedf008b9b32205ace182⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103074,0x99b15bf885c74300099bdceb9d675a7e0099c61d67f61833900970df163bff1386009732e286fe16b2e009747c4d7b93d854008f6f67d346bca9f009186f5e63bd32cf0091eecce07f6134100a34174330caeb8b009d9867e660e305400a186d4ec1cebaf1009bdf59fec251655009fa009c368dd6be0099cb9dc2a41156c009d702d9495554b5009754e4bdef8c2920099afb0f1a7932ff0093185481103716b0091b9f42f852b060008936dac80abad54⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103317,0x9716ccf95520e7700971e0e6d32a3f1b000000000000000000093733ce02a8e9890093a0ff8e3f34a1800000000000000000008d3fc5a8b734233008f1fc7f5e7d536f009f92d10396d81010099ff462095c73b4009de9aa6f3719e8b00992c7873e4a4526009d06699b0b4e4d000972306fdaa4775d0099dd2009feea4260093bef053b0528a80097307124db72c9e008f7f85861db6800008f39bd927e889e50085a6ba99c5ce9fa⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102758,0x9362c6972363fd10000000000000000000000000000000000008ff495abe5d368f00000000000000000000000000000000000089cb033b6b6f8ab009bed87122f48c500097396767b354748009b2d7fed97a66cb009572ba7576f330a009945b6480bbbd5a009369d257933bca000972afd66c77018a009113e06fff2553100937c2da4dd7da25008b97190fd61b879008b184b7dfe45d45007dd1f6f97607717⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102689,0x99256843888965f0093745212904a1bd009765da80d07db250091b7049fa5081a200957eff3149a62d3008fa4e09f2665665009355494068698b8008d2ab95d4d98d70008f8832e8498aae4008720a6a18a955a4008347a8b8a0000460077503ae8bed2d23⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104014,0x8b9cacff8f92a8a008bb022a16fe73ab008bbb273f3b5024c00879b9d80398b69e008900b2827d7b603008919c051e42d15a007d7c108d5df02bd0081ba006a9c00a1100832d771609639c5009554e8a44a98c75008fae44563252e73009397e05e064d645008def2fcd90ea5550091a3ef8f87d8b3c008bc2a928647b31b008f5b81edea2308a008929944193c4c7b008b51209fa47e51a00835d0902b53a20f007b379ed2da25c1f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106010,0x87b1e8bf3fb1b900087c410f26cd90d5000000000000000000083b3b605101933900850d3d5cfb7a74f0000000000000000000791e47e358fe400007dc7c73ca084d41009175a0f69b4bd8e008bd3d1d7c80fb21008fb5e365741d98a008b07281d1825e43008db7fda798281c10087d0211d9156223008b6745c6155e3e100852cf2d0bfe7a0d00877277223eb608d007f68650b2dad39c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107324,0x83c8db4512a753b0000000000000000000000000000000000007fec9d9f4cabf220000000000000000000000000000000000007527342e3aef4b8008d88e49aeb017be0087e9627973585ab008bc6db52c53ab3100870fce5d9de42b10089c32bc20572d250083d7c9b113fe58700876c9801a6c510800812709a5befc0500083759f6293470b4007b106facaae06d00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108408,0x8991e5bcdd660830083f276682e819030087cb9946491dc37008310d948ee088380085be3faf71b9d5e007fca9c6ab5bae1c0083583a49fc8a22a007bfc096e6d0ed02007f32b28a99d4af3007160e8ce94082b20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1148588059034355065049110301835373030216731928728075236890049641

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
