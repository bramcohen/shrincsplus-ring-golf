import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,44,29⟩
def factors := Factors.ofNum 5022 8796 5623

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d514408c1531c07000000000000000000000000000000000000d714408c1531c07000000000000000000000000000000000000d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨337,65538,0xd736b36027ac8cf00d711fa35262757d00d79eaadd2543c6e00d76dbd74e8e4a3f00d9143cfb96900b400d7e4cf5247145ae00d96e6a04fdf34f000d93c8ba909214e500d9d90a08cf5781e00d978d005e37e28f00d9ccefb18ebf85e00d32894e6a91f74c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨259,65538,0xd92ff8d59ab0b5400d9321dcf89868c300d933865cd4f434600d7f8a932913bbaf00d9078555d33519b00d90de59f7e6e18000d3406107361d90300d5771a965c9199d00d5ebbfb57053f6b00dd3590c3fb2bae900d91c6814d1252a500dd4f449b7ab5fa800d931df15cba953c00dd5be2324ebb96200d9347c0115f0df300dd4c1b95f8e850400d911f16a1035c7a00dbf3230d9133eef00d719917b55fa00900d734cba7d792cc700cdade4a2214cf5700d9307735ac90cef00d9329c2f9b66a5d00d93404bce6d44e100d7f99c31d2e9d6e00d907fed5740c27a00d90e5f1f1f4525e00d34348fbe3c646500d5788e90b365f4d00d5ed33afc72851c00db6f0e5f8a9ff0e00d91cd521bba253900db8e1bc4747f59b00d932572a00f1c4f00db9dcc5b7a4667b00d934fa6127d0f8c00db8c235b997715900d9126ae9b10cd5a00db298c701217b2400d71a4b7881642e300d55c76ac015037c00cdb227a2ae726ff⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨261,69509,0xd78977760f7d5aa00d78d63edfa46fb00000000000000000000d5df65f9271e1e800d5fb17b5446dc5d0000000000000000000d1120e675c58b0900d306aef730371b400dd3c70734aec53000d9148df8cb5696100dd2208c8a49408d00d7f2a959ea08ee900dbec0b1ee074f5b00d79014dd39e7fad00db6ea06ec95dbd400d70689cb46930d800d98e7f9ad90aa9300d36bd7b480e5c1600d3258e4e339400a00c9e0f2207cc22ce0000000000000000000d78a6dbb1a3fd5800d78e5ba916db84d0000000000000000000d5dfae1158546c100d5fb698b0d654030000000000000000000d10a5ba1ba29cfd00d3030ede097c2ee00db7b020d0039b1a00d91563142ffbbb400db5c7f60a82498000d7f419bafb19be400db288b12e76c63d00d7910d97305f95500d9bbf202bc04aa700d706b5cd5729a2700d7e3c77dfbea9aa00d3685aaadc8e10600d15b60281fef56a00c9a5b2864bdf37b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨247,77263,0xd56f33058ea6cc2000000000000000000000000000000000000d37ebb3f1547f6c000000000000000000000000000000000000cde7f89e2237de400db8f6020ad9ab9500d7502f41fac062100db472c1b446ee3800d70d242ca01c48a00d9e62a31e9b896500d573140123a025b00d9365f1d8aeef2e00d394de0450fe16a00d714957414160e000cf9b9730a3fe1c500cf5fa587cb945ca00c5f5bf4105d0e6f000000000000000000000000000000000000d56eb80179e0f44000000000000000000000000000000000000d37b5f26fc5a431000000000000000000000000000000000000cdc97ea61cbd14400d9e1cab5e4c06c800d75119751b9d5c800d98c5fd092ef55900d70d892021af20d00d9278d3f724e43b00d5729b37fd3e07900d77b767801bfd5a00d3918740d18059c00d553bc519a3ae4b00cf8be116826ef0400cda70301dd622c200c5b4dedc48d6eca⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨379,83036,0xd7c573ea6363aff00d531b31534c0f6200d75a36fcee1e17200d3c248f11b4efac00d5d75164de37f5700d314f3df690f6f800d50eadf5579ff0200d1015877d7f6bcb00d19cd2913fa54dd00cb6d97ba781935700c9bd67c094b2d5c00c18b6ec7d1f0953⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨463,87601,0xcf5309ee039a50600cf5cd6cbf7539e000cf63468c800b47c00cbce8cfed3d335800cd0baa67c2d19f200cd20667b7cfc7b556c3f95e69e1be7bd00c7474ac6dcf501e00c7b876c2526001900d720d0c37be211500d1cee3de1421c3600d59c9905ec1502300d13fb55bc48397c00d501f377b77a6d700cf67a926bae5d2700d307eff4447349100cd2d8ecc389a5bc00cf50129bc44662300c7fdb9da742a0d000c7232a1641fe96400bdc771031a902f400cf55f5f381fb44d00cf5fc2d175b492600cf663291fe6c3c300cbd4472775b6d2700cd0e877c13c36db00cd23438fcdee49c56c50f746c9c22a5f00c74d9e615817fb900c7beca5ccd82fb500d70196dcbf130d800d1d23a343a07b4100d5722395e6c384600d14210dab9ee90c00d3d114826809d1f00cf6a952c3946c6e00d1e05dc8319794c00cd306be0898c2a500cf37f14f5f5e1ae00c90206ba77a683500c70555becd553a800bddb6687d1f3a49⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨507,90864,0xcba58f56925181700cbb1238bc95186c0000000000000000000c924fb1160409ae00c94fcc1777670820000000000000000000c1906b180ee49e400c3aac00b6a1114a00d3858134216591800cf3392244bf9a6100d30c34b2a86500100cd98f9695fa1c5300d142eb3c776265800cbb9310ed3e8a4700cf437b098a99af000c96c4cfaa67dd4a00cbb17458a85d41300c5341181e045e4600c3626907bf07a5f00bb0d1d6c9ed675a0000000000000000000cbad145a8cbbe6e00cbb8b9dc0997a8a0000000000000000000c92be8036b8deb000c956f3cef82db2e0000000000000000000c1af6fd47f9eb9000c3baf0e581ccb9000d35c4a493facdef00cf383a6f77a403b00d1e286b3da65b4300cd9f6917e6322ad00d123b752479874300cbc0d328081028000cf26641229ff5a500c97399fd764b89100cb8efc847174edd00c53cc29692a3d9600c3469fc30021f2200bb13ee00125dcdc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨539,92458,0xc905d90068a544f000000000000000000000000000000000000c581786579cd47a000000000000000000000000000000000000bf4a6bd2b21acb100cfeb0f2eac8256100cb8101aa994edb000cf4ca993adfe45000c9f7bf7b59514fc00cd8a8522cb6202900c90b77e286c04c200cb87014fada8ac200c5af1d80425948000c902f6f9426598e00c137e1b50a9864600bf9d57e3baffcff00b71ae48f4ad87a3000000000000000000000000000000000000c90d366bee7a5b0000000000000000000000000000000000000c58f188ec1b78da000000000000000000000000000000000000bf65a8ef748c57f00cfb7a42a5f16ed300cb8a469c7e998bb00cf2b9715d44758400cb023a6850543a800cd64ad4553bfac500c912e7e7a104b4500cb63ddfe893fd9100c5bd420d7ad3d8e00c7dc0e82296ff3900c14758ebe06cca500bf7ea58c404f47800b726ff6c8e10e65⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨757,93387,0xcfd7b215be73a0e00c7ed61e83e0324100cf3bf8fe4ed300200c73f739e480b4ee00cd7075115cb051700c54d8ab4997e85000cb61cc1485230c100c1fe64c2f422f8e00c7b1364085e357f00bd2c53ef1a9e4d600bf4dd7c5b1f66e800b318847bfb0d879⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1040,94423,0xc1610bb926ebac800c16cd938df0cd0e00c17499a7fd73aea00bdb0af107660bfc00bdf8db4ed765e2800bf10fd68e6fb5df00b711471bcd7e43b00b91decd01a046ee00b97ae4c772968b600c978f56170894b700c525047871f987d00c7f25ec6058473100c374aa527eb779600c71c74d42ba29f400c179e1a349bd4fc00c5081033b580d5500bf1e0999b6eb0e100c12f1831d6382e600b9b3ca8e758effc00b9100e26a7a36b500afb2c413ed0016e00c1610bb926ebac800c16cd938df0cd0e00c17499a7fd73aea00bdb0af107660bfc00bdf8db4ed765e2800bf10fd68e6fb5df00b711471bcd7e43b00b91decd01a046ee00b97ae4c772968b600c978f56170894b700c525047871f987d00c7f25ec6058473100c374aa527eb779600c71c74d42ba29f400c179e1a349bd4fc00c5081033b580d5500bf1e0999b6eb0e100c12f1831d6382e600b9b3ca8e758effc00b9100e26a7a36b500afb2c413ed0016e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨481,95216,0xbd9827be06afff300bda4d26f487715e0000000000000000000bb084d60dada22300bb31b806317af020000000000000000000b385a4ecb4f20a800b579341ace2c2f100c5b1c1b09461b9d00c14ff5e440bd3f900c51c9a469e3adf100bfa8671bdadca5700c343f8d6e04ce0200bdada642ef5d14d00c1322d1e143255500bb4d52a5a88fd0a00bd81fb944ecbf1300b70bffa73f01f1700b549556ccf78a9a00abea9d2e4ca46930000000000000000000bd9827be06afff300bda4d26f487715e0000000000000000000bb084d60dada22300bb31b806317af020000000000000000000b385a4ecb4f20a800b579341ace2c2f100c5b1c1b09461b9d00c14ff5e440bd3f900c51c9a469e3adf100bfa8671bdadca5700c343f8d6e04ce0200bdada642ef5d14d00c1322d1e143255500bb4d52a5a88fd0a00bd81fb944ecbf1300b70bffa73f01f1700b549556ccf78a9a00abea9d2e4ca4693⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨553,95186,0xb9e6378eb6789f9000000000000000000000000000000000000b75762db06028f0000000000000000000000000000000000000b13688eb24f87ed00c1f0233edb7924c00bd8052bb08ff4d800c146373c3d384fb00bbe7379ad470b8a00bf75d6a855e84de00b9f1ade2cc42f3300bd6606f8d5cdd8900b782912acfe89c100b9cbc99807427d400b31484c49369f0a00b17004c4117630400a7fa7596acc74dc000000000000000000000000000000000000b9e6378eb6789f9000000000000000000000000000000000000b75762db06028f0000000000000000000000000000000000000b13688eb24f87ed00c1f0233edb7924c00bd8052bb08ff4d800c146373c3d384fb00bbe7379ad470b8a00bf75d6a855e84de00b9f1ade2cc42f3300bd6606f8d5cdd8900b782912acfe89c100b9cbc99807427d400b31484c49369f0a00b17004c4117630400a7fa7596acc74dc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨687,95041,0xbf1d6c8588df1ea00b9ba7a97a1e66ae00bd77a7dbb12d1c600b918932fed3e63c00bbad7e0b53e5d4300b71cd291f01e89800b9950a25dbf7ef400b3a6231200cb15700b5eb9c6c693177e00ade70d98ed828d400ad7ce0e2561d42f00a3bd76b188c0eb6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨374,111428,0xb3f3c40999a3c8800b5032bc5a383cfe00b509456990fc28f00aff8e2a1dc3ae8a00b1294f39d300dd100b142dfbd948685056a7bcfd74acaf04100ab0bf5cd18f805100ab6863625ec430f00bde020a5b527d4700b92992a65bf33da00bd0cb46f7bfcf5600b73f6b5ec52a7a400bb016ad4f82d17a00b50d6d58f41a1fd00b78fc0210ab0e2b00b15318a7a65fdd400b37b4e6b9796e8e00aba0f478547f56b00a9f415f92ffe56d00a12323dde08144d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,109741,0xb10f29ae4489e9e00b1187c11a58913e0000000000000000000ad25da6c2ad364f00ad58056e1ab70ee0000000000000000000a552f0ccd7e37e700a759885245fbcbb00b9ec506f621b6a300b53069536a7b70b00b917d21be3cd91500b34c386384876ed00b711d1e6907087e00b11efdb86797d6900b3ba99acc287cff00ad7980159e68dcb00afd52745471c2f100a7f4546f154454300a730dd7270e15a6009d53a248dafd111⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,108639,0xad346a0f8a3a20b000000000000000000000000000000000000a9712aceb39ad49000000000000000000000000000000000000a30bbe744f91cec00b706e8067b3e44700b14436c7860164800b52e626165d7bc000af66b437200d16c00b32d22c5278768e00ad3c63b434c173700aff24a6d855d3ad00a9a42271342584400ad105c214d6f44500a3f2566651747a200a35e2d4fab3f5ad00995ee232fa4df43⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨389,108132,0xb32248a47487c8800ad63f534962bdb100b14f3b6fb4e1c4c00ab8b61fa33bdfeb00af4e72951a5b58b00a95c446dafd26d700ad117395d06562e00a5b989728c47faf00a91b6a3d0997a91009fa001bf238e39a009f5e268971d3609009533698e88c151b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,108874,0xa55b38dbcac3ca500a5678bc0cb4f61d00a56fa3cc2f67d4a00a1626e14fa2357400a1a0ddb6bf201ca00a1c470f8212dee256993589d9a064f14009b76b6f70c5b283009bf77e18bca5beb00af4563446c66d7f00a98a2d2237c5dc600ad7404b7a9c802f00a7b04db228cfbda00ab6c28ab30131c300a5752777b6ffe0b00a91f173ab8bce5d00a1db041b61ef44b00a51134fe2634a7d009d232720b57563b009b6677ce085bffb00919099491afaaeb⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,109643,0xa180dfd0dcb9e4300a18d9aebcc20a6300000000000000000009da02e48752eed8009de63ec2f6bcb84000000000000000000095df8867bc67fa60097e62193e205e4000ab667252eabd9d600a5adb54c81e7a7000a997a27a07aa38400a3d55c3cd9b72fc00a78f67a1d74669000a1967c29ef5f37700a54237560c9fb02009f0a7f314ad837400a153a9a351150b800995f085b9ff28ef0097b9ca071dc7f15008de092cb96d8707⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,109632,0x9dbb1c3c1732c870000000000000000000000000000000000009b072936e0122e0000000000000000000000000000000000000937deb9aabb2d6300a78d3803b2016ba00a1d91533b733c2600a5c4b0ede5367be00a1036528057de7300a3bf0acacc1e61c009dc63b2f6e77d0d00a16e614b6ccb8d7009b2ae606ff7a8e6009d8cbb37e8d33510095608b036b7b0bf0095018f7dca7ca560089f30b9f3c3b20a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109620,0xa3bf3a82f23df63009f08760d7a592a700a1fd864aa30e1af009d21e093982b224009ff5e4ad63ebad90099f8b9321eaf8a2009d9548a4857f6d700973ca4766815fc400999fba58b0d3aa800912a0102d10e4c7008ffd330113108a900859a393bab9191f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110277,0x97006884840c8dd009708f5247c017a500970ea9b881d450d009309500bee5eb9c0093347fbdc3fd17c00934ce9c101c4aee0089da58c72669ed0008d2248da2c2bcd1008d784ee731fd034009ff4d388ed3ab51009b276e29ceb1d0d009f1abf6cc3809980099400ecbf0b0797009d11fd879dbaaa900971270f61c59e9a0099ac6f44a2cfda500935c419540b7f950095987cd4d5f9bdc008daede49a3f27d9008bec6420653d4da008324f1a76c18e64⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110596,0x931f099e8ae08bf00932815039b5402100000000000000000008f3c3e4e6bee647008f6de7e5dd265a00000000000000000000876e7120d2798940089818806490ee66009d114e404a4744d0097420ab6d56c1a2009b345ad7c0e05a100955d2baa3aff9c400992cbcc936cf3b000932e4cb82ca0af90095e461b3736dfcf008f8e7f98afc28b400930190d09eba15b008b0d0999ef182b600893ff6477684e96007f6ea78bc962299⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110017,0x8f44821c433f1090000000000000000000000000000000000008b83017709833b600000000000000000000000000000000000083e4f63fb6f57ac009926a1654e4e33000935b6526a28ea8300974e4f58746687600917b770e049b2d70095497c317cd7fb2008f4c6535371fbdb00930de662c091e4d008bb662797118d18008f24a515d2cff8d0085fec852b0d08ff0083ef6bd9018e2240075d861c671299d9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109707,0x9539c59f3e6ac95008f71f6d2ed389010093646c15da7abe3008d943e6531f690d00915dcc4c6383776008b5e25c258a2a22008f181afa6bdb7da0087ae580c92ca615008b14a557b0be1fd0081268b61a1a6397007b678ce1044e272006de3517cdf22c74⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110769,0x8736f93f3e5e67a00874729b2d3e5e4b008750544ce8f6e87008308ec01bf05d5e0083523be2aefa6b600837653a9fe2cfc30077749b17bbde0dc007bbf38b6059470a007d31b7d015da712009149bc7211c92b2008b832efcb3c212c008f70d3856d0ae6000899e8a32d421b66008d5da3581131dee008756933a338ef60008b04891e688a85c00838d20e9370782e0085a7d04b83112e0007d624261971a24f0071daa1b1bb0775200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112545,0x832dbfe3023ebf700833c02c892ca57600000000000000000007f00f23d5f0711e007f4854c670937b700000000000000000007318a99a2b708940077cd292e9aab519008d4a720abc1b05800878163f5c60a002008b6b4b05b99ce23008594ce6bf0e17e80089517b2a07800db00834578b086b54280085f33d78b95f84d007f7457f29386edb0081ba8fb88cf0aca00796d7a976cd10fc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113688,0x7f286e9eb2018d80000000000000000000000000000000000007b14f290caae01b0000000000000000000000000000000000006f216910adb53a500894048e7f66802c008373eb2d7f9fd2400875cb458aff7503008182cbf1e0555ee008540fcff0bb41e9007f337713b00fc0e0081d9cfaf696cae4007b563af7a6cef6a007daf3c33d94fa4e007513a7534ee3a180000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114518,0x853042a2d6ab98f007f6033b874714c600834862367c65634007d6a8b0c59d47ba008129ba5aa117f27007b19495c0ab61e2007da848b7742cf6f00771759fec9102f900795a9f5797b9318006b59fbc6c81b11a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 65262562947114594785900048520674493066868348019693804144330357

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
