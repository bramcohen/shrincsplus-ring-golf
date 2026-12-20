import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,40,31⟩
def factors := Factors.ofNum 5109 9152 5740

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d51f6ed0d9a1c7600d51f6ed0d9a1c7600d51f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d71f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨396,65538,0xd5c4c3d0691989900d5c58233dd85a330000000000000000000d72447e5fb21e7600d726dbf20018a080000000000000000000d7411d13299956c00d754ece8a65f99c00d907d8ce72491ca00d50073a1ec3102900d9602a24c218fa900d5566d7a10b56f900d9d561a2e23efea00d5c603e9babbc6500db37ab2dbd9e4df00d7287ec995b674a00db94d3632a6bfcd00d7610ce9d27929e00dba5540fc544dea00d123e7573366b8f0000000000000000000d7f4e13755438c900d7f5b5ea71545120000000000000000000d94325d321324df00d94607388ebdf0d0000000000000000000d9621cbf0c1435500d9783eef8d79b4300d7419756a6cb35100d71bdfcb282ae0700d7ad33705377db800d77af2cce5797ee00d91de74661d0a9d00d7f646d39e76cc700d97b27bc5e0ccaf00d947db2567e443c00d9e91c3df7665a000d985cab0dcbe43300d9da4c54539384800d313704c766bab6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨513,65538,0xd71d70ba0cb1f32000000000000000000000000000000000000d5f4d093ae13697000000000000000000000000000000000000d3b1813364d021b00db1f06aabbca02400d707b9405beaedd00db36f8506c1834400d71bbe4c3a1a2df00db42e684d62c29c00d71e5e71c89a6f500db34c47e2f47cb200d5fd2cc955c7dcf00d9d1d2c0ce0cb6500d50232035b1bc4b00d54107537f5004e00cd2e43ca8c5d184000000000000000000000000000000000000d93bbdeb4eb8fc8000000000000000000000000000000000000d914b6d6ac73f5c000000000000000000000000000000000000d5daf4a8a87b71200d96219e0885381c00d923edcfbb177ec00d98031cef37fea800d93a032aec1a94c00d98f9c606e40c9000d93cc77e92a6b7300d97f27cd037201b00d9196258a521c2500d920ae99648d87700d71bc7085eb67ba00d3792a7f9d4e69100cf43504cb52de98⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨454,69537,0xd967686226805d600d917c4c2dcb74ae00d94a4f0769a68c400d7f81947c0cad5800d918cb4699ae8b200d793a72755f549d00d7a3c5c53ff0d8c00d707c62bb8bfb1000d5c8b493356048900d365361be8de0e000cf82192c0bec2d400c9b5525fffc8006⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨328,77332,0xd55dbbe0988f67000d564e0306ef2bbb00d56990f8dda195000d34458f539cb18600d369a593fe73f1400d37ee64069d7bb04ecb99e37aa64e2f400cf2dfe56d0a14cb00cf9c922134bd89a00db8d0d9565660cf00d74dca1a9dba48000db4449e3179ed5600d70a4be44cbfb9400d9df379756a85cf00d56cc30eb8b4c9f00d92eeeb99a45ced00d38c62b53b186ab00d70ac11948b13e300cfe03ebbaf7dc8000cf0d6272b0f555a00c58f8051f5e099300d55e484fa750cd600d5656c9f7db422300d56a1d67ec62fb800d345085b5fa58b000d36a54fa244e63d00d37f95a68fb22da4ecba19aa60c9edc500cf2f29dd14d658a00cf9dbda778f295a00d9f26e09f42a04600d74e3da9d5411a200d998da3b640893b00d70aaa85839de3900d92f32b1a29b7c200d56d4f7dc77630500d7819e48fec137c00d38d121b60f2dd500d5562486ef4bba700cfe16a41f3b2d4000cd46f91bc95eb6f00c59424d6189af45⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨530,82832,0xd30ea0d9bb083f600d31408ccbe85bd50000000000000000000cfd4a7298c37fb000d103c4cd0164c850000000000000000000c93d85fc5fa5b9000cb78f092acbaab500d97069153a64efc00d52dc84822629a800d91851e23258fef00d3bf23d3f4a884100d77e8b30fe5540300d317c6fc1f7683500d5bdcc0575c9dc400d11498d4001d46500d369b6d78bcb42100cd1750a46a2719e00cb2203e6d826e0300c1c9902492da0040000000000000000000d30f734850eba9a00d314dcdb03337ff0000000000000000000cfd63b3a42ab05a00d10495dd467052a0000000000000000000c93ea2764dc893b00cb7a43e2e8957cd00d7d0b061f32a07300d52ea1d761d561000d76344ba3616d1200d3c06c594d1a24500d5e67dccd261cba00d3189c2597d360500d51d0cd0c62ba3d00d1156e5a6e3dd3000d1d17e9fc6b346b00cd181687cd48b1600c977902d570178800c1b80848cbf0de1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨563,86398,0xcf7f79b7e5f2193000000000000000000000000000000000000cd41685714b481e000000000000000000000000000000000000c7058e7d206e44d00d723289faac06f200d1d537740af842000d5a7e85b2a5e05300d14babe398bc44a00d5123f72476585900cf85e2fe4b15dcf00d32b53f4b33fe6200cd5f98435abdfa200cfb5e4df072830b00c90cd32c92eeb8800c74da2d4d2176aa00bdbe0a7b35ff88c000000000000000000000000000000000000cf810a1f00074dd000000000000000000000000000000000000cd4298c5d3622eb000000000000000000000000000000000000c7049c238f1000d00d5705600d20e9d300d1d72d2759c53c500d50d850a9ade7cf00d14d0bc7a462b2900d35dffb4ab4b0d100cf87775b3ef48da00d1805f5d0ded20300cd60d80587b67d100cf1b5f3700ee8cc00c90cd6955ea9abd00c5b3cad0be4675a00bda1bf82b42944f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨610,89254,0xd3061caad998a9700cf4a8e8448173f600d17220ad314ef1d00cdc0c91790d0f8500cfc9826016d8c4c00cbef1619fe2d21500cdd3125e3c3646600c98cd431e51494000cb2bf7d68b9ee3d00c39936ad754b04f00c1b69ccb71eab7000b94b9f35aeebb9f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨496,92219,0xc908c16aa6fac2100c91183de47b8c8a00c91744a57a7cb3900c5394dd3a90220900c5716b07643537b00c5916420023b9004ebd1ea2abbcc7e7900bf6da364dc4799300bfec502f375fed200d10cfe7c678276400cba64221d74a03b00cf6b7ee73851ba600cb127720fb6e98c00cda71370166855000c91b300a4f0817500cb8a26b7941762800c5a5ae17f32116600c7aa3dcef958fa000c11ceb6fe21932f00bf248b6227fb13700b5af39b3e4c774800c90b0e6c9a474a500c913d0e03b0550e00c91991a76dc93bd00c53d5aceea5496600c5757802a587ad800c595711b438e05c4ebd337e0de2bf21900bf749c0a43ef1b400bff348d49f076f200cfeede1763241f600cba941f6281fe0100cf508d4552a20d300cb1476ef66fd16e00cd89e2991ea52c200c91d7d0c42549f900cb731fee11b260e00c5a9bb1334738c100c79cdbe4c4cde1a00c12067c295ecf3f00bf17a5d474e613f00b5c002861f676f3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨524,94613,0xc5295d9e558ffaa00c532d46fba79efd0000000000000000000c16b7b3f054e5a900c1aa080e1c78a600000000000000000000b9bedc9ea3bd82f00bbd95a712010e7b00cd3e12cd9c4d57100c7ee0a425c8bd8d00cba2eea1e94fb1000c738a1c0119f7ab00c9db417cca2db8300c5396ca427fe21f00c7b81f72c09014000c1d3c7ac7a6279800c5052410e2aabfd00bd569a158ba28a200bb71c5d9226ae2800b3074b1156e3e6c0000000000000000000c53566b03f433dd00c53eeb208e262be0000000000000000000c1805246e020bed00c1bf32389a6552e000000000000000004ebb17ce24fe6715600bd024109142360c00d1013134416289500c7fe9cdb023d4da00cf52bef4eba770200c74376d1d1f5ed400cd8049f3e77af7d00c5458c9c981d01900cb63e16dc9b480400c1e926982b168be00c7a650534e9022500bd6cd61c0d045a800bf2afefa92d46d300b32e3cc93a6382c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1160,95648,0xc154b24debde39f000000000000000000000000000000000000bdc79564f8b355d000000000000000000000000000000000000b768e1e0e6742b600c9683054ecf9d3900c51674368eaab7500c7d60f85667d59400c35d80d4758264000c7093ac8e496a3400c15d241a08b3de400c3edeaade0f1e6300bf037dcba6de7a300c12d1412a04c87900b9567dc80479dfd00b7a0c11de0257df00af063a64e52a01f000000000000000000000000000000000000c16f749f0cf31b4000000000000000000000000000000000000bdf93389b356258000000000000000000000000000000000000b7e6deb24ef7ea600cd233f14ab9e02500c52831a7c3488a500cb7c168cdddf5b100c3751af6eb0a9c100c9aced10e1ab9c400c1781c5f05e1e9d00c78f60c298e399300bf1cf26a805b8c600c3e6e6761f3bc3200b993574b994c50400bb50fc27283e50e00af7513192b1c6bf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1288,96016,0xc9454220b7f6bf600c155f3509b0c38700c7a6c24f875d1d200bfae9e59ecfaa0200c5da10b1c6c051700bdb1607ead561e700c3b246ba159056100bb3f76c08eaf8d400bff66ec2ea1a70d00b58f6ed961b766d00b74fd90e916062700ab7198a340e7ba3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨734,113146,0xbb8cff6713824be00bb9be09ed7a6d9400bba5a667e28a6f400b7950e7da38e4ed00b7db569a1c37cc800b901b12178e3d394eaf89b6987c92bb500b1bfa3fe02b7a0d00b32cef10102295a00c58da9d2ffba7e200bfe5b5271fbb14700c3b6c59bcd4581600bf0105a9ae3d1d300c19ed81ad1fa0f700bbac4edafa837e000bf4038d564f57ee00b90e65cc6b1583400bb36933f895402f00b35c20c283aeac700b1ab14a0aa6652800a7d6ad9205626c8⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨288,110910,0xb7b2c96add7739b00b7c1a4cf5fde90a0000000000000000000b3dcff6d67409b500b5162d609ac68190000000000000000000ad0fe8ce0be6ae300af19230172fc76b00c198354a98def4800bbee29a6f2bcaca00bfcb93cb951d32b00bb0b4d0b42b29f100bdbec4b887f237700b7cc03d490ae34500bb692b01e95ac7600b530a4c25856ea900b784202fa266c4000af9a55938f66af100addbf1c0a64315200a3fe05f867c2d68⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,109453,0xb3f28819697bb12000000000000000000000000000000000000b12b6b768518f5b000000000000000000000000000000000000a9a0013d2a160f200bdb4d615b27fe1400b908134774a5a5300bbf3172d0924a2500b7227a51239645600b9eef077235b75a00b3ff4892e60390f00b7990f166fd439400b1540a3f935826a00b3bf609ca00ef9400ab8d6fc5bdf0cdc00ab065d38546b977009ff16466184a25c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨358,108894,0xb9e50020512584400b52398c4a30f8e500b91624eb7f7535e00b341d1a2fe101ca00b713cddd78dadb500b119e18190cdeaf00b3bff3efcb0048f00ad625ebcc4c2be000afc9642a4039be500a73cb518ea98b1c00a7021dc58f37738009ba3c0a4f7888b5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,109802,0xad16a25d3e323a300ad209be01e6338900ad2728f2d7cb58500a915219df81c2dd00a9473dcf6fda96f00a963cb23c975a414e9fb3ed57babd42e00a3162772dc4f0b800a3783170327e22200b70ff1b633ee8af00b14314c49a68c1d00b534265cd2e7daa00af5f1d3db949d5200b32a981507fd25300ad2b9f86fd6d55300afd0262894749ce00a975e960d0e9c4600abac092b0b06a0100a3b4319de58d20d00a1f2fe3dea7e3f900990b012ab6257d5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,110860,0xa9300254b6deec000a93a41f9eb9f6d60000000000000000000a53dddad808797400a57582ca73c4bf200000000000000000009d4b96984f7a65b009f60e53c9d8953400b32a0947aa0000d00ad5dfcf6685903400b14ee81e8cf315000ab797c895a7820200af436a480312cac00a94168367c1f4b500abffb4fdaa4249a00a59aa85d256203400a904fbf8d4903fb00a101f8fa440e365009f2d134bef2107b00953c1104399f253⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨295,111109,0xa5577e9cf7fcdd5000000000000000000000000000000000000a18a36e10c215df0000000000000000000000000000000000009b04f76136ca1d100af465b07224a7d800a97c5ad5956208300ad6e98093f7435200a79abf23be9c56100ab63bb4dc84560800a5605afb7c19d7200a91d1c7be7acee000a1c255e275064e200a52aade95d789f2009bf75272ef8b982009b597a03a6ccd260091376802768d854⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨326,111271,0xab695ca754f710800a5a1efc3dcbab4f00a99526594fd882500a3c25eba95cfbcc00a78771ffcfd08be00a17f571a8dcbfe600a5347be58813a2e009dd10fa03a6287e00a130ecd76f5ac1c0097928469005bd440097579c6dc52083d008d0cc81ea4fe6ae⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,112335,0x9d778553a3571a3009d8515f0f0bcc80009d8dfea7afdb48700996bf5e7fca22fc0099adb91c8f9d6c10099d33194f7cbd8e4e911f1ea48eef915009366b5e34a87f6e0093e35003c2ebaf300a790ed2cacae96600a1ca4469c4c156700a5bbd671c7f9d20009fe63836dabf59300a3a36abf66c37ff009d94107d773cec300a13d7ac49b099bc0099eaf89e9ef6129009d1d6c43a24fa02009517c8f78683ff40093509a10062299500895f66619e78173⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨244,113284,0x99988a7b72ca9550099a6665262ae6d2000000000000000000095a28db60c70f090095eb99dae3dff4500000000000000000008dbaa0482219901008fcc8da5a0340fa00a3b2f29e86609fc009dec0686a1da72400a1de4440520e847009d0391de677d5ea009fc3a9da9016a0c0099b011992b3c3fd009d5d82960b9e5c600970e2ea41e6c5a600995d6c17a8db26700914e61287a114a2008f9b8395ae2579d0085a4f7168b5ce3a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,113335,0x95cdc823010cc770000000000000000000000000000000000009304b9f3650ad650000000000000000000000000000000000008b5e7e6fdb5b3dc009fd8fcb3f3ae300009b09e9f5cfb6334009f04799d354e3210099198d31db0af57009befb2672aa279e0095d9b93d1598eef009985f69e2a6a7f20093299859d2966260095925397a0a3d61008d4b12405853c54008bdb66728031fbf0081a2bfbceaeb3da⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113301,0x9d04eefb3028f95009723925cdb0caac009b1f64b700ff0fe009534b34c5fc9f31009910f165addecf50093026ee4fabfd940095a79c174cca929008f359d9e5febefc00919e9d76222d45000890f34821b12c600087c9fdc2c376d82007d55e19e29a9e90⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113943,0x8f01a450c3fd5b6008f0a65987b4a157008f103d5035ca0d50089fc1f5a5134605008b284a07a75ffd6008b4029589bbc5a60081a44e6b4591b8b0085055584552baa00085539f2c5a2968300991ecfc47a77bbd00933fbea98432ee60097392d28d7a06ba00914eb27c29cceb5009524ae11b6d051b008f141bd30d444440091b7a8321684103008b4f2a02e119203008d8e3e00e0a192700858546806d1684d0083b560689b44ec80079e70108f1d3b23⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114249,0x8b12af82538f4b1008b1bd65b3f5ac2e000000000000000000087199120e90dd71008749b7de048a54800000000000000000007dcf00555fd027700812b0e08b5f39d100952d710c78c1ffe008f4f212942a9fad009348579d9c21775008d5e5ee449f0956009133cff72304ea1008b2221a56f47aa2008dd9850d1542c6600876954988075af80089d710621a5d3580081b55d7dc5a334b007f59d3edbf58ddb0071226c845e87565⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113974,0x87262bdc73c0eeb0000000000000000000000000000000000008341d3cb3c3896e00000000000000000000000000000000000079e8333600cddc20091369d9acb5139e008b59402a9086fa2008f536d72728fdff00896a9416eb296d3008d4027c6d709ad600872deb2b47dc9970089f0ed05470768f008372712dd84b6d80085eda507fddef9e007d640b7740a193a0075dd0a7619a560a00691fe492d698843⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114027,0x8d40b3c4651c9ad0087645fbcbf40b9b008b5d81fa4c9ab0e008574a03f9df6b670089463dd84bf714b0083306188d30c82e0085e8cf541769f82007f534806e8328ad0081acf8a5cdbf39100771d024ca4a6558006d299f79ff4951800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115612,0x7df9ca136298398007f0af7c880dee85007f12efab58c8650007970731816bc4350079e40c209fe408b007b0e7aaa92df2c7006d602b436b829740071aea65819eb0ea007326c6272d2f4e3008943c34670d90a5008365a8ee6d6648c008759ba467f875b700816c37b4aa37764008534f9edac63bcf007f185d9b38c0d660081a6e2886ba227e007b2074ba2ef380c007d1a805fb1887df007355be6d9b41e3b0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118037,0x79c6daa701acc590079debd182dfa1b60000000000000000000753ced9dbc682b30075a95de71e467680000000000000000000690944c43cb57dc006dbc1295faf00dc008533f35a897301f007f51289bf29b8c4008341588c85231ce007d4e8289a80a257008116db3dd4e63430079ee910e109382a007d7607fa69c4e020075ec297be17307c0079119c925c8a0ce006f606545831e6260000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119837,0x759c1908dfdc0c1000000000000000000000000000000000000713c43d85bb356f0000000000000000000000000000000000006511896605649f6008117a1685d9dea7007b30235f9e49d8c007f1f56efa60f51a007928d8746c92574007bea7b6b6c084a50075adad6a445b85d0079465388397a39800719b8ea259df3ae0073f7e17d3d1f9d7006b097075f4c87ca0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121110,0x7becbaee6373d7300770ab7af6be7da30079f46691178304c007500de2e332792a0077a3bc4755b624800716a177689e9cbd00750e8df3e58606a006d3301008cb14e4006f86c31e72a5cfc00614701c19e87c270000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10105425344951986982890588860920047318788289756517960431485118

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
