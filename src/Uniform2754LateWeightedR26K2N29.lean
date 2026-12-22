import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,26⟩
def factors := Factors.ofNum 5476 10506 6188

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨688,65538,0xd5bee7178687f0c000000000000000000000000000000000000d7225469c678ad9000000000000000000000000000000000000d74e58ae6c6a6a000d9040882005580100d3f98a068086d1d00d95b141854b2b3200d551833e82addfb00d9ce8cdb0601c8500d5bf68cd63be13e00db32fe5566ef51700d723f7415c1681a00db8e11a43eb07f500d75a78af9883fa300db9a213518de5ae00cf9769311c425d4000000000000000000000000000000000000d91c936fc7667cf000000000000000000000000000000000000d971942045c979d000000000000000000000000000000000000d9a8f8dce36837800d76bd5345ba217200d7421958822f13c00d7e59561d6b8a8200d7adf96cbd57d1100d9436c4b168a3c900d91ce69c8d87bbf00d9acb57392737d300d973ad4760da72e00db14026d00af48a00d9b885a86446c0300db086687a31b79000d1b625aaf7924bd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨971,65538,0xd986db7259555ff00d94383ee8b06e9400d9a74fd376944cd00d95b4a252e91b8e00d9b6d939185be4200d95ce589794d28e00d9a1e76f2f40c0800d932d97c188bc2900d93412c03abbec500d724eb000bc60f400d31578f0be8ae0d00cd9d291de019477⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨453,69837,0xd79e6361749c3e000d7a48fadaf20a6100d7a89d92a4ccfac00d5ccee9c90dddac00d5f8528fffca59b00d70885dc5645c1e00cf20eec3e3e73be00d1de98c535a4bf000d349f9245eefc4900dd5ae8973b99a3500d92e8387b71051d00dd3bb5013e06d3300d90e8572559c0e400dd088f776bc0e0800d7ab60aeed9491500db81aa2f9b3ce7f00d7105dfd44adec500d99230d14086e8600d381778ae05ede900d1b2e5726e8bdce00c7fb54820c2fc8b00d79f8da0ac4e63a00d7a5b9ece6d2cba00d7a9c7d1dc7f20800d5cea475ee6936f00d5fa08695d55b5d00d70960c9050b6ff38cf2b5f9db65ddbe00d1e22d0b423316000d34bc3476536f0000dbf070c425fba1800d92f3f3d84b316100dbc552bf9b4d51a00d90f3400d1fccec00db7d2a68cbd68bf00d7ac8aee2546b7000db173c26b652d3900d71138e9f3739a600d9248eb80e4e66100d38341ade6a60a000d127d037189f76a00c905e13f71d572c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨654,77746,0xd56ce53bbee0d2d00d572dd40623b78e0000000000000000000d35c9196a50ef7500d37d8482968b1fc0000000000000000000cb92fdf540b427400cf17ffe1b84775e00db9e32cf911d1d600d75b90570220b6300db5075e6af4a71900d713bda8b0a204000d9ee75a42e5332f00d576fb834ebc7f300d93777ba86da8d000d393388de2c57fc00d7111433e9cc8ad00cfab6a6ce96b82800cd5e392470e399400c50b91b0f4869420000000000000000000d56f1fa2ebdcefc00d5751b1a5e193e70000000000000000000d35f41d69cb4f5d00d380464faf3ca1c0000000000000000000cba2f9d5dcfcb7e00cf1c073fd81510700db2a8d6115dabb800d75d61c318b653900d9e726dc563232100d71541265215f9a00d967339383db71400d5793bb6be207f800d7c6f71cf01ca0f00d396057e292fabc00d590fa79812e25f00cfafc827f00738b00cd0095fdd081d0a00c50b23e1c35bce1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨694,83291,0xd30fa05b39aa91f000000000000000000000000000000000000cfda3c1f6109011000000000000000000000000000000000000c93d782ae07a40900d976064e84f675800d531c434d9f0f5c00d91a7eeec70acdf00d3c11ab6a0dae9000d77c5a7b62e1a9100d313afb5ce6027000d5aebdd66b3125f00d101cfc8edb714700d3420d8a452b1c700cb7bf8d013b456f00c979dae1b6f9d9400bfcdfc028f89ac4000000000000000000000000000000000000d3124b610212d02000000000000000000000000000000000000cfdfe156785ffb3000000000000000000000000000000000000c949152075642da00d90ee42ddae698700d5345a0e62f94f600d79b4000e0bca0b00d3c51a273ced6ae00d715e9327c648b600d3165fe9389a5b000d53cbd338c4497c00d104ba33204a8db00d1dd54b39fe38b200cb82919b631e00a00c919190094aa2f900bfd5965aee790ea⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨768,87604,0xd59ac300a5c7a1900d1ca672883942c700d5272d94838ef3500d13d03f583bfaf100d37300d7d6a5a7800cf63fc30a15ebe800d17e25f5e503f1700cd1e7fc55dfdb3300cddf8283dbb2efd00c5f5644e5614cbf00c50238bec67080800bb359383d90cba5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨651,91599,0xcb73d2e9cdf97fe00cb806bb8e5580ff00cb88b1af3d6a4a600c7a19eb770bf50000c7f2a53f1fb381b00c9106807521d8bc00bf289a4d84d41fa00c1a8f80e5c0873400c32216d46b3e6e000d37947776f5efd500cf28f8c4edbf1a500d3002f895b0b8be00cd83a04de35ea3600d12a458edd8511f00cb8e54a3572063f00cf120c059c3f92800c91f0dece0af14d00cb1344f430bb8ae00c351957a4e227d300c1199f124bb598800b789044339e923700cb76f57b24e66de00cb838e4a3c44fdf00cb8bd440945738600c7a7167d4b71b8800c7f81d04fa65ea400c91323ea3f76c0038bf41ce37c1fa21e00c1b1410974b21fa00c3263b51f79344200d37e5509cfd1f1700cf2af5c8fb8a2f100d3055d322ded58000cd86528c6abff9d00d1321ca3839892200cb917734ae0d52000cf1cc4cf1d307f300c921c9cfce0849100cb284040a02f34400c355b9f7da7753600c12a32c66074cc100b7936995671f270⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨677,94892,0xc78e5bfe769a19900c79bc369af1100e0000000000000000000c3c34c45a8fe4da00c50d6a1747c1f190000000000000000000bbb185a017472a500bf0538c7e827e0400cfb8a53afab9c5600cb55d25e96db9ae00cf2086b54b025af00c9ad36231907c4800cd42d126922872c00c7a51b38f8d252200cb220b64757a94f00c52aabcfa35cd7700c73f827e59b46ab00bf84d62b291420700bd4c7ed90a9798800b3c7e6682e0ab530000000000000000000c795647cfa3a94300c7a2de77624147d0000000000000000000c3ceb7d0936dcf300c51357f8f5128b20000000000000000000bbe18b2ae62654700bf0fa273315579200cfbfaaf2c59e3e900cb5ab561d38f2b700cf272d6e219501900c9b3aea8e163a6000cd4c0ac0855c28000c7ac42eb9f7b08a00cb2d5a24453527800c530bd4c556217c00c752d92899d84b100bf9007bfe7f322600bd5e999e6799dc100b3dc3df97a7bbfd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨704,96625,0xc3afb94cd17390c000000000000000000000000000000000000c10b9a7be34a845000000000000000000000000000000000000b952f8aef08d3ab00cbe1c0097cc850f00c772dffbdd2bb3d00cb36325b3851cce00c5ca13907333b7400c956327f0f8bcef00c3bb5316f5a282300c732de0e8d2e83300c1368119cba105300c35cdebc163461500bb6a5d1a663294a00b96e9dbcd525b8500afaa550d7310214000000000000000000000000000000000000c3c3dce01c40203000000000000000000000000000000000000c11cb1572f897ed000000000000000000000000000000000000b9972af67ae567400cfad5a4e749de7900c781147a2d416f500cf1475511c69a7400c5dc8b03b5aa84e00cd30fa710db2f2400c3cf9a6776281f900cb117db7a8037c200c1480a9b57119b800c736ece2512a1ef00bb8ced962b8b4ac00bd46bdc4d356e6100affe1ff460304cf⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1689,97419,0xcbc8549f16b869e00c3a2f3dc52fe7e600cb23606b557805a00c301a13a7b828db00c93deca6f1d21b500bff0a9be6c8989000c71753fd364566400bd5126a9ccbab5900c32bf120f57fab500b74a106294c82f600b92c40a3a5a367700abd4f068ec13374⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨996,120738,0xbdf1f34344e64b500bf03795ab35192e00bf0a5e92e6b9aa600b9b0b849895eddb00bb02f7427fe8d4000bb1b3dfc5938c1638b1262bbb5e3803400b3791d01a1b847500b500daf8104480500c93d1d5412bd6f400c36ee235aa1024200c7468b669a24ed100c1686152948a57600c51b3310768651900bf0f1134c19e70700c187df180aa96fd00bb2aa5a0c3d6c4200bd3e11b6847d48300b52aa79b8b145d000b329ecb1c44cdec00a9163c370fa0673⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨292,117584,0xb9ec1e2664c05a800b9ffa4adaa6915c0000000000000000000b5cb304f162034600b7135c83c03d5930000000000000000000ad7d679f9bbd06400afc1669569d3c1300c523304f9a59a5700bf4ced99cf2618000c333b72172995b300bd502e7ee2d717500c113fc2074fe04200bb06a6155ba860300bd92fae868c417a00b731f706ea628b600b97357f3ae8a4da00b1514e0778010a600af30b05d663a13400a52b19ef1d4ccb0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨323,115674,0xb700fa427a319a8000000000000000000000000000000000000b30bcac9b5b53c5000000000000000000000000000000000000ab18f081df164dd00c1174a9b84e9ce800bb3f6232d1b1ea300bf2c89bf91be17f00b949348f0efee1b00bd146625be8f1d900b708bb7deec8d5c00b9a0617b63dbde600b33854ab1816cc900b59078bda6b54bd00ad3062cce54062e00ab430abe53b465700a10d1eb8deb50d7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨355,114717,0xbd17ee41f48163d00b73eccf485688de00bb2f8d899342dbb00b54b2b00d0b53ff00b918c1a7020596b00b30adff45aa71d100b5a2b45377c81d700af29e7fb176d2e500b17b92c4b99323400a79d714c62f906a00a7272d3374d891c009b6fd9acba13423⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,115325,0xade11e6f576afcd00adf4019529278e000af003495aea7d8d00a9a53d90f80bd5300a9f97df7cb0aa1900ab14bfacaa80881389fd1fca357b137b00a35732d3a42cad600a3d72ec007930b500b91dc571b40ba1100b341fc874cf9e3f00b733143051027b400b14a612ee5474d800b51657c024e264c00af046e56726191000b18d1bc80c1b98b00ab23fadfee7dc9b00ad3d4750a50063500a512c1459eeb58400a1ebce677ab7db80097e5bdc1a54aaaa⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,116203,0xa9e3a9adc70766500a9f5fe72bf058080000000000000000000a5b9a6e4a4d97ab00a709d0038018ec000000000000000000009d522d881177567009f9d6a2e2484f1b00b51efb6294c31c200af3fe4a857350e500b332728c7662e3200ad467b996fe7bf700b1157fee4491d4a00ab016649cd5614900ad9457b7147296800a727e73d65f9d2000a96a3e21ec9788100a13741903ed68d0009f216aa29beeb39009514c118bd268e4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,116342,0xa5f96703f22936b000000000000000000000000000000000000a300079613a2a4f0000000000000000000000000000000000009b00c654aa29cbc00b120a4283e91ec900ab3f95c60d6994300af3470ca36eeaf700a946f850c96685300ad19190ea53de8700a70426f58607dac00a9a0648aee5e56800a32b8fd46cb083400a585251ddc1fd64009d1a2887f860d9a009b39d51530ed84e008ff7294e37b007a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116403,0xad2614b92f373b400a7434bb4e53d3f100ab3a0303ac87f2b00a54a80571b325ca00a91d71a71c7651800a305670f1fa3b2f00a5a0b1e6997d8be009f1c4b89122522600a1705148140871100977e4d4b897bfc80097153a9def890e5008b50ab6e2793550⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117148,0x9ddad7d730131df009dec8de7c889316009df85fb65b0bc030099a1319256582990099eebe1e5f823e1009b0d4a963cae9ca008ffb306a488c97900935b1073e3563d00093c96bfff81d2ba00a929cceae1e0a5600a3468238c36e09c00a73ae3eaac93bdc00a1497c7f22ce75000a518f16fe2831a9009f0019bf8b5d84b00a18a0d11ffca468009b1b1128ba5b86f009d376c9f6c83e8d009507b534f8cba570091c8c9377f6d1ab0087d0da47d34c2aa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117590,0x99de160aab778b70099ef902c2e2a8fa000000000000000000095b99df4e94608500970723a4fc47ee400000000000000000008d6387beaf74305008fae1209a7d8c7500a5256992dc98c59009f412cf0144baf000a335b1e3b837f6b009d4401425e030a100a115bcf27457a6a0099fb9c0594fcd2b009d91400759a4593009722fba40de708f00996767b845434fb00913696a92d5c36c008f1587aa6352ea8008513a83750bda9b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117092,0x95ec2497bc2b3a100000000000000000000000000000000000091f382d443eaf1600000000000000000000000000000000000089bae7fd0e1bc2800a11ee4e1480c651009b3a218af6f6f5d009f305940dbf92da00993f198e86848f6009d13e516e8b612e0095fa3fe6f566b7c009996f8dbdaf8d22009323368340b7ed200957c17b2cdd4ea2008d116f57da96d5c00898042364589fa20079b8af8cbdff9a4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116686,0x9d17849fdd3d0e30097322203077f4c6009b293531bbf3f6000953798bd658b12000990d20329e064620091eafea8623caac0095866bd28817a3b008f0751343b82e2900915101b3faa875a00870816a47766128007f6beea9a129796007145b0579ce525e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117552,0x8d91d65bd802c98008da889ebc4618c1008db56472430dd6500892ad76a6f6e0330089848ea6b65f1460089b0b9da136a557007d4952ed22f5d1500818fca4201b996f008311832a8b5caca00990e3df08eb1abf009327059dd614bcb00971bc0652e6839a00912728141e5a60f0093f23577e5f56d1008dbe268b2765bf900915183e95b5a3640089cca1324d8ac37008bd7b734b55449600833d08d293ee36e007553b934e33e86c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119066,0x896e0bd4f031961008981269e9202d6a0000000000000000000850d07532d1232a00856244050833d7e000000000000000000077f01f1a2fbd6f9007d9c40437fc93450093f6f79fc8a5102008f1105fb4b15db50093047741b707f70008d0d0e7218752f6008fc24fc739bda5400898dceeae914d25008d30bbf0f100308008596c9539add9940087d67c476b4789c007f46fa4e43757ff0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120007,0x8553d1c9616e0ef0000000000000000000000000000000000008114ec8708d16ba00000000000000000000000000000000000073ff95c18b7a4a8008fc83cb272a42610089ed9d79aa83d18008dd50bb207d28340087e2dac36010e91008b92f119a03f410008561eba24adf48b0089115b496d4d860008160e110f3dbc380083bb49da332af190079ecd62e2cd26c90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120670,0x8b97bc647ab3a7b0085b8138767bfcf50089a06d7b96dc7360083ab20f7813b9aa008761963dfb2b8a5008132de15a219d380083d263a3059f52f007d112399783a60d007f5cefc25807e5b007131cb47005b0240000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 220574791333683159220746451462283923572224304727387432147769314

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
