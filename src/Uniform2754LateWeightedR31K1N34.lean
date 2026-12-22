import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,31⟩
def factors := Factors.ofNum 5280 9807 5956

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d53401118816ba600d53401118816ba600d53401118816ba600d73401118816ba600d73401118816ba600d73401118816ba600d93401118816ba600d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨523,65538,0xd5c129259cc22be00d5c1e789112e4580000000000000000000d721cdaf8a70aca00d72461bb8f6765c0000000000000000000d73d7e360a0a5c700d7514e0b86d09f700d905c541a10f6dd00d3fce44c36b61ff00d95d64de72ca25400d553bfb3985458400d9d1a8042012eb300d5c2693eee6468a00db351ce6577668a00d7260493250539e00db911be4c0b524200d75d6e0cb2ea2fa00db9f160a0062dac00cfe57a01e579d420000000000000000000d90aa2c28c01d8400d90b14b89be5bce0000000000000000000d957e1cc38f3d3200d95af7f7fc851010000000000000000000d977e290bab76f400d98f9a4755eee8500d755e51fdf10e4500d72e45d4e4e1d0b00d7c84cd02f321b100d79381bbd3311cb00d92feecdae7e38c00d90b625cb3baf0900d992f40624bd55b00d95ced620269d9a00db03a177f2df9a400d99e1e37bd3222900d9f4174a6542ee200d1e8e0751ca8848⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨667,65538,0xd7179b61006462c000000000000000000000000000000000000d5e7e703951a758000000000000000000000000000000000000d3970bd3bb6c94300db1a1594720a94200d70326a33fe816d00db315ae42a7358400d7168c7bc5188da00db3c8aa0214fb4100d7188747916060b00db2d96ea35466d800d5f0331761bc93100d9c1cc0a6a678de00d3e93fee2f65d2e00d504832027ce87700cbc5edaf817c780000000000000000000000000000000000000d94befbb9715be6000000000000000000000000000000000000d9215862017d510000000000000000000000000000000000000d5df06f9091f12400d974ec9cea0901000d933ddba4ddefda00d9944854ad6d6bc00d94ad3bd0bf1ef100d9a3d20271cc6a100d94d0a23c476ea100d9911bce9f24add00d9264fcbab6e2ab00d92ace3682caeea00d720b7e48a12ae000d347ae4e6f466c000cf04d28f048e565⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨503,69691,0xd975e5678a5c14500d923072a37a822100d956965bd6c423800d9054215bed067400d921bcfdbad08bc00d79f9686e580a0700d7acfdee072632a00d70ba092e14f42c00d5c7cfc2fee2df800d3581de0fafb35b00cf376dd60dde86900c94fcb04048a5a3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨365,77677,0xd55dc82c61bc6ee00d565228b4629aec00d569f6d4cd43e4900d33ba8d0ed7a9d300d36180eb796075400d3771111b2d2add42cb5ea1504a4204f00cf182962c58f30400cf82af7846594f800db95516324a989100d754329a7b09a5700db49324711c357b00d70daebc854be2f00d9e23f3c87b747c00d56d411aff5528900d92c72c7f9cbeb200d384bff53bf10fc00d700b760194020b00cfc3e0fcf9d6dcd00cdab291febb9f3900c53cd48bae9056200d55e9688ff4375700d565f0e7e3b0b5500d56ac5316acaeb300d33ca79b1f8ae3e00d3627fb5ab70bc100d3780fdbe4e2f4942cb699b04a6591af00cf19ceb214adf1000cf8454c7957810700db10b1f346b7dd800d754dd3d00c4d0700d9bcf1b1c3edd0100d70e3a6232e3d8300d94727fa8e7b32600d56e0f779cdc2f300d79a3c78f2c342100d385bebf6e0156800d5619697fb4f3d000cfc5864c48f59dc00cd196458322c9ae00c54014e72d95234⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,83328,0xd306f736181bdfe00d30c699d39e6e7f0000000000000000000cfbb3306e91b43900cfedc033a76491b0000000000000000000c907408a952060000cb535c97b1a66e400d96ee8068c5eb0200d52be02d259c8a500d9153265795ba5300d3b8c481e782e0000d776653fc35f95d00d3102f5fb5d160100d5adc596da315a100d1079ba198f3b6000d353e2fe37531c200cd002e7544c355e00c9cfcb5a5862ac700c1618a435bb34040000000000000000000d30835c795e1a6900d30daa918be04410000000000000000000cfbdc3add0f332c00cff06547c65ef700000000000000000000c90d1d8f39d17ab00cb5647b40d6e28700d7f01f93d5d942000d52d1ed4e6a74fe00d778aae4e7db8b900d3baaa32b71671f00d5fe90b6c84675600d31171f42f2022100d526c1475cf385100d108f4a6cb543ac00d1d57b359f709da00cd01cbb94b5181000c941db4d7e6c13a00c161d5eddc0e4f0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨633,86953,0xcf6af41f4cd8b72000000000000000000000000000000000000cd28b2754cdc78c000000000000000000000000000000000000c5aa4c9ed87fd4200d71a7304aa25dc500d1c60d09647bbcb00d5982fddb2b5bc700d13e4d72fdff61900d505575abf4e13100cf7142a4ff7129700d31918d4837540800cd461e0651f395600cf90eba1f3263a200c7d85879ba61ad800c70394b8e91034200bd4647bbea87b4f000000000000000000000000000000000000cf6d8a4067fdaa1000000000000000000000000000000000000cd2b18e6d3251ba000000000000000000000000000000000000c5b25eb0a8f0f9c00d57f10f2746066b00d1c8fe2efc6d3ba00d51643455ac111e00d1406db39e38e4300d365a55de82e66c00cf73debd9d896ba00d1832596cc2e38600cd489c80f95692300cf1673f748137c400c7dceb275d398e000c56bc4f031c8c2c00bd44773394e99bd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨691,89820,0xd309a31307e4c4b00cf38d4b4698cecf00d1745af39c9672900cda559238279e8600cfc75aabbeec2a300cbcabf09789c7e700cdc974d5d9c8d9600c96711fb0eed19900cb1c5f0d5af6bd100c35040d5a13dcb000c15d6714cefb32d00b7d4062dde33e66⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨570,92818,0xc7dbd73f673c43900c7ec12f3c57325900c7f6bc4cd50232200c50ecb654e7977600c54191bc2be747800c55e8002eea500b42bbb0736f4b49c9f00bf2453826a76f4a00bf8c6a70f94bc3100cff1d18bb88268200cb85b48c0c3810d00cf4dc3f30a5bbfc00c9f6212a14a52c800cd7fe5e0bc466fd00c7fdffc95c5b60b00cb5ec22d5b4e52300c570dbc4d5b506900c76984c8eb75d0000bfcc1e95db59a1700bda7b76eb27493d00b52ebd713bdbacf00c7dfedfbf418dd400c7f029b0524fbf400c7fad30961decbe00c51253f0114a68500c5451a46eeb838800c562088db175f1b42bbd275f43060d2500bf29f6f716960bd00bf920de5a56ada300cfe0c86d30d858500cb88661e8a5fa4e00cf4482db53804a900c9f9b5b0f87406800cd776668ddc181600c9010b42f49bfd300cb5b1a42c2adb8600c574644f9885f7900c771395f7524be000bfd1c20a8778b8900bdaaa2d713b094600b536a7619a55269⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨552,95328,0xc502a539e33076d00c50b3e634688bd00000000000000000000c12dd1a78b93ac900c1656636a95bc5f0000000000000000000b94aea11f79fb2d00bb7054182371a8a00cd1e80c8fd3238100c7bb9f75a351fe700cb75eecbb41e6a300c715c62294df45600c9a23e48a662d4300c5113cd2b36a78a00c77ab8d7af21ddf00c18a87847ea709100c3adcff5af9838b00bd0e702f5fcb1df00bb084a352d77dab00b16712ce47a70830000000000000000000c50c9ff59d97c1a00c515453955787a00000000000000000000c13eb3d3dbc768b00c17690e778f01cf0000000000000000042b9a6697971a356b00bb9134bf0d6777e00cfe63ca11b75d2800c7c99438dc7782d00cf3d4f0ea36bff300c71edafffea173e00cd62e8d22e10c5200c51b4be7a17ca3800cb415f722600c1200c19be039ab88daa00c76cba03ff6d2fa00bd1f6890301ca9c00bdc089b0f00280f00b19e98b9c4e07bf⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1232,96496,0xc11e8e5b745a55d000000000000000000000000000000000000bd6edcc0aabe0b1000000000000000000000000000000000000b7050085cb3785b00c93ac207d1f344000c3e4e09c7bbb02000c796778c6f0504500c32c9dc73913cec00c5c3763b953b7f700c1260bef47683c800c39a9c11565d18d00bda61ee2693fd3800bfe0fda240c9ce100b9048b28ce4e51200b71e2a9eff8953f00ad5c009946c122c000000000000000000000000000000000000c133d85dfedb185000000000000000000000000000000000000bd952f2856a5d94000000000000000000000000000000000000b7641defc04a49c00cd0b183e1acc69700c500e96a589fd7700cb58ea9a0f0545d00c33fb58c1b83b3e00c97f1908377669000c13b8300793104a00c75c6e87464528100bdcd813c8c9be7700c39827b9faf23f200b93126e1f8e04c600b9e5aa6587be98900adeab7d64f51c90⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1391,96949,0xc9209aa5bba0e8e00c11e442a955f71800c772e32686ae72100bf63c124bd44f6a00c599058f4c38a9d00bd5e0d4e997799600c36dc69c0db721100b9f05433e7077b000bf964d7551a903300b51d57e5a2e7a5600b5d3f773d12790900a9cbc815b848ec2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨811,117080,0xbb4fd11dfe7f89b00bb5d1557eb019e600bb65cbe3405555000b73f30f8651b13a00b77980c6d43192600b79aba6fe57cb7742af04bcc230a8f6e00b13f9a30a1d281400b1b1771b94aaa1100c57e1ef069c90c000bfc28d86a28b5a900c396b62d722e19000bdcae6759b37d5400c1703cdfd3c140e00bb6bbb8ae6119e200bf0dd4231694d4c00b7afcfd2feb04c700b9e5877cb5e9d8800b1f7267cedf669d00b11419def871cf100a7140a89e3679ee⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨290,114372,0xb75ff8803122eb000b76ccc270b0149c0000000000000000000b3680859e5f4f5100b3a88549b2b0b1c0000000000000000000ab5d2e91f7d795c00ad85558e17028fa00c174868dcdd3f2000bbb345597b61fb000bf95e923095270d00b9c6b9bef0e17e200bd7b4df1e38282700b775c22909c119a00bb2477c0d942d5700b3d394599c8e11f00b726287aa3c360d00af210687d04d47300ad257bd7511f58f00a32e2f7fd482c6d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨318,112648,0xb383d8851c294b8000000000000000000000000000000000000afb55f76557da04000000000000000000000000000000000000a90691b999771c700bd7bf318d4ce52100b7bbc50548ba9a800bba50295e90ce9300b5d87bf3fe5d1e700b99275717e3563300b38e7c836a81f2e00b73e775a3ffe8cc00aff5fcefee4b3dd00b34877d5e891dcc00ab0ce2afb83ebb200a93f87cbcbef09c009f17bc7177cd3a0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨350,111900,0xb9939b7e51b950d00b3d529015018d5b00b7c1ba9d06c6bd200b1f61ce77c8defd00b5aec8ff8f35fe900afa669516fb26c400b34f902c6028fc100abf5eeb36178a9b00af42ec5c66e0b3800a588d5fa79103b600a52ddfd1994bb720099a8bba6b397e70⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,112725,0xab8fc9b9194a03b00ab9ebc46c4e1cb900aba88d72800593e00a773f43a8815f3b00a7baee2d873608e00a7e35f2ac160146429de69e6fbee4e7600a14e9c8e2aa5a3b00a1c8377750c704700b5b2334c44ad23600aff2f6b2dd284aa00b3de5956187a4df00af0715b463430fa00b1bfcbf645a39b000abaf3da759f9e4100af4cf8b8f96ba2500a7fd08cd7d9f98a00ab1c9853327a1c400a30951ebd84a15f00a10cc995da31b270097117f0b3c93566⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨269,113802,0xa7a28330902685f00a7b175b6d8b063c0000000000000000000a3971c75d6420e100a3e44708872ae0500000000000000000009b696d6c34a9661009d9cc97732f16e600b1c91a2e008d72700ad039926f5f00a900aff35b660d61fb000ab0fa3e24d9cfb400add1af82fd53ad200a7bbe4c8d34391700ab605a65266a01400a50bec3d6a8c01b00a74f4c81352820c009f3288c3a15acd2009d3f8bfc402732e00933d2d395865a2d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨292,114090,0xa3c6293502ab8dd0000000000000000000000000000000000009fe7897ca94ecc000000000000000000000000000000000000099173723998365e00ade03d7b39f8d4300a90eb2a1cc68ffa00ad062449d125d6e00a71b84d6f20b0d000a9eb3645bcd71ce00a3d2b13b792692900a778e8105a5b33b00a119d325681588800a37330dda1238ee009b1f8febd7a6479009964275f1c4386a008f2b7ad49d51cba⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨320,114254,0xa9fdebc2320542100a51d421a7718b0700a915db224e9a88d00a32a33ed16a755f00a7035381f598fb7009fe74da2337177000a387a098d75a7c2009d169ae7f2ca9cc009f6c3061bbf7f3e0095a70281e5bfc28009554330edba8d8b0089cbbffc4f6fefb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨279,115326,0x9bc832beb808e99009bd971248b730a0009be4c464978c6b200979d4ea4073c4460097ec19a520e289a00990c7f676f9add0428f0f8e61b75e21800916d195eff13af60091f00b76e76d48800a70f4c0cc92a5eb00a12c0b32bf235f400a523f2d192f9e7c009f34cdc22f8098700a30a6053835cb53009bec7ba1f6b3959009f81733405f071d00991abdfa8702702009b41261295a87be00932017a1dede5c50091330bfeee86f16008730a0067c24311⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,116305,0x97dbc0eb3031cf10097ece1a5981c03f000000000000000000093c55fdfc8f76f800950d89026fc11d700000000000000000008b989c2df09e50c008dc75495bc4960500a31a46b072decb7009d34fe366a91cf200a12db20184773fd009b3c35b5abfc450009f130aeebbe89990097f8d6dcbfdc701009b96fa71b1cb4e300952a2b35797907900977b85d73f13759008f4ff2eba4cd102008d718004919bf8500836509e0ebca129⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨257,116375,0x95020c76ea0850d00000000000000000000000000000000000091108209e3e1a87000000000000000000000000000000000000893d40cf72046ac009f26151a037cf960099400cbd4e9f3a9009d3aca1aee65b2e009748a3cf6190be6009b212b05d24038900950932c841f0c5c0097b3819fc5e0da800913acd8b4d3629e0093a645a3db5531e008b3f7f0c63a837200899e353feb4016e007f54fe1cc8ce0e0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116323,0x9b36bfb5af179cf0095502d5963ee1dd00994cb79b93a2bac0093594e59d2ca24e0097313cafc91353d00911576de034044b0093c5dab468ac5e8008d393c9991efc9b008fa1c138cb888050085e1f0caaaafacd00857fa20c2e2a76f0079febe025940573⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116961,0x8d08413ce7d8e30008d11a79126ecc8f008d17ed6e185d3630087e7c82d9d676ec00891e9cdf3740f71008936c3a94a39dc7007f5b2c08fa231c40081c342c26671a3c00832730ba5e0e6dc00974764d96687da100916161c70b377d600955b8ab3e210e17008f66d7ae00eb55a0093399fe0ec08efa008d1c14e203fa76e008fc25508f0af1bf008945f13e6934039008b7a7dac3703fb50083534ef4f2381cb00815707305c5e96c00776668a26962fcf⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117279,0x890f140f5b7985a008918a0adf278f19000000000000000000085035790384988f0085330de51293e9300000000000000000007b6f6b0c8319f18007df9b227cf0390700934aeb82de22071008d643301fde932f00915e72f2ef651a1008b694bc6357a819008f3d51b08ee349500891f33c4b701f75008bd31d8c1bdc8270085526806e9855140087b29296c0793df007f768ca57c3916b007d02a7f848567ac006d64014559d29a6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116981,0x85192bcf41327dc00000000000000000000000000000000000081213e62a7804d0000000000000000000000000000000000000777e7a7d0d5b80a008f492a6098238390089623f29b4183db008d5dce39e0e57ee008769133a46074f3008b3ef5ceb8c8f9f008521065c52057370087daff357eb69630081507917f4f4f310083be17f604cfc55007b2b5b854ec41e700732fc8fb124873b00653724e3a891130⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116940,0x8b4896b53ca8325008561aa18c6ca80300895cacff6e193a50083677269e21a0b900873b56e209d6d0400811b10d05cbc1b10083c71ab865f2db1007d2c0badbc7fbcd007f7caf579d0b3340073bdf4b4baf7af400694a6dca55c1d2200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118390,0x7bc9f4d48bea436007be421bb624404c007bf2f3cde38335f00773e2bc3d4cdcc50077a4668d42f6b4a0077d6baebbcdc286006b138556adbc2d3006f50ebad7edd693006fcd3c3f55c0754008742010ae340d14008158beec09e33fb00854f60c7c5b2af3007f55e600f946c8700832310380199adf007bfd0d02156a18a007f80b233b77beda0077f686a4fe783b90079e74552dd13a0a00710b5d5d4d426ee0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120678,0x7793db937aedf440077a9bee41cc843f0000000000000000000730a9961e6cdac9007369db2f74d6f270000000000000000000659f1166e051923006b5b6c0913ec00500832ac8e8e5b3fe5007d3d3dbd00d2cbf008130a619dba0ac7007b3323fed259323007f014f58852dfe30077b83e957a27779007b4e11001ca9ea20073a48595f0f6f020075cfd581b3df4b4006d13b2b8b57ed900000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122401,0x73673cb8b9ac8840000000000000000000000000000000000006f050cf04d2193f00000000000000000000000000000000000061ac01502d8b61e007f09a2856b865310079184c61b2df101007d0af58c1915ca100770b34b180c3e040079bbdf994b7dcf80073771dd57f8206d00771df582467d3c1006f5822b757e481a0071a51ab2985480f00679f55c54320ae10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123659,0x79caf71d2da79050073e21ef7c08740f0077c800bc475f11f0071c59f9091d4585007574adff721eeca006f3616a3627e41c0071d18e7e2edd1310069f5c0c034032a8006d438a4c8c3680f005dffab9936bef550000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2926037637139556882773458890518868851839409186657019790404841

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
