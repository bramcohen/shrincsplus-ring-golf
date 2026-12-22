import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,27⟩
def factors := Factors.ofNum 4282 5249 4457

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d349b4c39812b0e00d349b4c39812b0e00d349b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d549b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨57,65538,0xd5cf43b96832c6500d5d0021cdc9edff0000000000000000000d72b9916530da9e00d72e2d2258046300000000000000000000d74c374c0773e3300d7600721843a26400d90de12616b3a0400d50644529413e2300d96838385f6095b00d55e331f7127f2c00d9e041412ddd0ee00d5d083d2b9d503100db3f3b050d4e2e900d72fcff9eda237200dba03d258883ee800d76c2722b053b6600dbba0cfde96262400d1c6d30a06bfedd0000000000000000000d7248b4d1cd39dc00d725054ac6848180000000000000000000d77a1bf678302f600d77d69cf1f4c9c10000000000000000000d7a1d4dd45eda7800d7bb3863cb2379d00d57952b25d26cd200d54b702fcff0a8200d5f795ccfb4aa1d00d5ba74f8cddc14c00d74f8d60ff5de0900d725586755ea19c00d7bd7d5b1390c3200d77f828d84782da00d920800239ff66300d7cac2274bb6fc100d91e830a300fb1f00d1f11ed66db20f1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨73,65538,0xd72f54ed775fc14000000000000000000000000000000000000d70ec3425f7293c000000000000000000000000000000000000d504b7fba9669b400db2dcb1e418f5d800d715659bffbe54e00db47e50a7be8ade00d72b6ca67b946a000db56582123391fc00d73047f053276ef00db4b42ee9a14c0700d713093019cfff200db0324f0ca0972500d52f3549b7cbcbc00d70bf763893fe7000cf31214eef657e9000000000000000000000000000000000000d77f0d476e80359000000000000000000000000000000000000d75580ca5158830000000000000000000000000000000000000d5457d660ef748e00d7ab06d4ce30dce00d75e9235a8f477300d7d097290dfbc3b00d77a528af1bccd000d7e5d323b45e05b00d78044b24845c8a00d7d73ceae0901c500d75afaa746fbda500d77004d5a6ec6b900d57bf099e649d5600d369e34480c92d600cf7413c9f40addb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨188,69044,0xd7c00bafca999e300d75d21127e6059e00d79fc59f8f06caf00d73e24b6685009900d76747bd5819bbf00d7043492128ebac00d714de69667338700d563c401a413d7f00d5440a5719fdfa000d317ad7b796930b00cfbedfabd87066f00cb2910745b84e1a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨334,76246,0xd3ea16a7c4c559200d3f34bcfc6b960a00d3f957eca8c6d0e00d1eb3320d9a013300d30ec0ebba0ec5d00d31d15fa76c529500cb9393038788d5900cf04683e01de93300cf5afbbff6d465d00db056d7b618151d00d5b9b02e1f2c15d00d9b28ddc7cd806600d567730a184b3e200d949cdd60a918c200d3fd76a4b286a8e00d7b3967c0dfc58800d3262e3b11cc0c100d5a22312cc8946400cf8ff800414a05c00cf4a437cae5492f00c5bd499005cace300d3e7279b64e636200d3f05cc366da3d800d3f668e048e7add00d1e7617662c013600d30cd8167e9ec5f00d31b2d253b5529600cb85317845acb1500cf00cfdb31678a300cf57635d265d5ce00d7781238d7e7bd100d5b758dabd09a3a00d739c8aaab5b00500d565834677d3b1e00d5ddc77e9a8ae3600d3fa879852a785d00d53d0d2ec68304700d3244565d65c0c300d331b217ed08a9700cf8c5f9d70d2fcc00cbc400c18a9a01300c5a79caa55c8f88⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨473,81367,0xd19a478545a425e00d1a1b3cad227b450000000000000000000cf7d6fdec10fece00cfa1e8023c2fb670000000000000000000c9425c85f86d3fb00cb5629d47b2a8d900d90436aca22987c00d3ad2042d38648400d794716fc92b06c00d345834432aec8d00d71c54be621151b00d1a6d62c36e576200d5599d6b3e5a63200cfb9f8617af76fb00d32bdedab7bfd6600cbe8ef34ad8f76d00cb3b6498892728300c3104be32ce694b0000000000000000000d194af9ba344a2c00d19c133217368090000000000000000000cf764da8e41c0f600cf9a9e9bbd4b10c0000000000000000000c928dd92adf58bd00cb484edc3c7ae6100d578024647b58ac00d3a849a53797bd600d5257d1f40de1c500d341a61c06c266b00d39deb4f169487e00d1a12fa8e75f56d00d1f999be6331d8a00cfb2961ca2c27ff00cfb8b5a66dacb2900cbda66bc2c9b65c00c7c04d5da6329ae00c1c8b4dac77eb84⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,84935,0xcf36539ea982a7d000000000000000000000000000000000000cd13e8fc4225dc6000000000000000000000000000000000000c713faa16687fde00d5b9a33553a432400d16645c3e4679b500d5481b7c9a683c700d103020d04d6b0500d3b463d68eb030500cf3b086efaecf1000d1ee2e4e98026f900cd2ab440fa6601900cf7f5d5a856fde200c7fe8fc39990fcd00c7805969592aa1300bf13eb841de5984000000000000000000000000000000000000cf2eab9b6215745000000000000000000000000000000000000cd0a6eccd72f2b9000000000000000000000000000000000000c5eabf83a88913800d34006b5cc5ad3000d15f688440c515400d1ddd01c59a947500cffb37b729246dd00d13ed476266155f00cf33536a8507c0300cf6b1e95b9404d300cd20fd8c375e26600cd1b824bb80cd3000c7dc4dd60db499300c512e153d65abd100bdc087cf0fe8079⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨450,87982,0xcfe609eefb46b5500cf03b0b27da575e00cf5d7dd323735c800cd66c04b5df7f7b00cdbb2b60b1f753500cb9636969f5997600cbd516d8ebfe0ba00c953306aa40e9f200c941cc14caf85f700c387ddfac8ba1ba00c134c1222cf933400b968afc89709b34⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨308,91080,0xc7c973fc9df053200c7d7d3cdc39821200c7e1449a30cede100c51d869ded9ed0000c54d7d429e30d2100c568d176b3658ef74bd30ab2840039a700bf6d9d982da426200bfe6ebbc437afd500cfba54e183259a700cb5cd71fbdbad3e00cf2f1abe132d80500c9ccb6d754f7ff900cd67eb0cd5606cb00c7e7b326a5c868c00cb594750da20c3d00c57a2900e6143a800c78ce6ec81010dc00c1189490664fc1400bf44c842472f2ec00b7053e2610aedae00c7ca94ba9838b9300c7d8f48bbde087200c7e265582b1744100c51e8b3974d811b00c54e81de256a13d00c569d6123a9ed0b74bd367d2b19f957900bf6f851cc7e141c00bfe8d340ddb818e00cf1ebfeafda0cc300cb5d8ff99f3253600cd8b766b21d101500c9cdaeb9f063b5d00cbd813b96819bb700c7e8d3e4a010cec00c9c9b49b8c3d4fa00c57b2d9c6d4d7c400c70db8a57168baf00c1198852b36e4f100bdb44c10e79a40f00b707e11c77b2151⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨372,93482,0xc50deae3de39aeb00c515f2d9f2c30180000000000000000000c15ea5541daa2b200c19588230d20aea0000000000000000000bb09188330dead900bbf385f0a41abb500cd12480deed606c00c7ac0726934004a00cb6e5e36197ceb100c7133ace473977a00c9a85b4388eeee000c51b8a60ab06b3600c7954742cbaa80700c1ba1e45594f32b00c3fd2c6f2ba184500bd60a7cb4add61100bbd15bbaae8756e00b36676903a753510000000000000000000c5146cf58d88deb00c51c78424e95e240000000000000000000c169fb3efb34c6a00c1a0f2f28855c720000000000000000000bb1a09b4ae256b400bd058b409e33ed800cf38e2c224db96500c7b4fe1731bc9dc00cda1eee8a6c348300c7190f623ea7bc100cbe4155be24ccec00c522120f4f7326c00c9ce51f26a64d7c00c1c59656deb7aaa00c7226b4c189ecbf00bd6c9e06fbaebb700bf096d95e673e9a00b364a92a8e08812⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94439,0xc1452d52730aff1000000000000000000000000000000000000bdcd27cabadbb5e000000000000000000000000000000000000b7bb1a6c11453da00c9460658be4527600c3fa9f03eb2817f00c7afe2219d7359000c3436c64ada84fe00c5f24aa8305801600c14c9eaecafd7ae00c3df1b91085244400bf03331a95b707100c134c7a523290cc00b97ac99ed73fe1400b915e0018f7415a00af6e4fa108dffc3000000000000000000000000000000000000c1556e67afbd2a0000000000000000000000000000000000000bdec35d7d29737b000000000000000000000000000000000000b7ff9b52b20058c00cb73e96d6bccd3400c507e0ccc344f4300c9ecab6d68a47ce00c3518b1ea675da200c91c365d1632f2300c15cfb5734be08200c711453525030c500bf130b71ce3e9ff00c3603d5e9943ebe00b9a25f4b7d6562000bb3cfc30c7ace4300afdca3012ceb9c0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨914,94715,0xc7b50101165773000c13d52aa067e68100c720959a30ff98300bf95c79dcd70d6f00c54b63f45e7839f00bda2c7e2972f29c00c33a6eeacfb7e4900bb41cc9b49ff5f200bf840288046397100b5b2b3f0b6e3fbe00b74c7b0c27b841900abeefc779bf6f65⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨524,100255,0xbb08da21123a83b00bb11514795f44e800bb16e09a209c6d300b74324750d6979d00b774df9605ce29c00b791359c09b05bc74afb471b259ddb5900b1bac60a9cce0df00b323b98c38ab9b900c364c18014c8a8100bde5c926c512b6500c1bcf373091949b00bd23df6dbefded900bfe2353c2c76c8d00bb1aaa4d564850600bdaf113557efa4600b7a330c0b2032ee00b9f41f10ec309d100b34ec5b12f949f500b1f4fd273caf9e600a967bc74e24e827⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,101151,0xb745943cb9fd7c500b74eeee66a74fee0000000000000000000b3a54d077f6b98f00b3e061b5571191c0000000000000000000ad4cd745f2e485100af2ffa4135b2db700bfb68f18958282e00bb25bdf8e9e0bcb00bf0f9cc3dde953e00b95f2de97db221000bd267e2d86e11c900b75572a97115f6e00bb0cc10129afedf00b503d8eebd00b1700b7512bf4d94d2ce00afa91259341e0cd00af4101e4cfe97fc00a5b34b3d2a779f1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101212,0xb39ca47f04f9011000000000000000000000000000000000000b11f845b5c0c201000000000000000000000000000000000000ab13f672ddc3a9a00bd0e0afc8a8a0d200b766f130528343b00bb4ee04710f982700b5ae473a7cf7ab600b96d0f827b2229d00b3a57ce67f2855000b750177bd9dc7e200b13f7125b570aa500b3a78a415b070d800abce8972ae41dc300ab7edd579c65f4400a1dceb10b290f9a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,101447,0xb951b4fa848b98c00b3bc8b65d0953eb00b7a1664eeeba4c400b30962d6623b0fd00b5c3c89f24ac65d00b1011266b6c81ea00b39748c7baa8d0d00ad72f5fab0b9d5f00afe33fa98b296f800a7c03c6ac899cb800a7aacd13aa76959009dd12ba5f5041f7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,102635,0xad1d28d31b9e39500ad264198661ecca00ad2c3b10b5d67b600a94ede282f60beb00a98352efc53271500a9a13678d6f5b0b74a19a8bf6f8282fa00a3b1aa3354182e000a51e35b15a68dc800b5a77794ab32c5000b1127568d721e7100b501e5f5ffe78ad00af421a4a35a67dd00b310c9eb0b42b4c00ad304d153a30bdd00afd9fc0bc674b0000a9b42ddcaeae33700ad06cc36ba9356f00a548ab52bf4b2c000a3f3008b59ec4fb009b5473d38d550c2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103602,0xa95b78ab45ddd2500a9658935279fd7d0000000000000000000a5b11b9fb5c600200a5eef256104c24500000000000000000009f5257ec27a5c0c00a12eb218c3ef41200b3020b2b75213f700ad4ad1fad006cd900b137e724cbff68400ab81b6be43f634a00af495043b5b3a8400a96c8b963f1a54c00ad237aed4a9a63b00a70c0e0ac92287900a96001c5d8f524f00a1a5d8ebffc6d7400a14fe00f04ddf4b0097b593680543e08⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,103721,0xa5b53c58be10371000000000000000000000000000000000000a327856cdc24b800000000000000000000000000000000000009d1bfdf4016fb3000af3b249d173373a00a99132210f3508300ad7d30b57ce3a4000a7d4d69ff3f72e200ab94b2b8d9b9a1900a5beb54bffb625e00a96a45602280ac100a348bc8c50563cb00a5bbb7e556316ed009dd288cc42efdaa009d9667b7248fc950093e9ddcc1f77c0d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103876,0xab86b6e219b016a00a5ed168f7a3400300a9d79a267582cc100a51f66e07bb810e00a7f2476a60fcef700a30faaafa9c9ff600a5b6bda9e7e6610009f7f3a22581f07800a1fed84e244b1980099d0630959615d80099caf10c26a605a008fc44e26e9f7ec2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104570,0x9f30e0d9017e569009f3a14e59626b02009f403934a086f2f009b6929031f04fec009b9d6d8943ba62b009bbaf9d2aa920800093b0b68a718942b0095e3eae431b0625009734fc325628d4000a7dfcae39384dd800a32df06d9baef8d00a71ee5f693a9b8400a15becc2eae5f7800a52a851e20b1554009f444a700b7e1d600a1ffc4d4d03f8b2009bcd8b9bfe68d7f009f1bcc993aaa0d400975f7f0e385088c0095edb1a9b3e1dac008d4db6678b22474⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104835,0x9b6762df557ecf0009b71c493aeb05c2000000000000000000097bb7a1912396730097faa332da5278700000000000000000009107792f2d851d5009325dff9260d9ea00a5170afefc19deb009f5e46216603bac00a34ce059303f8f3009d931a19ee1c5e400a15b48864d89ebc009b78e36facfb097009f2fe5a34aa4b0d0099120075c45929e009b69d3f785cbb5700939f96bc21c80820091b4b15760ddfdf00852eb736204da64⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104642,0x97a12eb811be029000000000000000000000000000000000000950d0b65c73f73b0000000000000000000000000000000000008d20cde467b4b4c00a13acbf6db0dd34009b8afeeb3fcbd69009f785cc69c2e29d0099c7f3109c97729009d89daee7b58a120097aaadb8ee128c4009b58f2f543e249200952eb49defc8edc00978f80bf14a55ec008f64b15ec5153e10089b340fda66297a007d8b7562e00a391⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104973,0x9d61c6cf51a104a0097bb4a1d395584c009ba435dadd1a6b40095fb1bda50cc61e0099b04faac40ae7c0093cdae7dfd313c5009769b5dc62c27a40091278b353743fd800936bdd28b99e2d3008953146e90e6b0d00816efd91f671f2900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106872,0x8f995bf6db920bd008faeb491360424c008fbacaa4a50daa1008b5670fd77b675d008bbb231d4b0e2d5008becb62b193dbb3007fa2fb2e2245f4e0085002ceebcdb73a00855eb28c61372b400998026ba24999950093ddbb9014aefcc0097bcffccafc9d13009308c8cbca2f5880095b3d4ce5de1786008fc306e23a58b2b00934b5b8008f8bae008d0603e1e5feb45008f023e0e4b7349700859694060d68c810000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109527,0x8b82ddbce5d2f20008b95a717e0762820000000000000000000873a658cd7be2da00879aa734b1ca02100000000000000000007b3b98296f54cf6008108290243723b6009584128805250db008fdd9737f825b7e0093b583fee0db04e008f00c8b2345015500919e25565a33536008ba21d68a720eaf008f33466ea97480a0087d5f90dc0129bb008b04ba4c31fdc210081a3403187968660000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111414,0x876f32e27fe20b80000000000000000000000000000000000008347b8dcc0f525300000000000000000000000000000000000077456e5a6f90ffa0091734694abda196008bc59110efb8d19008f9b73aa8f2b8580089defe5ca334880008d7e817eca320ee00877d8b2a084d003008b192ac9b4f68d600839e0e5da9f095f0085efd927aafc411007d3bcc2544327890000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112682,0x8d5788fb68a9fce0087a19e2fd9ec0ef008b77f4bb4e04c6c0085b2cfd636b1b0900895712d246b7515008350f057b91004a0085e70ab2e5579f5007f4536b00a2c0ab00818876ee4e0b5a10073850b9d5f37fec0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11649747245898902426543479936715161329968068577230870964463381681

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
