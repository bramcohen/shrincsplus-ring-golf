import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,49,26⟩
def factors := Factors.ofNum 4932 8418 5500

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨282,65538,0xd5caed5d09695d5000000000000000000000000000000000000d72a9c2e5223d25000000000000000000000000000000000000d75a812206ff17800d90af3f613e103d00d503747d56d158300d96450791dd857100d55a719e56aa44300d9daf9eed72545e00d5cb6f12e69f80800db3b88dd3573d9a00d72c3f05e7c1a6600db9a8c8112e74fd00d766a1233318a7a00dbaf4d5c37b16ec00d1726fe22a45728000000000000000000000000000000000000d7d1ef57e57e6e9000000000000000000000000000000000000d92eff585f28503000000000000000000000000000000000000d95ed1fefef9dec00d72b481fa3d945900d707923ce1b03d900d78f6e349c1a1fc00d75fda9416d5cf700d90a1c1053432a200d7d274a1d71ee0100d96114908dab2ec00d930adbe0756cef00d9c84c7dfd96cf500d96b47a2335ae3700d9bf708d543a2a700d3438faca76edd4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,65538,0xd948c4bcffbc0c300d90f845aadb152000d9650e353fb536100d9247134d3a15b800d9742c8c7a20a5400d927d94a9406a0000d9669f1e4db627200d908a210bdeb15500d91268700d8298500d714342049aa30e00d3b2c1ddc79115400cf988e58c51b9f1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨445,69333,0xd7770ac8dddd9c300d77c46ce856a36a00d77fb6e5185847e00d5b8f128e7991ef00d5de5cdfdb1399a00d5f3af43e0fd8c500cfb6b4414a5306100d30b354f55c67cb00d360b582d36493800dd2f04d83f7550f00d908d7d95cf0ac000dd166a93a42f79d00d7dee59e3c44e7000dbda0c69f96ffc600d7820e7e3ad245700db6389860fa6eef00d7009b7b69f133100d98c3c146c63e5c00d3950945b5702e500d397f1365645a5a00c9c6716687a483d00d77733d4a1a8a6c00d77c6fda493541300d77fdff0dc2352700d5b92e62be2063400d5de9a19b19addf00d5f3ec7db784d0a00cfb7c4e6cf7979e00d30b7978b71019b00d360f9ac34ae30800db5b47083ac190200d908f1de4d4497300db4014bc366a57200d7df15a644cff9200db11504b02d93ac00d7823789fe9d50000d99bbeeea4f090700d700ba185534d5300d7cc002fd9f32c100d3954d6f16b9cb500d1b7a84cde0cb4300c9c89117ea91a87⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨631,76776,0xd5650f9b20a814800d56a65542ddab7e0000000000000000000d36c3b9e53e3c7d00d38a63ae7ebf7170000000000000000000cd435abbbc963b300cf5780c337c64ab00db80065d222261d00d743ae38b97a2f600db3ccf64111f0cd00d70550e857e24df00d9dc819d1e62ee300d56e1301f0c48fe00d9372e61af4bcdf00d39e36192cbdcfa00d723af99c9188fa00cfea57b92a0a17800cf353fc69359bbc00c70d3bfa74227090000000000000000000d5653f6a53ee65800d56a959ce0037290000000000000000000d36c34bf6d12d9600d38a5f43e20eb190000000000000000000cd4085666c69c6700cf562b174453abc00d9bb303d7f8216500d743ebf3d8994ab00d96f161c42b84b800d7057ecce7c842a00d914ec11a1ae0d300d56e439d691d1fd00d76b64557511b9700d39e333d40b24af00d555de1dcaeed3400cfe90ee693ec0d500cd5e3d0ba9af29700c5d93e95cab2580⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨549,82032,0xd31f0b081a7075c000000000000000000000000000000000000d10bdfed720e7c7000000000000000000000000000000000000cb0d9cd84ced03400d973c0abf3e92f800d531a9997cb3df500d91df2e71ba36ec00d3ca38ff2035f3100d78b44c2c57782800d322ea59d5b0fda00d5d17945be870bc00d11ff7097e533aa00d376ce9d282fb1100cbf93d73bf8325600cb717bb1e221ed100c3064b221cd010d000000000000000000000000000000000000d31edd9796c82fd000000000000000000000000000000000000d10b0579da189e5000000000000000000000000000000000000cb055db32c86d6b00d7aeff30fcc6a4700d531da315abab9b00d74d0fb9c5cb66a00d3ca55c664b295700d5ce010dda9037400d322bd61dd9545000d511981c2bc8d8d00d11f1d4ab2f4bb300d1bb3b4aa81da7500cbf0d1a11a74e9e00c9a61c339b947f900c1d0d32286b7eb4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,86171,0xd55f7a657d890e800d1e724c03cac55c00d501ad890551e5400d1582d4d5dff7bc00d34dc001fdc2a2400cf90e1826b70ea400d1687ed630d50f300cd59e7c9c39170500cdf5a1423aa123e00c7a039992ca83cb00c5cb4a4a415e10600bd96fa605135d11⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨419,89911,0xcbcd97fe2d97d6f00cbdbc7814e648d600cbe5189415d4c1d00c9261e6b7b03fff00c957083167d665d00c972e6edb1f99a760c1434eb149acb3100c3813e79c5b91de00c5010b72c2735ef00d3ad13207c8b35600cf5443baf88b7f900d32a0664be7e0b400cdc7ea4b90de2a600d1678fc7a4cd63200cbeb718351706d100cf5f1ad272c0cc900c9849660350584400cb9cbc9706532a300c52878d17dfdeee00c35ba09cc18e1f900bb155887914228c00cbd1a2031b4eb9800cbdfd1863c1b6fd00cbe92299038ba4600c929d9e81b770a400c95ac3ae084970200c976a26a526ca4c60c158b7a1b70cba600c3887c64c1a597000c504aa6840699b800d37424b22a4a91c00cf56c06f2b82f0400d304152487fba2600cdcb500dc0d8f8600d13b6ebf7f17ca400cbef7b883f274f900cf373cf946dcecb00c98851dcd5788e900cb76d11246c470700c52c17c6fbf42b900c33842799a6673500bb1fa68b9cdd304⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨486,92709,0xc9134df74484ca800c91b58f834ff64a0000000000000000000c56ab4543070c9a00c5a2e9aeacff3890000000000000000000bf045d5ea7c9b8100c1036b957fd197b00d110a975dce2df600cbab153a9c3c50700cf6f633a8d6cf7200cb1531e2b74067100cdadf03ed8cf31c00c920f22a025bbea00cb9f57dd7aff66200c5c85f8e257d1aa00c9088b001fd502500c1706af87734a1900bfc7dc833d77ac600b75d97f46b2a35c0000000000000000000c918396d29b9a7a00c9205062ca20b6e0000000000000000000c57342eba49bca800c5abc4e03322b940000000000000000000bf154dbfec743bb00c10ca17bccd95ea00cfd9fe8f8303c4600cbb199f3efcb65e00cf41584b2a5021b00cb1993213adf52800cd79c5236a1188b00c925f1b9d14400300cb6fe730c43867c00c5d16b5b848d53f00c7dafbb1f81f7e800c17a4f9c39a947300bf9a97bfe8927f800b764471b79a9e90⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨580,93927,0xc54d50cbf6c11b7000000000000000000000000000000000000c1dbe9d73b22c2a000000000000000000000000000000000000bbb362a6552d15000cd48d03f56d004500c90020d4dbdb32300cbb60f2c9c7dcb700c74902aa8f98ff700c9fcb8cf0383e9000c554d917da474a200c7ec5ad81c8ce2700c30b5c2e21b21df00c53ec53d28bcec600bd840c9f9228b3200bd0f6c6880e2aaf00b3756918684ad6b000000000000000000000000000000000000c55ebf64f3393a8000000000000000000000000000000000000c1fbaa7a2db1889000000000000000000000000000000000000bbf70c20d4b596800cff64a9dc18d23d00c90bb609dbf50cb00cf4e96470ae6f4f00c7585b7f33a2e6100cd848f07dda758800c5666048636c6cf00cb780ec2e08e7b400c31b8fb7c63f29600c7e6f32cbd0b18d00bda850217aee70500bf9e9f8a636241600b3ad12259bf8a65⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1288,94410,0xcd29603a489b2da00c546a80c5cda5c100cb8a04f530add8300c3a2f19fc3ba93900c9c5dd3a601331600c1b1a9d1cef12c200c7af573341e7dbd00bf4d2aed24e29ee00c508d0ac21a111f00b9b767cdc33b54c00bbb8ae063190e2a00afec1505e790f0e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨714,108672,0xbf79f260bf8ff4300bf8757829e1e6f900bf9023aa8eb326e00bb9da831b10434700bbe1f67acdf05ab00bd0470f69d59d3a60b3eeb8e6681b53f00b5f9b3adbc43a9f00b74ebe168e6ab1f00c94653b84c65d6900c3a1312c2d2481c00c77789d0d41565200c1cd7997fc7062100c574c7e0d19a70a00bf96220b88555e100c3300ee15a46c5f00bd10ca2fb99f64a00bf3c7f5a471862b00b780dc620203df400b71260de7d0157f00ad60f5698fee01b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,107075,0xbbb14472fcf2d6100bbbf1e1005020cf0000000000000000000b7fe34599e9e15800b9267761f7188ec0000000000000000000b166d5642b65e5600b34de4495e75c2700c5636e33a29b91400bfc184865c801bb00c39f3a1cd5eb14e00bdf9997065a0df300c1a56822a363fbb00bbc8c7181ba276300bf65f4d4685afd100b940b270e93e15900bb9b948ccc5411600b3d9f3ea0f2ca8400b34c5fe88adbc4500a98c9cdca2a592d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,105935,0xb9038626414d9ac000000000000000000000000000000000000b54e0bb9592f499000000000000000000000000000000000000af1b119347a985f00c190524cb36406000bbf941c35f9545000bfd972e50c2f23f00bb20308eff0ad2d00bde8f458299d84700b909b01f3f98f9c00bba7f84245256bf00b57748fb2c16e1d00b7f020b33e106bf00afeb2e4a670ae1c00af7c0f38dc6e16300a5a016bd5e5e78a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨397,105489,0xbdd2a039430b72b00b924cd7ead5a6ea00bd14d50e038035500b74ef49d9ca9aae00bb1dddeca8b16a500b533996df6feda400b7e8456cf1ec2ec00b19e5eca28c5d7200b50da067b21f35400abbd36a126dccc200ab86acabc82576100a17ebcca0b1cee2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,106330,0xb143c339085b2a200b14ea5b68e928be00b155cbccdde6e7200ad61be45fd807b500ad9c5679363718500adbdb962024515560a569d39a9bf76c600a79e1715166247d00a913f45e3561d5400bb13df949c37b5400b555d423927e1b400b943b81220096a800b381b07ad954d2200b747b516b6fdf9300b15aaaa05a4de5f00b50e1859f21288d00add2e8f1eeda49800b11539e5f0ec0af00a93e20b369a51f200a7b0ac8f4c6a43a009f078374b05015c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,107127,0xad78c3d7533064400ad8467863cc8d800000000000000000000a9b4c75884ddff700a9f839b4ebf45740000000000000000000a3231ec78b0b01b00a5161797b5f5cf100b73f54ac7dd177400b187c1c29ea439200b5748e500743bcd00afb80192a05db3000b37941eb0bcfc2700ad8c843a9e50e3100b13da471d6f89b800ab12960733df03d00ad65b91ed82e1e500a58adef7f23797900a5175bb79c6bcfc009b46fa8f8213e7e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,107131,0xa9c5e86f23cb02b000000000000000000000000000000000000a71eef152059ce10000000000000000000000000000000000009fdc77cc5609d6200b3735be9b98e4b000adc4d491563e25300b1b2113449ee0ee00abfe68ffa25ac8d00afbaa39a82ea35c00a9d077aded42e7200ad79bf861467c8800a74241783a3401100a9b191c2b12979100a19f34c81c6636100a15258870cff091009768597c5748336⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107156,0xafb5fd6b30d53ab00ab094dde7af124200adff87d394c42e200a92ab343f519f6900ad03e84b5abbce200a70df7cc702254d00a9b4a5f3fb9638000a366013b13166cc00a5db2cb37111741009d7d05d34ac0fc3009d61dcb87654c5f009338de287f2d099⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107831,0xa31549fc235c0c200a31e6f4d200d05e00a32489c7319a35a009f291b054526a28009f59eee6197aa21009f7589569b3de1b0095a2a6aae94294e009944315747844ef0099b22e5bd57021700abf50a2342f2c4f00a72e3918068ecfc00ab214d8c2049beb00a54f6f93560d8f300a9201a6b690679500a328947fcb3e74700a5d2112114e5397009f86e2407fffbb200a1d16c7c0a189440099f7f0d15e9f8780097b1716c1f3ba00008b1565b1a2c4bce⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108512,0x9f2a223e8740704009f33e04dcbc4f0c00000000000000000009b45061240c0000009b7cf47d9bb3d460000000000000000000915c0ff7647ac3500954c47238d6eda400a90d6d9e089cdf300a343c59edc428e000a735532b6f97a7d00a1657807c4c255400a5331da47cbabf7009f3a926646fe19600a1f6b36a780018d009ba1aaf6fcf19af009f09efbe7de3369009703681efae79f5008f97ee90511a7f500832115d81fe9bcf⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108723,0x9b43f979193b6aa00000000000000000000000000000000000097706ce44c1cf260000000000000000000000000000000000008d5a98256b3e7bc00a51eec3f5667a5f009f587d9aaa4036400a348bee6e907f91009d7b9c03864430f00a1459046b32a748009b4c4e786a94602009f088c4758c569e0097a8cc222a74f30009b0eb78421494fb0091837228e59a06f008715ef9450fe20e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109386,0xa12e17d2686e8e0009b69c5a2db5d492009f56f5c15cc1197009989ea4ed6a984a009d4cce6d70db4af00974de642c9cf516009b00ffc517e03d000937a624ef3026080095c079e69c09ae3008992ce41d79e8820000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111585,0x930e2456c69dde500931d9479484b6dc009326522f6fbce8f008d76848530410ba008df770316c19390008f1b74428e5d841007ff1b9394f28d01008530520fed30f020085a09b527fe157e009d31d5ac89ffc4d00976b2795c0d9b56009b51c298f37e7b000957de08c0a12cf400993644a8ed33ef500932c46eaa2c8d4b0095ac98c05e8cb24008f2f80b70f14ecf00910494fc154e0b40085e2fd55eea2dac0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114701,0x8dcf33f5f303a46008de9061cdc56c8d000000000000000000089208b9c8be3d680089967032095000a00000000000000000007b76e80e111130f008139ce4c2796bdc00991e8354d9755360093502ed7fffda46009732babe4a8b15000915525cdf670c8200950e23aa460947b008dfa20c16f3354900916677352cc573a0089df0251f42b033008bd42d29e5148600081f20b35131fdb10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,117284,0x898a27b4bb464af00000000000000000000000000000000000085084224da0902e000000000000000000000000000000000000778297826bf81f40093f70d091002259008f2442be1f0fc21009306fbfeac1c8cf008d20f0b6cd872a1008fc2092e3dfe44700899ca71050deee1008d23845eca0a3d600856ce64adebe76e0087940a176c4787e007d7725cef1012840000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,119292,0x8fa52e1923295b60089e5b8133c5833f008db02db598d61d80087d609e51fec4ec008b681414feccb77008542d0de71511b00087c021623cad85e007fe907c9168a9a500832ba9457d986860073ce2962b13c8d20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 98398702910367389896200010058748949656745658415273266559473914324

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
