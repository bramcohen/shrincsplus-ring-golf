import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N40

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,40,30⟩
def factors := Factors.ofNum 5109 9152 5740

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d51f6ed0d9a1c7600d51f6ed0d9a1c760000000000000000000d71f6ed0d9a1c7600d71f6ed0d9a1c760000000000000000000d91f6ed0d9a1c7600d91f6ed0d9a1c7600d1674a85100a39400d11f6ed0d9a1c7600d3674a85100a39400d31f6ed0d9a1c7600d5674a85100a39400d51f6ed0d9a1c7600d7674a85100a39400d71f6ed0d9a1c7600d9674a85100a39400d91f6ed0d9a1c7600db674a85100a39400d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨396,65538,0xd5c58233dd1c63d000000000000000000000000000000000000d726dbf1ffd090e000000000000000000000000000000000000d754ece8a5fcfd900d907d8ce72128a900d50073a1ebf8f5400d9602a24c1ce28700d5566d7a1068a2200d9d561a2e1d853300d5c603e9ba5287000db37ab2dbd57e7100d7287ec9956e65000db94d3632a0b82a00d7610ce9d2168db00dba5540fc4c0c1e00d123e7572f2fe94000000000000000000000000000000000000d7f5b5ea70debc8000000000000000000000000000000000000d94607388e6d6f5000000000000000000000000000000000000d9783eef8d0b89c00d7419756a688ae400d71bdfcb27ec41800d7ad3370531caa500d77af2cce523b1800d91de746619219700d7f646d39e0137c00d97b27bc5db6fda00d947db256793c2400d9e91c3df6f0c5500d985cab0dc5018c00d9da4c5452f281800d313704c71b66f6⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨618,65538,0xd95dbdccbf6303b00d9211c0aa4033ef00d97b54652f0c1e300d936e5e9f5295c900d98a607df621d5a00d9397dc44884afc00d979e977941e5cd00d91636389564e0d00d91c379523087c200d716e52a9372eca00d368951d3950b8700cf344dd97301e72⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨450,69568,0xd781b1c61a09bc200d7873db4bfe0fc300d78ae246e43dedd00d5ba2a4cb2869a300d5e181907360c8000d5f7ec089123b2700cf6b84956d1e46e00d1f3e4c5093e58800d35047e21c17c0100dd3cd09c351bd6600d91498ec29ab80e00dd21ca8960cccc600d7f1978a9388c5a00dbe9cd924c5c67200d78d5da196bbebc00db6a87d9783769b00d70312bae972f8000d987ee5beefa11000d3851e2f282fe8500d339583eff3b6e800c95efeec1327b8200d78248b9564efcd00d787d4a7fc263ce00d78b793a20832e800d5bb0948d74a60f00d5e2608c98248eb00d5f8cb04b5e779300cf6f47c8ec5972f00d1f5c65ec8dbee800d35138aefbe68b100db8ad6f254213f100d914f8d066a672500db6a55e9e4573cd00d7f248aab62c4bf00db332e93b88a78c00d78df494d3012c700d9c8d9d6a2577b900d7038238fbd4db600d7ef99f5f52d3fa00d3860efc07feb3400d170b158629d5bc00c96515830ff0461⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨587,77226,0xd5624d55025eccf00d567d1d3fade8630000000000000000000d35ede48136559700d37db6d8ee162290000000000000000000cd05f6ebbceeca600cf34760697e7e6400db86a89e0663f4200d748953b5cff6db00db3ff9e05fe5c9300d70722628529e0a00d9dc23ad0e8a0f000d56ba00acae947900d931d69b2a7e67100d39202460fcf96400d7161f7e864007600cfc4fca3486732600cde11fa0e2c196700c59577eaeeb32610000000000000000000d56365ee817090500d568ec2c498cc130000000000000000000d36015f55b33bd800d37ef776712d6550000000000000000000cd080166b64c6f100cf35c56fbfd9f2f00d9ea5b3c841b80c00d749849b7d496af00d9934f959e360d400d707e6dba86112f00d92d0e8bd69a50f00d56cbb9382614c300d784b1bf177c03d00d393488f9a81d7900d56301d4b86614100cfc679710ce154100cd2b730f2f1839100c56ec856620ef79⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨545,82602,0xd3130d7fadfd456000000000000000000000000000000000000cff260c4f46a6cd000000000000000000000000000000000000c9ab680a643197300d96e51db69aea3100d52c64348f3c51800d9176acf448413800d3be1ec18f3f8dc00d77da1be6bd171b00d316f08b67d075e00d5b98c7332070ca00d10d2fd3a82fadd00d3580eb82e850ab00cbb6a3c2cf8010f00cb16eef7f70af7c00c17800d30168136000000000000000000000000000000000000d31434e30a9a331000000000000000000000000000000000000cff4317e05399a0000000000000000000000000000000000000c9a7fb04a05faba00d7cdf648ffdd06d00d52dacc3ed2fc1f00d76210d74f622bb00d3c00573f449bc500d5e559450ce0a6900d3181a7d607fba600d51a77a276850c500d10e23532dae4e300d1bb2aaec8fcaeb00cbb5722e471cbbd00c96981d17ce13eb00c1584f9e6f31fdd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨613,86802,0xd56c7741224deb200d1d1b83fe22eb9800d508cb1c050494300d145e00554ffedf00d352621d788c6af00cf756d09c5691e200d165ec8293ba0a100cd3893a0d37799b00cddc86aeb77672400c74b3e4bd99829a00c563bee782f83d100bd1057e0b46de89⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,90660,0xcb9bf259e6512ca00cba929274ba661a00cbb1d6e19d9167700c7f1d6adbeab8a100c9251e9cafad15600c93e4de66b43eaf4ebfccda90fd5291300c3273643c02542e00c38dc02d800ce0100d38deca0782654300cf3a82c277cb76700d3119f879cd39ab00cda08d32537c64600d144ff6e4b6893400cbb7c08793293f200cf351fcbdb6228700c94e491e2c2b61000cb549fb3caa4def00c3cc8157cf870b300c1d95b2bfea593300b95e957fe08b95100cb9f8344c660a2d00cbacba122bb5d7c00cbb567cc7da0dda00c7f841b7afba1d900c9285421a8345f200c941836b63cb34b4ebfeeb09e7bd5f3a00c32cdb62366651000c393654bf64dee200d36d9690197b82f00cf3cbed2732df4800d1fa01b449d350000cda3963b04d4f6500d12e2c5c3ccd31000cbbb51727338b5400cf22aa3d278d63300c9517ea324b2aab00cb497b96fc5cb2100c3d2267645c819400c1c3b7c3c8755ba00b96c64772cd4c86⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨554,93658,0xc7d523ab591a95100c7e3b4e3193f6320000000000000000000c522a5e8a1fe56100c55416c6d2b61530000000000000000000bd6200b5da38eab00bf7da558ee8eb8300cfe728447f4a4d600cb7bef06e91e0d300cf44273baa2312c00c9e622e2c047f8500cd741845b9737f500c7edda3b316b32600cb5caa812b1c31c00c575150f532b92a00c7a2c83ba4ef82900c1147e7815c001200bf252ff366ef9ce00b5a50e2b01169e10000000000000000000c7dd874d5d3128300c7ec2da1919d35a0000000000000000000c529bfe03406ab100c55b729af6ecb4d0000000000000000000bd7f4925684976c00bf8c1d8407e458f00cfc09a360b567c100cb819daf3e34fb400cf2c77e999046e100c9edb6dc47ed26400cd5a98b61da83c500c7f6615bae82b9300cb47a9a06faf70a00c57c9aae948297b00c78fea5f2a86c2c00c11c42c31fb200600bf182b03cf79d5000b5b66e613e90714⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨617,95072,0xc50eebcde29bab0000000000000000000000000000000000000c16d74a93520c23000000000000000000000000000000000000bb1f582d9cf2d0300cd19710d7f6c19800c7b441715acc6bc00cb7190cb392f75600c71393845597c2b00c9a402f003d3fb300c5158295b9d13a100c789deb0080cf7a00c19fbcea31b2b0a00c3e39e6adfcbc0100bd13cd9ecf1535a00bb4df43a3b4957000b1ae07f8377447b000000000000000000000000000000000000c51c7bf6f527678000000000000000000000000000000000000c1857fa6c967f49000000000000000000000000000000000000bb517f7ab7512f600cfc724d3d410d1300c7c6c19ad6cc3c100cf2ad414533d60000c71fb90fd44e2a900cd539e60131868300c52327db3438de900cb3e7b1056827c500c1b853ad36323ac00c7870d186af5c0500bd2e29b50e5aa8300bf0e087b15f04d300b1faaa4acfdb2c7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1415,95665,0xcd013b12865faba00c508235801f600200cb4f97caabe95a900c34ce226c7997dc00c979f0248bdad1e00c14e98c7c8163db00c75bb06bed87a7000bde8f1c4818ac9300c393a1256d3969500b91d63b1d9aa9b400bb104f772bd93fa00af08f5c6a22303b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨812,112767,0xbf2d6df77b17f6800bf38eaf1e37565b00bf40767ec6187f200bb2dc1f3757612a00bb638a8da5d912800bb822fb70e3cca64eb3232a9232780ce00b543ac8ca55afa000b5b1ddfeb798da400c92a4064a74aca100c371cf74d595a6800c749ef0167501e600c18809c1eb0505f00c537cea8d11745500bf459a72906424400c1de5248792c87e00bb95a1f9303937b00bdc4066bdf8ce0700b5f54e69145507500b535cb38fb779cf00ab59f73b11b25a4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨294,110653,0xbb446132731aa0800bb4fbb9ac53f8520000000000000000000b75d3ebdfa9964700b7995099a5edbeb0000000000000000000af8ec1a611d7afe00b19798802f96e8200c52e9a0622c308000bf730949ba9a03a00c3551da35e107c500bd917a35d79aa6300c14ae596d53f47a00bb57a8f9636336500bf09909a3aae1ac00b7c1676fede9d5b00bb18737a048fad400b328784215f9f4a00b15836f79493cf600a772ec8ae4ac396⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨325,109272,0xb76e5cb77f7da5f000000000000000000000000000000000000b3b2e9161532eaf000000000000000000000000000000000000ad2fb68967caba100c13ebc601ae390000bb862b15e52ec9f00bf6c7227ed5e72c00b9ad1d14cf7e08e00bd68b607833f26000b777fb92293ea0400bb28ada8b54d2b300b3efce034c4c79d00b741c64c79b41ef00af201cbdeec0a6900ad78f2efa17937c00a369cee6a1bdf83⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨367,108663,0xbd5c7a26aeac74f00b7a8458dc7d633d00bb9055e62da3dba00b5d4b25ec4afcff00b98cebe705ce95a00b399cd17c58867e00b741eb907cb04b100b1008f685b97f0200b34869afb5e419500a9cd547f050ed5400a9722efc1ff8abc009f317b43bcdedb7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨325,109442,0xaf91ff19d10007900afa07f6b8a4f47800afaa0590af08a0200ab90e1b5fd5e21000abd970a9e88b1a300ad0164358e242374ea33b877ea362fc600a59440d2024f72600a71187d52607b5100b98210b73f14e7800b3d086849227db000b7b6c9a6c44c76000b1fa2b0d5e0ee8f00b5aa13596acf1db00afb082a8373421100b34bd3836217a3e00ad0e823eaba9fa900af33436b73b24fd00a73d3afdc43ec2700a565cf4e75c5663009b83e8cc46f8d26⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,110352,0xabb52b03617b13800abc3ff0873b646b0000000000000000000a7cb2949c3868e400a90dd9dd726928600000000000000000009fde8eec648c61000a1ffd67e661abfd00b5a3b14e607f09000aff3513393d082800b3d9bfc03f526f200af0e73cd3dba4b900b1cb6a049ed8c9700abce57684ecec0600af6d11562379ef200a928bc198c3263e00ab7643f9d2ea1a000a37695c720e6b8600a1af0c8bcc7c1390097ca02330f08e81⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,110494,0xa7ecf4ade376abc000000000000000000000000000000000000a51c4772061c8330000000000000000000000000000000000009d780119a13874900b1c965b378eb30300ad0e162848756eb00b102510d922740500ab2542a2f575d2b00adf802d220026b000a7f9bbd4401137400ab9624d9de0163e00a544dee4cec44e300a7aba95d72e490b009f6c50ec0d6b6ba009ded257095d36a70093c1aba242a9163⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,110604,0xadf90cce9e3c39800a927ee30cb219da00ad1ccf9f4f10a2700a740c67c51d291c00ab14c2488a517a600a51288b0ec4a0cd00a7b69bdfab11ac400a14ea905e119b5a00a3b377880ec20b0009b2156efa64a5c50099e7076ec57ac2c008f7fdfa4dfde088⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,111660,0xa10c24a5fa2c01400a115db9ade34ff400a11c3cf787f191e009d04a369080ed75009d33f61baef5dc8009d4eece5cfb43d24e9397f8a9846b94e0097008b25eb93deb00975a1c54b69f9e800ab17a33b92ff23400a543bce978e667800a9376480416023300a35979b2e37601e00a727e3275d21af100a12095c3f6dab0800a3c21f4152cd8de009d600929122f945009f95982373737cd009790ed2e7dca1dd0095d930a73bf3a8f008bf0174e29ba774⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,112634,0x9d22c1bd177f151009d2ca9e31c366290000000000000000000992a6262e3abe2c00995ed90c496bb44000000000000000000091385eb511d9b5a009347b8bc3931c8000a72ecc74a72c27c00a15ac580bdd530b00a54ed023a04aa70009f6fde8ffb6191300a33dcbd064bb2cd009d339365eab2629009fededf499a4502009981dfa699ef9e9009beec6d2eb6e3a30093dd238d227d0d500931f42cbfb59a8500892782ed0d0f055⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,112726,0x9947755012175bf000000000000000000000000000000000000957246cf94352fb0000000000000000000000000000000000008deca8f3c5c9c8000a34888be6f6eaa7009d75ca759ef39f500a16bb9413f5ce90009b8dc14e1721792009f5bafeb3ae1b8700994ff979803c042009d128bacfed09470095a71f5cba21a4400991bb501c985f7c008fd55023f1d9623008f4a55abf291a7c00852411575c4b5ce⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112734,0x9f69809c1fb79f80099988b8ed40405e009d901132eccf7280097b28873d049e1c009b7d8688b6c893200956d0bbdccf7e32009928fc534891cd80091b5d8636cc5697009522cdf233776fc008b7c02f29301b4c008b3ba694134313f007fd6da7d0a4de1f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113405,0x9169fbc45460fdf00917659a7338d74400917e9a680bfc167008d64b120e10ed6d008da068aae94fc9c008dc22b0789a526a0085232d4daf2a98900876c892bb8921350087da3b7596b7b90009b8bcfbdbe4504f0095be39d9f9a3b510099b21f3d86c91820093d50f30e9079b9009797301845b53410091841189b00352700953285c08e117bd008dd762556adf684009115174f010209300890fe742c98b18f00872a9a89f742402007d4e6f1534fd88b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113739,0x8d8c285be7911d1008d990a9480db9020000000000000000000899f02e6f47b2e90089e2e8452869659000000000000000000081b939c4a46944a0083dcfd243700e3f0097a66418cd2db150091db986c042ad350095cee3e25898de1008ff450c0f170f280093b4f8535cc7a8f008da1e735f8be38a009152f393ef0bcd3008b07be6feab4624008d572468a937af400854f3ed8e7528c100837f1aae6928b0c00799df63d961d29b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113149,0x89b7340fd26664200000000000000000000000000000000000085f3d51184996e90000000000000000000000000000000000007f20543c0d72c120093bde57e2d86ed2008df6602743045030091eb758a20e65eb008d0a3d80d1fd0c6008fd4fb3bd341ce00089c23ffe0b949db008d72756850e5d9f00871c9f3682cb7c00089802780cce13d40081391e3850667a3007f220d18f623cc2006fe617788731c83⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112796,0x8fd22205b31cd88008b069d596f670c3008f0146007393d1a008916969fa2b4686008be95c96a526c000085d2694c9b685d500897a679690f0bfd008312dc7b571751500856656711ec5ef4007b5cb97357703cb007583865f357c7fb0067d3b6154cf1aac⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113824,0x819777be7bd01770081ad085450bee570081b93e1a475c241007d4ca85f6be2aff007daa4e82fb7b146007dd8696e033a45b0071b774306910698007708880e00bf34d007769bdef3a0cf4b008be192f14d3cb6c00870e41be70da9ae008b05e8b72af38e9008519212daa7a5d60087e19bc35d5b32a0081c18ff0f01244000855acbe51b77dfa007df589f1dcdd02500810d745df0ece380077a3364e98f49e2006bdf5070f27e5d700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115573,0x7d8650b60aa7e5c007d9922ad3ceceb70000000000000000000793de75a501f8290079989c1d99f790700000000000000000006d4b03e9757b367007310c6ce044cf4e0087db6ddd81331ee00830911f9268b54b0085fca65566f1e6c00810eba4381fd0890083cab2d75a66552007da59df8976be630081483fd7b81fabb0079d087039e0a6e1007d16e02367cd4470073b07444c7c76230000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116696,0x797b15f7bde22a10000000000000000000000000000000000007553ad1e8df2eb6000000000000000000000000000000000000695555265b37f5c0083c6ab6b0d1baf8007df8e17becd51770081e1f1894e5378a007bfed2042f9e687007faeee31bd2bcfb007989815f16599e5007d340b49460dac20075a62ccb83f210a00790e064f406faa9006f46191fbad494f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117501,0x7faaa647b97ad990079d85b3ebf50925007dc08990c6a879d0077d94b83df35857007b8b58008f101070075643c6cf1de6d10079114583dcd2e3500715534f84b4d7b70073b067562a3b1110065980e28982b2da0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8309999748395324975789320723387906196490371177135713605904996

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N40
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
