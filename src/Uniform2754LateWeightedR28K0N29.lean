import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,28⟩
def factors := Factors.ofNum 5476 10506 6188

private def p28 : Recipe := ⟨0,65537,0xd19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨612,65538,0xd7d4bf290a0d93a00d7d634c9eec86c000d7d72a2d63e3c8000d903f76e4299fa900d909cc7cc5b500700d90d1f35f1f418600d726f8411980f9e00d78510a54e296e000d7b822a5ba4fd4700db36b9d4ab6a88500d72baa9bdbf8dd500db8e6ac148bc91500d77eafbe4b37c5800dbf226326f03a9800d7d7d15bdda69b100dd296f9c8af045800d90f3b0c9b3c31700dd3bef3e7f8abd700d7d7640b91d1aed00dba01776a19b28800cfaad49917b739000d7d699fe6b8491800d7d80f9f503f69d00d7d90502c55ac5e00d9051be4116b86900d90af0f294868c700d90e43abc0c5a4600d7298a93a973b3400d787a2f7de1c27700d7bab4f84a428dd00d9b385e2f75beeb00d72cbf61f16f23200db1777039cd4faf00d7801f5bfe240a800db5dce721792aa900d7d9ac313f1d98f00dba22849a1466f300d9105f826a0dbd700dbb9cc5c979b65d00d7d9f65e21c468400db0ce4b517e2f0300cfd02bd6f06e734⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨775,65538,0xd7bbdf179bd2ab300d7beb8780b27c050000000000000000000d74fe5cbd280cd400d75c4384493e2140000000000000000000d32778ed984361e00d3dac17a5f3b14900dd082d9afde1faf00d7dd9e70b1d5f3100dd0df7c000e5c7e00d7e2e43a915709d00dd04a656656313000d7c0aaf3e45ce0f00dbc68d1a81d410d00d76437ba8be566000db2d93826d56d5f00d52edc17812f16a00d3d92a2fcbf64c000cb84d0fa8c624e80000000000000000000d7bfe7a0065a0cc00d7c2c3bf36084dd0000000000000000000d753826988e168900d75febdb2c36e170000000000000000000d3301ae4d518f7800d3e42e37e31ec7c00db77653d05bd86200d7e16665b6a842000db8074af082ede800d7e6eaafcc088f500db740d43c5a49b400d7c4b819d6de19a00db457ce8bb9ac0c00d767e781dedff9100d9afba30d3ee4fe00d533d08305ee61e00d3420d8f517a17900cb547b296dd579a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨405,72284,0xd5e8c1e6207da4a000000000000000000000000000000000000d51b355b471733a000000000000000000000000000000000000cf98762e885c65b00dbb87b96e17cdeb00d77bc3e86dd541d00db82a9e1f23961400d746f73b0d9065f00db36e5ce1accdc700d5ecd1e3cf8e4a400d9b0a0a211eb00200d528310fbe9a45000d7a6892e0364d1400d14d38972c988e900cfcaabffff98e8f00c7113f1bd2f0a49000000000000000000000000000000000000d5efeb76f24cdf0000000000000000000000000000000000000d51fac1b50c9101000000000000000000000000000000000000cf9c7c0d65098eb00db3be995e0eee5300d780b9a5d351cea00db1657204277ac900d74b71a4237e1f500d9c12388e79d64d00d5f4042270b930600d93a1b5dea7846500d52cc38a06ce23d00d733bd8b2d6810300d1507e37c5d3d7f00cf3fc9a424dc8de00c7067cd7a2e31e4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨515,79691,0xd9593f1d9e3f62d00d594210f0fc4e2800d912246b3d5b75a00d5372685edd42cc00d785b3a4b96b44000d394070b4b99eed00d5d34126d92f6e900d18e88cf725ea8a00d36ff28e104926d00cd249f0bb35ddc300cb090630242ed5d00c1a11deea941d4e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,85528,0xcffc28ae1587ae800d1053a59350f2cc00d109ec3ee4c764500cd5f7ecb54c5a0800cd97d9bc8988ad600cdb7f602e601eba38c52c7f5b967a56b00c7db2d21cff897600c9482bcf899838b00d795ec8c194540c00d3486ec8e07edef00d72901fada345d300d1d139da6336e7b00d57d2fb590370df00d10d1f1717527f000d38f78782687ca600cdcc564d8fc7cab00d100b27334d2bff00c97f9bd248519dc00c7360807155871a00bdcfa8309e47f0500cffdab848ad94ab00d105fbc46fb7fad00d10aadaa1f7032600cd61097e8934ed700cd99646fbdf7fa600cdb980b61a7138938c5376efb71fc5f600c7dead5f313d19e00c949ebee3a3a79f00d7268a9861097bc00d3493a26aa7eb3500d5b17d48ce90c4e00d1d265387f6512300d5178cf104421cf00d10de08251fb4d100d327bb830b57a0f00cdcde100c43717b00cf83e091d0fe19900c9815bf0f8f3df000c5cc4a20359da4900bdd4b688672ab42⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨667,89783,0xcd391f45ad50c6100cd41b98ba351eb00000000000000000000c9ad418c5c91a8300c9ef075de0ff83e0000000000000000000c1b58f8da0f18a200c51d353e3dfca0a00d51a557d63a4a2300cfc01c002105bab00d38925085c0d55d00cf2d3bc790b2f4800d1ddf6875f8e3b900cd47b4965a9110700cfe08d91025920b00cb0d6a627d8554f00cd3ce02a3749f2500c5b032b9c79eb1400c3645b1fbdbc04a00bb02c097331ca8a0000000000000000000cd3b09a99d7caa200cd43a8689cb5f8a0000000000000000000c9b0b5adefb0eaa00c9f29b2422c1ba10000000000000000000c1c41e0e8e127eb00c520c3d4da050b600d39b21cb42dbe7a00cfc26b40446a31400d31ff8c9d05ebdb00cf2edbc3f6136ec00d15fa4ced028d0400cd49a67f6eee72800cf6445f769d503700cb0f3e4fd1e944c00cbdbabb2f23dc7700c5b415c9e40b6ad00c30b20f88ab6f1000bb051ae7e6f4369⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨708,92161,0xc97a28b22092b65000000000000000000000000000000000000c70d5f82cc3e6c0000000000000000000000000000000000000bf595ba159e04ab00d16443e1f4424cd00cd17b97facb78cb00cfe376baabc8edd00cb6e3fbbccd5efe00cf1dfce08b6899c00c982826ecba1ea400cd18361e5c0c52f00c72fe71393aea6c00c965446ae9c0b7000c187abcdc7ee2da00bf870f730c23ffe00b5d3542fbc743db000000000000000000000000000000000000c97dba9bbdddab1000000000000000000000000000000000000c71080e17042074000000000000000000000000000000000000bf649865137596c00d103e03d6e0bb6900cd1a02f60cb637900cf62ccecd6a41e100cb7161ae5ca3d0000cda57c917d2122e00c9861dd921c85fc00cb9ff083df5f2c800c7332a4b6cb888400c90c2d02f76cf4500c18de211d97c52300bf269e3004ccb2800b5dab2c3bd92ab2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨771,93734,0xcd371092f0623fb00c94fea867cab1e300cba0daea0ac576a00c7aedc66b728f7d00c9e20de2a6b86ff00c5b6f843641f44500c7c664148ca0c5100c33beab26ceda1800c5074e26b3b129300bd0f666ac86a0e400bb126100538b0b500b14707359b39837⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,95620,0xc1a9fb5dbea798800c1b983eb4d47e5700c1c3b79afaf177f00bdcadc2d47f43e300bf121a45ef6d52d00bf2b8e748a0607338b54c2fbb40d671300b7cc9c8a9a0be3700b93a51ce84b272500c9eb380820d328300c57bd4ceb10a60400c93f1872cd1998c00c3d8e5c9f63810700c760f2568ad015100c1caaaee034a64400c534774b4e0fcea00bf3bb56404c799600c12d1141a2df1e500b96dbc9905e923a00b7389bb4385fffc00ada86db384e777000c1b0fd453e8e6b900c1c085d2cd2eb8800c1cab9827ad84ae00bdd6776ccc008bc00bf17e7e5b17379b00bf315c144c0c2e138b58262c4ef5fa4300b7dded6746e2fb900b942fa3cdb1dfe800cd3454bb9a1a8a600c580bd901e85c0600cb9095511e3a02200c3df3f16702d17a00c9bb14396482f8800c1d1acd5833137300c7833d42291f18000bf418303c6cdc0300c379f389c5d6d8a00b97665075c54afd00b98870775e4583c00adc36c826b54237⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨853,97295,0xbdbc6192f84278200bdcc2863a9107f80000000000000000000b9edac46df2eb2d00bb2707ac52326ec0000000000000000000b1de3287c66646200b51b84bbc2995c600c70788954af7de100c194943ee18d8e100c5508da20bf0bc000bfeecf66fbc3f9600c36e54c57fa731700bdd72a9a9455b5c00c1415a7d485e34000bb473fc00bde35f00bd5c93a04945c8e00b5a5b958d50d89f00b365e586a8ac13300a9ee88c80d8594c0000000000000000000bdcc2df9b0bd4ff00bddc1e4642b0c890000000000000000000bb04060ae3ac5a900bb34aeae311d7a30000000000000000038b340ce5736f07b200b535de77395bebc00c94ad5166afcea800c19fd14b565842400c7a67fcd4dbd56200bffd72634ffcaa000c5cbe1ab6f2083b00bde73cc06eaaff100c3936af906b942700bb5532560ae9f9f00bfb597d357fbfb200b5c1b4e57a47ec800b5c14b03ebff04a00ab2d82378e1f283⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨982,97937,0xb9dbfbee4ab2ea7000000000000000000000000000000000000b723f25ff62f489000000000000000000000000000000000000af7421100df3ed200c3133c6ee5892df00bda55d07a3dee7f00c15dc16677d569800bd00a7c4989106a00bf7c69371be230f00b9e9409f357192900bd5121311b51cf200b7531ac7d0e875c00b97c1392c46155900b1899a6f1998e8e00af8a42bc0f11aee00a5cf0ad43e8fd5b000000000000000000000000000000000000b9f7ed6552ff22f000000000000000000000000000000000000b73c5e43d1ecd54000000000000000000000000000000000000aff2c62e35a3fb600c55985fdb76716100bdb8afd2acc4fb500c3b712aa02af89400bd0d5f9c6c77e0100c1dd8e958ea114300bb02c1247ce80d700bfa7390b05abd3500b76c87ec89e10af00bbdd23125f47b0f00b1c0437301a3c4600b1eef186d56ad2e00a7304111fb8a470⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1212,98104,0xc1669ba428e53c700b9d3073bc06bd6e00bfc6d3026153d0d00b91d983adbe4b0c00bdecb17c405818900b711acdefed167f00bbae4e8fb74c6ff00b372d9849c5577800b7cc3ff13895b8d00ad7ce5076ff616500adccb24f516b4c500a304af8f47af1b1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨704,121692,0xb514a339fa3046e00b520353f7626f4400b527ce9e6cb4b7c00afe35bdf17e295b00b1208b3b33d32b300b13b3f20674fbb938a739287699951d400a9aa95773540df400ab241bd90fcea6c00bf6bdd81d6767cf00b99c5d3ca083c7000bd73d0bb57fc8ff00b7921bcbf992a4100bb406f3a76ed3e600b52cfbfcaefda6d00b7ba1e7aa3dd74300b14c30f0cc7d73000b36af8ed2b9c5a100ab54586905e027e00a9457c898896309009f36a491a7c8d43⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,118276,0xb1137ff508ade8900b11e4f9fe1cab2e0000000000000000000ad0341671b5eb2000ad35e4a495e60950000000000000000000a3a58cd52dfe8b300a5fc9e904cca69200bb4c246f900809500b576e2599c2e78600b95d273c9d933bc00b378c4d6e5542cc00b7381540c0a8b7900b125ded2e719ee400b3c7baa5b21f29200ad57be55889009c00afa7662c7d9b84f00a77f71c12b3103600a55b1e84f3f087f009b559579c3f3142⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨307,116182,0xad2221b4a383976000000000000000000000000000000000000a93022e3698d503000000000000000000000000000000000000a13aeb0797c329500b7402aa2904e34c00b169c1348d5513500b55738401be1c3700af73ae819ca4eb600b33b01a5b3b6bb500ad2ac44d449fc8d00afdaaca99551e9800a961ae420ac9b7300abca2db1dcf278300a35959d70e82fd700a17574650c9ada30097350b17a603479⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,115149,0xb3432802c02b0f700ad6be14016e772e00b15d4503463836900ab78eaa7edd5ca300af4261def6fd9ed00a92f8250eb2a2ae00abe0608995b076e00a55368b9c62763e00a7b334ebf4c02bc009dd38cf9ac76ac1009d58590661802320091a950ebc6d0c54⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨276,115758,0xa5137fa7bbe024b00a51e3d17a26ca1300a5254ad80eda17e009fe1bc4a024a19b00a120dcc01567c9f00a13c357d9ce9041389710edf44dc398d009988f381bc9eb48009b0cd7a84ce72e100af4c37bb5b0caf800a97256c06e8d4ea00ad63c79ecec734200a77ad35f794a6c400ab41aafd0405b3200a52a19172a0427100a7c9f2e2f837f5f00a14d8fe8d2bd04400a36cc57abe6d8e2009b3921aa3533351009923ef8e81ca8d2008f215733e83d288⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨223,116655,0xa116274338cf84800a1209f16bfbe67200000000000000000009bfb9812ae12825009d311f9c0e5a2d100000000000000000009391da1bee7d44b0095deafe4918199700ab4f3f08e6905a400a572086b5b467a400a964aea01f76b7400a37859367df17af00a741f940de1a6dc00a127eee1e3f30fa00a3d3cc8d2299720009d5373cc557769f009fa263e39d9706e00976607de7a3f99d00955cab41e914e72008b4dd77f7c08f70⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨250,116789,0x9d23ddbeeb78da10000000000000000000000000000000000009927f70d657476100000000000000000000000000000000000091338f2e0e080ef00a75245832a71c5d00a17333fb99cf97c00a5682e392dae1f9009f7a7b6d328cea400a34740f03ef619b009d2c6826685be18009fe3ad302c0ac45009959b9ee69f20d0009bc45c70264a7ac00934969db25a3fc200917db86da40f4b200873463519a9b49a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116793,0xa35983ad0e58e0b009d78e32538952c700a16fd34e5fe747d009b8039aa25daad7009f4da565ba069ae00992f87e6c5ef206009be6d55d39d976700954b22d5f70d1090097b08f2552a41b1008dcc9d728fcafda008d56e3c7e7d8f300081aaa8653eb3fec⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117464,0x950f3911e85e9420095198176848fe440095205e30912b347008fd5cc47d55ee660091180fe2e39587c00913197faef612d40085884c9fd5f671900896b76718c567b60089f06d366d8facc009f5aba805359928009978b2517561b8c009d6d348918e083a00977aabd6c1eff0d009b448a7335f445f009524e98c97f1f5c0097c566ca5099845009141a398f3b82190093634e086ccdd0d008b2261129df1b28008739254ab25127a0077ac7bb8cf14cd5⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118111,0x9104ddc8e69352e00910ee9d65a27a9d00000000000000000008bc99144f25f220008d157947e75e5bc0000000000000000000812c215740533c900856b678ba78672a009b4bfe61a5e6acc0095675d0ac01bc8200995bfdb50ab6362009367cb1f41c9f91009734fe20a4e99e4009115d758a97f39e0093b76f7a5e73304008d3584b9941addb008f78908f5f88e18008723e06e5733122007d6aa9ebdcf7a6d006f249ec2b9a5f8e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118149,0x8d0165c1b51f31400000000000000000000000000000000000087e4643250961a70000000000000000000000000000000000007d27ce58cc4bb4600973c08eb9669ac300915607aec3d34e900954b71f0334cf58008f56e5f3da44a3700932720d1cbb1d99008d094cd4319236b008fa6058be3fcb53008920ac6fc7b1ac2008b6cb12a2bae61a0081a6ae17b65e48e007332d96d531816900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118384,0x932c430fc8403c3008d44adf4aaf9602009139b17b76f0e19008b43b6d804d2778008f1432291f0fc2a0087eaaf80c6b9348008b7d070f1e330060083de3efbd25746600872216952f66f58007957c7ccb7042a50000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120066,0x83719e64a01df990083884e4ba64f7ad00839526bfab4cd55007dc40e0c20f6ce3007f337ffa1651be9007f5b9c3efb97f74006fa8ca1c963eaec007503ba14585ce3b0075638f256f87264008f16c3a3abde2f200892b974d97323a7008d1d3b7abbbd7f1008722a6246a0f61b0089dfdb5486d37ea00839de76f1b21a5f00872b9ffdc0e69e4007f74f33e688f8a300813d8665b49e13900759c36f01f6b4940000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122642,0x7f2ec5871933205007f4107a6a0f227900000000000000000007946b3fbba108410079d9edb007ad0a900000000000000000006b3ff82e81c9a8700710bd27e23503180089e8191230b25f4008503d931bcfdf0c0087e79901e57d4c30081ea78298bc814800858cfabfbf31af4007f4d1c605a8b6930081e139d799b61bd007b1a43648b8b048007d1033d183cb8880071a91014e7c46780000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124874,0x79ee16e38f35c78000000000000000000000000000000000000751a391476cf29b0000000000000000000000000000000000006749f1485f5e2280085965bce7b08129007fad371ebec1bd100838e1af13599a70007d8c4dce37dc34600813c0d81fa711a8007b03af2051e7f27007d7621ba1b1e25300759620a833863630077c10891b98aed3006d402ce2d31bb260000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126848,0x8144afcf72308a1007b548c2efe2b345007f38718662d114d007933e91f9b1c2ba007be2cb43c196ad1007582e62f23a6f6900791191eae0a3ff8006ff7844a9bf9d3d007341d1fc17e4da600638a704e6dfddd80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 117284312120866354229662353409203203249475761986817933025404610

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
