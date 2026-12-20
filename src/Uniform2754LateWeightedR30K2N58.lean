import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,30⟩
def factors := Factors.ofNum 4285 5267 4462

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨58,65538,0xd5cf67bc335cd34000000000000000000000000000000000000d72dc0dcb5f9d91000000000000000000000000000000000000d75f60ee828a0ca00d90d897d03c872200d505ef6895a69ad00d967c2d47938c1200d55dc14c97708bd00d9dfa22560309c000d5cfe9721092f6600db3ecb9ee91074500d72f63b44b97ad200db9f92df7bb7fa800d76b80efaea39cc00dbb8d1607dd833000d1bd1eef289f1c4000000000000000000000000000000000000d725b6f53076c70000000000000000000000000000000000000d77e47aa3a0e1e9000000000000000000000000000000000000d7bc0ac3fa4a31000d57a22f338bbf1700d54c3c1af21474800d5f8ab36914ad9b00d5bb848f0c46d5800d750445b319a1a400d7260a5ab628cda00d7be682c7ced28f00d780623fd1c201d00d92105d9423541a00d7cba22b7c2f50000d91ea13162cd9fd00d1e7ce3e515af68⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨162,65538,0xd7a131f37d0943500d7587467018de7b00d7c5a008d8e040f00d773880ac14ea8200d7d9ef92817340200d778f69c10b6af700d7cb05b4f9d903b00d753950760ce27c00d764c58097faff800d56eb641a0c5d8b00d34d1a3db9ecb5f00cf509eacd0e80b7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69123,0xd5e7d94d1ec119c00d5ee84b9870296100d5f2e61c929fcf700d5248b0e013862000d53c8d7d6e5556000d54a3ba5198757b00cf484045e2664f800d175476c320cd7500d1e6cc1a065a3dc00db84d4dc16a19a400d7541b15d8356e000db66a267211fbfa00d734d942f60833600db333ac349ff29f00d5f5e21ae0e47f300d9d202f8b277c9000d552e9fca3c9ab600d90a4356a5b634000d31622bd5282ab200d3451738b8335cd00c94f49bf1816fee00d5e50dbf0c15a3f00d5ebb92b745720500d5f01a8e7ff459c00d5227034769d7da00d53a72a3e3ba71a00d54820cb8eec73600cf3e9e2bdbb83d800d170765f2eb5ce300d1e1fb0d030334b00d916c30afbc996e00d7525778df9645900d901e4350b62a9d00d733381cae9094d00d7bb1c4a083931f00d5f3168cce3909700d75167c7badd58900d550cf23192ec7000d5822597ddec79e00d313ba36d0d726b00cfb3c224dfe4c2900c93ba00d32dba72⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨600,76421,0xd3db789edadf67900d3e2625475b700f0000000000000000000d1eeebdfa09dc1000d30b32079f079300000000000000000000cbd73a1681679c600cde2b8fa98b627a00d9f5d59f4513abb00d5a79c9ff123aac00d9a05d61ec27d6e00d5582fcbbde1bb900d93bb85db50943c00d3e72651894061000d7a1717e80baca000d3182889300327d00d58f3e27974a75e00cf5495a2e8ccad100cdc244208d1ade700c58983f160edbf60000000000000000000d3d53a4854edf3700d3dc1bb7e691b9e0000000000000000000d1e635dc3b0214100d306c16c57b894b0000000000000000000cbb45a31cea2f8f00cdcfcd3b4a5323f00d76a3dce3e7c37100d5a2f0382d6509300d72db77bf15abe300d55432f7d614c4a00d5caeee451d144700d3e0da11f92846500d530c2b005b4bd900d313aa3909270d900d324620ce9031a600cf4aab8aca7332a00cb3e3a465a23d9000c541ad2ef9d9eed⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨483,81676,0xd1856618d32cc0b000000000000000000000000000000000000cf71065317ced2a000000000000000000000000000000000000c98667fc63f399e00d7ef84fe2ad400600d3981b7b6d32cba00d77f51da7b869cf00d333d1a6d7ab08400d70af5fd2c9c18300d18a8472050460d00d53d96df8328a8b00cf8bc849bdce56e00d303bdab31f391c00cb64d07fb6a660e00cb0c6af6ccfd57000c18051fe675d5e8000000000000000000000000000000000000d17bffc2058c936000000000000000000000000000000000000cf64b188cff608f000000000000000000000000000000000000c95b97239e2525000d5675178db44f4b00d3906cd504edb6700d51739c55b335cf00d32d84724e8388400d386437a696b62000d1810fdf48fc1d700d1d2e1b974d59c800cf7f2b44248f79200cf7ffa98513388a00cb4ced11847e2c700c77f2ac5b0c151800c137e0fe32363e4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨449,85921,0xd32a2db602821a000d1412da1916cfe700d1b74ede71607c700cfc72e8bc832cde00d11e5e0f7db354200cf09fbb6e44235300cf3819361519c9800cbcc43a1cdde25200cbb8fcc4c08ca8b00c711ee58db86c3b00c3a724bb2524bdf00bbf40b09e9d9db7⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨310,89787,0xcb333160825540600cb3c9adfd495f1b00cb42c95cffd873b00c7869b9adba736100c7c7b12a10f311e00c7ecc6b18d3cffb72bf9fcafdc07ac7d00c1fa9ba049e305100c35219eb9e319dc00d31cdc544bdc9ba00cdc3eb801f9ef8100d18c2ad1575c24400cd2f18ba57b422900cfde6d0c44c8d7000cb46ff809d05c3500cdd312905d916d700c9022779309025300cb11324f52f33a200c385ff7675732d800c1bc20f689f7b9d00b9651f607230be500cb33f284cb5408d00cb3d5c041d94ba300cb438a8148d73c300c787ff09773fcab00c7c91498ac8ba6a00c7ee2a2028d594572bfa7f1271a61ade00c1fd44149532f5200c3536e25c3d995a00d171aba5d70050300cdc4da9f9ae03c300d102a6cd36fdda100cd2fbba4560b9d800cf3a033329aac9200cb47c0a4e6048bc00cd35ce5c969fd1100c902d9307e5c6f800c9737ed368430c000c38753b09b1b25600c12a7081dd3096600b968c8f0516b2f4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨424,92689,0xc76e94947fde98800c779465a341f5860000000000000000000c3e196cde4cf1b400c51629018da9c060000000000000000000bd59b8c1af95c5400bf57c01aae5dd5400cf6b7140b6b77c600cb1c94df963a54600cde9b0d10f901b600c971592d632ffb700cd1e6907923d91600c780b7ee568ed4700cb14462ebf900cd00c52f104e7acd90100c75e959d463a9ca00bfe72cdf4ac9fee00bf2f81d576457b800b5d193b89357b650000000000000000000c7702e0922c5e4c00c77ae4463c4218e0000000000000000000c3e3d2edef1a66600c5175550f42c6770000000000000000000bd5932878c27e2100bf58f02857eebce00cdd8b5acc92263800cb1dc5a421fe05400cd40787cdf2526e00c972e4a469c3c4300cb789a5885c310600c78258e55b887fb00c96e428f7729d9500c53045a8607c39e00c5d738d0b44fb3500bfe89d0fbc7035100bd9aac7b00c8eb500b5c1ab13a6081d4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨457,93966,0xc3bc04c7a63eddd000000000000000000000000000000000000c13c922c31778d2000000000000000000000000000000000000bb242d427ebf4fe00cbb6fc166954b1600c755ca5da8aaa3700cb243e5d28202a500c5b6bb901c9a9c000c9531888879cf3c00c3c60ad9bb8d86500c747c7106f3738300c163a5c98aad2e500c3a7f19d4568af100bd02c9624ee6c6300bb7147d476f724d00b308842ecb69da6000000000000000000000000000000000000c3c6ec96e6d5aa6000000000000000000000000000000000000c145f1ca3a6156f000000000000000000000000000000000000bb353ccf9d5aaac00cdf5bc2f3d7324600c75d7d56007d82300cd4e04a7491483600c5c0a5e4cd9b74d00cb8391524bbf8b400c3d0fae2a02c6eb00c976a1acf09d04e00c16d1e2fc35360800c5e48b4ed88c9dd00bd0c1c392f14cf500bda61130fdd888900b3053bebea9ed30⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨987,94451,0xcb2953e36690ee300c3a5719623ab12100c989c1385df300800c30d66aef67763b00c7c5622415d416100c115346d8f613fd00c5aef19e73db74b00bda500b7cb43ad300c3095d6666229a300b90a8e8c230b1cc00b9ce109a524225d00af2ae5af1afe7c0⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨587,100391,0xbd59532b0285d5600bd648e3804b7d2500bd6bee784f8c61100b99b63d8eefd39b00b9dc8b0c0a4927d00bb00d5504fbe8e072b30a64afe9c6c4d00b510fdf33688e3c00b5675060f6ba75e00c5d60c8dff98f1600c140aef5386ef5d00c5246f2e361f82900bf8019187f307cd00c33b324b7e0385d00bd70f4ec3df2a0100c1168364fad5b8100bb0c9ca11f7c5a500bd39c2b2422488000b59c24cd11e0f0c00b52eac5c58c37a400abb5d827ff78299⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨311,101524,0xb9a0ca3b6b6feae00b9ad0f5938835b70000000000000000000b70796a1c87b71a00b72dcf61fd4a7580000000000000000000af981fcc5c3f5db00b175af08984e91100c31dd4756d4ea4500bd7eba20c0f374200c1605db2a9e3aa900bbc6f14bd7d1b5400bf7b057cc5a428000b9b59b850592a6d00bd558c41953b5bc00b7474211badac1c00b9a37eb8b9fc34900b3054526cc76db300b187600c178b03b00a90504c946213d2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨368,101677,0xb703ebb9d7c9c45000000000000000000000000000000000000b364367f1d0fed2000000000000000000000000000000000000ad4fe6ab08bccba00bf5a407f10ed3ce00b9cbe06d149af0b00bdab0fc499f474300b911ec73d7e081900bbcde7ccdc4b69c00b709a420c0d9c8b00b9a4cd3010bfb4600b38d104e07c24a300b70565c9025159200af1adfd5554d6bc00adcb51a9464a37700a51be234246924e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨449,101875,0xbba9e50c12d2e4e00b7181b29820fc6e00bb05f1a91e30be500b54ca6b7ac0127f00b919b02f7f532db00b33f9d3e8b2e7bf00b5f7c97633931a200afc7feeebdf4a7000b327bdf43f331bd00ab0edff261527a800a9fa28cbe50e09d00a110142f2183040⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨309,102989,0xaf5dd43aef587c700af69238fbeaa59000af709121dd194d700ab964c1fae891c500abd6c72b2ded3b600abfb84a85c5508272a3e184853068a1400a70282b83d3082500a7565ca1238d6b500b9070f5199fbb8c00b354c58f9dcf02200b73f27fde32535d00b18e2aa544c632300b54fc2e9fe80e6f00af75a0a8e30d64f00b321a7696b427d800ad096a859826b6200af3d97fa3b27ed500a789adf1e377b4000a721f0c45fe5ea8009d84abbf172dcb5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,103905,0xaba58b9dc91766b00abb1f3224e9c51e0000000000000000000a903ad0bb49d4d500a929781dcb895e00000000000000000000a18a83fd92554be00a3640e2d314744f00b53ca2ce300b33d00af95a2cc212bf7900b37d6ca74a1cde900add72389e37439100b190cc51e9115df00abba9715044a49200af60796ca07281100a942a20c96ab99500aba51834ef5b4c400a3f364f18c23fe100a382bc2de498afe0099ef575dae4ccac⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨343,104003,0xa9065acd160231a000000000000000000000000000000000000a55ea4b33876e270000000000000000000000000000000000009f46f4e4017938400b17e4682591037000abe64be705076af00afcce82a06ac01a00ab1b1c6a0f969f800ade71276a3dd7e500a90c23a034f1a5700abb13290f19faef00a586fccf4533f4a00a9065f9db1d00e300a10fa78fbc2d9b2009fcddd148d423920097115de27be5459⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨420,104165,0xadd4cc85fa1185100a9278ad5c98b55800ad19fd6b78a95d700a7573905329b99200ab287eb2bdc194700a5425e249f952a500a9033389efff7ff00a1c1aa708d0096800a529e1f0d60efdc009d091321c12b723009bff8f1c59148d400930c5f4e947256d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,105217,0xa161c8677d863fa00a16d30addbd2bdb00a174aea1d46ab6a009d94a14c535865e009dd43731fe635cd009df8721e77000767295e0b6bad3cac8d0097ff340ab1a828d009951a84bb1243be00ab20fb21dc9d21700a56735eb316d8dc00a9573f00a44b75900a39aeb708016b6800a761a7a2fe28e2400a179c95218aec7200a52b36793e55607009f07b7d395ce5f300a1439c4a3df3c00009983e04f87df1e200992a181405d3c2e008f8203514555012⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,106021,0x9dacbdc950963f7009db94639e81692900000000000000000009b04c95e1b0eeaf009b2a36e6433d5ba0000000000000000000938e82fb6da69250095633a6a953382c00a75c01fa748dc3600a1ac3e26861eb0400a59b018ba40edba009fe7c42960cfe6f00a3a7cc2dc14b54a009dc201058b9d33000a16e5c93a269032009b432146e3be23b009db00e604aa5bce0095effe349d91e8200959101cc3d1a9bb008bf0f190b1e0ec6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨318,105996,0x9b0c9fc245da9a50000000000000000000000000000000000009762ac27c649ffe000000000000000000000000000000000000914c3e44e5a87d200a3a56d4973bbf1e009f01bbc40922b1b00a1f2c52e79fd3fe009d26aa03b3ae91800a102f677aae164d009b127da25a410bd009dc55dd59f5539900978acf92c39745d009b0f39bfe130e69009310e471ee3e5fc0091e45f5d3312f84008915f0d93c5af84⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106066,0xa1038d044da8021009b3af5cf62a6f7f009f32c79a3ae092e0099677bf605f0110009d3d4208fe7f54700974c6f6161bb3e3009b11454a0f92a310093ca3667a658e16009736c5c6a7166da008f0e9f73945c1a9008f0e3c414340fef0083fde5dbbd3c31e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106740,0x9373744a17dc8eb00937eb75b35e630a0093863b5ec3d3169008fadf4400ec51e7008fec72eb854ad8f009107e3a639e2f050087f397c29fa36d9008b18d1f8c37b6c2008b66f099b5d9e93009d3d3502777d80a00977ff0d9631a243009b7396210e22c610095b149775a7c79800997a88026570b6900938b35832ea6bbb00973d777ac2aa48d009112fda01cf2b3b009357f581534de96008b987ca38668091008b2122543d0d4f0008176ddbe8ab99a1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106994,0x8fc6de9ad90a905008fd3898584e021900000000000000000008d192f60e74e86d008d3edf8761065f30000000000000000000859faccddfe622b00878c78f2921152000997a0ea4358d91a0093c9228263be5170097bacc12f22816100930254af6fad78f0095c64a5277e22be008fdc39fbf3cde9b009387f0edb147b75008d578eee6f9cbcf008fd18d9aec0e6ef00890d0ee3093651b00878c4811d36871e007dec070454ca6b3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106402,0x8d159b05a723720000000000000000000000000000000000000896e09efc9eb6820000000000000000000000000000000000008321343dc53ec790095baa91767b5d3b00910bd0dea0fa40e009504a8ba75885e3008f30cbed318f73400930dd37bfc8b62e008d1b8528d84f025008fd73176c267d0800899700f9d289a3e008d1877c1ad7610900851108fabb7daf000834f2d4efd306090075bd9c1c188931d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106251,0x91faaf4652a73b1008d325f28474967200912a1a8d43a3cca008b5bf0120c213bf008f322b124d4484900893e7f026c56e27008d03e954aadfbcc0085a941e60d20ba5008917b0f80863b93007f665a62a6b8b59007b49170b9771ec4006f1c169e0de9369⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107530,0x852d442caa6a56400853bfdfda85d2de00854454791dcbdb6008118676819f7923008160d97480dfe400081848405c0883e70075cefddb12ea074007b1142cdf1461b5007b7527cf505dcd9008f1c36320143450008955f70e4b8f6a9008d4865e431e02d200877b6caa8451914008b44be06db69a9c00854a02ddb3a16920087ffdfdf4f0c74200819b0c466b157380083cc2c311a37d5d007bb0366816b5bde007312d340c63167f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109512,0x81335761a3107d6008140cb3881dae7900000000000000000007d1f645a75f30ea007d677d55ca4ae450000000000000000000715cbeb314b5aa1007719c7357a0b6de008b2da50cd525f040085682722ce62b1e008955af933ad1f9c008386f0ac20fc27100874a0bcde730d5e008149b9fc14e57bf00850117171643e90007d93f70d440969c007ff06766cdeef4d0077be194db6610a80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110806,0x7d3b55d9a699537000000000000000000000000000000000000793f780172851dd0000000000000000000000000000000000006d679d67e1eb4e7008733d2d0592fe0b00816db2b4a8a7bfe008558aef6ec2835d007f884425b0fcbb600834916c221ffb7c007d46257e17bbe59007ffd0b70d6f4e6f007982e04d4cbdb9b007bee96c24f52f80007350dbfc77056c70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111809,0x833263dd25ef33a007d6a97e44f65e6c0081535b48be94b84007b7ff54236cb889007f3df0106d93b830079362011d93f53e007bd78c9e312fd0d007546ea8654cb9dd007792fbccad9532d0069ade94c1087e8b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 66540263472245634417544942509206186028019945675372111324683658

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
