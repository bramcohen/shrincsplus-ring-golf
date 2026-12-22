import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,31⟩
def factors := Factors.ofNum 4272 5185 4438

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d345afa23d4f15e00d345afa23d4f15e00d345afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d545afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨51,65538,0xd5d1ae716c9d51200d5d26cd4e1096ac0000000000000000000d72d4bef2f2e05500d72fdffb3424be70000000000000000000d74ed63925248d000d762a60ea1ead0100d90f4017c2f91ea00d50798495581b9000d96a0e4ffcbccf700d55ffaf52ff79c600d9e2bee68a1de9200d5d2ee8abe3f8de00db40fa6816fc13400d73182d2c9c292800dba2ec87f387a3200d76ec60fce0460300dbbf1367b30acb500d1ee5d998e4728b0000000000000000000d722344364f7bbb00d722acc447bfc730000000000000000000d7773edc002cbfd00d77a826477355190000000000000000000d79f842b4b2ae2a00d7b898727a6d9be00d5769da9ae6f4a200d548bccc7cd42e100d5f3fb1cf97a37400d5b6dcaa6566bd900d74d2e475718e9600d722fedd6b6af3300d7ba78a44b7f74a00d77c94977e0a6bd00d91ed61e4f36fab00d7c7f1b5f650b7e00d91e7cf816e21b500d30baf9077e2fef⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨65,65538,0xd7339d9e99040aa000000000000000000000000000000000000d713b507599fb06000000000000000000000000000000000000d50fab4390435f000db3142aadb718ac00d7189e46704d08900db4be4bba97fbc700d72f24b379819fc00db5afad55af65b600d73491d962fddf000db50b22a46f9f5700d718007ce4adab200db099d9841c094500d53a67ce7f7363300d7278e078c0edb800cf5c856f9a5fe2e000000000000000000000000000000000000d77f5ac4e479cdf000000000000000000000000000000000000d75727c082382e4000000000000000000000000000000000000d54ea1d491a3d8a00d7aaa75aa021b2b00d75dfb6bdaeee8b00d7d0800caa2397000d779fd6c5af9ef900d7e65c809152c8e00d7808fee8fc69e600d7d90f9f40896c800d75c9785fd8e90700d7748378d22c3b300d584bb20310b90f00d38a7276de99c9900cfa3764c546ed13⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨177,68927,0xd7c393d3c798bf800d75ff3ec9e4735f00d7a4074d4c55f0000d74197b858e2d7300d76c60e1fd331cd00d708593c826290500d71ad01908ab57300d56d373de54181700d5508c4a516002500d3289513e5a9b5700cffc27be9cdb7e800cb615d4458c450a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨341,75989,0xd3fc57c5bb0e7b800d502d93b10a665b00d505eb9cc3d65fb00d3035beab6af1c500d31d2e522a1ec9800d32be4d6caad19300cbcb860e2e28f2400cf1c093d0ceac9d00cf77d86248cc54f00db0b2bd72cf402d00d5c3f31e992d20100d9bdf7a59b106ec00d5718d60ad4555000d954a119486db8000d508035e70c308200d7c682c4c86187800d3353aefb3ebd3700d5bd0a51ded519200cfb0088129b942e00cf84326df30340800c70487c41f6aa0200d3f9099222b7e6800d5013221447b1b300d5044482f7ab15300d3012f66db1e55000d31b01ce4e8e02100d329b852ef1c51c00cbbac7bcc40c62500cf17d9a8b263a5d00cf73a8cdee4531000d77b8ef3caa1d1d00d5c15616278842700d73dfe4bf4f97c300d56f6208bb01b7800d5e7397a1a9608b00d5065c44a497bdb00d54690ee45e26c600d3330e6bd85b0bf00d340f89595c23dd00cfabd8eccf321ef00cd05c29dfdeea8500c5edb80942b8e30⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨491,81016,0xd1b22d94cffac1f00d1b9d70b7d8d6ed0000000000000000000cf9aa1f84e98ec500cfc0a699484e0c70000000000000000000c9726a7ddb7c69500cb7b8f514b5113c00d90eb67f834641700d3bf2e23990ce7d00d7a6eb4d93bf6da00d355259f15f9e5500d72b77d503ee83700d1bf236de39f03e00d56fbcd20c08ff000cfd9b8d68286b9f00d3445e93e2557ed00cd0c583b92d457200cb6fff0c2e36ffb00c3428ce7400fc7f0000000000000000000d1abbdabc83cc3c00d1b35d59b62dc790000000000000000000cf924efb7b6791500cfb826febdb33130000000000000000000c953d3848f14a7b00cb6af9c414e3d1c00d5824b06fa51da000d3b9affa39e35cc00d52f0864e033a2400d350bcd642e062400d3ae6e160e611c900d1b8a311a45511000d30988258523fc300cfd11cec28207e500cfd66d4b40680f900cd03a874aad05b700c9020c56a52c80500c30b5de4c3a547a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨480,84569,0xcf4e381b2f01ecb000000000000000000000000000000000000cd2db233fd61c16000000000000000000000000000000000000c7402daf7e4a5d700d5d3f337ad6111500d17c471520381fa00d55d6c620fcc52d00d11475e8effbc0600d3d3f68936082b200cf532944c09d58e00d30b7b04c08b8f000cd45c9eada6534e00cfa593cf352bcda00c91f2feec826aa600c7c6c80cda3634500bf4da944342c369000000000000000000000000000000000000cf4538a434c2886000000000000000000000000000000000000cd2267a210ef4e0000000000000000000000000000000000000c71ad0f9a33cf6e00d34eda8e4f88cc200d17455074e6964900d1f673992bcfc6900d10e2c5926f6c8500d151931887a227d00cf4a1ae110c25a200cf841116c9eb21400cd3a39204c040d400cd33ae2352c554b00c90a5652be09d4d00c540f6bec70633e00bf0bb07153f0a4c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨434,87631,0xd102b85c24d5b8900cf17a14ec3e67e900cf75dda14d52e0800cd844619c3ef70100cddd527b749f5a900cbbb39baccd5eca00cbfe46eca28dbce00c9774a6e1f44f8a00c964b79f5eb3b5b00c3c7578bef1da1000c171369a017177600b9bfcff4ebf2c1c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨296,90713,0xc7fc83c2939aa1a00c906196eb6839f000c90b3fef7c8dda800c54450c6406d9e800c579624bbfe5b8a00c5979f24044087a7cbd7143b818878a600bfaf60b6ee78f8300c11e2a83147943a00cfe3278cbb680f400cb7daaeccdf955a00cf4ca98d53f89b100c9fad15da5dc57000cd8dd6e4db7ac8200c90ec239079db1700cb81fe38c4c3ab600c5aacf34064f14e00c7c735761eb7b5d00c1494c75fcfc55700bf903f9330f36e400b74b44b2589f47700c7fdc5a00d8009900c906ba5d737652f00c90be0de39808e700c54576db01a720500c57a8860811f3a700c598c538c57a0987cbd780a68abfe58100bfb19c49902632500c11f484c654fe0b00cf36fa84277e37b00cb7e76cd540c22600cdaee31483eb44800c9fbe3e23fd5bb300cd02fd89b01685a00c90f6327c49065500c9fbc0e3c19155d00c5abf548c78896c00c73282ad1babb0400c14a6a3f4dd2f2900bf0aa7a6473b2e900b74e89f12a45ff1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨374,93063,0xc531d9daa2265d000c53ab8e9563d02a0000000000000000000c196ffbdf22e54900c1d4667116ab4eb0000000000000000000bb4392b72bf72a500bd2bae23000b27500cd309f57b842ef700c7dc45880c3a36a00cb991a36f06cde000c734293583a7aa200c9ddbe2d47a543f00c540e5c9f5b80bd00c7cdfc852ee2d1a00c1fd4edae4ad6af00c528f773dde7fb800bda3db750e25b7200bd218807c03cda700b3cbaad37daa17b0000000000000000000c53985cd9440e2b00c542689500177510000000000000000000c1a48240d51e33b00c1e2008797044630000000000000000000bb5627a0047341100bd3a0d756eb4d9f00cf591e06597995600c7e6ba03fbfe7d800cdcf7c7b0e12d6c00c73afcfc6a1560800cd0ea02e9e49ba200c54897feb41cefa00cb05b33f61a334300c3057bf3b09069e00c7507198fcffba200bdb270a70d2cd7e00bf4805250802f1700b3c635cb71fb93e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨811,93961,0xc17797eb8eff451000000000000000000000000000000000000bf1041d4eaa46f7000000000000000000000000000000000000b912b804d43794b00c970b5cd4beca5d00c51f16044d2bc5500c7eb5f562d8105800c371126af6a571800c71df925f60009000c17fefa7a2b24a700c5167475ecfa79200bf30a6bab6dd86200c16e77c84cb486800b9cccc9b72c500500b962dbddc90786700afdd5a64a568caa000000000000000000000000000000000000c18b304f31c9344000000000000000000000000000000000000bf2340a19061378000000000000000000000000000000000000b93ccda6186758300cba1b9783e6c73700c52ba35e7d6dc8100cb1658ad4d1eca400c381eff1803a31e00c943fd2cc9dbba300c193a876d126f0500c73b78a13a2324f00bf4405f711e334500c39f2f24a526e5f00b9fe5e55d94c27500bb9208281ca8ce800b13724ef919c5d3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨903,94208,0xc7f4539f516a7e800c16fbf87a05934100c74c7b587da5f5100bfd9b241a5160fa00c5814410f394d1a00bdeecb3df24835100c37246931eca44000bb83ef5d1c973ad00bfd2d83b22e4d5400b7113913959b8b500b7adb2616af030800ad4cf795e0cc103⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨531,99536,0xbb3e6f1b80fc1fa00bb485db89f7c6a300bb4ee3a31d69b7e00b78e5203357dc2800b7c9fe06aac12b600b7ebfe1712f02f47cb119ef425baae3200b31b3d6dd8bd90a00b37373c82b99fda00c3a0c52d1ea209d00bf1cdbd4405a33b00c3060c283a3d10900bd59757f92abef500c11f3da55c8dc1600bb535556f969fca00bf04ddbb7e53e7600b900c8b0447eb9f00bb36f3dfed8a86900b3a9705eaa81c8e00b34891cff9a43ae00a9ea62344bb126f⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨320,100453,0xb7900cceac78b5200b79b33e8c92c5fa0000000000000000000b5093c178ebc82a00b52d1ab57cca7de0000000000000000000adb4a27ef814f1400af8b70e1c5ea4a100c1062d5bee34f3300bb60799511cfd2100bf4751dcd68037f00b9a91f804a8946a00bd66c3d7ac0146e00b7a2f7a73cbd4f700bb4c392f4d7d6f200b544f597281cf7800b7aa7d25e8fadec00b1122e59bca0ba400afaed64751b549c00a72d0b4d43b0786⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨374,100549,0xb5029bb97a7cad3000000000000000000000000000000000000b1701ac1cc94b66000000000000000000000000000000000000ab70a57558f7e1600bd4a36544f9513d00b7b858eb67ce58e00bb9c8bedb46e1e100b70a1eb19d263ab00b9c64aacf9b551500b507f98f4793dce00b7a7d300fcf58ef00b19759b48c16bef00b5108048fbe18fb00ad30d29f93f4c4600ad07f215f3d4ffb00a34ff38a1328102⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨455,100835,0xb9a5d7358ae221a00b5166b2941b49e800b9067b9d800aac000b34ef5ff9ab39f300b71ec5c053f346200b1484e245fccac600b505d2c1a1e4bcb00ade2a285df4667a00b13d1b4df53121d00a92ee1a29f588b000a92b1a4b2c7e2fa009f4e8e7123658b7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨315,102061,0xad735bfa7b012df00ad7efa0a434bb5b00ad869b51975b99200a9bcd9d96c8c2e600ab008c9d03e245f00ab13fe16ee4eb2a7ca31c189188583a600a528b5a4e5fcc2400a58677f7da8d5ab00b70dc2878b46d4800b15e76b7f11bf0900b54aaf8a389edd200af9e45bd5a64a8600b360ef3b5565fe900ad8bce130962e0200b13680f836a799c00ab20549e14f238a00ad5ffeec361624100a5bfd9971afaa5800a55e0a9e73d51ad009be9ca29b534e89⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,103071,0xa9cc790991b36d800a9d97e0c6ea2f670000000000000000000a72490c700927bb00a74d291e93950cd00000000000000000009fd76d5fc3f365400a1a30e74525c06e00b34f3ebb0327b0000adae7d89cf22df900b1979be393c5e0200abf9430e91a109700afb1f229b69d7b500a9e28e9d4cf0e4900ad847a177305b0b00a7682be0ae5259c00a9ddc91e2cfb26a00a3226334e90a74400a1dc9469867175200993da677ac16347⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨346,103240,0xa726958b2288516000000000000000000000000000000000000a394de4d32305d80000000000000000000000000000000000009d9213d02ce8f0800afa169096ebe0bf00ab09f8d1a3c9c1c00adfb98e69e7f60d00a938b17bce5b48d00ad0f7c7adaef38800a72ccc26d7d0d8600a9eafa65fd0770400a3c0e5b6f42ca4200a7316b783061891009f46afbda69fd07009f276a705bd62c700956c1ddf27938a1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨412,103446,0xad07ca143ff82f400a74d1e645f6ffb700ab3ff308025bc5200a5867624c67e47100a9546a6bbfa2f9c00a37473a78c95f4e00a72eae0797aa8d600a10aa34c803feeb00a3664f280aae255009b4e0581de50de2009b5779caf3cd127009179f2521f47841⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨271,104479,0x9fa77783b6e7e0f009fb4a57dfc59b95009fbd4d6c93cc8b6009bf51c3149da7f2009d204262a416ee2009d35be20c03549a7c954a1e61812412300974f558466726270097b6bb973699acf00a94f75e918dfbd800a3a1c4dbb76f39100a791dead9026eae00a1e29d842bcaba700a5a368846f42200009fc3331faeb643600a369bd7b8fa666e009d436011402b510009f9610c75e2940d0097f6037ef6b220a0097a4f3b81b52f95008f20492d6f1dbce⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,105212,0x9d098b2c823e390009d10f432f6d9b150000000000000000000994f565d43a700800997c9378178a7030000000000000000000931729fe49071770093e4ad473aafb6000a5a0f6b7e34f94400a101328464769da00a3f108a85024f35009f28132c107e07a00a303d110b52224c009d161ce1dc84a4c009fca5418824bbe600999aaa2a66068e0009d17f701a3c769a00954c46bf3ce49320095243257bf06153008b7e290e6c7799b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨313,105119,0x9958896c9b0ad5f00000000000000000000000000000000000095d78cb30e18af30000000000000000000000000000000000008fe3aa874231ea100a305306a9afe2b3009d405ca06daa75b00a138374be5e3492009b7270d9a0d1b5a009f48f723a48132b00995faa01f5c88f9009d25fdee32865100097048b4ff4cd08300996c5eecb654f23009180154c028443d00917308a597258570087bf12be59d6a0f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105130,0x9f4d56ac0225452009995c3aa1c7177f009d8e2f0dbdd0e590097d4bae7e6b6a7e009ba23844e276a140095ba55d9be760e400997082fb6c0c5ed00933bbdce1a680700095b47f56857f4f1008d95848891f8122008db56094c4b6f1e0083b9c236b69e6e0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105718,0x91ec790b9a10ea30091fb753ae979f1e009302baa74c001b1008f20b5d161923ec008f4bc60db8857eb008f641e4827b33090087074b4a5c4c87500896d4a3fb85c0450089e2596853421d2009b99ab6306d18370095f0bb048c5cdc00099e451b382b6a0f00951b368a35587770097f390163dfdb850093060a55c5da8ca0095aa3548a8d48ad008f736aef2ee05920091d848a46f133ce008b164bf856978e600893952712b7246d007d09ac581fa9023⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106314,0x8f1a84ffc689294008f22ed66651ea2800000000000000000008b50b2210cb13ca008b840f16a9b77b7000000000000000000081d2fd59fa4db1200857f8f7e393e04b0097d600788acaab200931bed464871bc7009714614fdd2bb1a009142456ab8ddd7000951c426a7befbb1008f28b1f3179429d0091e97ca8a07d679008ba5b7634555d47008f19b4c38658b68008724e0c9652f677008180bc5e8e9ecc900755970e58e4ab3d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106584,0x8b44321dd823cbc000000000000000000000000000000000000878bcac2c657c020000000000000000000000000000000000007dd667d701dff8300950ac4df610b687008f41f0ea289a42a009338abe28a2a59a008d6c05e8850f84200913fa5b13c6efb5008b4bc28d8b072c8008f0ef868e9069ac0087c164415df003f008b26df955b622c80081c0d4368c8ce0f00794d79059f728b400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107531,0x912974543409737008b65a59e4509c8e008f58367eaed733100898de5f6e92a586008d56d4b8520103800875c9e315a3ef85008b11d10fa18ef5d00839ffa548b1d3e20085f53e5e5511a7f007b11593621d36b20000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110077,0x83254067a92ecc70083355ec08c0acd900833e7f1a72c5a79007daaa153d216649007f1c2e0493a0c3b007f3f1158bf97830007151c2c39aa512700759d07dd1527a9f00771ab6ca0aab289008d3b907d04e1dfd008777b00c6f034c7008b61d783d0a9231008591f2277ccf3f800894c03f3d513c1b008344b70bad0f17a0085d81c594cd1948007f551bbadd3c157008130cd14d3b6204007747c31e453117a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113493,0x7f02a9ded806281007f106f7b6ae2a8e00000000000000000007957ca897d031650079daa4b0721114f00000000000000000006bfcd4dd72d7e3c0071a9e784ecd0f9c008932a65f9f77f7b008368517d5ffa06c00874c3eabc51e0a2008172bf8bccd83e2008529d1d1ac43a36007f19904f00984cd008195c6b42a1c6c5007b159b143a01f2f007d1a90282fca151007351fa6623659c50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116211,0x79c4f60acc203640000000000000000000000000000000000007546bb9f22788d2000000000000000000000000000000000000690658779e76f4b0085158bf52632fc5007f42c6b5a22bf6a0083255a2da832652007d4342f238ac833007ffec6581e159a80079d91b125cdba6c007d5451367bb24040075b7ae0bbf165f70077f5a9953d4a703006dfd28ad9c188fe0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118189,0x7fde910ff6f001d007b14371a17f0525007df099f9f813ce000790ef6d2642e45a007ba57ed033dbaac00757e66ca796d13600790e4f07c836a9b007134e21441b3edc00737b96e15cfda81006539a0cbf9a089b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 959012284594603192236867354123527517964809100178914406372257164

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
