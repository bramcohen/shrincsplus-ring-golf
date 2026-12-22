import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,27⟩
def factors := Factors.ofNum 4932 8418 5500

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d508616595281ac00d508616595281ac00d508616595281ac00d708616595281ac00d708616595281ac00d708616595281ac00d908616595281ac00d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨282,65538,0xd5ca2ef80f74c5a00d5caed5b83e0df40000000000000000000d728082143d78bb00d72a9c2d48ce44d0000000000000000000d746b14b20ea75a00d75a81209db0b8b00d90af3f5451dff500d503747c850acdf00d9645078042507100d55a719d38ddc6300d9daf9ed56e7ada00d5cb6f11611702600db3b88dc2f7866600d72c3f04de6c18e00db9a8c7fadd4dc200d766a121c9ca48d00dbaf4d5a513f40a00d1726fd2cc0c87b0000000000000000000d7d12bb2426487800d7d1ef565536dc80000000000000000000d92c5915b4a70ec00d92eff574e80d660000000000000000000d94a763c3b2c4b400d95ed1fd8bb3c6800d72b481ebc0080d00d707923c0a2029200d78f6e33604c10d00d75fda92f126dd500d90a1c0f7be501200d7d274a046d74e100d961148f67fc3ca00d930adbcf6af55200d9c84c7c6d4f3d400d96b47a0c014cb400d9bf708b32eb36f00d3438f9cdcac807⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨366,65538,0xd726796b89fc53e000000000000000000000000000000000000d7048ba822730fe000000000000000000000000000000000000d3dc2b96760910a00db269116ff02eb200d70eb5f20916cf300db3f94415f5fc9d00d723b8c9a173fd400db4cb9633ff150f00d72769de9d5c6f500db3ffed3bb3439300d708c5f95f536c600d9eb718c6b6894300d5180dd2965750300d5a5f16df3ece1300cdb7ab6f52a07f7000000000000000000000000000000000000d92aee8e135be9b000000000000000000000000000000000000d90831fe2ba91b9000000000000000000000000000000000000d5de4da61aa7be700d94e3d4e56f3fe200d913034ea3dde1300d96b2122fb761c700d928499106149d000d97aaefa0c1fed000d92be5a35374dbf00d96d220925e779800d90c8a2b464768b00d917fad0beb748e00d71a47421c9b9fc00d3c87f4a0466bcb00cfaf3f66e45dff6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨387,69295,0xd959b088cbf271500d90d26236a0edac00d93f38ad0c2940a00d7e7b2c77a7a91300d9119222f6f927d00d78aa711815dcba00d79f2c57a7b389800d707c5bae7dc1dd00d5d47138c63e8bc00d381acf51ae806e00d1036a163beb19200cb40f965b2ac82c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨343,76793,0xd5659250db22df300d56c8ddc88bad4500d57123decba55ed00d359770734708b200d37ec396052979000d3940439599482300cbf6fa1b681f70f00cf59b6aeb85670d00cfd11a2b2a89df900db894673bc30c1a00d74b729b248f87200db44070128fdf3700d70b14aceb9502500d9e55d9529af8c600d57443b6f352c2800d939bf2fdee7c0400d3a180a8663851f00d7210c3ffb4ca3c00d10d15a36401a2300cf7af65dbb75bc700c7133a67554e93600d565ba5f221596400d56cb5eacfad8b500d5714bed129815d00d359aa14ccdf92600d37ef6a39d9880500d3943746f20389900cbf868b8c787b4200cf5a1256103081a00cfd175d28263f0600d9c5dee5499f46a00d74b931dd371aee00d9777eee134f53000d70b2f68e80825200d91a2f89c5a187400d5746bc53a4579800d76ecb66c885ad300d3a1b3b5fea759400d553ee50e795a8500d10d43770feeaa900cda3f394cc270ea00c7142042d517063⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨497,82070,0xd32124f2ce44d5e00d3269c52382cfe20000000000000000000d1048ef5d4a4f1800d11ed8dcde4bc310000000000000000000c9985f38b94bb3b00cbc1a32f64e2b7500d97b198e1b0892400d537a103c6ad51600d923a4ae9770f4b00d3d37764b9ef81f00d7945536263765300d32a64ac3a4080700d5e20c179fe2e6a00d13036635b0188900d3963dc092c354e00cd44c166b3efcc400cb8ba03648c6cde00c351e0ebbd6c7fe0000000000000000000d321443664f389800d326bc0c5f6be660000000000000000000d1047906bc4029b00d11ec4f9abc18d50000000000000000000c9940b22a572b4700cbbf955f76bbc8000d7b788b8774c57e00d537da55a98adc500d753adccbc13ca500d3d3c37ae44b5bf00d5d87410cbce45800d32a84b7287eebb00d51b191127c261600d13023cc9ad8cc900d1dfb8201af4b4a00cd43c32243546e000c9d1ada4d8ad20500c32f48c96e2abf6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨538,85575,0xcfaa3609a201652000000000000000000000000000000000000cd7266f2424551c000000000000000000000000000000000000c75d87c2871e22700d737e09a9d5eb9f00d1f8851cf8a112c00d5cb3705be247e400d1691ee48dd5eab00d52dc5209e4090800cfb0f01e794d45d00d3509a916ea031100cd928811e84c8a200cfff1c563fc3a3a00c94c7aab6e3f2e500c7e01ceee1137c600bf546573d8966ea000000000000000000000000000000000000cfa9e226a8b8d35000000000000000000000000000000000000cd7125f9191bffa000000000000000000000000000000000000c7533fa1752cb3a00d56aa6b77d8a78d00d1f8cb9179c4b3000d50c5020c2fe16400d1692bf2114a2c000d361de2b1e9efd600cfb09ce8b1cd91500d18d0a071cc7b7a00cd914773384555000cf2f880c2c2f3c200c947324f657688f00c7186845b6d27a500bf2e868993bc5fa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨542,88442,0xd30c51687f1fe3d00cf6f5f4c49d258f00d17f14d5e16301d00cdf8aa4435ee0ab00cfe11948769c28500cd1bb974bf478fb00cdf6dc03c867ede00c9d659451b8e4d800cb522599a60da2f00c5109ddf0eeb6fb00c32f7c2b02ede9400bb08c54faff33ed⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨422,91359,0xc93cf21dd98032300c946fc540a37c0400c94d945eab2105c00c58ac1b35dc5fe100c5cd4451d7d7c2800c5f329dadda015e60bdac6b50da63c7200bffad59532f148300c151cebd81e664700d135017f74f568c00cbe6ebca2a9ad7900cfa63baf31fa88a00cb408b5dbe1ff5600cdf3ba162fc075700c952126bd266ac800cbde1c3857279c700c7059b0cf8588b300c912d611a1ec53600c185748969818c900bfca0633c867a5700b76af6232d5b3d600c93fba7ac958ada00c949c4b0fa103bc00c9505cbb9af981300c58fc971dabb5cc00c5d24c1054cd21300c5f831995a9574960bdc8667e978a2d400c10228832c63b1f00c1568c7614d172500d10c4f068b013d100cbea7a690a8d74f00cf70f07afe7aa3c00cb42ee7c61d4bd900cdb6f350f7c7fa300c954dac8c23f27f00cba8689c205504f00c7081eec36d33a900c7f410da5e3ef0100c18a3241fc6c9a600bf9c17ae187fbf700b77857392e52635⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨495,93625,0xc57449530e9406a00c57f7224f4bee140000000000000000000c1e2ad70d1cc13300c31758a8e58fceb0000000000000000000bb56dcde3f02daa00bd55ebcd9321ff200cd7bc9aea2d3ff200c9283bb8b3293ec00cbfa90f5e4d307400c77c69595c95f1b00cb24ea0a8b45e0c00c58737855a4b5b000c9176c5798ab7a500c330aeee5cb214d00c55ed53c3aaf91b00bde4e8839fb3fd800bd2ad27d4df0eda00b3c866c91ef1b200000000000000000000c5845058b2a42ef00c58f89a3c5c8a540000000000000000000c1ff4040dc2594f00c325d5af844d1540000000000000000060bba1b9b312d9de200bd757ef95c2d39d00d12214632acdfbe00c9330327ef63fda00cf82e9884fee4ea00c78a9cb4200ba2c00cdbf73c4bb606ea00c5975a3d4d8562a00cbaad7f08fa772700c33f4cb67e4e86600c90bf6ce28b2e9400bf02b03dc1e94cf00bfc87a2a89dfd9f00b501ac22dc21e67⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1082,94513,0xc1be671a8a3ce20000000000000000000000000000000000000bf3b6439df246f0000000000000000000000000000000000000b91eef72533564b00c9c0ad34023d5f100c55c9776b500e2100c928f39444570eb00c3bcb75a60fc80800c7563ddc12cda4e00c1c8b37aa2d324e00c54891f6d21c0f300bf62f4e9a5796d000c1a5cd35c11a56800b9ff9c7beeca35400b9649d965b9a0fe00afd5e12ed43a690000000000000000000000000000000000000c1e41237ee069ae000000000000000000000000000000000000bf5fa1cd68d061b000000000000000000000000000000000000b97d28358342c5100cd56b24aa155eff00c574b991b3d934500cbc59e96ada53ce00c3dd374523b8f4500cb0566ef7f3ca2000c1eea5c7c24736f00c7f5eb791a55fd000bf88119d109c8fc00c5422b64f6a5a5e00bb2f24070d04de300bd10617d3fa704000b150ec81ca5c3fc⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1178,94789,0xc99078eb26b377600c1c3bec2ec0698f00c908369f259cdb300c12178b8f7d1e2100c72ede8417d688400bf2c0d61931be2300c51e6355182b9b400bbd1392a8594ffe00c15dd6e85fc795400b743e622e0e37c000b91bf1ef30946f100ad679e7dd863c8a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨642,108941,0xbd098a7cf4258e900bd12cf1c0388b0300bd18e56116d91ad00b927531e2a73c3700b95703b9f2804d600b972300661fcdb060b16418d9cdaaf0e00b37043014b67ccc00b3e8fdc24e9eddf00c5ce55de8a0a71f00c12408f26924db000c509936b619164600bf42c1d5ed5f91700c307e67724187f500bd1d0b049efb33000bfb125e9c46fd8000b9836e3e18e5c3d00bbcc577fe37bf4700b51970798e5f3b300b39094cbc56c1b900a9f7f4f48cb7de2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨273,107217,0xb934e0449f3cf9d00b93e8d64df2ea4f0000000000000000000b570d1bbfdbd29d00b5a84eee92fe8cc0000000000000000000af028386c84114f00afe4cd4aa52fb8500c1fc9fabaa1601a00bd3e831275972d200c128f51cd391d0f00bb6665ad650f8d500bf2e0fbf309559600b9454cc74d3aa5200bd0220a8167c15a00b5cd4478179fd8a00b92c81967ff27eb00b159382c1736d0c00afe1d5407b1e7d300a71e1caa2950233⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨306,106044,0xb5763610da80c02000000000000000000000000000000000000b1e53226d3645f6000000000000000000000000000000000000ab98337158db79700bf2246b00c638bb00b96adb63849fe3400bd5727b9d2b3ea700b79e09649b5340700bb62eba4ee0155100b57eebdc57a96f400b934bdd2eae86aa00b30fe60c108815300b56af41200510e700ad641fd6e5d6aac00ad157ad858332b600a32b8d6174f21d4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨402,105675,0xbb563cd2dc0043800b5a94e0835a188c00b995766c70b62dd00b3e5fc62a548b7900b7a278212a6eaf400b1be76a565676ce00b5654d75cff7a5200af2cf5a57dd1ed900b189f161a1b590c00a94086b8639c5bf00a91ab048d9ed458009f10180893c10d4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,106660,0xadd6ed97d0119f100ade6ba07ace8f1100adf11a4ced84c7b00a9ff978a2a2d59400ab2a5a80c871e1c00ab429a2c643fd9d60a300e2fbd578c7500a528227368681c500a58b5b120d1381800b797c53b1a6684b00b1f3f73a681c32000b5dd01a7e1f407700b1193a0311869bb00b3e1805cb77013a00adf82bfff3b2a5a00b18b78164ff6d9500ab51fd56a1fd37500ad932af7d354bbc00a5c814760f1663100a5345d5bee3d979009b6f5b2681dc078⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,107615,0xab11974cf07dab000ab1a0cb26bf69510000000000000000000a73a7690356b82a00a76b5c08cb240f800000000000000000009f9a508a7835fb100a18ae8d40ec139c00b3d9d0a126704a100af1f5da305fb7ca00b3131739e45dabf00ad413930a9c472e00b1152bb0d0b854400ab1ff1d578368a100adcff4dc44f307400a78bf272f90646100ab030853bc3ed8e00a319575a2aa6c7c00a189e28489b4a800097c2ec4b2c8ed86⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨277,107745,0xa7488df760274a0000000000000000000000000000000000000a39b46897673f480000000000000000000000000000000000009d4d81e5bdc9a9200b113a81aa6dda1200ab4c1e4eb7aaa3100af4049300b1879700a97411f1cd249fd00ad447f8100da85d00a750399d906d6c000ab12d8f2f2aea7100a3ce60de37be4f300a7384bf77ce6d4f009f25231e330e3d9009dd8eb45d00f3420093ebc23918f87b7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107865,0xad4491a36ea37af00a78445ffcbbb70800ab7876f3aba1f9b00a5b21065f6e3a8d00a97bab5dd4e071300a38514b99ae4cb500a73c1a2dbc30fa3009ffe461cf8ebdd000a353c1d3bb9d44f009b095df02092b090099e8bf6461a1fb3008fa4e1b5883ddb2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108613,0x9f9c93d7317b128009fa9c22c40bdf0e009fb28e0856fdf9c009bc099285d11325009d0318c8fe685e7009d16c4c73ac39a40093c2995560b67270097098b22636de5f009756255be12f05a00a97b0edc56a7eb200a3c42dad38174fb00a7b35dee92870dc00a1f33be104f368200a5afb1997be2919009fb86148dc29b1100a35c5bd34fb21ce009d2321a7b222bd3009f5f57a661533c8009786bb0dc027fa40095ebdbca99fa699008d2f91b58126813⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108974,0x9bcef7a9f75e9f0009bdd4c3d53587f300000000000000000009905e9aed3c97b100992ebb2b7db81b900000000000000000009104f606747f65b009338a5b154a988000a5a47787ca7beff009ff411b3dfd292500a3e15a5ae60cc90009f13788efede6ef00a1de375bb647bc6009be723b0cedb92e009f8a366703d0c3b0099497f42ccf39fb009baf947032749c80093c1c2e5971edab00919b22a6d3b53940083c11980688e91e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108789,0x9902537ade9562a0000000000000000000000000000000000009534a0cc685a5510000000000000000000000000000000000008d1830171a6db8e00a1c63be960acee8009d0dfb75494335f00a1049b8a1a40000009b2a71ec1ce7c6d009f03fecab1c05ad009908a2897579457009bae9d930cc3f0500955ef3d6a6c399e0097d03f8ee24a71f008f776f16905d1b00089568018e12616e007d00cd3e7333af4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109006,0x9de9f7922792fb2009922f5bcf4524c2009d17c54d4ef23a800973f6f9b91861ba009b134115420fbf9009514a5bbbdc59710097b5ab1ca2abbbb00914c1c723ee8d6700939ce80bff482e4008947ea38255600a007ff3f1a6916d84800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110761,0x8fdb3324a9b7ff3008ff4c81b8154f87009101a2137c59be1008b743489f8554da008be55c2a36cee32008d0e88bc3236245007f952f7413074aa0083ef7b180313bf700855326682d60c1d009b00c8c095a757500952eeaa66a89d2500991e9f522145a9000934304b7e627ebd00970d29410362a35009106915e8eae5cc009385c20af85ab3e008d202189b9ccb7d008f1a22374492d1d00858930d86820d780000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113317,0x8bb612d4908f9be008bcc2fb109924cb0000000000000000000874ad0a116b71740087b5ed523495fe100000000000000000007b3133ea5e6a5f9007ffeeca2b6a2ee10095f7cab785d56e4009126421b9f382eb00951224cd9a4aab8008f30fab19d528ac0091f2a20e3180a3f008bdad9015ce0f5d008f60ebb93fb80d80087f7eb9ea85e84d008b1717c4a0643450081957231bc317600000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115175,0x8796398eed15b8c0000000000000000000000000000000000008351a22401f2ac4000000000000000000000000000000000000773ab730b9dbdd50091d5b723f61d381008d106d86260f4ae008ff6df95e234a05008b157c7555da9c2008dc169d2492bc1a0087a6cd503f33c1d008b3b5b0d4602ff90083b0b2bc3d913bd0087054dddf85d456007d316630034c4160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116446,0x8da829c1de5f7460087e9a9becce2da7008bc09d58eef258d0085ebef90dfbb516008989cf58dc50f2100836cd8c5f62c87f00870b59b191e4349007f4b8dbc378826c008199a60cce26a270073783c39f73bd3f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8328893783283654634961700267655474467728993045602310151401282119

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
