import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,57,28⟩
def factors := Factors.ofNum 4288 5284 4467

private def p28 : Recipe := ⟨0,65537,0xcf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨49,65538,0xd7168b769b33d1a00d717476148a02b500d717c2cc5f9b8e900d754834f596d6e800d75a612d8164f0d00d75db8ebe9d842800d72a087a3d5976300d7595bc02e3707d00d7730b543411e9000d953a0acec52bd500d54923797396a5300d9bf01e158eb32000d5b0c03dcfcd34f00db239385b7afdc400d71816e1e5828a100db766f9da7c90d500d75fd7f2238cba900dbcb9823cf78e5c00d782c3a33406b5100dbb2857a61085d200d170906b0f3ae7c00d713c544de6565500d714812f8bd1bf000d714fc9aa2cd22500d750e144048325800d756bf222c7aa7d00d75a16e094edf9700d7255ff52c7490b00d754b33b1d5222500d76e62cf232d03800d5de4c62f942f2000d546039758be7a700d73ad55b6f8523800d5ac91cdaf286b700d79abceeb0fabfc00d71550b028b41dc00d9078b82cf2859100d75c35e6cea271a00d94160530f1df5800d77e1b1e2321cf900d91b2aeb13c670b00d142727505cac30⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨77,65538,0xd74d22aece8242000d74ed0d98dfd2990000000000000000000d71890098fc825000d7205da4b92c9a30000000000000000000d378d8e63a58a8c00d5008f86db1206b00db5e62bd01f62a300d74064bc0410a6100db75b0ab25edfaf00d7531f1986801d800db7d683f1f87ead00d74ff6b4dc3d64b00db66a0ddd4709c300d7255f0352bf31000db0cd2a596d0cd000d52f9a442d96ee300d5cbb44f0136d0a00cf1380091cdf7050000000000000000000d744fbb4630271900d746a5c40cf03620000000000000000000d70f7d157776adf00d717380ca77f9eb0000000000000000000d35196d6b69899500d3d86dad353505400d7f3a07d4bca78900d739db7422d7d7400d90ad8ad7a52a9d00d74bc848cd1bde300d910d5dae7be65300d747c8d34274a5e00d90139120aed80800d71c2d97216cbee00d781280203c1bad00d51ad12d70b951c00d33af617b9a658a00cd252852701877c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨56,70122,0xd5b5f33a6f50a82000000000000000000000000000000000000d51c29516cf7d9f000000000000000000000000000000000000d14e4e51c19d5ff00db5e78979f6044600d731ad7c264228b00db3fe2a575820d100d7128ef0bac79eb00db0f17568270c4400d5b8e87a20b039e00d9976579ae5371c00d526195ed8cc56800d7ce238cfd2e0c800d1beb3f07dca79200d33e2e06e6b069200c9dfda1466cfcab000000000000000000000000000000000000d59cfb54b7f0517000000000000000000000000000000000000d503d509b365d74000000000000000000000000000000000000d100036037b9a1500d7f88456457f7ec00d725988e5fcdedf00d7cdecca1cbbdee00d70620ffc6074eb00d78899ba1cdc4fb00d59fdf52ff5d93000d7282f71b8c315a00d50d834f890084200d550246b395791300d16be683f1b0beb00cfb8043529b75e700c918ff7e3924666⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨189,77629,0xd73f2288b1cd40b00d5587aff2392a0300d7081c2cabffa9200d51200c2d76649200d58ebe8a3ae5c9e00d37644e78fc4c5100d5069d1c8deb76800d1928f7cc2556ed00d1f3dad5cf19a8400cd895a02504f7f200cbb8bc09a12969a00c512ed124388acc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨354,83278,0xd10b047746abee100d111a3afb8f180900d115fd0f0a26af200cda72748950995900cde013f8494e6dd00cf0041a4d486bec00c70c7b0b726760000c965004f8f4a43f00c9dec417b05119200d77dcdf456059d400d33800a6b7cf2cb00d7203b2f245610c00d1c9cfd682cb45f00d58356b8fc6f79800d118f397844924a00d3b4974e48d2abb00cf0a8c2343ef2b500d1482171d4ec6bc00cb14a4bdbf3624900c96b9b6667358f400c11f138c3ac729d00d10973aff4cf37000d11012e86714c9900d1146c47b849f8200cda3bd7a1c1ef7300cddcaa29d063cf800cdfd197b3022df300c5ffb410fc5349600c96045ef8fd7ba700c9da09b7b0de8fb00d51625d6a74bb3300d3366d2999c32eb00d3a61899cacc0a700d1c775e47e90bb800d31ccd568195d4200d11762d0326c6d900d1436b1a7fe2a5500cf08d73c0779dc200cdec3985d1e25f100cb12478dbf7cdfe00c701a98211cd4eb00c1158ddf5779da3⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,87186,0xcd744f13acf11b200cd7d0285d05f70a0000000000000000000cb252b1e01d683f00cb491dfb173e7b40000000000000000000c3c1a19f3053bf600c5d9412d6c58b5800d528bba3940713e00cfdc5efcc8c903700d3abd5d0c63ac4900cf4d23b56a9be2c00d311b027d490d4700cd830c75065bce200d128ae988cc766f00cb60f8d27ba3ce600cdbd84467efe4f300c752f7ebaee8fcc00c5aaefb387553c100bd5e38813d058940000000000000000000cd6f5ac3270214200cd7804f0b0686700000000000000000000cb1f9c7d3a251ac00cb436c5376d5ce50000000000000000000c399ba41897385200c5c719fbe7d1f1f00d1b1bb6172a782100cfd73ef4298a3e200d13a57124beee2700cf495a45e3c0ee600cf93a5b563d1ef300cd7e088f765bc3400cdb83fe228247b700cb5b30f0d12cc5000cb4d26895ed134d00c749723d9b8f22600c34094a36b9317200bd2cb71316e2b0c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,89405,0xc9f7ac58bc55f19000000000000000000000000000000000000c794f2920374d3d000000000000000000000000000000000000c17e95899704da800d1a43676a81497800cd4e0298997980b00d1279808ff4dd0600cbc775512468f1c00cf700a93006aa0200cb007f661d638e100cd830ff34eb98ab00c7bdabd9dc1c6bb00cb149ff254889ee00c360a2c8a7d587600c1ffdc7f9afadc800b96b19e3049a4cc000000000000000000000000000000000000c9ebc9168488eb8000000000000000000000000000000000000c7877638839bb02000000000000000000000000000000000000c15403112aa7b9000cf33a434efbc99e00cd47eeff749943300cdb3254046b2ea100cbbe6f58fdf9b8a00cd0fdd0116f940000c9f503e016dddd600cb1fa80d107bfa200c7afcdfaef188f000c79e711eee131e700c34a7be807cd69e00bf79be776cbf8b400b929d9e13bbd5ac⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨461,91085,0xcb9c901d48ace2b00c9af901683fadde00cb1e240ddfc60ba00c91ed43811d567a00c95b9dd0efe497700c73523f9407671100c75f5b1ed15674f00c3e7e3af0246fd400c3cc562a96546b800bf0ecbdeb9fd24e00bba15d687603fe200b3de3df979bc163⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93124,0xc34d697f7d112a900c35859f31ef8fc200c35f8934cd8986c00bf93a4dac77a16700bfd8a27230b6bc700bffff1c7a83a36470b7a2c9590e0a1be00b9f62780b16ad9100bb4ee7723aedeb200cb58c5c176cb00100c70d6e8e3a51f7300c9cdbdfcd0503aa00c55b347983b9c5a00c90ad896f0af41300c3646e4789a3df300c5f1c051795af1e00c10c71ce2c12d4d00c3162f1f570073300bb8234f543c487500b9b8f8c3591b2bc00b15c7c52c8b908000c3539bc9619cf0c00c35e8c3d0384c2400c365bb7eb2154cd00bf9e823197e037b00bfe37fc9011cdd900c105678f3c502bb70b7dff0a250b5f0700bb04ecd385674ee00bb58c085679fcd800cd6862f631c441900c7119aec467987d00cbe2a74f7b5f5c600c560ab4ef28ab0500cb16ee5606a5b1200c36aa0916e2fa5600c904258f94f8f4300c111e0799445e5800c522c851aa5920500bb8c0e08707669a00bbccf14771ec3ec00b1771c70b21c818⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94776,0xbf80a8b4e66782d00bf8c8ad746fb7470000000000000000000bbe894b8139c10d00bd1b7b4942ab1480000000000000000000b555b93860adfe200b754ac7d650473a00c79776ebbcab4d300c33c1e1235d277000c70c4b8bffda55b00c1907313c994a8e00c531a74ccedca4300bf94d253aaf69b900c31ee1da76ce79e00bd359d753145fc700bf613e191a47e3d00b7e29584a2ca99300b724e889e49c51c00adb7c916d5020000000000000000000000bf903aaa526987000bf9c417b7f783cf0000000000000000000bd02841d5f9f58700bd2a24883369c370000000000000000000b5a41b671a779e600b77700c3d969ed200c9a9eaf679beaf100c34676297b5354400c9187217def8a1100c19e38a3f39474800c73f7ef8715af2200bfa4a1f5c6da8a800c52bdfe4f39fe3b00bd448d739cb11ff00c1713d810d5095400b9036284eefb88e00b9322c71e34ec6100af12731fe52c2cb⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95267,0xbbc80ca6e7182ed000000000000000000000000000000000000b93dd1e8ead6f78000000000000000000000000000000000000b31f4fb6dec698600c3d5c89de6453ba00bf6bac494bd946e00c334537a2d02c0900bdcbcfba63393b000c15fd86a5bc35b400bbd2d48b405831100bf4e2f3db0c1b1b00b96662914adfcc400bba7dd9c8021ff800b3ff1d84d551c3500b3621088e8eb37500a9d69a083c179f9000000000000000000000000000000000000bbe6e14eb1cb1b4000000000000000000000000000000000000b95b71e4a1d9f4b000000000000000000000000000000000000b36b4ee0acb621800c5eb0f2bcceaee500bf7f38574d9c11200c5424a21fd7c98900bde6570ae9fd8c500c36fc79f6cdb3c200bbf1f691d1f4e2c00c15d51b163faf7700b9850bdd0dff99800bdbb0fcdce8f89b00b52681c1a7c62f800b57219789c379e400ab3ca6ab46a5238⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨817,95289,0xc31a7d4ee3bb38400bbc417cd0627d5600c172ae9b727e37a00bb1f9f7c6a7562500bfa62d8dff7c45200b926d75684e81d800bd8c8c4eaad75eb00b5c166bb99ed0cb00b9e18b8241f9e3f00b12baef5694481800b18985ffd22532000a7433b0c6d96080⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨464,100694,0xb572a4a72c3fc5600b57e9d0c4e447a100b58679a7b3ef08f00b1bf485df4d557b00b30276cba90fa6600b3164e384950e4170ab23c4ef2338cb300ad2c0434aedb9f400ad8d22550d9e7f700bdfb3699570562600b9583239bff8e9a00bd3ad04888c8d0700b79b8884813e3f600bb5330f2ba092db00b58bd4d4ad8586a00b92d0623f1fb5e600b322e570be35c8700b5592d15578614400adc89229193f89c00ad4d89806180f8d00a3d1e4154b17c6f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101486,0xb1c2f446a3bfe8100b1d017824828d120000000000000000000af2067e943f05bb00af49908ff7dec540000000000000000000a7bc8c0dd1d3ec900a9981394cd97e9400bb337caead927c800b59b5423027a84100b97b773f5f0aba900b3e9c11d7e94af600b7996279e1e766d00b1d93e2d746c6a700b5731ccc78c904900af64f57385d7fe100b1cc636a105a50900ab1f1a9c1ec949200a9a6cb192499ec300a11a9723f8aac92⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,101509,0xaf1ae2731ff2205000000000000000000000000000000000000ab85f0e30926612000000000000000000000000000000000000a56d0006e685b0400b7766d1eeef814000b1f12522cb1f2d000b5cec18a5cdaad000b128d964312a15d00b3f616f9da8564200af210bdd80058d000b1cb426706d6d1200abb229bbb30922c00af1e4966e59e2ba00a73444d64739d8200a5f365afdb3feef009d3192bf77bb707⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,101732,0xb3cf2c5438b7f2000af308eaf8d9d46700b31d4d49c6a2aff00ad6a4a6749788c800b1335bc188fe38800ab5cd0d1ceb8fa800af133938a2130c000a7f22e11b5a506e00ab42b8ba948271800a326340ff26d71200a311cc97a8ad575009925a67eae197e7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,102927,0xa77e4fa50993be900a78aa781d19878a00a792c2d07a5982600a3bb9011e25c2a000a5010117039cd4700a51512e28269ccc709d060258324c95d009f19b6b6853b3fd009f74c9555828f4c00b11f417d5666a2100ab73ff699f58a6200af5cb79608fdc3300a9b2e885fd4407800ad6f0adedc3070000a79848b511f9fec00ab3c96e62edfe2c00a521cf252cd287800a75a652341d6e9c009fac861339f69fb009f3b902ea94b86a0095a73e417819f5c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,103905,0xa3ccc58e67056fb00a3da52486e4f69d0000000000000000000a11b970b8e6eeea00a144dddc430631d000000000000000000099afd6abf642f0a009b854e1114bcd8400ad5a56297e39b7a00a7bb87d1cda580e00aba13152ba2088d00a7018ee7a52cfef00a9b64cfa8260f9800a3e3c26c2c7054c00a7813adb66f614f00a16059a50bae3db00a3cbb67a94c188e009d10953765d6da6009ba76823d57be7f00930f70d473ecb01⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104023,0xa11ed2efe5ca0480000000000000000000000000000000000009d7f565f125801a00000000000000000000000000000000000097670466fca956c00a9a22fba54db22900a509f1e9009805300a7f81db1c7d9b9a00a33597743c98e8100a70a4df37017ea600a125251aaa9c0f300a3d99383949b410009dab66276baee1200a11edfb576eaed6009929ac67d723ad00097fbe8e6f0f004a008f2cbc7a1b035f4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104169,0xa7004ad12f1d73f00a143336f8a8f28900a53455572f5a6ef009f775b6080e39fd00a3443a9e7527eb7009d609f7446058c600a11b9006ab651050099ec5115ae7c9b1009d4659e7fb36f7000952368879f331db009519c9585302220008b1125e9d949936⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104865,0x9986f2f3ef70a34009992e5198a436e400999addf408d772a0095c996042d593180097065db95fe6343009719587ea239d96008f09b540767378b00912cc072dfeaaf1009180df17a2133f500a3373a0248fbbfc009d876b6b2cbb64300a172f6a885000a1009bc14fb9374167a009f8017d9601147b0099a0257869c457f009d46dab2aac668f00972545fee76a1d1009965a91840952320091b639574e5c95900912ae441cd2fcdf008790ae48b18bfae⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105135,0x95c83be10c534060095d59a324b872b900000000000000000009316230721cc67900933e76a0e3924cc00000000000000000008b401ffc0d163f1008d6ab7e076809c9009f66525173250810099c17144d2bd9c8009daa06348ef3258009901a0fba4d3c09009bba4fcd08002fa0095dec622444a93900998066b6c4c7dfa009358e192bc599f10095c47d9aa36fce0008f0178ed7cab42e008d0537df24c1aaf007f5bbf987eff682⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104933,0x9306ba335ee7e1a0000000000000000000000000000000000008f4f7a8ae33db28000000000000000000000000000000000000875d3a659d49937009b90a220b12f6360095f6543b41303a20099dd73cfcb6018a009520df1b0e897740097f1653dd7b4d8500930ccafd310fa540095b0fc1fd55ca79008f7a38d4268351d0091f0db7022b462a0089b71f89d0952170083f4d422ccb57b40077b9931fa838011⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105235,0x97be878b56a4c3700931794e888436ee00970871ed970da8c00913ed1d1b1cd4fc00950f020dd55a764008f20d59683c56690091c32782b759304008b6ee71279008a6008dc22f6b8edc5ae008399b3fb8bf5c73007b99911acadd57a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107098,0x89fcd7437ef027f008b0bc65cb5bfad7008b13560eefc1fff0085a5f4aaebb902f0087117b73872b6660087304119f64fbc00079fa3f07245fef4007f3588124e49b98007fa7bd8ba0e698c0093e16ea08863b04008f2b36f256fe4d00093162d5645e5da9008d4ac697c762df700910f84613a0f17f008b187d00a1a5f2d008d9ad6f81732aec008743b1d23e3513c00893ccfaec2b2c16007feb428d718c3350000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109726,0x85de4f6aad57be00085f5ba8f25795ec00000000000000000008180a86f9b23c720081f7e3fd5fb81870000000000000000000757d537b7475b11007b3f2de2dd29352008fe36df46219f9a008b295d93718f46f008f0ff0f5dee639b00893efdf5ea5e71b008d009d4175a7a05008702a188d9d13f700897b0024b0609e1008320aecdfecd5cb00853e72c1eac82e1007bfa926a499942e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111604,0x81c3b061ffd5b700000000000000000000000000000000000007d8f26ba965e306000000000000000000000000000000000000718936290c7fd49008bcbff86b589170008718e33c7bddd4a0089fcc1d3e5c6624008527f04e4c62b090087d7848f729beed0081d58026a1e000c00855901b73cc7033007df9d719d8013cb00812dcefdf332efb00777d924b07a55160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112870,0x87a767ea73ef12a0083014734515e9c50085ce779cace8d8a00810b42db84d83630083a4c82a789275c007d9c8b20483e6440081296fd3ecbf81000798b37b99060589007bdcc88d5bfbac0006dd6134d3f51fa90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1644916923188696132032922802898698780106979970458631602104001400

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
