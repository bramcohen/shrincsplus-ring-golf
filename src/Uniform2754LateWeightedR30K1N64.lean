import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,64,30⟩
def factors := Factors.ofNum 4270 5170 4433

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d344be6e6c093d900d344be6e6c093d90000000000000000000d544be6e6c093d900d544be6e6c093d90000000000000000000d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨50,65538,0xd5d307d751a706f000000000000000000000000000000000000d7304d26bc5b159000000000000000000000000000000000000d7634f5881a820000d90f97eb9fa098f00d507ed5eb314c0a00d96a83fd5bd51db00d5606d128570d5300d9e35ea4b5925b100d5d3898d2edd2a100db416ab8560d5af00d731effe51f8e9a00dba399f99c99b9c00d76f6f59adc1b0200dbc05b07daae19a00d1f86f09fda1b30000000000000000000000000000000000000d72223ffa8686d1000000000000000000000000000000000000d779da1a1394c36000000000000000000000000000000000000d7b8057860c58a700d576012e2f8fc1200d5481efe04ff78900d5f32addd144fa800d5b60ab2de8651400d74ca581417c5ab00d72275dbfed3e7a00d7b9cb994febfb300d77beac4704d99c00d91e79199f4045200d7c7535ddb8f4e800d91e8a5befa557000d3108cbf4cfdea0⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨145,65538,0xd79f6ec6e5eecd100d756d1e419dd9f500d7c42c688b6f7db00d77237415ad7d2800d7d95713a5ad28c00d7788c190e40a8c00d7cc581a1168a8600d75529647b19e5200d76a3e732cf409000d57a80c7162bffb00d37aac41c45d17200cf9206e00ebe25e⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,68951,0xd5f1a6387e6ba5900d5f84fc2771010300d5fcafe8a90938a00d52f98aac768af800d547b7b12f9c40200d55576231c313bc00cf7adb05d4e717b00d1954e67ccd1be300d3053cbe9c2196500db87f0a55e7fe6100d7571e1d756752000db6ab19222a53d300d738c1666ec6a9c00db385cdd5f480f100d5ffab0f191fc1a00d9de41d1f5e1df700d55e2ed0f1db19e00d9170004ae4b16b00d329175d7017b2000d382ea8b7e36c1d00c9941b899482f6700d5ee6a50cc3938200d5f513dac4dda2b00d5f97400f6d6cb400d52d23b6aa993ed00d54542bd12cccf800d553012eff61cb100cf6f5bbb056ca5c00d18f8ec2651485300d3025cebe842f9e00d913c4bf7953db000d75516aa0af72fc00d7ffe214c3e1da000d736e0b73c624b100d7ba0cb8b075a5300d5fc6f2766ed54300d753af48cb5fe0100d55bb9dcd50ba9300d58cabdd3616e5c00d326378abc3915700cffc5969328806d00c97b3c81ea01ee4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨624,76104,0xd3f1284b8f4168200d3f82ea7852eebd0000000000000000000d307d81c041c87a00d31c0f29f4a66760000000000000000000cd143eca60bfc8700cf0cbbe3a7d3a2700db01d589e090d0100d5b3f5d271538f200d9ae0ad23ac24e900d564432318b25fe00d9488c911ee6b1a00d3fd0625677f1fd00d7b75b600fa9a9600d329543887efdc400d5acae65cadffad00cf7508f5e77005400cf0edc89354e25500c5e34fe453520e60000000000000000000d3e9c06e90bf41800d3f0bd37ef570f80000000000000000000d302998ede37a5600d316b766993816a0000000000000000000cbfd2842a1be96a00cf0103e9bf1fe2200d76d43dd1fefa2400d5ae7d941b3067500d731c44cc4d26ad00d55f929834f49c500d5d48bf20fe996800d3f58e303f6400900d53aa186be714d600d323ec75906dde300d333d11364055b000cf68c6466dc8d7300cb77429e8b1d28800c5851f1def3b8c9⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨491,81288,0xd1a0cb865acde92000000000000000000000000000000000000cf92866244318b6000000000000000000000000000000000000c9d0aeaf1d93ba700d9043db8ac3c55c00d3ad7954ff3aafa00d794f5302d08f9000d34603dbca36f7900d71c5249829e45600d1a61b4bf0b3fc400d55634b5317f8b100cfae75ffaee545200d31dcf8b14d98d400cb95be855bf5e0600cb4987e8dbae6c100c1e73a2189c7c5c000000000000000000000000000000000000d1955891e481522000000000000000000000000000000000000cf8342ceda7c831000000000000000000000000000000000000c99a0078b3e31a400d5725720ac149ce00d3a4464055411dc00d5216cc6902f26c00d33e6b4395a37ed00d397c4c64e8180700d19a97817f8a38900d1ed745bbaac71a00cf9edc05ac1388200cf9e4179f4016d600cb775ce5cc8676c00c7cd2168b0faeaf00c183fb7d787bf3d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨425,85506,0xd33a3a688b60f6000d158289e8e4c3f400d1d1bed5aab0c6e00cfeadc7b0b39e6400d13246b588a951d00cf21d9dba2605b000cf52490fa981f0f00cbff220c7817da100cbeb171b82ac2f100c7471d1679532f600c507f8d3b69d4c200bd49c7a07cecb33⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨292,89310,0xcb57e7a8404b9e700cb62295e543632d00cb68e5dc4aa8ef400c7c359e3597ac6100c905d072f60f24100c91a67d4960579e7ec108a714570bc9700c3358f8b93d63d800c39ad231226d6a500d3374fac762829800cdeef585edbbe9a00d1b3be41170104f00cd4e6a28ed122ff00d109b44f6b4f60300cb6d7cbed20bcbd00cf079c645a40de300c92778dc288ca5200cb404140973609500c3d8cb1145103ea00c321d8ec185034500b9e63ba6e6419c700cb58c0bdc7423a100cb630273db2cce600cb69bef1d19f8ad00c7c4f069891e02300c9069bb60de0c2200c91b3317add717f7ec10d8773b9627bb00c3372b253f45fb400c39c6dcacddd28100d18fa8430309a7b00cdeffe7b67282a500d119651dfbe8f7000cd4f1fa3f24a40500cf58eec9e3556ea00cb6e55d4590267600cd59abd89f22fe600c928441f405e43200c9ad7efefd7301700c3da66aaf07ffc700c180c8e68e5bcaf00b9eb0dca3a3adf8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨402,92103,0xc7a64172369207300c7b21f09408b9f30000000000000000000c51f5ee8a46bd4300c549920ae177b690000000000000000000bdc51d0571cf26500bfaef00123a031f00cf96bd6558829d500cb3f53932426efe00cf14224497acfd000c9a224368d758fb00cd46d6894344e9b00c7ba607fe620b1900cb411140785efbb00c565ac60d9405fd00c7a577197d1307700c12dc565b30d6a600bf993fbf498e87800b7487e4de44fcca0000000000000000000c7a80aabff591de00c7b3ed482b8d6650000000000000000000c52092e3c9bf47000c54ad651b473edf0000000000000000000bdc1203274cf2f900bfafd9f6d751d7e00cf05a6e9d89ebff00cb40aa56e5afbf300cd6573e08d9ae7300c9a3e0b8136303700cba8f534789149a00c7bc322a5eb31a300c9a4b394e74ef1200c566fafedecba4b00c71793332f8004c00c12e612c1d347fa00bf11a7e233f49dd00b733ad583b67fa8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,93280,0xc507269e8fadf64000000000000000000000000000000000000c183a4e5ccdab5f000000000000000000000000000000000000bb85f1b39686ae100cbf88679edfa18e00c78a08a9a213b4b00cb52d58d424ddfe00c5fee3bbdec79bf00c98e438c3456b0900c50cd57b2147c8e00c78831c216975cc00c1b08f954c25f6300c50599bb9c82bb500bd4ba007d5aa4bb00bbff0bd845220ef00b379dae54afc7ee000000000000000000000000000000000000c50de4a992a020c000000000000000000000000000000000000c18f4a520bee920000000000000000000000000000000000000bb997df581907b900cf1d55cda51e99800c79373b5d6d076000cd7f41ac974f35a00c7058924e21ff4f00cbc27a4745f34df00c513981f72ccd5e00c9bb9cc818ad94d00c1bc505f9b17bac00c727e5b345379f000bd56d9fabb6c38a00bf2105eae7d92b000b36f6b0bc00107e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨964,93708,0xcb5beef1ba440af00c3f541b6e4c4fc700c9d10f85f10a8f800c343c5e7a9f2b1900c90f59f665b8cb100c152f28334a556b00c706e9faa20ac8400bf08f6f63c23ba100c34eac45704282600b96817a7fc4c69200bb45d199c1be06100afc09220f1caf7b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨594,99337,0xbdb14a1b9ff66d400bdbee0bcadad40a00bdc7cd66b086ca400bb0c7d3ee164b9100bb3535321e3947400bb4c689ecfa3d0600b3764cd8b5d4a8800b57ae5e89194f2e00b5ef1a3d33697d300c71a736241bf57500c183c334b29d4d900c563bac5d5382fa00bfd6c5bc1c229a900c385f43509f04b900bdcde1ed6fa8e4100c160f8f91badc9000bb5b2190f3a060800bd9f8564689125100b71b1c3b843b8c000b5b3b9db795880a00ad4fa72fa3a0965⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨321,100457,0xbb0e8cd451bd21000bb1626e4239fc070000000000000000000b7642800fd8fe2400b794d7f072f124c0000000000000000000b12673f1e11b19f00b30a260051ab23700c36377e6282b1ec00bdded106fad5f3d00c1bb90069dbe92c00bd2079dedf70a4b00bfe5422572f241200bb1b71dbe598fdc00bdbf9b5fc4f87d000b7b53b20f15373b00bb1d7a38b27c54300b36f6aa99a83fca00b324ac6fe191d0c00a99962ace56c1aa⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨378,100617,0xb75c7ffc65b6480000000000000000000000000000000000000b3eea56a01582cb000000000000000000000000000000000000adf39004c8ef5e300bfbdd41897c9da400bb29bfc529bb72b00bf163dfe178409e00b9677548e94f7a300bd31e716345405000b763c83db98f60b00bb1ccd4e13d039400b511dc26bb1feeb00b76dcb4572aa62100af9bb631be5150e00af6732d46172bb200a5ccfdc01f0ca45⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100860,0xbd1bc0f3f1236e500b7773372db3928600bb6108a3e9eed0700b5c3414e0a9db4700b98197179c60f4700b3ba24b6c0e43ca00b76026a39c35f7800b145536ba50cd7800b3abc2bdd7f31ce00ab9bdbd13aa945900ab99ceec04d7b8c00a1ce48b593a0a02⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨319,102003,0xaff50da1ae79a0b00b10259778bb70f500b1077cc0415fb6a00ad2d5be3056f46000ad5b5cae15cf94f00ad7592efa618ab37ea5854c3afc9517a00a7952815a4bcc0b00a90a533e83c1aad00b96a696a0ca5e3000b3d7c678510075200b7bc94b28c2fb9f00b3170e15eccdb0b00b5db004dc6fc43000b10afcd85e8a7c800b3a2c0eb05b040200ad863506272c3fa00afdd1f91dba10bc00a93156bb49c751500a7e090b8de25232009f535af8d76db7a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,102940,0xad37988c1b8a8da00ad405fa62ff19230000000000000000000a98decab33442e400a9c4c5a86f78ce30000000000000000000a34359f1f61976200a51f070b877aa1c00b5c2d1c1b77e57a00b122154bb55db2600b512777cb6eb94a00af5503da5e6e2d900b324c7c0e258d3000ad467c1fae76b8600b106dcb7578de1b00a9e9432b40c853000ad44e1cdc72004a00a58d23b3e0053b500a5480840316b2e5009bb8d66d9df352d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,103066,0xa98febe730f0417000000000000000000000000000000000000a714166de25e2d6000000000000000000000000000000000000a1146055963c38700b3194ffb406078a00ad674f128174b7800b156baeb882915c00aba746dbbb9da2600af6f7b9cffd3d9200a998514ac94329500ad4d51a7554077600a731e5fb15f646c00a9a0938a9dd1c8600a1c04901b03888400a197fdc318b19950097f8bb6252cc415⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨423,103260,0xaf648c8dddcb2e800a9c334be2fa948200adb14a4548b995a00a908fbfe7ddc0ce00abce18d2ec40c0400a5faea945d9ab7900a99c17961b3d7be00a36c4f7aed0cb7e00a5e9db3b7b43929009dcaf6c56a1efc3009dd8e8da3a94f8f009504dfc871a2a3a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,104303,0xa320813793080d600a32979406fefa1b00a32f5d38b9210c8009f56396b6def649009f89bd74903fdc3009fa717d1714d0837e97c0bb2f4fc794c0099ca85a7c655be5009b2c4c7f340e8de00abc665e029a901600a71b7076554310e00ab10a5712818e1200a54809a43440cca00a91d1ff2dd6a12800a3336097626c1a300a5ed035eec10bc9009fb9b829cf62bdd00a3157f0de7f0105009b57c6471d66a30009b1de712ed897e30091877505ece22e8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,105075,0x9f69d9eecd5be4c009f73f1c978bed9200000000000000000009bc958c74ee0916009d0392f076f69fa00000000000000000009579c6cf19ab12900974989cd6f4a48100a91af6b34c7592800a35d81138201fbc00a751bae10c9add800a192de361a96cdc00a56192b115b333f009f7af89a2185a0a00a338485c5f962f1009d18205a2357222009f7ddaadc7a68490097c4e8040e3bd0d00978aea3f72a7db7008f01d193c7d53b6⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,105035,0x9bd501d96a0802a0000000000000000000000000000000000009940ba253b949c60000000000000000000000000000000000009345d7c6904c98900a562e2f04911672009fb39881d08a0b700a3a884621b9d85c009df80991c3084dd00a1bf8f0fe2fda72009bdeb7b40e84131009f9011672d630770099628ba7f927937009bef532fab71d950095041230d4818220093f1fc706a25c75008b2bcca7274a227⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105107,0xa1c4f3bde305c6f009d13b9ff8176f1e00a10e8bf3458a522009b3e8115157db02009f1c14dbcb59c5600992c64036000b2f009bf420f1bf40bab0095abeb22f1de776009927446717e269300911049b8d56dacc009123e9ab3b07f740087238e1455770e9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105750,0x955d3f1fb70c55c0095676c488c04a6a00956e36d5fb5e1fb0091a46b3a135cced0091dec82b4d5b55c0091ffc697b376795008b0ebc3da22783a008d243fc0810190b008d72d96e362d9d3009f1ed859f220d2d00995c5efdb51a406009d53bff42a77a9300978e1ffe02ff57a009b5fbb9f32b8d23009572b628e6c6f7e00992e12a62f67ac200930a41612887603009555eec02017183008da4b3833d39686008d47e2019c4e9e40083b5c6de3245c24⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105966,0x91a8261bab85c7d0091b3e6461b5a4fb00000000000000000008f09f28c48cf8a7008f2ddd3b36ea6b80000000000000000000875468b9f313cec00896ac51f919b03a009b5797b23454a5c0095a03f987f936f8009996182f5b96b210093db42c286b47690097a5a07c9c0df920091bbf3dd42c0e1500957164aae020ba0008f455eb9ecfcdf30091be381ba58d9ea0089fb0acb635500900892c9f35ab66b29007bc3cbdeb7f7cb8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105775,0x8df8027dd440e550000000000000000000000000000000000008b487aad323c048000000000000000000000000000000000000837ac8b0b2bcb9b00978dde22801b1c10091e1c9e7926cf740095d7306edfce11a009113c9122dfb7bc0093ea4e7fc39597f008f0181f5a9340730091ad033750a492d008b6f6c0386f19fa008df505e146d3ce80085bc02cf23ee82000814f9cb05e1c7ed0075405538f03b042⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106189,0x93ca2d0381924dc008f14efb4d38f35d00930d3ea54c2d468008d39cd0e7be2394009112f0d991a9f41008b1c700851708ca008dca7347894610f00876db49c7a299680089cfa0f0deeb882007fbde4d701172690079352d611e0183200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108227,0x870137a5879bcef00870e5e5613d7d6f008715d0911c25b9a0081b18af55c48c7f008317126393168dd008335be561553dd50077137b89426dda1007b50dfb0da56e58007bcd2bd671e8388008ffc189b628a20a008b30ac91db8e8a5008f22d8ee04e059200894e1d4de5a4bb0008d1a60de53a816500871ae36f067df730089ab9249a9ecef20083491ed17bf979f0085518f5e3003e3a007d0b53da2b08bf80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111007,0x81ee1ab7130d99b008302c1dd5640d8600000000000000000007d9685ca8fabc6c007f0739a1bbed0dd0000000000000000000719f02a27974dc000775b5facca13697008d05481fc16c720008735fe9b14d2bc0008b22e23180031c50085497fd83f020bb008910bc470ab249100830a86384eec385008592cb065b2c4de007f2c2f6a1d8b54a0081594473102d0f0007913a8e9acd88c20000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112954,0x7ddc33952655c9d00000000000000000000000000000000000079ad5b1bda3a6a40000000000000000000000000000000000006dabf215f21776d0087fc2a5b0a6fcb600832b35b94e14e9d008715fb661070168008138459b024c45a0083ffdeaf4380595007dee4a6987c8a530081764eb7ed5e7d4007b0cda0638de15f007d4b79a505c39db00739f46fe6d91cf60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114258,0x83dda1d9fe2a81f007f17d6604d06cb2008301f5e6fe7e90d007d1fdc5faff59da007fd20877dd191210079bb0273de211ed007d489c5a1d8f5ae0075acc9dafd488cf007907e93337120cb0069ff9964f779f7f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 592443555773876651797036608211797574921276882973336417214854361

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
