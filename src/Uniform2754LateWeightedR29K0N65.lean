import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,29⟩
def factors := Factors.ofNum 4268 5156 4429

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d343dd4f202e73b000000000000000000000000000000000000d543dd4f202e73b000000000000000000000000000000000000d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨49,65538,0xd5757684e98d26900d54790ef407e19a00d5f2726adabad3000d5b54dc477d56b200d74c2c9cb36bc0f00d721fad1c9eb09100d7b933bbb8134c800d77b5346cc532fe00d91e29f9f44488a00d7c6cb3caccb27100d91ea63edc1010a00d3157a843464ae3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨41,65538,0xd77ac0b02bb487a00d77d516856a340600d77f00b8db1edd700d7408da6d90426600d74df68b7accc7800d7559a8f7c79c1f00d318646fbbe8e0600d50de43edcfbba600d55448aef269d6500db7d8c8deace14b00d75eafcf3e4ff5b00db9e637c30f729600d77a5ef8152a4b600dbb03ce7715f93400d7802692e3ca95600dba123ce057d9cb00d75a73c7237edce00db43b5db4fc9c7300d57f5d5760517b900d72815efc3fe28100cdd88475c84372400d77633ad1e3586000d778c46549243ec00d77a73b5cd9fdbe00d73c29e3d79ca9000d74992c879654a200d75136cc7b1244900d30aa013891ffb900d5070210c39748000d54d6680d90563f00d90928337841fff00d75ab9fada89bb700d9205f3ff6e9a4b00d77608dd877e27b00d92d459850911af00d77b998fd64b93c00d9237b372bc54f200d756100422175f800d7c3efec083d3d200d5787b2946ed09400d387586c2a5a6ea00cdbae908c17d17b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨48,69091,0xd70664f76810b3e00d708d426c1a9a030000000000000000000d54f6c5d346929900d560bed2eb6172e0000000000000000000d1136e000f1978d00d1b87efd80b2d3400db988a5fe89c44a00d765c9a3a87179400db79d27703c868a00d745ddc125b2a3b00db45557e8fe11a200d70a7f7903b00b200d9f24aa2921b97500d56bfbadad2d59200d92085fe7c966fa00d31d65c4ca3c65400d351970c0f4e07100cb4db05c9c429720000000000000000000d5fd0598bc0dde500d700eb3f81514a30000000000000000000d540f8c17a467e000d5521e2b59a1efa0000000000000000000cfca42e601f4dc100d18813a867dedb100d91eb35350b995200d75d2956b91842d00d909efa22ce742800d73d7a828d2042f00d7cb4ba305598c400d70291fb11a1e2600d7612b915361ed400d55d3e7069e004000d599a3f2dce1bb800d3048a0256a627d00cfd32b358bb7cce00c9abf9bf1437cd3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,76540,0xd50c452b505513c000000000000000000000000000000000000d32c69e2498932e000000000000000000000000000000000000cf134fd803d261500db137a09ef9e45900d5d1db5965b661500d9cac8de240562100d57beeaae251d9c00d95dd6f89c1485d00d50ed218fafdc6100d7d2e33710e064800d33b29f1dbaed1000d5c9eb56a18013500cf8a6483e74f7ca00cfe5e11e22d4fa500c7a1c2bbba5a9e4000000000000000000000000000000000000d3f52c15acc6353000000000000000000000000000000000000d30ee7f9a811a0c000000000000000000000000000000000000cd96885c2f0c07600d78542c7362ce9c00d5bc97695130f3b00d745678c61bd4c600d56818fdeeaa30e00d5f1d29193224b500d3fa23784ffdab100d54dbedbfca671500d31d39c28b228fd00d3483d3fdb15c1300cf3cc97ddb115f900cd53844c3763f5b00c5f13a0286a5cb6⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨168,82043,0xd58a33590ed373600d3a682e38c3165c00d53454e815525c700d33c5b50eb9becc00d3b402d88376d6200d1904c5e6c2087000d30ad1cac70a2b300cf88420125acdbd00cfd1d1be8661b6200cb50f6c6702abc000c9a4bc256f6bedf00c3055511c908a2d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨367,86289,0xcf08a9d07f3b4ec00cf0fbeee8a9031000cf1465bc44ca1ac00cb8a0a3aeec496800cbc181f5c806e4600cbe11cc5bee3e7c00c503bfb5ae1090300c7420faa694eb4000c7aa5eeb266e2de00d5a57fd65cfe0df00d153b3a3f77380800d53297147db88e400cfdf21a604c0bf700d38a3abdad89a1600cf1791059f021d400d1a66cd96285e9500cbf52ae96ea417e00cf2a111cfac618f00c7ea3588146e24100c765e8f74d8f2ce00bf202f71fa2068900cf094f2f2a539cf00cf10644d35a87f300cf150b1aefe268e00cb8b5e1516ed0ca00cbc2d5cff02f5a800cbe2709fe70c5de00c5071f8488ccb8800c743bf91d6acc8200c7ac0ed293cc42100d50d7ee3789df6200d1546a09f1f886500d38a2d36448556800cfe026728fccc2a00d1fd1011324d9c600cf1836644a1a6b600d112ef25ec0048300cbf67ec396cc8e000cd899499a7fdd4200c7ebe56f81cc38300c5be489defaf29400bf23bbf8a80839d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,89209,0xcb643262dba090200cb6d04df40a5ae00000000000000000000c90f0c0f337779d00c93157c5438fa220000000000000000000c1c11dff174e05100c3bd2c4bab40a5f00d32ffae1f91b65d00cde386bedd6534d00d1abeb5ee9112b400cd49a6c30dd2a4c00d10a3965811d47d00cb7325eda82254800cf1830cff6a7d4a00c9481f42aae564100cb991b250a78cfd00c537c989d42886600c3b3b91242f2d1300bb7096d67fcdb790000000000000000000cb65b9569758b7600cb6e8fa5f8cd4890000000000000000000c9103843fb7193000c93291998c215e90000000000000000000c1c29af27e0ef6500c3be6fce04360ef00d185a0176bebbc000cde59169fa3289f00d113c05797bf64500cd4b08efb8c67e700cf58645f007608e00cb74b34f5a5019a00cd6cc16764d26e800c94961bbfeb4f3600cb0c86183fc4c9700c53894007a66e5f00c31a3836962f5f500bb4de58a46230d1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,90602,0xc7dc9fb1c91d579000000000000000000000000000000000000c57b6dc3e38f748000000000000000000000000000000000000bf893113f6add4b00cf9c8b41c0c6e6400cb460faffbee90000cf1e2849563701100c9b62beaaca918900cd5f01ccf51aaaf00c7e5bd7dff6592600cb6c8a1bdf5f4fb00c5a1d7254cbec0200c9040de4327806e00c15637f45f28bca00c110f3fb7d6957000b793a6350dcc5a8000000000000000000000000000000000000c7df160d80f5fcf000000000000000000000000000000000000c57cc480abb6a0a000000000000000000000000000000000000bf84080f6467c2600cf08ad5e861046700cb48011703dd56900cd712ee45af755600c9b8a982f17fda300cbc66e69239534200c7e83b876aaf0e300c9dac5563d265c800c5a346efaf1cda900c7555300b641d4c00c1540072c13af2800bf5a4978960b00900b7695de6fd3a14d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨516,91549,0xcf326027097fd8e00c7b5c346917a4bc00cda41df65d2b3d800c72220e344f16e800cbfa36edc1be33000c53a0b2392df28800c9fcddf584a4d4d00c1fc24b4d2c0e3d00c750a8c9f8ba31900bd4df2dd3a88aef00bf544bf19de5ad800b382066419e6daa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,92830,0xc162c734f470b8800c16de412eae638a00c17530804ea380100bdceb0731c8904200bf0b459e261691100bf1fbe2ab2acd9800b746eb3b802fcf500b95255a595a882d00b9b9b5f2fe4695400c9624d9d58aded700c51547663fc569700c7dd9548d61c36800c36862883d9d3e200c7181bb5f5fc71700c17a2972bdbff2400c50e0ff63e6281d00bf2cbba19b8700100c14bc58ceeac75000b9f8fa528f50c1c00b95de566f8c83e800b13c8b6e45c4c5900c162c734f470b8800c16de412eae638a00c17530804ea380100bdceb0731c8904200bf0b459e261691100bf1fbe2ab2acd9800b746eb3b802fcf500b95255a595a882d00b9b9b5f2fe4695400c9624d9d58aded700c51547663fc569700c7dd9548d61c36800c36862883d9d3e200c7181bb5f5fc71700c17a2972bdbff2400c50e0ff63e6281d00bf2cbba19b8700100c14bc58ceeac75000b9f8fa528f50c1c00b95de566f8c83e800b13c8b6e45c4c59⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨410,93708,0xbdb2fe05508f16600bdbf6f95eb222180000000000000000000bb2d0a443de2ebf00bb578da742d21db0000000000000000000b503e8d9c3f382c00b5da998f8c403f500c5b164a6d233ace00c151d54e6cc52e500c521a422be7fc6e00bfb3b4c61fd4bb400c35276cf1fd1f1e00bdc819889d2b11d00c14bcb4a0dd5f1400bb73d8ee87515f900bdbd3b22e71f1cd00b74782083ff1dbb00b5db453cccf39bc00ad7ef246aa1a4090000000000000000000bdb2fe05508f16600bdbf6f95eb222180000000000000000000bb2d0a443de2ebf00bb578da742d21db0000000000000000000b503e8d9c3f382c00b5da998f8c403f500c5b164a6d233ace00c151d54e6cc52e500c521a422be7fc6e00bfb3b4c61fd4bb400c35276cf1fd1f1e00bdc819889d2b11d00c14bcb4a0dd5f1400bb73d8ee87515f900bdbd3b22e71f1cd00b74782083ff1dbb00b5db453cccf39bc00ad7ef246aa1a409⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨480,93696,0xbb1284c2e0e6217000000000000000000000000000000000000b79cd9579eb0b0f000000000000000000000000000000000000b1b7e890a87652a00c30726e5a37247600bd9a457efff2f3a00c1606c14ecb459400bd09780dc1c397700bf9e8d3b3c6175a00bb186ab2e60862d00bd9baf11e834cae00b7caafab559c44200bb18c0facaf0efb00b36d911f4cd383600b3212f627036c6600a9ae294ab1ea3cd000000000000000000000000000000000000bb1284c2e0e6217000000000000000000000000000000000000b79cd9579eb0b0f000000000000000000000000000000000000b1b7e890a87652a00c30726e5a37247600bd9a457efff2f3a00c1606c14ecb459400bd09780dc1c397700bf9e8d3b3c6175a00bb186ab2e60862d00bd9baf11e834cae00b7caafab559c44200bb18c0facaf0efb00b36d911f4cd383600b3212f627036c6600a9ae294ab1ea3cd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨576,93540,0xbf418d48db6e00100b9f5ab6fc29fd5100bdaf1a49057576200b944d634efed2a800bbfa40a500fca1300b755718d267bf0600b9f03651406a43500b50ca7b16d03c5500b742847d5da7e6f00af691c6e7239ad600af44a4d45f87e9200a5a9568ad9e121c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨336,99214,0xb3b5607432c88d700b3c30bc7c71024f00b3cc0609b574f8800b10d20e11d5449f00b136601ce99df1100b14de09ec419cee80a96022e5065577600ab70cd2c6fc383400abe547af66de75f00bd1d1f1a806b15900b786bb74d41578e00bb6767027e1250100b5dad3eb5bb272200b98a39e056a5d6b00b3d223d34d3b24100b7644749087b1c800b15cca7adcd304e00b39ee7eebb61f1f00ad16486e63c548000aba51a1ba88e98400a3395c539032710⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100356,0xb10f7c96ae117b700b11726b256909e50000000000000000000ad6266bab0c81db00ad937e07079ad950000000000000000000a72282c55511f6a00a904e21645776ba00b963b9a93d3cc6400b3e146100f0ec4600b7bc2d511e63b0f00b3220b1e4e3db7a00b5e59f97f2396ce00b11c7cc51b54dd400b3be72bb0fc399f00adb427c3e230e8d00b11a005b878710800a9695ab79a8321b00a91f42f7b70695e009f978f1ee511f26⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100578,0xad5bdff1bc84835000000000000000000000000000000000000a9eb1abdcf9fa10000000000000000000000000000000000000a3f3071d1fc8e4a00b5bc491294a6ef100b12a019a461da0f00b5154a1f21922a300af67a3195ce3e1600b3307ff58681b7100ad633259e24b30f00b11ab265f3e145300ab10307dd438e5800ad69437a633f1c200a5975b1dc0f992700a5688243ece0fc1009bd3ca83960ce49⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,100815,0xb319aa7fd75ed4600ad762074d35b20400b15e8e72453de4800abc201b3af8dbab00af7ecbabcd8fd2900a9b8a0f41f4cc3300ad5d671a195d65900a743f8f6313d05400a9a8ce685af43ee00a19fef55140e82700a1a3fcb44b7ebb40097e571984547b7a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,101860,0xa5f600ca1507c6500a702cc2f6b2ef8e00a707eaf69f696ae00a330c0de049f78500a35e90ab46d45a900a378ab02b0d2562809b9b3b348a4c16b009da2c0e700d463d009f11c12ab5e532f00af677fdfdb484d700a9d67bc03b40fdc00adb9c03c4cc780300a916c393948b1cf00abd8f83afbc852400a70b67fcdc6ace700a9a283f123fd8da00a3893b62812ff8f00a5e1e560d5a0151009f3927808209577009dfe8e343778cf8009573b0ce944e783⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨280,102622,0xa33b562c14564e000a3441d77e27ea5f00000000000000000009f988d547746372009fcf8b4e04d0c8f0000000000000000000995a1ad03a93e95009b2f5fb1b8d5c1a00abc0773fb491f3600a72271e10a880ae00ab120ade1b5568d00a556cde127ee75800a925c6f79d18fa800a34a39f5d7c3cb200a709b7d33dbe780009ff41e7d73b4f2200a34d04535ccb192009b9f7aaaabfa4fd009b636c2721818230091ed3100f182956⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨338,102574,0x9f99f4503071e7f0000000000000000000000000000000000009d1fd1f1979196c000000000000000000000000000000000000972e14b72fe3b0400a919e71261acc6800a36abf91573eba100a75959def239bd100a1ade63d18e1f7a00a574fe0eee4bd9c009fa268dddf2b76b00a355c384b634663009d3df3fa0889f2d009fb29968056cac50097e1bdd1807b7250097c8d9bb8f09d75008f214f584bf9f3c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102617,0xa56912ee8842595009fccc5a0f91e01a00a3b9e7b68d8792d009f10b1081e1da9400a1dbaaa6f74013b009d07cbc53c477b5009fadb40553e18ac0099825aee3dfbf65009d0521b2e4efb4f0093fc78ba80f018400950e1dd47db3628008b1e0946e1b2da9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103201,0x9926483e30395f800992f380844e46b50099352ec9b4f557b009561b05b9959a340095966219dd8a3880095b42c21b3d2af0008d4c30a444b8a18008fcb0e4da81663c00912eeacd0995fca00a1bcc0808e2723a009d1aa977701239b00a10d52e7df60a65009b4a3993d01034c009f1ca73c76a5b7e00993921da7233a52009bf1c54bd0c6d290095c6e4b89b247ca00991aaa49ee15f3500915d76c7f772809008f83b3cbc3158eb00835bea57c7a2781⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103798,0x9551f5b54ccfcb400955c0051e8339020000000000000000000919ccd2f7d7a7ce0091dbaed84889dea000000000000000000089275bc08910118008be28631748cdd1009dff02eabbe91390099439b5e904e968009d33cb6b5862bdf0097783fb1d914e66009b444d578b52393009562e3aedae880100991e129379a1166009302719507084330095517713c0062a7008d701ea49f1c5e00087e0b892ee7f517007bc7042ce3cb211⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104074,0x918419bb99bd0b40000000000000000000000000000000000008de58b6b24987030000000000000000000000000000000000008529a6d85bf6a89009b225fe95412d3d00956f551316675f800995c8f509618b230093a96554cee00f100976cfbad63bd9c100918d247dbb6e77b00953cf2fd7a70848008f1398afd2a842f0091617159f0cf46e00891a5c35a024d15007fa319ed598851700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105006,0x97440ec2a4a9dbd0091986a66ba2dde500958006dd5ecdcf0008fd1563639c0694009387bc44c17b228008da19c12f67eb140091407df7cdf22fa0089fe97eabb9efc5008d2ca0e28bdc4f1008159ecedbe5737a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107496,0x895f8e0b3eb1ff3008972dcff7dbab4600897dcbb6f35cf480085062c150fd3bd800855d27bfbb5b7e2008587fa89ec8656b0077ab70a36ec2539007d0558f296b5315007d65c716f3a215e00935808f41c3e3ba008dad520325f0f2400918b0aa46f8e787008bd663f470850e4008f7ba2b0c7b728b0089853eb41187567008d14817a89903490085a3084d1db63dd00876e3b9e73b547b007d9ec960e7296250000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110833,0x8536568a8718173008546d7ab159ce2c00000000000000000007fa73155e3c0849008123ee9c4545a5e00000000000000000007341f746daca5d500790d7e4ab2c1d9a008f4e8a0814aa3f400899c0838235d3dd008d732e36170a5220087b22dc11e84f2c008b54c7e5c11e0aa008551c82d5b6415c0087dbb769e37bd37008155659490db67d008353e0c099b326b0079abb70b8411c410000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113482,0x810ffa73d2981b40000000000000000000000000000000000007b92b1113b1e4dd0000000000000000000000000000000000006f4c004ed9f8114008b2f01ac2463d0c0085715f8516c052f008947fb4f83056dc00837adee156a15ca0087247afb7569caa00811c0e2d641327a00838f6257c4fc612007d0eb779aa8d19c007f2dfdd92f3c31a0075422c4f5bb8fff0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115407,0x870573dcba51a0b00813c5d3426308db008515dce86ed3981007f3de04a8d1087e0081e33241ca4266b007bcbb08bc26f5e7007f3d92862902f6a00777cf4e9da8fbe90079c94eb0f19b586006b8ce65a5fb1e230000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9286647836018909729087672743268729124619249683537014440786862556

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
