import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,29⟩
def factors := Factors.ofNum 4268 5156 4429

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d343dd4f202e73b000000000000000000000000000000000000d543dd4f202e73b000000000000000000000000000000000000d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨49,65538,0xd5757684ccaa82400d54790ef25f909900d5f2726ab3a2fee00d5b54dc453eaca900d74c2c9c98ecd5000d721fad1b194cbe00d7b933bb9428abf00d77b5346ab5a37c00d91e29f9dbee4b900d7c6cb3c8021e1e00d91ea63ebb1718a00d3157a83427a775⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨41,65538,0xd77ac0afb509b0f00d77d5167dfc14c000d77f00b86418b6400d7408da65d4da7000d74df68afdebe1600d7559a8efeeed5800d318646e0d0790200d50de43df8ce99600d55448ae075315600db7d8c8d84d495600d75eafcede1ae7500db9e637bbde99e100d77a5ef7a8e76d800dbb03ce6f18c79200d78026926cabc4b00dba123cd7b8e05e00d75a73c6a5880c200db43b5dac40a10700d57f5d5670ffb4400d72815edffd8da000cdd8846f0f7b66800d77633aca80c07400d778c464d2c3a2500d77a73b5571b0ca00d73c29e35c7d61100d74992c7fd1b9b600d75136cbfe1e8f900d30aa011dd019b600d507020fe0cb9f000d54d667fef501b000d909283331791a900d75ab9fa7ab338d00d9205f3fa70429d00d77608dd1ba9e3e00d92d4597f7bbf9e00d77b998f5fae1b100d9237b36cbcac5700d7561003a4b7c6100d7c3efeb45aa9d300d5787b2858fcb9d00d3875869c193e0c00cdbae902228509b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨48,69091,0xd70664f6745237600d708d425cd364180000000000000000000d54f6c5b9bbe72200d560bed14d5daf60000000000000000000d1136dfc20d4bd900d1b87ef9441a0d400db988a5ebd0833e00d765c9a299c438c00db79d275dca56c600d745ddc01d66d8c00db45557d77f273800d70a7f780ec135400d9f24aa09ecb0ab00d56bfbac0bbf5e400d92085fcf54123c00d31d65c29287ff100d3519705baac52500cb4db0523ac5b350000000000000000000d5fd0596dcbf47100d700eb3e90f5dbc0000000000000000000d540f8bfea10ebe00d5521e29c4196120000000000000000000cfca42de6b587e600d18813a44ea981500d91eb3527f1ac0d00d75d2955ae4392900d909efa15e0d87300d73d7a8188cec5600d7cb4ba17c3193900d70291fa20cb7f500d7612b8ff3b96a600d55d3e6ed0f116d00d599a3f0b489ca800d3048a0030c4c8a00cfd32b2cc488d6700c9abf9ac50a253c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨45,76540,0xd50c4528d905cb0000000000000000000000000000000000000d32c69deacdf50a000000000000000000000000000000000000cf134fd05603b5f00db137a07fe8517700d5d1db55ffdc50300d9cac8daa8c784300d57beea7e0cf51b00d95dd6f5a57915300d50ed216819f05b00d7d2e332666a30800d33b29ee32b454600d5c9eb5060d00a200cf8a647bae784a800cfe5e10a3c4eeed00c7a1c29e92870e1000000000000000000000000000000000000d3f52c10f25802c000000000000000000000000000000000000d30ee7f63d3e456000000000000000000000000000000000000cd96884e314996100d78542c47a69c3c00d5bc9766069292500d7456789ececc3800d56818fb0800d7600d5f1d28d6206f9800d3fa2373918155100d54dbed8acce42b00d31d39bf1437da200d3483d3b679ddde00cf3cc97654b0acd00cd53843e41d9ce300c5f139d435a0339⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨168,82043,0xd58a334f6f7ab1e00d3a682d946bec6200d53454e01f1188200d33c5b48a5d0d1300d3b402cc2c3c70300d1904c5247fa42800d30ad1c21982eec00cf8841f1ae65f2f00cfd1d1aa6c20b5200cb50f6aabdf4e4a00c9a4bbf2150244d00c30554d5b8ab5c8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨367,86289,0xcf08a9ba6f9e31600cf0fbed843f4fa100cf1465a5da10cbe00cb8a0a0a632afa500cbc181c30c8f7dd00cbe11c91c46b6c900c503bf45fd7dd2800c7420f62c521fd500c7aa5e9aef6e50700d5a57fbc888e85a00d153b38e68605d700d532970058b3add00cfdf21851f8d72200d38a3aa0a15ce4900cf1790ef1bad81300d1a66cb4106c63100cbf52ab4a9bde1500cf2a10f6ff1fa6400c7ea35329e2e01c00c765e86443c7ec200bf202f4d8e16e8500cf094f18b8c9ff800cf1064368d20c8300cf150b04233c99e00cb8b5de3bdeefb000cbc2d59c67537e600cbe2706b1f2f6d200c5071f12af8c6cf00c743bf491e294aa00c7ac0e8148759db00d50d7ed3032a8be00d15469f3f8b470b00d38a2d1c7f490e900cfe0265111c9f7500d1fd0febe1e0d4400cf18364d64d94f300d112ef0dcb830e300cbf67e8e0481e1e00cd89946818c7f6200c7ebe518f7354ef00c5be47dddf9397000bf23bbd36b2e89e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨423,89209,0xcb64321ed34ff0800cb6d049aa0c0a700000000000000000000c90f0bc60d00c8d00c931577970329800000000000000000000c1c11ca5ae18a9e00c3bd2b7eead56ce00d32ffab6fe3145900cde3867813c673300d1abeb1ddb2ad7900cd49a68eb16eafc00d10a39381c2263400cb7325a8a00c59f00cf1830979cd92d400c9481ef51aa91e100cb991ab86c694b300c537c917dd1ed2800c3b3b7e1c47b13a00bb709677a16fba20000000000000000000cb65b91138db27700cb6e8f6000779c40000000000000000000c91037f9db8839300c932914cb715f830000000000000000000c1c29998f4ebedb00c3be6f00deb604f00d1859fe0886125500cde591215ec664100d113c02de391bca00cd4b08ba23b10ec00cf586424921760300cb74b308f83e86400cd6cc11e66f5b7d00c949616d6790d8a00cb0c85d130d8b7800c538938e36c6f6a00c31a3809e76d02900bb4de3db3e1c0e6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨475,90602,0xc7dc9ecc4dba9cf000000000000000000000000000000000000c57b6cce1c137fb000000000000000000000000000000000000bf892e88bc5746c00cf9c8aa9e0fa84e00cb460f33b5ba7fd00cf1e27d8ee3520a00c9b62b371d95bbc00cd5f0133f21f65f00c7e5bc973567cd000cb6c89637804c8700c5a1d629e0dc66a00c9040d3838101ef00c156368c66aaeab00c110f1fad12e6b800b793a566f1976fb000000000000000000000000000000000000c7df15227db537e000000000000000000000000000000000000c57cc384d593532000000000000000000000000000000000000bf840558773583900cf08acfd65e2ad800cb4800971c02f3900cd712e53fd35c5100c9b8a8ca94216f200cbc66da3c180e7c00c7e83a9b1288e1d00c9dac466a9e260a00c5a345ee21f93c400c755521e84effaf00c153fef4bdc984800bf5a46b065cff4a00b76958940d54e24⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨516,91549,0xcf325f12a0803ab00c7b5c16afc3162800cda41c617a5391100c7221f923de887f00cbfa34cdaeb793800c53a097bb11038200c9fcdb70a54f78500c1fc212fd769ed600c750a681777f32000bd4dede6636544600bf5445f036b034000b38203a4fc17037⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨774,92830,0xc162c2cbef67cbc00c16ddf9ae5fd10b00c1752bfe6fcea7400bdcea7c884c4a4f00bf0b410926702e600bf1fb97167151aa00b746a25f6cfe0d200b9524acffd7056800b9b9a9940042ae300c9624a7906bb90a00c51544da6eca99500c7dd90b5e870cfe00c3685eeabc72bc200c71818a86e2921f00c17a24ea28c02de00c50e0c5c205195b00bf2cb6d14799d2e00c14bbf0d5c4c33800b9f8ed02ce1127300b95dd5148f58fca00b13c41e7949f4ca00c162c2cbef67cbc00c16ddf9ae5fd10b00c1752bfe6fcea7400bdcea7c884c4a4f00bf0b410926702e600bf1fb97167151aa00b746a25f6cfe0d200b9524acffd7056800b9b9a9940042ae300c9624a7906bb90a00c51544da6eca99500c7dd90b5e870cfe00c3685eeabc72bc200c71818a86e2921f00c17a24ea28c02de00c50e0c5c205195b00bf2cb6d14799d2e00c14bbf0d5c4c33800b9f8ed02ce1127300b95dd5148f58fca00b13c41e7949f4ca⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨410,93708,0xbdb2f25e24489a400bdbf63ceea369950000000000000000000bb2cfe4f95dc37e00bb57812f2d7c4420000000000000000000b503b61caa00aba00b5da73a7a481d3e00c5b15c5af15a3cc00c151ce98d9bff1600c5219e20783b4c500bfb3ab4a25dbe4100c3526ed0778897900bdc80dabac52c5400c14bc1c5f81a1a600bb73cc20b63824300bdbd288ebc908bf00b7476d30f157d8b00b5dae5bc0802c1300ad7ebc7c8cb1b940000000000000000000bdb2f25e24489a400bdbf63ceea369950000000000000000000bb2cfe4f95dc37e00bb57812f2d7c4420000000000000000000b503b61caa00aba00b5da73a7a481d3e00c5b15c5af15a3cc00c151ce98d9bff1600c5219e20783b4c500bfb3ab4a25dbe4100c3526ed0778897900bdc80dabac52c5400c14bc1c5f81a1a600bb73cc20b63824300bdbd288ebc908bf00b7476d30f157d8b00b5dae5bc0802c1300ad7ebc7c8cb1b94⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨480,93697,0xbb127815cd4bf86000000000000000000000000000000000000b79cbe31bac69bb000000000000000000000000000000000000b1b79416c8567c000c3071e407efbc7200bd9a3784d1f714d00c1605f636dcb13a00bd096e01c067b4b00bf9e7c06bb3618900bb185de800001e500bd9b9a1640aa52500b7ca938b616ec4c00bb18acd22ae2c7200b36d695762ea2fc00b320fbc02a25a4200a9add2ce85ea6c0000000000000000000000000000000000000bb127815cd4bf86000000000000000000000000000000000000b79cbe31bac69bb000000000000000000000000000000000000b1b79416c8567c000c3071e407efbc7200bd9a3784d1f714d00c1605f636dcb13a00bd096e01c067b4b00bf9e7c06bb3618900bb185de800001e500bd9b9a1640aa52500b7ca938b616ec4c00bb18acd22ae2c7200b36d695762ea2fc00b320fbc02a25a4200a9add2ce85ea6c0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨577,93541,0xbf417a40e8b92b200b9f58c9580dc1d000bdaefe525013f2700b944c011850596000bbfa1b007b10a1b00b75555ac036d75800b9f0098317c981200b50c8a4d088fadd00b7425ba346a5ecb00af68c7ddd2b5d1200af4444ec28e030700a5a8771e3c17e4d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨337,99218,0xb3b51e4591be5cb00b3c2c87b6c31b3700b3cbc201b27fe4800b10ce32efac821800b1361de78beaf0f00b14d9bd72a4484080a95f52f6e8d8d9c00ab703d8b9d8a78e00abe49cc7afa279500bd1d0733736eb6900b78693a1a435d2100bb6743ba288004e00b5da9bdaccb25d500b98a0a9e780924200b3d1df4b70e219000b7640fb3f7cc50700b15c841191c591000b39e83e023fa29f00ad15eaa1bcaf63d00aba40336353b40b00a338585f258b714⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨315,100364,0xb10f307d4b2841700b116d99e8d799200000000000000000000ad61d6503561e3b00ad92e5a7b2c86b90000000000000000000a721843ebeb97ad00a90432202180bb000b9637fe6e6e1a5d00b3e0e9b71d728c300b7bbd97001e809700b321cae1f3c60c900b5e530fab9a2c2800b11c2f04555b36b00b3bdf2b0d74893900adb38a2db3ff32e00b1198ef924ff8ec00a9688dd484b3c3200a91e2653954a012009f9565fa10b60c2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100591,0xad5b2b7346ebd08000000000000000000000000000000000000a9e9bc0da6c7b7b000000000000000000000000000000000000a3f00906b70bda100b5bbb5a6d3b7bb900b12991b72b0063400b514e1e5bc15c6f00af670a626e0d6e500b32ff9ab529f88800ad627c450756ce600b11a1a198f35eda00ab0f7a9e2ad98b200ad683a8e15f738400a5958d23020951100a565a5cb9f7b86c009bcef001dd36039⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,100838,0xb318f2d8c13e80800ad750f842bf9bf400b15d8e2d1b5c81600abc09177302439200af7d85ab7a936fe00a9b6eee589385ae00ad5bfa7de0b0c9d00a7424dc961a9aba00a9a66028e13104700a19bd699899b8dc00a19d6a84cc170b10097da648cb30ebb9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,101907,0xa5f2101d5bec05f00a700cc2b08646d200a705e5e7021b63100a32d3dfbda7acac00a35ad1616120ed000a374c94dc500fd1809b8f85989e1c654009d9a96f7ac6d3a4009f0d09e0cb1544200af65bf07988662e00a9d3e151da3965a00adb750ebc6a0a2a00a915057a73e42c900abd5e533008242500a7095f7d8a8941900a99f1d745199eed00a38543d66c750dd00a5dc29787337f41009f340cdf0adc0dc009dee515d4a7045d00956447c63f47404⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨289,102712,0xa337599c88b05ee00a3401250a7c880600000000000000000009f913547ef1861f009fc7c2e5a6f36c30000000000000000000994dc6c6cc6286b009b2685c4440a4f200abbcfc20fe4a04c00a71fddaffc1a04500ab0f9ad8c8fc3ec00a55352d0998651700a922aba6941a5bf00a34624bc9764bda00a706396a3a727aa009fec0c91dd079b900a346f9043d6f0bd009b95249c2cdaf86009b54d8d5b5c37200091d3bd7c2e16c80⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨349,102716,0x9f926c309fc5e130000000000000000000000000000000000009d18b776532e5d1000000000000000000000000000000000000972098f0d9614fb00a91699cf75d3f4100a365f1d99ea20d400a754b9caf40496700a1a766550b471be00a56f19f241ac481009f9acade28f95ab00a34f284fc29c844009d368156d17c852009fa761269f3d2100097d0106bd0db6740097afbeea0b4d0a3008f0f10ff97db7fa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102816,0xa5630eb82c80c94009fc42be3b48d1e600a3b1894fc49711c009f0ae94beb1908d00a1d12240e62daa0009d011fe68823807009fa22556080e355009975c4d4a3a0997009bf79d2094884740093e25bc316b02f30093f8c1fdb1bf250008b05f6f6a1f08c7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103456,0x992a06ab7ec307a009932bc99f3d393d0099388cbedb7ac6000956d9779b21e62c0095a091c313a8a460095bd635bd6a85bf008dde0149c14604200910275824ba170a009148144bf0979dd00a1c09c19ba2e439009d1cf1e5a2927da00a10f85426f1742c009b4cc2db75c4654009f1f274d59edb2400993c663dbfd3bf6009bf7726628aa0200095cf7fd1d0be7660099222a1a0c094bf0091743c515be65f700911a1ff9c6b596800878900b4f7a2d0e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103682,0x9568d88e50bd795009572e231cf6953d000000000000000000091cd22b55533d34009305e0a582e5d3800000000000000000008b2bbcfbf8c1944008d4051d57636869009f0bf8155a9a56d0099538d6e689dd58009d43a376dd7479600978c1ba5ff71141009b5732e4fb4f3eb009579c35eb5b47fc009932e5608d491ea00931a5eb2911b073009579da561db9848008dc009469e0d738008d01d9e4ec5911f007f920955f6de329⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103500,0x91abbbc1fa65a360000000000000000000000000000000000008f1c4b3cc628162000000000000000000000000000000000000874d2acf66d0bb7009b3576a4db8a850009587f5fa31ad7480099767fe8504b7900093ca799d1bebee900978e0cb0a5d7db30091b51ce3285623f009563971c0e22d0b008f3e2e46787658a0091a7a37f3324bcb008987d185dd3e05800851dbb8b200973e00791b693946e5876⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103896,0x97637945a3cc9200091c17c74e7ea03f0095aaf75cdae90a70091043af6069f7810093bd732591fbd18008de1d8a6d75b74300917b4efbf665be5008b3c27d9630ae21008d8789cc4ba30080083881caa4c9918e007d056beeec2b4f500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105874,0x89b2f89cf706e060089c93fe432a12440089d5dd1b25cfdac008576307ca1d19cd0085e1e86f5199e5c00870b784ba8307500079e4828a7abdee4007f283dce4085334007f958bef27897a7009389613fd521af5008ded8036f53e2960091cc55f790ec320008d14900cf26dc49008fc8b6d06e20e8c0089de756d69ee42e008d613aa1b685f1100871c38ad20244c000891c92b0ba695ac007fd62aca052c9a00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108580,0x85a140827f3223f0085b50f96723cb8b0000000000000000000815e59c1acd33ff0081c5fa58c1950260000000000000000000756cf4132325416007b317993715ff6c008f93e9ca93d69840089f550e239cf94d008dcbb28535f53bc00891058d5b767028008bb885d2fa7114d0085c234731e45f6300894c5d8bd5079f1008302ecd433bf96a008522cecdb4344df007be4d2590f5de130000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110477,0x8191af1b8b1a07c0000000000000000000000000000000000007d71b1b08952c520000000000000000000000000000000000007178541ca49ea1b008b883f8c63099d40085e33aa2c1236cb0089b6bdb7508da4b008501c84cf74f7c900879ce29960958360081a0f9b877e67d3008534844f24e4d59007dcf44431d4941c00811701d39e0f38100776d30305115a620000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111747,0x87703b89bc38d2e0081c366defd96eee008596aad411cf428007fdab850ad2c0b100837780aefc4914d007d75525af1ea82a00810e98278f8c8ed0079710b93a3aacc5007bbc18b2d769275006dc1e4645c83cdd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2013088808213804104999739339667923660226317309775799613630237564

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
