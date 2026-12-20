import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,31⟩
def factors := Factors.ofNum 4257 5089 4409

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33fa7f03529ad800d33fa7f03529ad800d33fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨43,65538,0xd5d5ebb643284c600d5d6aa19b79465f0000000000000000000d7304a3b7f09cb900d732de47840084b0000000000000000000d75381f5e6e59a700d76751cb63abdd700d911a643cc1d6af00d509eb4056731aa00d96d4576b71522300d563192d063f63d00d9e71d5395dba7700d5d72bcf94ca89200db440ec9405d70600d734811f199e58d00dba7b5b4ef7ec9a00d77371cc8fc56d900dbc8382db08d54e00d31b2396ab455880000000000000000000d71ef1cc38ea13800d71f6811f154dac0000000000000000000d77352d2325712800d77686e26141dbe0000000000000000000d79cb3a1ee596ae00d7b5510a1caf7e900d572eea512d797000d544f4112b3e54c00d5ef14fcc29560200d5b1d490db6de4800d749f9017590a2100d71fb8a5f36864500d7b673f56a953a600d7788f445a9543300d91cc4da5be5c4b00d7c4618d918a01400d91f6162361969500d32e78ca0fe1983⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨55,65538,0xd73b491078968ba000000000000000000000000000000000000d71ca2abacf565f000000000000000000000000000000000000d523bf3cdc59bbc00db376912a26cf8f00d71e56026c6bbd000db530243fbeb4a900d735c432396883e00db6344ad02029ee00d73c3f6e677b5c200db5a7d0fd48deb000d720f7e033dc7b500db156d34bc0d1d200d54eec7beae529900d75b1c056cadf7200cfb0f58614f624f000000000000000000000000000000000000d780fee8b7bcf77000000000000000000000000000000000000d75b1c76863b22d000000000000000000000000000000000000d5600861f10115800d7ab2b39ed28d4100d75debb06e67c4b00d7d1a2302069b2200d77a78d3994253e00d7e8b0cd55f5a0900d7823100cc5c20b00d7ddaf1a55cabdc00d7607e9319169dc00d77db358908ec0900d595ad49190330900d3c6feda41a296f00cffeca3057b09f8⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨159,68718,0xd7cb2c7385e318800d76603256dccc0800d7ace105f249bce00d748b994689728d00d776a6a7a51854200d7109f60f1dbff100d7267c71978b62700d57f94d4d584c9600d568bb8a187a53300d3491faa520a6ea00d13a85e6b10c48900cbd812c42e2ea00⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨351,75536,0xd50fe1a18e1ce5900d514b473b38976600d517df726e5067a00d31e1939bab703100d339380bee4379a00d348abf8aa3748000cd1f16ab4f0ea7600cf4b4264e4786af00cfb12454f9b197900db16715f4cab9f800d5d80c1af9efcd200d9d43ec543edd3200d5853d4d9bc535200d969ac9c482077a00d51a07f8f4a8a5100d7eb4494116aac200d3527a4263d8d0400d5f1adfdc1762a900cfef7eb1e86c56400cffd8a86328a09500c754452df94201700d50ddecc754d4f700d512b19e9ab9e0500d515dc9d5580d1900d31b6781d4feb1e00d3368654088b28700d345fa40c47ef6d00cd144e7abea17b800cf45de4c9c41d5100cfabc03cb17b01b00d78416111f6863200d5d4ebc9454e4bf00d747814d71a450e00d582a0a5604ba6400d5fb58852110ee400d5180523dbd90f100d55a06ece000d5800d34fc88a7e207f100d35f8036affa72900cfea1a99a035c0500cd4fed01b82e94d00c7405219c66edce⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨518,80405,0xd1e0fa1ff84f82e00d1e91aba50a4e760000000000000000000cfd45b9d21571b800cffd62c8096b93f0000000000000000000c9d5ab1af61b56b00cbc774f2eef25fe00d92325103040faf00d3e2531d42467dc00d7caeda6397dfb600d373a37720ff5b400d7490f29b2b2c9600d1eeb8e89b1dcbd00d59b3cd982c983300d10c3514694227800d3751f12f7d663900cd3c6d4d182e38900cbdea3da185093e00c3aebe6e4e141cd0000000000000000000d1d8d945693abbe00d1e0edf7f53e5cf0000000000000000000cfc997fe183a5be00cff267dd77dd4ef0000000000000000000c9ac395a70689ed00cbb112faf2d4e3200d59789e1d090ab900d3db8dbc2804ed900d542854ab4fed0b00d36e2711745920800d3cfd0258d9dd8100d1e68409cdefe2000d3231f660358e8600d106a613d47ec2b00d1091a844d4b9ca00cd30ba3c96f972300c948c6fd9dcb33800c35e27d6de5a2c3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨487,83937,0xcf7db397dfa3bd6000000000000000000000000000000000000cd61865a3c110cb000000000000000000000000000000000000c79cc06048ae1f400d703d399738099c00d1a7903d578bde100d5877450e5fdf1e00d136ecbad80b7c400d5094403d16571800cf831acb9107a7e00d33431b9a2fc10400cd7c2a906f5db1b00cff2f4d371d03d800c960f8bab22ac0c00c92f1b70409134800bfccf26f88180eb000000000000000000000000000000000000cf71eb6b69e89e5000000000000000000000000000000000000cd52648e31123bf000000000000000000000000000000000000c768985c9d10d8200d36cc4a2ec3c8f700d19d6deccafa8e600d3140b9c68e152600d12ed22a6c08a0200d1775432b69264700cf773fdd73d880f00cfb66bfd28917e100cd6caed2e91d8a800cd64d9e3932b7a200c94400e7173680600c5a33035e2c0ecf00bf6a051dfe73287⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨411,87030,0xd122704bec930de00cf3f4cb097d38be00cfa731025a2d6ec00cdbf3f36293b4d200cf115344976c1d300cd02d25bd0d54e500cd292e8ef536da500c9c0b210914b1bf00c9acec7811d641b00c52664ca7ca0d5800c1f51d430064d8b00bb42664c2026c8b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨278,90091,0xc93287c939b7d3500c93bb0687caf2fe00c941b449f51af3d00c59528c87647f8f00c5d49b8ef5b58f100c5f8c278627da5c8abf0004c8ab9b10800c11e588adf1917300c1797a3f470e26800d11abd2cbf3e6ce00cbbff63fed5fe5b00cf8885a181ad89300cb2c2f6c7b5835600cddb1e64849c43600c945cd663abb48300cbd5c7ad946f19b00c707d9a7182b60f00c920d0567d1e5b500c1b140387ae238700c11d067da7446a600b7eec11c8cfb55a00c9334a74735b97500c93c7313b652f3e00c94276f52ebeb7d00c59693ea45c3cc300c5d606b0c53162600c5fa2d9a31f97908abf0468dbb154cba00c11fcf7f0a9b5a400c17af133729069900cf6805c2080cecf00cbc0e85443b0bc700cdf6d4ae1d2f72b00cb2cd3965d717ee00cd31d6eb7bfb33000c9469011745f0c300cb315ee27d352b500c7088f37ffe94a900c77f7f8daad3a8500c1b2b72ca6647b700bf771508a568ef000b7f373b2163dd84⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨383,92357,0xc57cdf7c4ff376400c5877496409ed1e0000000000000000000c3077e03e8d74d500c32ce5437ec88670000000000000000000bbc29558c8aec4f00bd999992c48ed8a00cd6ed95008fad7400c91fb119d5bc8c700cbf1300ee2b61d300c7783378692aa0b00cb264cf9f5b7eb100c58ed18bb6b1a9500c92285548a472c000c345cb029faf33700c583afda8c9edf400bf1b333fc338fd900bda03771c098c8800b55bb1731f0c9880000000000000000000c5870f4c08aa02400c591a8e668ec57a0000000000000000000c3109f68f2218eb00c3361536ed9106d0000000000000000000bbe307ff381fe4700bdadbbd2d7d0b7a00cf9b511784917f500c92681fe29842d500cf16ba351850a0300c7812a7561968f900cd49f97ea248de100c59908ed0497b4800cb45bc8df1aa1cd00c34f0432b1af73900c7b2ae43827a81200bf2567b71d90efa00bfd2ab2a42794d900b553777dd953fab⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨795,93168,0xc1e30a30890c4af000000000000000000000000000000000000bf6ad052cec3376000000000000000000000000000000000000b98a535daba24c200c9c9f10a4cec8ee00c565d4ada65b15200c934381fb1c68e600c3d14c729c0790f00c76c083be76bdfd00c1ed3e84335c0ed00c569e0ed848257f00bf931277ab73b1000c1ecaa1bb37b37500bb425f763e69a3e00bb0bba08730ce3b00b175608a5c88771000000000000000000000000000000000000c1fe0f6725aaa8d000000000000000000000000000000000000bf85a368144ce28000000000000000000000000000000000000b9cb872b3faca4500cd00b9c50a47cdb00c576b7850a1bd3800cb59948d494b27f00c3e83361070bab300c998289b6a512b700c304374d4637ea900c795be794efa44b00bfae66e9851323b00c514310d2f8a5f800bb66b57e4279a6900bd2c2ded493f0ba00b1e8111ede1f3c6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨876,93373,0xc93d9d2e96bcd0100c1dc07acfc38a9600c7aa8a1914861d600c1364bccedc064400c5f5abe20df9adf00bf4a95a448ee79800c3ec6c4ca72b93200bd0bce426b7249e00c14185e8a7fa68500b795b097870319400b94c3f36bf3f61f00af146f2c7bdad3f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98368,0xbbb6df435bb2f5b00bbc4012bbe3a21f00bbcca12cfc548f800b91e61db0f9a10300b9474984f3cf61200b95e982163760bb00b1b5c8fc2b8b19000b3b1ba3de01e07200b51a1fbce3abc1c00c511d7c29241ff700bf78c937ef2786c00c35d10c3e5b145100bdcfe9dd8dd13fc00c185e7e5402d16c00bbd281798247d2800bf6b9cbecaba1f100b96d6253eeb86fc00bbc5f33ec83341100b5421053952567700b505adeeb6d893800aba0ab56665099d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨329,99285,0xb91e51004b7966100b925e552d49207d0000000000000000000b58bc09e2f3f80500b5bdff9c8a385bc0000000000000000000af624a8a5d1949c00b137cdeb9d9c1d000c1663ab864761bb00bbe4acc00aabd6300bfc543009fb6e0200bb28ae10692f55700bdfa0c6bb3fdff600b92b2b675cfe7e500bbe06fd237572b400b5df61c70e56af300b940af648ebb3ae00b1aa5114da7d83400b1685d24a74aaf900a906f5f9f349b67⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨385,99417,0xb57f684e85036d7000000000000000000000000000000000000b31ae93da612ea9000000000000000000000000000000000000ad334a2cae6521000bdd5077b36be7cd00b93a9a744db42ba00bd28c6e726f8ac400b781b5b36fa80b500bb4c88a3f3a5d1b00b586eddf0bf180000b93d63ac6ebd16c00b33703c73a749c700b5a68c627b4b8b000adec9d9aef3efd600adcc577380499eb00a53142a0bfeedc3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,99771,0xbb370f996c7ad7300b59cd4438db436700b987ca3afe2013700b3f755f9bb506e900b7b31ba69fe4e0100b1f791ad2ce987500b5962c15e0afa4000af7e517633fb22400b1fe41bd6291ac700ab02278ac7cc9e000ab0f51f56fa879900a140930f1620d2c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,101023,0xaf27edb372e47be00af30d6930aaa48a00af36b096386d50f00ab70af481021da500aba6bf327cbd82c00abc58cfe0c7ef378aa3ff7bb210eafc100a70554c9e31c41b00a7553ea7beecf7900b79c6e37a1134a800b30d49a8031622300b5ff939633a331700b1428e056b6a97000b51591b4507f28b00af3aad2c312cb8d00b1f42159dc9920c00abd9190903ee01e00af280f92995b25c00a786270a36ebb9100a7439f4fdefdb39009ddfc7f1072c6ae⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,102032,0xab7c4d3c8cb970b00ab868b4163029c50000000000000000000a7f6c9c77637b3700a91c3465e2017190000000000000000000a1b0d75c45f11dd00a37c2856a5f83e400b509c4b3629a5d500af56e1631090a1900b346f2ab62ca07700ad97c6b3a168e7700b161e139fee0c7000ab8dabd1650d09800af4429d04a264ed00a93204080d1bbbe00ab9df192e267cd800a503caef699ddb400a3c5dbd5bb0413e009b3e68827fb2557⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,102216,0xa7f751f22497c69000000000000000000000000000000000000a566299d1cc637a0000000000000000000000000000000000009f7d4bc46fbd89800b1573525afc7f2a00abb73e2b986b54f00afa62dcd6545feb00ab058a05d443c3800adcadca1c6ab49b00a900b0b01401f0b00aba7f0740a38fd300a58a821372561a200a910bc81546a0da00a12f6ab8f8022cf00a12740c73db674e0097797ef2f5ed386⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,102466,0xadc184a0079015c00a91ce327b4e523900ad1399e0cd848cd00a7520825135b50c00ab29ba500eef03d00a548bb8c6c7772700a90e5a69c02769700a1e57f9cbeae5f500a54b51f29d28a6b009d43c129b6ef41f009d623ac091889e00093971e045dc0b0d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,103533,0xa1830bf3e4f165b00a18eade2c56a7e000a19651b505a2f2b009dd9d0eef3b3b65009f0f3bfcb16726d009f22caff0e05c8b8a974d4a5b00f32f400994d8ebe9e13a050099b1c7320b282d500ab27c413f713ebb00a5717ac8550643a00a966105bef38ca300a3afef04e6ef91800a77b565ef1ec04a00a19b8631efc37fc00a54e34afccf5adc009f2f3443cb2ee7a00a18567a6b4870b90099ef1d282dfb47a0099b35599094b2460091383620dda35c8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,104318,0x9df4c8c401543d4009f01160fb9c5c0d00000000000000000009b46ba5b20a1230009b709e825533dc90000000000000000000951dbc80d65eba80095ecf867335d66100a77c69f906f815b00a1d650bb54d39e600a5c9f613cd763b100a111bd57ca7dd0100a3e58ee09ec2ff2009f05be83f49dd9a00a1b4a382add82fc009b8c75b8e80f178009f132204ddefdfc00974e76730cb573d009734e46b919d46b008da49f4b5ab3f86⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨334,104301,0x9b4e662463aa02900000000000000000000000000000000000097d698edb35e25500000000000000000000000000000000000091fc5a2038b296100a3ecb9bc4bd594f009f2e8f89f0dad9100a3292a218cb4e1e009d61705b37b2a8b00a13d217333bbfca009b5500c850e0fbd009f2054d64c4267f009902a5bd9f24e30009b6f0a0a310e86e00938e043f5ed95ea009397c4e5eae29a40089fa80aa7f16297⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104404,0xa1449a5344af9b4009b8b48f141bb721009f86e2159f6d17f0099ccce53793215e009d9f547c774e95b0097b965d4e9f595a009b73ecea7fe8142009542ba7c4825ecb0097c47f03aaff732008fb2a54b4c9771c008fef1aef207df13008701e6857aab57e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105045,0x950964d92854b73009510dee005b50de009515dc334ac10fb0091495780f1974e50091755bb1c2a97b000918e3dd5dedbe320089cc0ed16055369008be0744c492a3dd008d2ef5fc3c13b32009da82bfad8699f5009901a361eaa0e3c009bfa7d4c673e380009729334e0645918009b0968a40bf93860095192a15cd1d1f90097d043f6eecfa6100919de128cc9f5e800950fc387e7c91f7008d56bfdcd6be70e008d211693123cafc00838a480e6720a48⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105252,0x914b57da2a196300091542c595e3382300000000000000000008dac29da3ff2a6f008de34653c9406870000000000000000000872a001cfba5bbd008930af3d605dc59009b055aa106bdd4200953cb36bc41797a00993764b52a1fc8300936cf773925711500974732956283e6400915a385ff493dff0095239f6c8c55d8a008f03a8b8ac4e1b200916a7b08686714c0089a51895a6b5ac70089121d1e4a3cda3007bc9aa90fd0a9a2⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105090,0x8d92373825798330000000000000000000000000000000000008b0cd16f3ca8cc60000000000000000000000000000000000008350aceaed00b2a0097361276dfc3807009177878d256e32a00957208797fdba4e008fb1b13c14c967500938550af7b3ff3f008d9aac35a56535b009159db6ad9ee3de008b2b2d3cb7ab01a008d9d948642730ee0085784110118e6e60081536ac7b6db98c00755d6b8a23ce0e7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105581,0x936d238fe979831008db9544722352650091affb252356401008bf7d98af904d57008fbd48107f462e30089ce45be8881641008d78185a112bdc300872f2a7f3e62b4b008984a1bae02c900007f8d7b54776401c0079525758930995800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107710,0x85a9c4915a9000a0085bf2429f90fa6f0085cb3e330f9ac9a00816f811a47e5fed0081d6cc0ecd444cf008304d335d0d45d80075eb2522512e098007b2c4c5e2701baa007b9b19b2b2b67f1008f9cca1b3a19c0a0089eec8a02ded222008ddb3827403485b0089110e960138e01008bd1417d91afa630085d37d2353df19f008964bbdf9218468008314e365bb28f86008521f290cf9dc36007bdc9b1971a4a3c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110550,0x819f4bbcf9eb9010081b28562ab6efb000000000000000000007d5f73b15204995007dc38c525e5ff4d00000000000000000007171f386f035410007735a8823d87e52008bafa44e8731b0b0085ffb7da3a238780089e2e9c1e635f000085118cfffcd9c4f0087c855a978996e10081bf481a79ce56d008555284bb0f0d9b007f00a0a97ea20a900812c213c1e74f470077eb7608af4245b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112513,0x7d9611208b4d0c100000000000000000000000000000000000079779f46c426d590000000000000000000000000000000000006d7d7b7174012bc0087aa3b1f9c1e2840081f5828963207a80085d48a707387af00081073325e3a12c60083b2b5e52db3d98007da5177582fe431008141a81dc8fd9ae0079d2b1f02bdd783007d22a28a4a9686c0073723076dd79ce30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113830,0x83969511f29a88a007ddbfe537dde3c00081b9281623eb2df007bec4b4ddf6adf9007f91598f8d1ce5a00797e9b7ec92a669007d1de9f5481ee5b0075793f5f34936610077d1354e041bb4a0069c80d9f4f5c5f70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 633584372876153694099611780488293270846444271363012604819408185

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
