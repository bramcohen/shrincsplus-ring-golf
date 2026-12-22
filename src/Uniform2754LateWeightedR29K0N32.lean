import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,32,29⟩
def factors := Factors.ofNum 5351 10066 6042

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53c237305be85d000000000000000000000000000000000000d73c237305be85d000000000000000000000000000000000000d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨571,65538,0xd75dfe71981fd4400d735990e12afe7700d7d31c44848d4d200d79d4903e7646f100d937208ae3522c300d911daddde337c300d99c750f98d04cb00d96553f95c958ba00db09ab17e98ea2a00d9a7da9fdf8ba9700d9fe9ad30048ba600d1d47828f8317c8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨404,65538,0xd94f2272e72671a00d9518ea676ce5f000d95325fb158eb3f00d91321a55fbb14b00d91fc376bb316ad00d926f60c8f230e100d30e8a9a7816ddf00d57903d998150c800d5fc38d80c9c2ab00dd5752c2e7c8ea800d93b5a38efde4ba00dd734858ed42a6200d95293c9855786500dd802c7e5ab3dec00d9543b7e0c0f5f600dd6c951a001b22200d92b87499fe8ec800dd0cfda5ce28ec800d72642cb3cef73f00d5df67f0baaf5d800cd2ee027af1e84800d9505988fc409fa00d952c5bc8be88d100d9545d112aa8e1f00d9144dcf60f1b1600d920efa0bc6807800d92822369059aac00d315a87af30d61e00d57c92c9d5904e700d5ffc7c84a176ca00dbd1e3dc38ab1ad00d93c622efd8d37700dbf895bf22cd35000d953b9300e2cac300dd0584b4c44679100d955729421298d600dbf1d37e83f652500d92cb373a11f89400db6f3cc0571f48b00d7280a435bad15000d535a48623e712e00cd36787397b1b67⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨338,69761,0xd7a08baaf59d9b300d7a4e1f6809846c0000000000000000000d5ed1ccfc3511a000d705cc5ae941d170000000000000000000cfa2880681d10a200d1de1d67bd5ca8200dd554cf90de5c4c00d929edc8981a62600dd3741809e6f3f100d90b111a03a4d1700dd05cc3d3c43e6c00d7a7db97c6d35db00db801b16664c31400d70fb3a65092c1100d992562a4d28c8d00d35c9c97d7dc31c00d195afc617df25000c92cea5ebe8c0210000000000000000000d7a3bd04b385da100d7a816e90e78f100000000000000000000d5f143fcb1e60e800d707ebf99b7962d0000000000000000000cfa8fdd0736f83000d1e270e2595d9a700dbd3ecb9820897c00d92c030d39f5a5e00dbac289a5a43e2700d90cffac3d746dc00db6950f3175624a00d7ab12fdac9737b00db0a5b2b61e412000d711dae79d512dd00d917e19c7704f5c00d35f1c3150dced500d113269c0b6d03500c91d84f83f312ba⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨320,77768,0xd57050ce0715a7f000000000000000000000000000000000000d36f931e0c5ef02000000000000000000000000000000000000cd5bbaa7c6b436c00db9e1cddb710d7200d75bb0b927e5ded00db501faa7274ce800d7136f37af5734100d9ec20e90acfad600d5747559373a46000d93249de748059d00d3870f8ee7af79600d701cc683d0a3ad00cf5941c5ab70dda00cdb7de82d6de0da00c51835c1cebf8ed000000000000000000000000000000000000d5742f389df1c18000000000000000000000000000000000000d3731932904ce8c000000000000000000000000000000000000cd5bb1ca23ebef800db1dfe50e48cd0d00d75f5d01c39aeab00d9d259a0950061200d7165a41e6b749c00d956b4b82f927bc00d5785aeafc4043b00d7ad2cb6b5fcc0000d38ab952093ba2700d56b5a42087d65000cf5a2990f60b51100cd302cfeb34f2ca00c50ba798d087627⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨506,83820,0xd9014f8d728647400d531ec90ba9b54c00d78388e60f9993000d3bc8e18dad682400d70204099f0503d00d30ac846e5d3fbd00d51d4f10a19bdcf00cfd78253331839500d18e914d64be59400cb0aca99f910b1b00c91f2f7bc8fca2a00bf978f47ace7e96⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨562,88769,0xcf2fd7557c5c15800cf394811e7853a500cf3f7b50227932c00cb7970e1b52f54d00cbbc1d8193174b400cbe21af9bb68fd83ec33c21e6951b33000c5c3951b6cee74400c73460de89013cf00d713edae631dce900d1b7efc0314b76200d583c4125f6a62a00d12a1a152de955800d3d83d425ddb2b200cf43b4b0eca212e00d1cd6cdcb88ef0900cbfa3668dddcf4200cf05d286a5ec5fb00c766ec2477cf59100c54436cc93a518e00bbceb043b93aed800cf3267540a7f23400cf3bd81075a848000cf420b4eb09c40600cb7e3bf115057ad00cbc0e890f2ed71400cbe6e6091b3f2373ec35799aad2e6d7700c5cc81697ecb70b00c738d70591efbb100d70e987e5ddd57a00d1baf1a3419e43f00d57ea75dc90461600d12c35adbb06d9600d3d4913a560e6cc00cf4644af7ac520900d1cee218adfb21800cbff01783db31a200cf0de4fbb2a6d2a00c76b624b80bdd7500c547931b4ef027200bbe3746391ab726⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨630,92481,0xcb5d31a6823749000cb67d2578cca0dd0000000000000000000c7b5937717e414c00c90027fde5912040000000000000000000bfd145e9714e14000c3169491fec6b9d00d35dfc509df61ac00cf1265d0f2d2aab00d1d7bc03bd9528b00cd63de095f6bf0800d112a6af459e41800cb6f3867a7304c900cf04ffbbafcae3200c919172ad11b8de00cb3cd5779a4012800c39e534053ebe4600c1756e8085e8c2800b909566187c197f0000000000000000000cb635f5e20e193d00cb6e0f3aa4d7d570000000000000000000c7c05c505e4cd9d00c905bd9a67c615a0000000000000000000c101ed41fcf52b100c321ed2da9666a300d35837b90732dcc00cf1663ec803fa8400d1d2fb9ed5cf82200cd694e9a96d7fa300d11135e0ebca7d600cb757fa0883045300cf05e9b9aeefb1900c91ecbfdace213900cb42fa23febe7da00c3aa832a536296c00c17bb9c12b0c96a00b91552bb4eac2b0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨667,94409,0xc791ecd633d19b6000000000000000000000000000000000000c50e0e4330046a4000000000000000000000000000000000000bd70585fbd1d16a00cf9ae9358ffad7000cb3f6b390b5cd9700cf0f96da73336b600c9964e82da69fcb00cd36a51a24a796c00c79ba5ff971662600cb24596293a1e8000c53403be7d955b900c76437dd46f9e8e00bf852d18d77900a00bd9eb507d3630fb00b3f21b34b17707d000000000000000000000000000000000000c79d4532d0a6833000000000000000000000000000000000000c5181678c49ce47000000000000000000000000000000000000bd99c41f248a44c00cf94bb78a182b7d00cb46e7ae0de289a00cf0d3a2869415ea00c9a0645f610134000cd354a5dd56d8c800c7a71d4e56cf6f600cb254c838b37d7a00c53e757e6f8d24800c769f2c8108a57500bf9ace00a4f0e0c00bda6daca63b8b8500b50d5850e40fbf0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨887,95439,0xcf92463768013a700c77a2fa983bf7fe00cf06ca1e417741f00c5dc3d3b29484b100cd27a907769ad0700c3db1b6565809b600cb0df8f640be8f100c15115116eb382800c72ffb133ff8a5600bb4a69a09f8299600bd4f6b5d20695e900afcff3a15e33332⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1270,96452,0xbfd0252eb1e2b2e00bfe0f518b301e9200bfebffc8bdd70fb00bd03f3ef3b5567d00bd339e4f8303e5500bd4ec70eda31c3800b500390c957024600b7269100e71b10200b78cd9155db0e5200c90edac36257c5b00c3a15e1cf59d7c600c75d4e50d6be37a00c302019bc8412d000c5809639ad3caf900bff3859667ce8fd00c352932e461dc4800bd600305b010cb500bf5eb0634fd81e800b7cb71f5532c5ff00b5dc09f93b1ae9800ad426c2918c383300bfd0252eb1e2b2e00bfe0f518b301e9200bfebffc8bdd70fb00bd03f3ef3b5567d00bd339e4f8303e5500bd4ec70eda31c3800b500390c957024600b7269100e71b10200b78cd9155db0e5200c90edac36257c5b00c3a15e1cf59d7c600c75d4e50d6be37a00c302019bc8412d000c5809639ad3caf900bff3859667ce8fd00c352932e461dc4800bd600305b010cb500bf5eb0634fd81e800b7cb71f5532c5ff00b5dc09f93b1ae9800ad426c2918c3833⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨536,97280,0xbbf26ffded6a83600bd01cacf1a00eaa0000000000000000000b9252aaef0054a000b959cdc3da830240000000000000000000b157d9bada08caa00b36e48e722e725300c521b7bff77101700bfbcc9aab06de1000c372d214e53334100bf110e93c1ee01f00c1971110c24a1f600bd07c628f74e35100bf6d2a1dbdc1e4200b97cf3c4b9f291500bba4068a78f0b7300b50c9b87fe0583600b3072adaf1744b000a965d9bb6cf718f0000000000000000000bbf26ffded6a83600bd01cacf1a00eaa0000000000000000000b9252aaef0054a000b959cdc3da830240000000000000000000b157d9bada08caa00b36e48e722e725300c521b7bff77101700bfbcc9aab06de1000c372d214e53334100bf110e93c1ee01f00c1971110c24a1f600bd07c628f74e35100bf6d2a1dbdc1e4200b97cf3c4b9f291500bba4068a78f0b7300b50c9b87fe0583600b3072adaf1744b000a965d9bb6cf718f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨575,97277,0xb91487abe65cf14000000000000000000000000000000000000b565e27597b89e0000000000000000000000000000000000000af0547c6530290800c133def728318ac00bbd8a8e3c63998400bf8acb62bb950e800bb23271686e1b8300bdb45e409e0d79a00b91bdcb4f58b6bd00bb8d71e1357fd1c00b59a96f349920c100b7d69cec73b47b500b1007d95dc9e0e600af1ffce3cb5619c00a55c40835779f0b000000000000000000000000000000000000b91487abe65cf14000000000000000000000000000000000000b565e27597b89e0000000000000000000000000000000000000af0547c6530290800c133def728318ac00bbd8a8e3c63998400bf8acb62bb950e800bb23271686e1b8300bdb45e409e0d79a00b91bdcb4f58b6bd00bb8d71e1357fd1c00b59a96f349920c100b7d69cec73b47b500b1007d95dc9e0e600af1ffce3cb5619c00a55c40835779f0b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨754,97112,0xbd49128809a0e0100b7f993124f1b51200bba67b58f6d978c00b737b075b7815d100b9d2382d0b1ddba00b52e31ef5ae1f4900b7a264d62f1edf900b19eae0c8671d2500b3d354795fa078e00ab8a93ed4b6eeda00ab0a078ec34896e00a1106bcef7ffada⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨399,119025,0xb3213deff6b410000b32d29b9fab853e00b334fe0de5f2fce00adfbaf8b1354f5d00af2fe18b6e68e4200af4c6460e95509b3ea53bcbe97e3878c00a7b4770f10c985d00a92a045b7ad2e8d00bd6240c7e4f2bdc00b79ba2e3fdad41800bb71fd19672f90200b59a6a3610315e500b9461989cba5af600b33a5396e30808a00b5c9eaf5791e0e900af5e7bf4f305afb00b174d65f2c60e9a00a95ad885a2dcf2800a74debf9face9b3009d5225193341ba5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,116211,0xaf1f375c417fd7b00af2a73e3fc97ef10000000000000000000ab0db9faf84fe1e00ab4374d77df276e0000000000000000000a1c6c6f79b304b900a50a0dcfeb8749000b945e1a7a21311b00b37b15b6d0841f300b75c7746786547100b183641172fd77100b53c47473b85ee700af324ec2c1020a700b1d2359b8d0b67200ab6762a4c1c94e900adaf309106f812700a58d3632f45a88100a37e7b2d6a31951009983722084d419d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨318,114576,0xab2d05bd4b52bcb000000000000000000000000000000000000a73c7348e101c160000000000000000000000000000000000009f5b5ea23e013b800b53bd83e085f7b300af6f141a5fc22c600b3571adce4e70d200ad7df0f2d362b5d00b13e7cfaab7f1e600ab3602d5fbddb2a00ade3bed63dd5f1e00a770bf5e11d1ece00a9d54c68755272300a16f05647dbbe52009fa4ca22db40b030095694b0f117bdd8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨341,113738,0xb13eb6aa8a78cc300ab70cb0939250d000af5ca53a9932f1000a9827efd1eafd1400ad4576088dc4ea500a73a9863c585b3700a9ea7c756c4e34300a36426b3b4be41b00a5c480de2ca5ee5009d05389b03933be009b8d61c8320e69e00910c0237eedcc6d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,114280,0xa31f68f196bf71000a32a8acf1e5257500a331da84e4161d4009f02a0649e5e270009f34fd10002f470009f51af21320fbce3e9544e57d693a8f10097bf0d8e1d7c9b600993063aa884f96700ad47b05fb79896400a777608d227af5b00ab6390f57cb6ecc00a58518ff66efdb600a94604be4b1cbe600a336d5b3df4b16300a5d8608d93dc7d7009f63e4ae33b271200a185d2df78df0b7009961e0c84089af70097607d5029bdaf2008d69a8dce2c5017⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,114967,0x9f26168efad3ba2009f30fb362c2e7a800000000000000000009b167468e71dfe1009b4cc8bf71dff8f000000000000000000091e498180c3eaf8009514a16f3124bf400a94c52a143d8a0300a37912270f226c900a76708b80d0895a00a185aacf0a7887500a549ddf5b2faafb009f3896d47c7803500a1ea31c9996c9e9009b711afa7c2d04d009dc6ca0dab5fc2a00959a00c53a194220093a80649489a1310089a68a0e2d53b7d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,114886,0x9b39be0f0f5f736000000000000000000000000000000000000974a5d6ff5a8c760000000000000000000000000000000000008f76add7c42f45300a552ff84fbe4000009f7e8e71ef257e300a36f48cff05a44c009d8d3ede73542f600a1548f5dd19abfa009b42b3f66ac0f2c009f020ef8a23c9a900977f89619a4dcf90099f43cce8d1035b0091819a9a3ce4b01008fd772f41c3effd00858f36d42253440⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114745,0xa15fad6040486f5009b8a909c2439c43009f7d72a51a134d600999a3b7ece2babc009d61a39784887fd00974c487b02872be009b08efe1226f284009377b6d0c8060990095e8a74dc01aff9008d1b338abc451c3008bb0a537d5220d4008122cebc6f67d24⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115307,0x932f002de1aede500933a41eda3084fc009341c5100d81ba7008f11250a204e4ad008f44633ed8a8a94008f615b3d07b7df50083f5ad0e3570b6d0087c3c1e67757156008933a11c196b889009d66a9b85d9d0d0009790f08cf61b68d009b813d80abe3edb00959b75c4648c49000995e53d41e6b6be009346be9f605525c0095f7ac31f39e3a6008f738fd4522975e00919d3fc51b3ec630089677ab2e6336510085a22ac36385321007742416901848c7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115884,0x8f2875ac7491325008f339834cb7103d00000000000000000008b0f45e08214b0e008b4705d7b7bd7dd00000000000000000007f8447805f509090083c50c10f8d253d00995cee6796c116d009384b878dbb734c00977527a6bc189a300918d83f949b29c50095533528e6d4c21008f3b44c8df9acb30091f067200acdb94008b6bb2e967e322e008dbb8d5298d295300856a70109944fd5007d075d4957c2baf006ddbc9328fce2ce⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115901,0x8b291e1a98efcab00000000000000000000000000000000000087229ee660bd97d0000000000000000000000000000000000007b7f1b049996e1b009551ba175962202008f783391a46a2a000936965b482334fa008d813b0fe7907c50091495d6c227e739008b31fc13cdafd8a008de4017366f3f7300875848c1be3480c0089b1460e4cb2de3008107886219832130071e604a5e64cf9600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116168,0x91461b74fe07474008b6ae5c9a9059a5008f5b73b71ad6ffe00897153a04b94133008d38c91da973bc800871ef54bb6ecfb90089ba7fecc363fc7008320db6ef2b5cc200855ae9bdbc5fd7e0077bd3d060e6a8d60000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117905,0x81b5a642560a13b0081d02f4e7e50ae80081df358d5909e70007d12d42e3568284007d753f14746836b007da5b30052ef3e9006f1313db16ca04d00735060e7c3f8ea70073cc7e458ebfd98008d3320da821601100875395fce076f7e008b4031f9ca4565000854fef6a81e4ead008913021ddb740a90081e9724e49d0fe900855f71bf278fd19007dc44f33834cf59007f7ef5e107f60cd00750aef3db763a1f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120557,0x7d6929d33802a05007d7ea86e0c2c9c5000000000000000000077910a604a324a900792197d6049640c0000000000000000000699e6671192a46e006f5adcf00e0b2b000890ffd01d6c0d52008329d0cef2e12400087148330bbe681600811e331a55ccc0d0083caed013e9e7cf007d8ce20a080b86100811c054c6167fdb00795868852a939af007b4aa4498b2e7b7007113412a6d4349b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122851,0x7928992d58de876000000000000000000000000000000000000735da068b706c2f00000000000000000000000000000000000065ab510646657d90083c8ec52403f246007df026d8dec7b610081c72dc89e88a75007bd210ceba5df42007f700382792d6760079378fe527747dd007bbcaa22426c75e0073f3db218b66dc7007712ad3822e1955006b9eaab353033230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124835,0x7f6fda2502961c000798c94be0bdd439007d67d79707df33700776cb92ca646c56007b1b1dd596bef1a0073d3b318daebaec007747a8559e66ff9006f39c099e10191600718bedbcebf13fe0061fed8d9737329b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 91169829122649431583838915959250644907712096209374136922383810

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
