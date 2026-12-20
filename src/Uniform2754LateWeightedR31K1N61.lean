import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,31⟩
def factors := Factors.ofNum 4277 5216 4447

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨54,65538,0xd5d07906c5e548d00d5d1376a3a516260000000000000000000d72c7248bfd44c300d72f0654c4cb0550000000000000000000d74d85b447b591c00d7615589c47bd4e00d90e90a8e90c58400d506ee57d33288f00d969234b85cabd200d55f17116cfa78f00d9e18004c42c5f600d5d1b920178785800db401a7ac20a71600d730a92c5a68d9700dba193bffe9bf8900d76d758af09565000dbbc8ba32967f6800d1da74efa3dde8a0000000000000000000d723526ac3eabe500d723cba4170b9290000000000000000000d7789c04ae5f23e00d77be48bfcb153a0000000000000000000d7a098ebc3b58be00d7b9d395a09a05400d577e747bf7ab0f00d54a07672d20cf200d5f5b1e0835858c00d5b894a7012a94e00d74e4ebd1c3ab4000d7241e3ae2e50af00d7bbe6cb458b13400d77df9ea85384fc00d91f9da7d2d916d00d7c944571ec292d00d91e71849ec84f800d3020dcba71b468⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨69,65538,0xd731771cabd46b4000000000000000000000000000000000000d71138a31e7fff9000000000000000000000000000000000000d50a25d2d298c2c00db2f85e64cf7f8b00d71700f9b132f5f00db49e373316ffcf00d72d47441a1529e00db58a748a5a2f9900d7326abb775357400db4df6f7b41b56400d7158154045a05e00db065b0347af89e00d534c2a5d71c69b00d7199863c439f6d00cf4665f400f0613000000000000000000000000000000000000d77f22a18c8c7b6000000000000000000000000000000000000d75643e7131c44c000000000000000000000000000000000000d549fb8aa47992500d7aac496199aa9a00d75e3775f9d20b200d7d07738711cc8400d77a1733695985e00d7e60206b67d54800d78058ddc3b01bf00d7d8101e726d55100d75bb87857cfe8c00d772306b67f88bb00d5803f3f5c3938f00d379fbebdcc4ddb00cf8b57e8b9d3f9d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨182,68985,0xd7c1ba5778f672c00d75e7999e57879200d7a1d1849f7188f00d73fcde0d94972700d769c080787f3ec00d70637fd7e732c200d717c525babe02000d56863f3f37dc1400d54a2c15efa616a00d31ffa2d9954def00cfdcd6a23cc2bfe00cb443e8cd2e7274⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨338,76118,0xd3f308504161ee300d3fc4fb55cb440300d50133e6635013500d1f8afe361486b200d315d3026b1f64600d32457c359bfeb600cbaebe4ac6db78400cf0feee0c67a01100cf691419ad6df6d00db083b6eb0948d100d5beb397895c73100d9b822b8582ff5c00d56c64789dfb84100d94f1ad1f2f7e0f00d503475702aa30800d7bcdc1c453699c00d32d8e481ba970600d5af4ed93f93cc000cf9fa2e0d60dc5300cf66466c578936e00c5e1bf53396f60800d3efea7ce91b51300d3f931e2046da3400d3ff49f96e5989c00d1f49beff102c1900d313c908b2fc8fa00d3224dc9a19d16b00cb9f36a9b3c069300cf0c0cf881b33d400cf65323168a733000d779abf26ccfd0900d5bc39d8d399dfe00d73bc38a2f2628a00d56a57579b2212700d5e24c1a9a3bc3e00d501b86d5686e2000d541a74f5c1c8a300d32b844e63869ba00d339221da13f13400cf9bc0f8914701700cbe6a4fada2c6d400c5c95ed020703a5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨482,81191,0xd1a5fa2388438cd00d1ad845d0d586bb0000000000000000000cf8bb47bca162e400cfb0eedde9dfc6d0000000000000000000c959a5c795cd0bf00cb6858deb174f3500d9095b3090645b800d3b5f81bcbeffc100d79d7ded4be324100d34d2b55c123c8800d723bde54ad7f4500d1b2bb4dae3324c00d5646f90e83289900cfc97d9142f3a5300d337d400863f4db00cd00184688599a600cb54c244e7f0a7b00c32889484390c9a0000000000000000000d19ff8d3b5cadc200d1a779d3ac818890000000000000000000cf83fe332f0a6df00cfa90ebc784e39a0000000000000000000c93db2475351ad300cb592cfaa2d6d2f00d57cf8a868f4a6b00d3b0cf53fc8f29500d52a1be4acc084400d34909d7dd2525000d3a5ef3b682c6f100d1acaa7b63cb15500d302fe271572cd100cfc182e1d5c6ed900cfc72bbf05c3a2400cbf0494cbc8487600c7e10a4a9bc7a3400c1ee575d6f9762e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨478,84752,0xcf41fdf054b55ab000000000000000000000000000000000000cd2079711df3de4000000000000000000000000000000000000c7295b8b43d35d800d5c68256808830000d171090250782e100d552875e559335000d10b89d929629f300d3c3d014e8e6b4700cf46d04aaffe63800d30109893b0c5af00cd37e759730cccb00cf91f57b467086500c90ec1e04f0786500c7a24ba8547f14600bf2f79fbee68985000000000000000000000000000000000000cf39af6d7dbcbb2000000000000000000000000000000000000cd161eeea75874c000000000000000000000000000000000000c70780d70be891000d3473b3fe43f4a700d169a4f0b31698a00d1e9caf5b4025f800d105b5219e37f7b00d147f2953b28f6f00cf3e73d69d60c7f00cf7740d402e5f5300cd2d4b993ec059d00cd2740aa62b659a00c7f7ad330aee9ec00c5291fde63cb25c00bdea3f270022b1c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨442,87806,0xcff54ebf2253a2d00cf0d6c595ed169900cf6957608082eae00cd7526b2e51cf6d00cdcbc44412b03fd00cba83eb35e690c100cbe91696c91895c00c964bdab6fc98bc00c952b770631bbbb00c3a688fceb338ff00c151a87b45a630e00b992316713bf229⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨302,90896,0xc7e23ebf9c4597d00c7f141e9567b74500c7fb1dfdb2c51a900c5304bfd9f7fc1f00c562be0208d045200c57f7c3d20de1b778bd4f8b0944ffdca00bf8d4105ce09f1c00c10806bfda9998a00cfce35449d6d93800cb6cd1d13ca8b7200cf3d7c202c284b600c9e322deb4655cf00cd7a58a39675c1c00c900ead09321c6300cb6d07393f4a5c500c591b9821a7f65600c7a91447f15b2e700c1300d237373dba00bf68b9fc41285df00b7265a9e903509200c7e36f8ea32861900c7f272b85d5e3df00c7fc4eccb9a7e4400c53160cca00b1cb00c563d2d1095b9ff00c580910c216976478bd55d30625106b300bf8f5105ef5c39f00c1090ebfeb42bcb00cf2a888d065213500cb6d93ebb7dffda00cd9cae7509fabcc00c9e427b135ff51100cbee5eb95c07dbc00c901833816932af00c9e1f9eba90dc9800c592ce511b0ac0300c71f82021cccf0f00c1311523841cffb00bde28f61609b9f400b7294ad1ca53771⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨371,93271,0xc51f4c5d5ea211300c527bcde153ca370000000000000000000c179ccfe3f75f0300c1b3d8e48c7e70c0000000000000000000bb25938b5d14c6500bd11a7e5ae8ac8000cd2101a7e436eee00c7c36f11a91583300cb8316a14be8d4000c7233095291dec400c9c234b4369908800c52d9cfc2a0754b00c7b0ade9ac9008600c1da87bb8be767600c512fcfff44b67000bd80e32c89f503700bd043081453cdb100b396f912c719a540000000000000000000c5265d511783b8100c52ed158093833c0000000000000000000c1862d57342aedc00c1c04f6ea023bea0000000000000000000bb3760a0cea184900bd1eac76929828800cf4884e1d86a71c00c7cd1d7ee85472500cdb802b95949a9100c7297fc0d1565f600cbffc1e8da0ff4600c534b3dccd135da00c9ebd5b09f27b9900c1e70c5aa8a85ed00c7389596f2b1b6200bd8e1981a1c3bc100bf27c322f1b42cf00b393872d3b10da1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨815,94198,0xc15d75ed3ee0c58000000000000000000000000000000000000bdf527f806de305000000000000000000000000000000000000b7ee37114c58fb200c95aa92652c114200c50da204288bcb600c7cc9cb8c522e5f00c35974f7760b08800c70ae73435567f700c16556eab095ed500c50244fa54e26db00bf1906765b81bb400c1506eb0b7e17b300b9a1eb975bf32be00b93a7740b82f2fa00afa27f57c9ef59f000000000000000000000000000000000000c16f4eaaa5bc2d6000000000000000000000000000000000000bf0bc0e5d7ecfc0000000000000000000000000000000000000b91d1786850c6cb00cb8a0e4690117a200c519263d586107200cb05cb13040b55e00c368e352799b9ff00c92f64d058a152e00c1774d8e70e800c00c72594688e7d62b00bf2a8bef28533e300c37e6dd2e1054f000b9ce3a56dbef88200bb65758e915da3100b110942599a37fe⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨909,94459,0xc7d37cf46e1765600c1558f6ce21cb5000c735b1bef9b95f600bfb6613201cb09b00c565420bd2b2d2400bdc72ec9b3a33d100c3552ef99a1adb200bb615911475061d00bfa9a245730eaa200b5e7dc43f74b98500b77a1ff0c35372800ad1f69a2b16760b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨528,99893,0xbb2268ead50df0800bb2b9433db5383b00bb3199d516eaa9000b766dbc6b226c5500b79d566aa733dc300b7bc6105a6c437478aff0573d3fc719e00b1f51a9e0b5359f00b34966296ac57de00c3818c8d886fff500bf0701ab097e72200c1e2dba49096e1900bd3d824173301dc00c10727343b4365800bb35b4226b4409500bdda4768aab459200b7d013a727b535900bb16f8eeaa2fc4800b379a775ba74d6900b31f0fe4945f62900a9a437cfb0fa5c6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨317,100798,0xb768e6fa51fc09100b7731da95c4c8ed0000000000000000000b3d8d549ac4e67200b50cf8ea14750d80000000000000000000ad7cf755039c99500af5ab8728ed2b8b00bfdf7badbafcbb400bb41ba2f4298c0500bf2a2483826b19c00b9825a2f7caa4ac00bd4509dc0c839c100b77a3a56c47003d00bb2ad626b064a0c00b522a11b1927ee200b77b5035f95c24100afe2e9c207abc1c00af73be985902feb00a5ff7841c973f2b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨371,100878,0xb3cde64c106bfa1000000000000000000000000000000000000b14541a4e2f293f000000000000000000000000000000000000ab3e6f5376ce24500bd2a908f9f7087300b78d7acfdc34e4600bb73a1680f554c900b5de750b91aa9df00b9972f85797883100b3d7a492011479c00b7795f3fd0f11de00b168a835455060b00b3e05870fd56e1100ad094f931ed48da00abc09a50274224c00a31a0fe2de997ab⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨453,101143,0xb979442f4c5415300b3f13eaf817c1f500b7d3dd1d64be33400b329f564d826f8c00b5fcb94b0b4cec600b12247ffc11534900b3cd6fd06bd32a200ada6a00a2d4e0f200b11469959dd524a00a903ae15f44806a00a7f657cee315c7c009f1473932dba5b9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,102364,0xad44a06adcf524800ad4ee606b0c11cc00ad55a513f24d2d000a9806827a7d8f9400a9bc2b2e82ae1b100a9de385bc14340c78a1de00ee32803ef00a3f76c250db9a2e00a54c18d5a58bb8b00b5dd644d87458d700b135a96bd3c1e2f00b5239a6703fc19a00af6ca1782d8aa5d00b335b643f18f9b500ad5a3db4ec1ceeb00b10e9717b738b5800a9f3d3f7584345c00ad2ee047d4a7ebb00a57d4b355221d4f00a524070a090c06b009b9179e85b4ebe6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,103374,0xa98e31c760a3f1700a9999eba85425580000000000000000000a5f3f19fe27321600a71d5053ba46dac00000000000000000009f897144cb8ff4e00a15fe7f3736716d00b32569ba592faf300ad78479287f640900b163878cdade84800abb7efa75ac9d7100af78aa47a3faf1c00a9a193842c9c48a00ad4ee9e9f72a18c00a734d5e639b482800a997434b8cf760d00a1ea0da4781ecb200a189225b6c9d888009901adef51a6aa8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨346,103543,0xa5f7fa2717863af000000000000000000000000000000000000a3567c495cdcdcb0000000000000000000000000000000000009d4b6d5c2f6f67700af6938db561d75300a9cbc3b2aa3aeb700adb5c4e9bdb7b2000a90d3a013b4937500abd2059aff6407900a701650af514a8c00a9a29d4e7fd6a3d00a37c937651accd600a7019f3ab3c2825009f0fcd190318976009dde233055143ae0095226323bf034be⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨418,103750,0xabc3325bb9cd78a00a71c877757b152b00ab10aee36fe4eaf00a54c363cfa91a9000a920b1f47cb1d9600a33add80fc197e300a5fdc6fc6ec4635009fbdf8993a794d800a32a051cf08949f009b10401ae2aeb13009b108cf1a6c241d0091253e5c9d99acb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,104808,0x9f607ecc7d06b49009f6ba31c1c6cce7009f72f46d1564fa2009b9ae5a16587b3e009bd9f5c7a01b0ee009bfde47eee5fa3878950348a8b17183300970be39198b89510097602a7dd7c348b00a91b366f220c49000a360280dff62a6a00a751fd59bf9174700a1950f8338831f000a55ec2d8c21b5c4009f77f0b4367161300a32c0070bb6430e009d0a58d5e8f148e009f4b50acd663403009793be861ee9970009746ab708ac8ec8008db3b1a129c91e6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,105588,0x9bb343dc434ff39009bbfaac02b80e1e0000000000000000000990e32d971f9c41009933b414d58a6cc000000000000000000091b0951af2b5e8700937bcba3899122000a55b342e8735bca009fab88b2373f5c400a39c191920bd3e7009de9c1ab7ca928500a1ac1fbc0b9de63009bc84d8d031b128009f762dd37c62e5200994ca8824d469cf009bc1daf26aeff80009506b0fdfdb2d890093bcfa5cc0f0bc1008b1b82a15ae73a1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨320,105544,0x9915db8252378630000000000000000000000000000000000009575f0e7e98f0a50000000000000000000000000000000000008f6f72f56390e9300a1ac7eb69502e9a009d063864451d5c7009ffdbfcaa9d4512009b2d917880d7815009f0ab28839b8a3a00991bbfe0687a365009bd80bd8cce534800959e9d0bbb577de00991fb2f40ec221a0091285996bdf5cde0091121dcdd2f8a83008743d830bd6526c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105602,0x9f0d15eb590d309009946bb8b1d2c335009d3fbab8930a8e00097772ec423f2ce1009b4d44729cb72c100955e95eaae8ffb40099226b46f4da7f80091ec156bc27749f009551427efedd36a008d2f963e55cd6eb008d3bb0ca52d4e5d008333d1698409007⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106247,0x9190b931c0b65b500919c99ac496b6240091a486bc4faad65008dda4781a313397008f0eb2668346828008f21aadef04473b00872474692bc97620089412454540c056008998c6f38475cc6009b4f7c1f9284c060095965c88aa2aaed00998b37e3526e2080093cd97ceb39d1d7009796149633d6dd80091a9c671c3b0b2b0095590de81d340d5008f2d96ed27db21300917f598da4c7d8a0089d05c01cc979d400895bc309a6109ab007fca3f6ead8a74c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106468,0x8ddfec5737604c2008ded7bc56815fce00000000000000000008b27e7aba62aefc008b50db74a7d31100000000000000000000836a33b93df67f600858a75989a48ed400978c232122d60560091dea01ebc6dacb0095d1af89c96145c00910f9a7563f7c740093dfee7c8c2cbc8008df6c7c2edc98330091a04181b4f96bf008b6baaf03ae3f9f008deed4de49da2980087153b661a80c23008539880ebb765d00077bce860c9cbaac⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106261,0x8b1a13b0b149495000000000000000000000000000000000000876a767347f26440000000000000000000000000000000000007f901887321f0830093c518d977fdc5e008f119e19d3e70d600930ae9c72639fc6008d37748f86c4c1c009113d3cc3fa008f008b205b416356bcc008dde56f47477ac60087968393f365ac0008b139afa37f985e0081e0ce26eb3157c007d4bae1a81e858600712f808d3cba989⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106636,0x9101f1346058098008b370dbaddcae7d008f2dc12847063f300895ea95033c1d23008d3245a8f0cb0f200873b7a811a2c0db0089faad0e5a60618008390fa07fa019470085fa363dffc8250007bd65dc09c264ab0075253108473bad900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108628,0x831aaa379448d560083294050f785e4a00833182934983fbf007dd624de88384f4007f2f619151add7d007f5102cfa5099990073229a2141b37080077635cd875672c30077e67b667984050008d1b4366757ea42008752f1d1fd1d6c0008b42f7cbeb96b590085720157a8adb1c008937d675ca815c10083372330467dab90085d490d1e6071fe007f6641b764898c200816c122c0e3808d007919ffddb90a4a80000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111379,0x7f0d68b8e2069dc007f1a52b736cc21c000000000000000000079b46f28302ec40007b1bbf0dbbefa3500000000000000000006db5c9a0117823d00736e705b31a0d00008920e5c4a84c30700835607ea03433000087406d16120f83b00816a05f81df8cb900852ae01217f391e007f22e41eeee3db90081b619eabeef551007b4422263c6b126007d7218341013ffa007522c9ff397202b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113320,0x7b01c368aa2514c00000000000000000000000000000000000075ca18e442cc54f00000000000000000000000000000000000069c36ed23160cae008516c81f022906e007f479c50b076d0700832fe46cd0d521d007d547f9fc3ca13100811659d107d5736007b0baf94f6d3077007d94223c4072dbf0077200b3694697db007961b52c98cbf41006fb611bc7bfa6bc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114620,0x810415fd34f6a62007b30217ba59876d007f17f04209adecd007937982a3ef35d6007bf740ec7a9478c0075dc787c0fa950400796086d4891fec90071c8207246a32c6007518d5bbd34a70e00670dd6bda09b7640000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 142304571045622905056734283494713164278042594006949018690105312

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
