import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,61,30⟩
def factors := Factors.ofNum 4277 5216 4447

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨54,65538,0xd5d1376a3b733ee000000000000000000000000000000000000d72f0654c58f97f000000000000000000000000000000000000d7615589c5865ee00d90e90a8e9a93bb00d506ee57d3d01a300d969234b869f62900d55f17116dd01ed00d9e18004c54cfc100d5d1b92018a962000db401a7ac2ce49700d730a92c5b2d6c100dba193bfffa5ad600d76d758af19fef100dbbc8ba32ad058800d1da74efaf2860c000000000000000000000000000000000000d723cba417c421f000000000000000000000000000000000000d77be48bfdaba65000000000000000000000000000000000000d7b9d395a1ed70f00d577e747c054b4000d54a07672de976100d5f5b1e0847fc5a00d5b894a7023aa5f00d74e4ebd1d032c900d7241e3ae39d9a500d7bbe6cb469b24700d77df9ea8632a2700d91f9da7d391a6300d7c944572015fe800d91e71849fc2a2300d3020dcbae4bb10⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨153,65538,0xd7a0218888dd7af00d7577c42d06a20000d7c4b2ca084d46d00d772b54248f919200d7d96c99b3825c100d778957b942604400d7cb77caf35875500d75435d299f7ca500d76751f77454b0400d5746513eb58a1d00d3637bc148d0d3c00cf706cb54d9c530⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69037,0xd5ec7b3f9f4e81800d5f324f419f948100d5f7853636f31f300d529df97d4bd6fe00d541ed65a001e6800d54fa20794e532500cf60dff7c67df3100d184d50655dbed000d1f81c0dd63a0f100db863357fba5e9b00d75572b24c792c300db687c7e4a8af4800d736a584ba5526700db35a237318d94b00d5fa806fac3e26300d9d7db442d53c1200d558547b6965d6c00d9106c0bf6ae1a300d31f5486590554c00d3631fe359991db00c970805f00bcf7800d5e97841d16d4d600d5f021f64c1813f00d5f482386911eb100d527987a38a79dd00d53fa64803ec14700d54d5ae9f8cf60400cf565573c00848a00d17f8fc452a117900d1f2d6cbd2ff39d00d91502de1410aa300d7538d778ec740c00d900ae2d473122300d734e4f00911df800d7ba2b9e87edbfd00d5f77d71de5cf2000d75239a2673015d00d5560d5dcd5004b00d58702239456e6b00d31cb1e55767ea100cfd70dcd68d314400c95a3b41174a4d7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨612,76263,0xd3e5f18f561996100d3ece8a76b89c650000000000000000000d1fecd83ef88f3e00d3135d572439ec30000000000000000000cbfe9ad093a310c00cdfd3ff107ec4e300d9fc72c38199d3000d5ad863419e8f6c00d9a6ee828456a9600d55dfe10d51b46500d941e7690dc736400d3f1b5bf3feb85f00d7ac0a2aa0dbb4e00d320792b9979e2400d59d8151f6036ab00cf644e761d5768800cdee5454b8b5de200c5b4c6514dd3b920000000000000000000d3df21ce0af9bd100d3e60ffbffd22e60000000000000000000d1f53a04d8c4f0a00d30e7c37c4adb0c0000000000000000000cbd7a240ebfacc100cde824110c8907800d76b68a37c3c4cf00d5a875a07e8eab100d72f7286b06325100d559a91ebb7905400d5cf45dd898f31d00d3ead70107e68f600d5355cae97d79e600d31b89371a65cfa00d32bba2973faab000cf594159ae7ddca00cb59b94d0c5356300c562047883b4aa6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨487,81482,0xd192a9a74837986000000000000000000000000000000000000cf813f2d0634ab2000000000000000000000000000000000000c9aa42b95ebfb1700d7fb95161ea12f400d3a26f9645b535f00d789c8eeee38e5300d33c9f3e6c7fbe800d7135cf9ff41fb900d197dfc77dabf8100d54981c36a95c2600cf9c928c5bd8aa200d3105a7a5cd931300cb7c748662ff76500cb29c3f13c3010400c1b1564ebd89073000000000000000000000000000000000000d18844ce69bb568000000000000000000000000000000000000cf737f4d3a1db86000000000000000000000000000000000000c979bad75412b1f00d56c7034e4d74d800d39a03a0d04fa2500d51c01e8656f07100d335b0d9da44fe400d38e8a9d55c645700d18d6b6cd8e1a0700d1df8a2e1a8c05b00cf8e8388ddabc9300cf8e7dd3265aadb00cb616ff683eb31d00c7a4a591b29acfc00c15c280cf37592c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨436,85713,0xd331ced2f81b5e900d14c4c5abaa44b500d1c3e8d81df338200cfd87250d5bb19c00d127e249b5391bf00cf158788ecd8aaa00cf44a608196004f00cbe4d951e8556d600cbd10c29890c70e00c72b8568e84c92600c3d9301ed9f23ae00bd1fa1a2a054348⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨301,89547,0xcb44e86fa7956ce00cb4eba8740d5b6600cb552db650b9c3900c7a3d68576b810800c7e8660c1de66c500c907bb556cf865478bfd57450e8fcfc100c31833fb4f869c700c374ec04501a4ab00d329a5a98d9941700cdd8b8fe233869c00d19f4a4090c23c000cd3e39dc5d75fb300cff801e726b3cd400cb5992a7149ae5d00cdf012fa66fdfa300c9142059e3fa9d000cb27d0131ffe7c700c3adaaaafc662a600c1fbeec99abe8bc00b9a147a82560d9d00cb45b51a680da6000cb4f8732014defa00cb55fa611131fca00c7a5527fa92105800c7e9e206504f61500c9087952862cdfc78bfde5e9ee292e4300c319aa5ce2a42a100c3766265e337d8500d18015f0633482f00cdd9b496d0ba36100d10d969eb03dda500cd3ee5b9e1fd11300cf48e27f3d6501700cb5a5f51d5131f000cd470de342cdafc00c914de56fd2f17700c98f59e0c08ea9e00c3af210c8f83b8000c153212d26ebd4b00b9a57c825517db2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨413,92393,0xc7895860fdf77c600c7949aed02afe360000000000000000000c5071997f03e59500c52ecbfd3e975c50000000000000000000bd8c14e9927de9e00bf81245e7d6a4ce00cf8051ded2a66b900cb2d54a526ee6c000cf03eb7d1c5f5a700c988d8f1f8528fe00cd31dcfc38b495600c79c70e3e234fa600cb29c8998a70c4e00c5493e4ce795b1600c7807bae08c7a2900c10f49a713fadad00bf60c875cce0b5500b714d679ecd89430000000000000000000c78b0911bb1d1b500c79650595fc5f4f0000000000000000000c50842d8c0f630c00c530047951bde350000000000000000000bd8a233087450d000bf82375d20333e500cdf106b3313775400cb2e97bcc0522ae00cd523d6a5ab231900c98a7c19470d18e00cb8fd2c241a272d00c79e2989b8154a800c9885f3d7a9a8a800c54a80734f4809600c700a2ee8d493a300c10ff66fe4de31f00bdda732ac4fde8200b7076f3af82b53e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨461,93618,0xc3e3640a5581e67000000000000000000000000000000000000c15e6d23fb5b092000000000000000000000000000000000000bb51dcd7db8c9af00cbd678b6790592b00c76ee12c8b81aed00cb3a99d9e9c6f6200c5d957088b6451e00c96f70a10a8b4eb00c3ee0f9228c26cf00c7668dd9d24adb600c1884fb7a08875d00c3d71ec80300c0100bd252606ebb3f9300bbb1e309c85cb7900b33cd5feff1f3bd000000000000000000000000000000000000c3ef861ec7aa81d000000000000000000000000000000000000c168e274d1c0f3a000000000000000000000000000000000000bb6445631d43cc200cf0b659bb5c8aae00c77765dea28aef400cd659ce2b4bd29f00c5e455a437f1ee800cba1ad070efc5a400c3fa3a590fa246a00c997933e9a0b17900c192df173a9b1d300c70bc3feadb4ed300bd2f6a5eb93c11f00bded35141ec164c00b3367d01dac9ba3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨974,94073,0xcb418234646ab2e00c3cb93341d7495100c9abc9336c366ef00c32755f9027145900c7efee935172f3f00c13292ec2a81c1a00c5dc0187cc844e000bdd88fbb9e1eb6000c32a12bfd6771b700b93638724f1b3e100bb12d21aa6c60fe00af6ecd6e377b36a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨591,99847,0xbd82d943056841500bd8f332410ebfca00bd974fc5cae143700b9d641f69072bc900bb0f8efb09d17f300bb2450cec1b983f00b33c44a581cfe1300b54207753b94f0c00b5a64dbb403c9fa00c70182aaa4dcecf00c1607ee158ec2ad00c54269d7f15a16500bfa92573c10187800c35e8890aca8bd800bd9cd6916395f7800c1399453e245c6300bb317cc58ffb2e500bd694ce4f2dd13f00b5e3ac2708e683400b56bc23603d416c00ad0fb9f4d0e1625⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨316,100975,0xb9db0fc3dc1b02500b9e8b81f96a4c180000000000000000000b732a99fa8897af00b75dd07751aad910000000000000000000afeb1be2688d0c100b1beac7d56c4a2100c33ead78708454900bdac0a3eadc11d500c18b4f4d51fa68300bd002e44874145e00bface9c6d474b2a00b9f23b1f3de41b700bd87268238b80d100b77a882e485f20700b9e9d307cba02f800b336421e57ced0700b1dfe4635abafda00a947edbf454784e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,101132,0xb72d28a12297c2b000000000000000000000000000000000000b3a43d0778690db000000000000000000000000000000000000ad9a8a0553d007300bf88ea4dd6a995e00bb05b3cd5e8371400bde797a89e48b7c00b939e61bb594cf300bd09e804ec585b000b7339d1a1e5d97500b9e9ea828574ee500b3d2d1ef0ba6f2900b7359186ee4296100af55df90b0f28fe00af201ead1ba8c4e00a56b302da8a62c8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨453,101352,0xbbebcf446e9ddc500b74459590b2d49a00bb30420ba6377d000b583b4c0860fa4300b949d0ef925ab7400b37848583b9703500b72a2502add6fb700b110be330462b2a00b36439e43c59a6f00ab4ee0ffd6bddf800ab4354d46727d6400a1645e791a4d9bc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,102479,0xafa34ca709b011700afb09d553727ede00afb95c0e80ac91900abefed48df3347e00ad1e87ef6a3538300ad34819a513b0ce78a5348b47c4dadc700a744bcf4b2d8cef00a7ac66f983d3cb900b93502de92bb5b100b39155e1ac7ed6d00b7790cf43949c2400b1d7f0bc8da4a8d00b58fd8f443bc63a00afbf5148bf2d5d400b35cd3519fbcce500ad427373213900400af862a8ef0075f300a7ebd8768a419f800a77862a355c5a9f009f03484962e0232⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,103401,0xad00d7d54511a3600ad083b2461139b40000000000000000000a9427993f52c70600a97014eb648eb450000000000000000000a1fca8c0ba44d9500a3c669cc593ab9d00b57a46dc7a6344200afe5d5b17bb232600b3ca3dff9a94cd800af1bece542909fd00b1e5501e2176f9f00ad0d6038b31007600afaf702f4ba27b700a98e6f83c6b6c5400ad065cd1a538d6800a53c4baaa0fba3100a3fbbd0e2db3390009b4dd09ec2e8c04⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨344,103508,0xa9450bed2ee17d0000000000000000000000000000000000000a5ba21fd7f1cf760000000000000000000000000000000000009fad67bbfdb1a1c00b1d0c7fa3c3bb0c00ad285040f703aa400b119be7ebbf5c0c00ab5b27f7cc1cbb900af2c0b08f64523c00a94c0725d33439c00ad0daaf28ff2a0f00a5eb480ec0b00e000a94c393b2be853300a15f8c9748c10d200a135e50b10f1ec3009779def839edd03⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨410,103672,0xaf2232a966da33000a96ebdc4627e23d00ad5f0ddb75cfad100a7ac8fd458830a600ab74036b489f90e00a5969b81059f59700a948d7ea9c603f200a3206ef385053ef00a5814740ac56f92009d61fab20d192bf009d63e549808cc5d00938240fdc87b6e1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,104689,0xa1c8c023f6cb0aa00a1d7238749e730c00a1e096ac1ef8039009f0b552a9a36f73009f341e73f741e5b009f4b5bc1714321078975726e0b40380400995f8bc93c5f32c0099cd1f71e8ac81600ab6ccf9deb0f8f700a5c6b6a327ea5b000a9b3efea849c36100a505ded64ae59dc00a7c5232b1d55eee00a1e706d1a15933e00a5846ca36038e51009f5a1af842243d500a1aed3db3043a66009b0817a5966e9e90099b14797d4ca99a009124717bbb98e8a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨250,105415,0x9f1b3bdeab3df44009f23426ec7b07b700000000000000000009b61bcd0e2e3ba9009b92609448c8eee000000000000000000095203960a3958640095f71d86190de1700a7c03f6b9b6a34b00a314c65da62115000a70a837c5dafb5000a13db189dc13f5900a5158a154784884009f28d90945dcfc900a1e6b787c12e210009bb2bcae16b9499009f263950cab8b5f00975a8248c190e37009729d88807df65d008d8063b962ce857⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨310,105316,0x9b6b8eb3755914c00000000000000000000000000000000000097ecb3f9354b0d000000000000000000000000000000000000091ee2598fbfc16400a515907317b1b39009f54d5d4c46a8ea00a34b02e3ae58515009d890501665ba5300a15b752d0f04ac1009b733536d8945a9009f34ce1d0fb5ae0009910cf4fbaab3df009b7b1d6a547d35c00938b77dca0c85fc0093744b7b9420aed0089bc2a2ec767530⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105316,0xa15e34dfde33377009baad57aaeb5e05009fa165c10d39d460099ebc240d0a0b57009db4cd9ebc027ea0097cdc036dec7467009b7ebde8c306aa1009546abe57167c7d0097c0bb439794264008f9b075a174f5b2008fb1680d222a6180085af8dfdeb13bca⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105904,0x93fc82a09e025d30095061398e15cd3300950b4bd20de04720091271552ceb453f009153a32f98f6eb600916cd327daa907c00890497c2c34b032008b6f1d574369bfd008be5c3c143747fa009daa0954d51b5ba0099029d3f4eff0d6009bf68a83c8636200097261acbfc3e361009b02369ed2c9c9200950ec0b59fb1b250097b600476e877c800917ca76423e88fb0093dfc384f430d65008d18824b31b8679008b3062cde85eeb0007df222c5a942a20⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106497,0x9121501b087f98200912a07038b2594c00000000000000000008d556e3d1a48874008d8a4bad4bf2e73000000000000000000083c9c41c347f11300877ffbf1632c31e0099e4822c446a10000952510716bd721100991c4af2fdc1a7800934bc6c747561aa0097235db61e5421a00913001cc96171ca0093f30e4a3d5dcf4008dacf1d0e23893c00911c95ed6b6da830089262df52ab676a00836888810800c7500773a9eae8932d93⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106748,0x8d49bc7f0b42959000000000000000000000000000000000000898f86c4d0eb0860000000000000000000000000000000000007fcc3fe96946193009710b962f4ac61b009149930a49d615000953f0dbd8c1bdf2008f73d2340d30919009345355e81400d8008d5186404daa9d200911287ea58d6ea60089c672c8322f011008d28cd76688cf1f0083c10b6a9c38c54007b2ef4320c9395200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107652,0x932de570ce13155008d6b8a5d18a7ffc00915ce041f8a29af008b93c956f960e68008f5ab5f71428a8b008960b2a5b372f09008d140aa0012e8bd0085a29a257e958c10087f6b599f8dc127007d0b726aa5720910000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110152,0x8527347868277c9008537831bc58e0c3008540becd593870d007fab0e66998aa6b00811cd700c69ba0800813ff2ad4d03cc400734a77f67e461440077941d0bd03de6f0079149c3b29a7f9b008f3e6868bf465d000897bb773e582c73008d64b6f1fa5047a008795ca98ee41279008b4e28573340e5a0085470960035b0d40087d9dbe37f1eafd00815620a807349a800832fa49df74974b007940af944d2ae100000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113533,0x81035dc0288a8a400811142be4ea7b8800000000000000000007b55eb7d8c2003e007bd9687a60a5eb500000000000000000006df1d88eb18433b0073a0b58c97f8d59008b33fa3b628ce3400856a8a2fad40c2600894d80584a555d8008374bc65bdcd27700872a8cc2db4720500811a782fb571572008395b45c434d158007d152eb71482860007f183cfc17c741c00754aae6588a75be0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116239,0x7bc458aa5355111000000000000000000000000000000000000774349d0dd8109d0000000000000000000000000000000000006b00ae7c4173e8d0087159f29bdba7190081437744b0b06550085254a77d643715007f43b3b092eaa0d0081fdf443cf7a81c007bd89d07f7a6a87007f52c387196dbdf0077b498e3276a1f20079ef99f27728a5f006ff22a8f9ebd19b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118225,0x81dcc308390dd42007d13ad51967e668007fee70be03b0e25007b0e2ff5e791310007da2fc5e9fba6f100777c3df47bcda67007b0bd5ab2b0c99a007330bd6de902ac1007575fd56cde251f006732db6070a08b30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1719704816066044074071918608176634061090656937568687073052208784

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
