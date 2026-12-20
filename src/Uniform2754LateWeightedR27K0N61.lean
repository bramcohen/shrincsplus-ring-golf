import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,61,27⟩
def factors := Factors.ofNum 4277 5216 4447

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨54,65538,0xd5d07907bcd716b00d5d1376b31433040000000000000000000d72c7249674c24500d72f06556c42dd70000000000000000000d74d85b52ac8e2500d761558aa78f25600d90e90a96eb528200d506ee58596f6dd00d969234c3af427f00d55f171222fe5a900d9e18005ba0dafd00d5d1b9210e7953700db401a7b68e355a00d730a92d01e0b1900dba193c0e0f99ff00d76d758bd3a8b5800dbbc8ba45c6e58000d1da74f9425fb7c0000000000000000000d723526b6126b4600d723cba4b44788b0000000000000000000d7789c0583a1c1200d77be48cd1f3f0e0000000000000000000d7a098ece4e024600d7b9d396c1c49dc00d577e748793654200d54a0767d8125a800d5f5b1e17f0799700d5b894a7e8f386400d74e4ebdc704a9400d7241e3b802101100d7bbe6cc2d5404a00d77df9eb5a7aed000d91f9da870150cf00d7c944583fed2b500d91e7185740aecb00d3020dd1c707ed6⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨69,65538,0xd731771f22fa608000000000000000000000000000000000000d71138a5b7eeef9000000000000000000000000000000000000d50a25d7b1225c900db2f85e8688e58000d71700fbaf5829a00db49e3759252a9c00d72d4746581bd4700db58a74b4a34f8e00d7326abdeef5cc200db4df6fa8dd793100d71581569fea37f00db065b062a2490200d534c2aacb0d26900d719986d1c9441c00cf466606505ee1b000000000000000000000000000000000000d77f22a4ac2b6f7000000000000000000000000000000000000d75643ea5db0781000000000000000000000000000000000000d549fb90cc9ad6600d7aac4990f7016800d75e377880775b400d7d0773bc8a848700d77a173640d466e00d7e6020a6de8ed900d78058e0e3ed9a800d7d81022760204e00d75bb87ba51a76300d772306f78abbcd00d5803f459f9bd3900d379fbf8ca4fb9400cf8b57ffa198a44⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,68985,0xd7c1ba66de85c9100d75e79a50019cf900d7a1d1938a6fdf300d73fcdeb7f4c08600d769c08e47c1eaf00d706380721e1e2c00d717c5319aa733300d5686403d275dc900d54a2c2798c6c5400d31ffa4261e1c6e00cfdcd6e6f506ea400cb443eeb2f086b6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨338,76118,0xd3f308899f6e3a900d3fc4fef12109a300d50134035aaa58a00d1f8b031c16369900d315d32aba709cc00d32457ec4cbf12300cbaebf55ebe86fa00cf0fef2f6a4e1c200cf69146ec045ab200db083b86b850f5000d5beb3c17e7119600d9b822e29417f5800d56c649cea1f9ec00d94f1af4f4a712a00d50347740d8d37a00d7bcdc516a1410f00d32d8e7176860dc00d5af4f1cf8e103700cf9fa339d8e1f8600cf6647343e391fd00c5e1bf9e768b0f900d3efeab2e61df1000d3f9321858c050b00d3ff4a2ffc0467b00d1f49c39d9ee88900d313c92ec6b62c400d3224df05904a1b00cb9f37a36e3df1200cf0c0d42cae37c800cf65328220db0b900d779ac14b0d33d900d5bc3a001fa634300d73bc3a8617684200d56a5779b103a3600d5e24c4cd27bf2900d501b888b0e512e00d541a775aa4dc4400d32b847582cb9d300d339224ebc94a7500cf9bc14d397758d00cbe6a61b1d97bf600c5c95f1445772ae⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨482,81191,0xd1a5fa9a61dc58a00d1ad84d4a1674f20000000000000000000cf8bb51011b711700cfb0ef76156773c0000000000000000000c959a776af9dd8700cb6859d5f4662cf00d9095b6b3703fc200d3b5f87fbd0b64900d79d7e4e43f80ba00d34d2ba6e5e64f500d723be30495880800d1b2bbc5c2061e600d5646ff9be3b3eb00cfc97e2bf0f913400d337d4753fa797b00cd0018cd347ae1400cb54c3cdeef439400c32889af0bc8b4c0000000000000000000d19ff940624bfc700d1a77a4109783f80000000000000000000cf83feb9fb45ae000cfa90f46fa9d1c00000000000000000000c93db3c20b7870b00cb592dd65d9f0ab00d57cf8fc610bbb800d3b0cfaf5fba87000d52a1c2a4fe7ed000d3490a22222248a00d3a5efa77cab4e600d1acaae939b56e200d302fe730c5a18900cfc1836ebd7f65800cfc72c69ba78ce700cbf04a3dba7f72200c7e10ca9a2806ca00c1ee5bcbfc12f0b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨478,84752,0xcf41fee64c78add000000000000000000000000000000000000cd207a91b1eb1a1000000000000000000000000000000000000c7295ee1a80b01400d5c68368b6e590500d17109e885807bd00d55288367cde1ad00d10b8a8ad098eae00d3c3d150cad0a5700cf46d141bc77aa600d3010a56ee5ab9e00cd37e87f3215b1700cf91f71dbd16f9c00c90ec3b1b5e162300c7a250ffd57928900bf2f7ae9f25d18d000000000000000000000000000000000000cf39b049e794b68000000000000000000000000000000000000cd161ff1e3a0d6a000000000000000000000000000000000000c70783f930dfae700d3473c04cb0360d00d169a5bf238b01200d1e9cc2d481ec0600d105b5c0e86ac2d00d147f379dbcda3500cf3e74b4056ca8500cf7741ffda01ed100cd2d4ca13ddc75a00cd2741df2b2be9600c7f7b09b261790e00c529240df51364400bdea4caac0fcd03⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨442,87806,0xcff551b9866916900cf0d6ddeb77771c00cf6959a89b6a11500cd7528f7d11b57b00cdcbc77c8311d1d00cba841b908b324e00cbe91a9dd9e36ee00c964c1170a2ff1500c952bb50dce1c1700c3a693493586baa00c151aa3bde9b44900b9924ddb5fec8f3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨302,90895,0xc7e247f93c9d98700c7f14b3e5753fe400c7fb2764ae9979600c53055225427b5200c562c7a28e4b75f00c57f862432c471c78bd4f93397bae23100bf8d57daf54bd6d00c10813c278c4a9900cfce3b89ad24efb00cb6cd6f4c02c7df00cf3d80c514ddcf700c9e32a4a21af3e500cd7a5eed84d5c2600c900ef8a3109a7200cb6d0eb0de540ca00c591c395f0e431c00c7a921d3671262500c1301b1fcb1dc9500bf68c700743abba00b72662e4d82228b00c7e378f0be3bb4300c7f27c35d8f21a100c7fc585c303795400c5316a1708f7f4f00c563dc97431bb5c00c5809b18e794b1978bd55db5fb3c9d4200bf8f6829a32a33b00c1091be9cfb3d8000cf2a8c95e25b8f200cb6d99288537bf700cd9cb475d985a5c00c9e42f3edba865000cbee66e4393dce400c9018805f1d8b5000c9e203b14f4922300c592d88aa5b471900c71f8af9f90100f00c1312347220cf7b00bde29f6dee77e1900b729534d49af9fe⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨370,93271,0xc51f590c774b35200c527c9adb51f2990000000000000000000c179e6089de427d00c1b3f2fd2ae56ca0000000000000000000bb25e6d734e79d700bd11c707a66d59900cd210ab2804f32200c7c37dc65765d3200cb8323c731b72e000c7233afa0b63e5e00c9c2461e256b06900c52da9e22de1ec300c7b0c226864c04200c1daa284319e12c00c5130ed09698d8400bd810641d28ac8600bd047b8d866139800b3978485da613550000000000000000000c5266be0357ebf900c52ee008263e33f0000000000000000000c18649c48c6604900c1c06ced3e2b52f0000000000000000000bb37b90a4fdf08100bd1ecf5e893fd1e00cf488f28e7da06000c7cd2eb5f07c4ce00cdb811ab6d8339300c7298bcb3780afa00cbffd5b44488a8700c534c2a39fb325000c9ebecb1caa868900c1e72a8b390a9d900c738a9d71b2fbdd00bd8e40645070b3000bf281871dfc084500b394116993240ae⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨814,94197,0xc15d93491e755fd000000000000000000000000000000000000bdf56345fe71ea8000000000000000000000000000000000000b7eee5e54dc92b300c95abe542c95dc600c50db31b7b9d22500c7ccbb48451f80400c3598d03ddb29bc00c70afb567ed7a6800c1657486a46ee2700c5025c6167ddd5100bf192521697eb7a00c15098aa31d200e00b9a23efdf636d7d00b93afb88cf6b5ac00afa369e2e2fe752000000000000000000000000000000000000c16f72979103e43000000000000000000000000000000000000bf0be55161e2d50000000000000000000000000000000000000b91d80e62147dfd00cb8a2659aeae59b00c5193b55b9fe14b00cb05dc71934967500c36900d38c7a7e600c92f7bb3522f22500c17771c330175f500c725af02b91129300bf2ab175e7d3fd900c37e9d8976a1b7100b9cea18d971143a00bb660bec83c708300b11126adc579469⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨907,94456,0xc7d3b1b7792071b00c155bf914d3d8d900c735d7cd028020700bfb6a4d20791e3700c565742590ba9e100bdc782210e8d6bc00c355692b5b2c96800bb61afcfa5b883b00bfaa0a8f758094e00b5e8d3a082dfe9f00b77b2fcfecafaad00ad208355dd1422d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨526,99884,0xbb22c870db6817600bb2bf567a7c7aee00bb31fc2326bd68e00b7678d44491c98d00b79e1548036a9ef00b7bd2781d451fa178aff25d7e013ca6c00b1f6b6f0c2046cd00b34a5c4d2af66b600c381d412537221000bf073c217299a5600c1e3440046ae13c00bd3dd3d816da26b00c1076c77180b06a00bb361730c8e9d8e00bddae99e829241d00b7d0def9408549200bb178a67e7d3cb900b37ab611036b07a00b3206351a604b1700a9a6cb4a6e4eace⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100781,0xb769b7fc3e05afa00b773f184bbe67f50000000000000000000b3da5e619ece4a300b50dc90962e71870000000000000000000ad7fd4670119e0700af5c8a0d9adaf4e00bfe01d4cd95e1cc00bb4239e2cf38b5a00bf2a997efe1572000b9830b6ff05624400bd45a3a2223156800b77b102a4f087e100bb2b879d709d4aa00b52378d1914d7f900b77c87e69d32d1d00afe50f554f4983400af76e2397e8099a00a7029bb9c32ca8d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,100850,0xb3cfbacebaef571000000000000000000000000000000000000b1470481d993941000000000000000000000000000000000000ab4245be6a9a36a00bd2b4e96b73985900b78e9d4057af0d600bb74af561abe69000b5e0026633abd2200b9988c0dfabf96000b3d97d816b1c3b200b77aea3324f4b3400b16a7d617e9ca6800b3e301ce68290fc00ad0b95387b8eeb600abc7b04d85c6f2f00a32036446fc5374⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨436,101097,0xb97b0672b10a86300b3f3e395eadd5f600b7d654ed658d26800b32bbf2aad077d600b5ffdf0438be8c300b1246275f25ad0a00b3d0f3cfc2aa8df00adaabb351bddf9300b117640cc7268d200a908ac0ba532ae800a9030193797c129009f20e5d5b6f69a0⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,102273,0xad495b2052f50b200ad53b3c9fc1748d00ad5a7f5adcb90fc00a988bf8690744e500a9c51731ae2c45500a9e77910958b9fe78a1f899879af7a1400a505271350cd50b00a55715706a5862200b5e197bc351160100b138ccc175de5ae00b526872ca44517d00af70d526598fd3200b33967e307e69d300ad5f2082719fe3700b112aa0508dfbe400a9fd4a6a93da5ae00ad35aedf0db275000a58939ec9bafd3d00a53652d6f86d036009bb34ac2d4768c5⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨269,103200,0xa9977db59c00a3600a9a30decf6ef45b0000000000000000000a7026922a5a4ead00a72647d3159e7b300000000000000000009fa41d636f3370d00a1739b34c41105400b3297b4ab6008f900ad7e56c770ad96400b1693ca4a67b5ea00abc01ad8347dddc00af7fed9b45bd36400a9ab1b0f2b6d76b00ad570938b0a481200a73e25e5bbf4d5200a9a51e1e4f9374b00a300a36fa672ff600a1a8540a6adc45e00991bf486dd456a9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨328,103275,0xa7047a489f3f48a000000000000000000000000000000000000a366388db47b6be0000000000000000000000000000000000009d6790d0c8b5b2400af70c0e949052e500a9d6b9fc99edc2900adc04e7119c500e00a9149e14bab51d900abdf6158b802fa500a709fc00a73931300a9b1753e1c4a14700a38d1eae21c095800a70dfcc11476fb9009f22b7b517d76fc009f0899d96237ca4009545da6c4ff5566⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103384,0xabd069a1d7c4eea00a725f4f9d6307bf00ab19d8289c0cfbb00a558d19f7c3708000a92c247c605809500a34940c8c0b93bf00a70b4b01e57944a009fd8914ea36e1e100a33d865c98a8e36009b2a4589b25cef7009b31ec663fd1cbe0091386a5c252f34a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104022,0x9f687e91ac0013b009f73a60a254beac009f7b17a31cb6a90009ba75d3fa293c33009be7d121c0b8ff7009d06206dacaec6e00937563f24df1a480097093320766e44f00975f4cf58520db900a9196fcee089ca800a362cf46615ec8400a751e03122a6c6a00a19a8fed3d68d5e00a5610ee3705a4df009f80059561b507700a32ffda793f876b009d11937071eddb0009f507e10dcf35d1009795e8e3ce503cf0095a7b2c59b3e925008960cc98df60653⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104644,0x9b980f7cb8cf911009ba470f9cd8101c000000000000000000097e743c94e5fc8f009919bc7c89ac1d300000000000000000008f464a589df8c8d009314d3f1c06cae400a53eb0b3c05e4b5009f904b5923efc7800a37c7f23fc7ac4d009dcceae80d8ade500a18c607dbb6db6b009bacf013719e961009f58934a78ffd2a009932b6cdbd10706009b8dc86f58644be0093a8eb2e828a65b008dec46605808cba0081b5f194ed73909⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104903,0x97cf0080ada1587000000000000000000000000000000000000951c3da9db082220000000000000000000000000000000000008b47ba0b196810d00a1650ae4b2525ec009bbff7e830dec52009fa8f0495fabdd9009b01034e9eca9bd009db851350f1fa3b0097da05ccb3f12d0009b7987c8c4df7b9009543b594704383a00979dea2e3c1ebc3008f43a049cc41e6c008595e31d57f351900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105774,0x9d896fd4399ec710097ebebf1cdebddd009bcea7e2a0af877009715f08ce20efe40099d39bbc94d7ad00093ed884f93870e800977a6571b72ebb500912940efc4455f400935dcdb90300e2b00877ce0cc6a4de720000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108202,0x8f9bc9058eaf767008fb29a9ef88c8ff008fbf862747aedda008b2e61844495088008b93a8c7f872664008bc5854271fa5c2007dd6a0fffb5530100831fc1150e4b4f2008389ed88a41f37f00999d65c5f37ac5d0093ffefa24908aba0097d76b8124d689800931664cf8dd3ee60095c14baf854b569008fc853d6c5d0f0b009343e921cd6818f008be5053df93e388008da507dc9beae5f0083c8b2714029ebc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111496,0x8b68f6e589cb588008b7c5f8dd6bc1f3000000000000000000085e27a0dae1020700874e8948d00cdbb000000000000000000079627f65a2b9ac0007f28b921a5a2fbe00958eae16103f853008fe763333be634e0093b78f1444e678c008dfe1d918ba281b0091907485e23d5f4008b893c6f48ae48f008f14b68ecaefdcb008787fa6fecd1b610089839ea6151a7ef007fd6ee853bf4d8d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114141,0x873a0c84212abe900000000000000000000000000000000000081c6e1dbfd99adc000000000000000000000000000000000000756d8c0163684da00916680aba79ee0b008bb1cf407fa4c21008f81a5e9395f4200089b9f982cab6cb8008d553620379fb1a0087482e2b115b1e40089ccf9ffa6119d1008333c46ef77b2a1008556026891ba06b007b62b9c9ebcf57f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116092,0x8d331b46df7a491008770d90dd433e76008b444c5811a65aa0085700565c547fe5008917a7ee31598680083075b4601d2bd300856b856612d9fe2007dac1612f4b0356008101b1f6abed69e0071b500bf85117780000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 71257840013591492922093223979178779323134037267534104954772924760

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
