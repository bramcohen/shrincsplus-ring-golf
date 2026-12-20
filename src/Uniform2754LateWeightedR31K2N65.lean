import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,31⟩
def factors := Factors.ofNum 4268 5156 4429

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨49,65538,0xd5d2e47fb42097200d5d3a2e3288cb0c0000000000000000000d72e2664a2a46a700d730ba70a79b2390000000000000000000d7502955e40e30c00d763f92b60d473d00d90fefbbb47a4e300d50842704d7a51000d96af9a8aba8cbb00d560df2ddc0d28700d9e3fe6c927bb6600d5d4249905c2d3e00db41db27eb3d0e800d7325d483d38f7b00dba447f88d1181300d770192c8cee03f00dbc1a4f25e71c7a00d301491f942bc270000000000000000000d7213159c1b6d4f00d721a92e1a5d5e70000000000000000000d776052ea98717200d779440acac6a9b0000000000000000000d79e97948963f7300d7b787f305b489200d5757684cc3c73500d54790ef2593fdc00d5f2726ab30e0b000d5b54dc45361f1300d74c2c9c9887e0c00d721fad1b13811600d7b933bb939fd2900d77b5346aadc95e00d91e29f9db9191200d7c6cb3c7f77b6d00d91ea63eba9976c00d3157a833ee0b8d⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨62,65538,0xd735c957ae4fc07000000000000000000000000000000000000d71639679fd9bbc000000000000000000000000000000000000d5154a3ce8b974100db33022abee422d00d71a3e35d2aa87d00db4de9bd504e79f00d73105c0e8bba7300db5d53bce3a526000d736be2ec942f3b00db537597c96378100d71a87a4722147e00db0cedd7cb0d39500d54026be557668100d735dce267326f400cf73890482cf8e5000000000000000000000000000000000000d77fb773e44246b000000000000000000000000000000000000d7582e42b2ec104000000000000000000000000000000000000d553741a1c9d98900d7aab0d63e0c64300d75ddf79757ee0600d7d0b39538c383d00d77a06c8610690f00d7e6e4c041a89a100d780eba7a9eeea000d7da3ddc0e7981f00d75d99bec29ea0600d777009fe5c006c00d589682c07be72c00d39b50886df221a00cfbc7d4370a09ea⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨172,68868,0xd7c59c2b1b7ea8b00d76193182c873e700d7a66aff23a4d1800d7438545811b69a00d76f2cc5df8d60300d70a9b2f2a0b45200d71e02d93bab64e00d57242f3356ec0100d55730e873d88d900d331856d6538ef800d10e777ac26305400cb8097c22778574⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,75860,0xd50307ea847d6f300d507bf7c7bb4ae100d50ad89574fe59f00d30aad31ab11b7b00d324daed085eba200d333c57b3733a0300cbea198adec8f5a00cf28c744205367100cf875ac950a5b2a00db0e42d16942cfe00d5c975fab1b021100d9c4143345065d700d576f44ab4997b600d95a6744ec169c000d50cf4ea765532e00d7d095349d5163100d33d3c998222ccc00d5cb648ff83d66100cfc13c703408fd900cfa4392331ea5b700c719971570dc7bf00d50147b18a4f95200d505ff438186d4000d509185c7ad07fe00d3085c8ada1067e00d3228a46375d6a600d33174d4663250600cbd811f166819c200cf24455dc24190c00cf82d8e2f293dc300d77dc15d1cf200c00d5c6b499e1b31f600d7407eaa108cd1700d574a9b844b056000d5ec99c638040b400d50b34b17c2758f00d54bd26d5f8d86e00d33aebf2b1217cf00d349412efd5a91100cfbcba89d5f727200cd1972005b2aaa400c70a4d702ce47ce⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨499,80841,0xd1bef0fb2eaa84e00d1c6bb1d246294b0000000000000000000cfaa4b499a4ad9c00cfd12305357491d0000000000000000000c98ccf7f502436800cb8fe71d0dd86b200d9144f80dcf56ee00d3c8ce21bbbd6a800d7b0c56d7db836900d35d7c1da4f6ba300d7338c221504ba000d1cc1ded3aba84c00d57b932d6acf67000cfeabe90cadbe3c00d3518e4a8e178b600cd19473679d16b700cb8d32c3401b7f000c35ee368f728de50000000000000000000d1b80c92004c4a500d1bfcc567dec59d0000000000000000000cfa151e2e6b244b00cfc7fa1b23132d70000000000000000000c96b60ed76d2d0200cb7dcc68696d10200d58803fb82e087400d3c2f6e06e2685700d5344bc4231ec6f00d358c8a6c8bc94100d3b776a73e1442b00d1c52816c9d686000d31075a1732991400cfe1778048323a000cfe6923f585a91a00cd0fcd1988d12fc00c914cec1c88178000c3211c6c782adb8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,84387,0xcf5b12dbc1a254b000000000000000000000000000000000000cd3ba6ad4ee3b95000000000000000000000000000000000000c758a6e0c69274400d5e207a8bf658e600d1880eee0e0f55900d568d90bd87720f00d11dd22bf530f8200d3e4ed07ef7bd8900cf60243f90a9a8800d3167a403bb21bf00cd547027e48ae8f00cfba578c936b15400c930b2f1405376b00c7ee65f0b16c52900bf6ea3cbe84673d000000000000000000000000000000000000cf515686d9d7221000000000000000000000000000000000000cd2f59ba37c1f85000000000000000000000000000000000000c72f72d0756f1bf00d356f23606a40e100d17f86c673c819200d301f014ba682aa00d1170c9a3d3583b00d15bc6969bc173b00cf5657f5793558500cf91a57e50d231e00cd47d7b649351fb00cd40e1d487edcb700c919bd0ff00c41400c55acaa77f1ed8c00bf24349588ac692⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨427,87457,0xd10b4653c4a92dd00cf225db58eb08c300cf83271ef4c5b5600cd9433c5d157c6900cdeff65ba051ada00cbcf4341700a98500cd0a6874fad482d00c98af3aae520bf100c977f3941231c7a00c3ea8bfccafd98e00c19374b48ea251400b9f218a00a73328⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨291,90532,0xc90c36d99de0b3c00c9146928cb8f42800c919cb44d56d13200c559b9df22b00c600c591931fc8035ae00c5b16580ea8d1b380bd95e489b92aa3200bfd44920638187e00c13611a6838aad000cff94a83d258de900cb8f7b6ad3fd8ee00cf5cb9ef1d0994800cb09f344f9c750900cda284852f2669200c91d762a697358700cb984fc49cc8d8300c5c596e762cb60500c7e78565f52b20f00c164894f3feed5e00bfbb79acd47907b00b7743109298d48600c90ce0e38163b6b00c9151332af1245700c91a754eb8f016000c55af278409f53e00c592cbb8e5f2a2600c5b29e1a087c62c80bd9d32c43091d6100bfd6b3d6a880f6400c1374701a60a64300cf4429f182aad3200cb9051ae9b9c58d00cdc2324bea5d56200cb0a83d237e92dc00cd0f887b415345400c91e20344cf65b700cb0b9bf55f3aa8e00c5c6cf8080baa7f00c746e1226a8aeea00c165beaa626e8d200bf26598ba24ea7900b777d3b5d9cba0f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,92857,0xc545b41a96fb1d900c54f0868a0049700000000000000000000c1b67741e997fa900c1f7702854101950000000000000000000bb6490d341120f300bd480e5dd0bbdd500cd413985f67521000c7f6b1c3a02729e00cbb08ca4ff24b2000c74640a532d9d4400c9fb26bacca0e9500c55586af98c3fe800c7ed68ffd4fac7300c3115b63018b47300c540b280b03854800bdc9dc1ca522c5800bd420c5231e3d9300b503760aef10e250000000000000000000c54e081e960d9dd00c557605b3f352360000000000000000000c1c535ab2284a9a00c30323d099f2d520000000000000000000bb77fe585bd4dd300bd57e9a5e5c4a3700cf6aca176bf908f00c900fdf3be2d82c00cde884d7d8a851c00c74da3c9a07a07c00cd1e630edc2d9dc00c55de150069816f00cb16a09af7b4dd100c318cf1303ba01a00c76a319997059e600bdd9f1b5b85a27300bf6bb82a549874b00b3ff008e09cce22⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨807,93728,0xc193c23906d0ebe000000000000000000000000000000000000bf27c8d211a1b0f000000000000000000000000000000000000b9314b321d6ac3800c9884f49f80a30c00c531c7893b6b4e300c9062e713461c5500c38a6c7aec51a8600c7327c8127370af00c19c989a74638af00c52c4269ab6bcfb00bf4a42cc46616a000c18f25de624557000b9fbe3278c52b1900b99023b11a085b000b10ff1a8b8c5b73000000000000000000000000000000000000c1a9445f4362bee000000000000000000000000000000000000bf3cc83ffd07e27000000000000000000000000000000000000b95ff14da92c54200cbbb128c6a4282400c53f7518b0e46e800cb281b339a48ec200c39cda29d68c6a100c95a24dd5d6a0a400c1b23de7813ce7000c7531c8197ba23200bf5fab3b65a2e3200c3c2cba4c8bc8fb00bb19a623977944500bbc3ea4f6486aff00b162dfd3889b89b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨897,93961,0xc90bdcb1a2d5e0100c18c09961ef10ad00c76518637e841eb00bffff23518b7e7300c59f9b9e48a29e800bf0cf06e5ef076f00c391ee54eaa068900bba9d3897e5cc7d00c100064def99db600b731e43313e509700b7e7d4b561f629d00ad81595e8e7526a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,99199,0xbb5d4ed9ad3646a00bb68131b52cf71900bb6f25564da1eda00b7ba2641906f18100b7fb86f54a6869c00b91063a6bdaca0380b13ff2365200f0f00b3400a5019e13db00b3a2b518e2a942f00c3c2fe2c558482b00bf34cfb23f8074700c31cabf3fc1400d00bd7823c9bb82cd300c139bb1e807f1a700bb73f6a28ce9cab00bf1f12559e7361a00b91c355cca4763900bb5a9ac9f0b98cf00b3df17aef51773500b377a0980f3d6c200ab1da84df36c791⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100123,0xb7bb816d5fe306b00b7c7b0ce14e4cbe0000000000000000000b5297cbe290c78c00b551045205a6dcc0000000000000000000adf5d04e53cbc1200afc29b7605c8f6900c11ee6e6fa56b2200bb825fbfdb4360200bf67899732f244800b9d3f7dbf6f160200bd8c1f41a60412800b7d02c2d1c763c200bb716137cc5b0c600b56b4c8796bac7d00b7df69ba826f04200b137217a6bc412d00aff2653fc78689f00a7617da7d99eacd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨377,100234,0xb52187d7d37ee1d000000000000000000000000000000000000b1a058f68e68f57000000000000000000000000000000000000abaae87fa2aba8b00bd6d551c5f8017e00b7e7f21663dbed900bbca0e18f8858ec00b7280e546d958f600b9fadab56a6b18d00b52771cd74f8d0100b7dbe3b44c6c50800b1cbdca4dc537be00b534fdec4277d9100ad5dc3090c6082900ad35b678a46e5ca00a38ec759509412a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100540,0xb9d7a572cb692cd00b537baac63f78ff00b926746ec91a10200b3786e37c74791200b7432d907bf080d00b17315c765c10af00b528e95f948628100af134815461dd7000b16b5d81fd7f43400a960e8cfd5df6d200a962cbd589cbb74009f93438cd86070d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨321,101773,0xada846582f08e9b00adb567f0fdbf12b00adbe07bdf83926d00ab00f6aa9c2f73500ab27e3db609306600ab3e11e2f3ed53780a35013a286550fc00a55cc5324e73a3000a5ca0412a0a681b00b730a9c206ee59500b18c54ad0b550ae00b576b282e8d6ac700afd63893144620000b391c59ce8b60c500adc3e7e6e2b941600b163d8bc4610b2600ab4c24f5e3e604d00ad986db3c6920ed00a7067004532eecb00a5a14ccbb81b725009d289a0ca74dac4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,102783,0xab09a1dc0013cc500ab110aea1cf09d70000000000000000000a75550f47bc72e300a783e2505aee0510000000000000000000a117f07d5833f4000a1f02ba93697c0000b37e740d922603300adebad9bceb894b00b1d284648da555900ad21989aeee7c5400aff2f4467e0d28b00ab163383afdaeb400adc18eca0acf7df00a7a2dc640d51fac00ab17639dc1b41af00a356968c22e995800a31df05d5a0cf6c009982464fc6d8ef4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,102960,0xa756dcab6ea3756000000000000000000000000000000000000a3dbaea5644447b0000000000000000000000000000000000009de07cfcd8b99d500afe0e1106acdc3700ab32b5422ebf9a800af254d271fd0aa000a969d944a3f275c00ad3b1ba431ecd3b00a75dfd9f531b18e00ab1e9adeb18755f00a5073d5c777595e00a767cc7a0054492009f849d2ad14b92c009f65bf2b602d2260095bbdcb1b91712f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨428,103190,0xad32a341677ea0000a78376af19e58a500ab74f5455d5a7f400a5c795c142eb23000a98e5ab42ed741d00a3b4b25a733e2be00a764104cd90f2cf00a13b02700bb576000a3a8f8dfbc65fef009b8fc8b991132db009b9fa07553513650091cb71137cf7b10⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,104263,0x9ff3379b09adc4000a10155c895ef87600a10668dd5d60ca5009d29062b9ec4c88009d559183216984a009d6ef2fb17f3bf480958737b092eaa0500978faa348dc9767009905b5deaad8f3a00a988c87c1a8acb900a3e92730e4be0a600a7d79cb71c18fae00a31b452cd65e82800a5edc2ef85f069300a109ddeb857a84a00a3abb0f33b03b26009d7f0e0a9aabbe0009fe3357fe85cc1400992b948d16a3ae50097f46284aab453c008f5714ea7af8c18⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,105065,0x9d3a17c6d7d2dc5009d42d0084e1e0060000000000000000000998dede5ed6640e0099c374ccfbfa3bc00000000000000000009349264257a4ec800951f486680aa0be00a5eb6b063e7b14100a12ede57b28bbf900a52553951fb1cce009f5d3d527c4cc3d00a3334bd2ed251d7009d48e1fab1991a200a10fbc36f78f42a0099e70e166d8938e009d4d023282f78a700958ac4bda44736400955981d1136bd67008bc33a1450e5153⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,105058,0x999824d25f98ab9000000000000000000000000000000000000971774ec9f5316d000000000000000000000000000000000000911c1765f9d890200a3355ea67434bc8009d7ad8fc485e56b00a17204d86a65a3d009bb65cf7df951d4009f862ec00bcc9da0099a08e625d79829009d5cf509cfceb0d009734cb248bb71c30099b0791f90d33d30091c5905ab87fc6b0091b3fab0f03877c008906771aaf681fa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105165,0x9f8c2577c1235940099e10a9623a9e51009dd8fef7e86ddb5009915b80073240b3009bf0866eff8fc30009705e9b1d7af55f0099b50802c646d7200937536468795f420097020fc3ef4cceb008ddb0d7b850a317008dff863c09899200083fd0647f76146d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105837,0x9330f6ca79a5fec009339d63fb83c98e00933fc21b13d74f0008f6efbd0941bd35008fa1e2a89781146008fbea9438b7022a0087d8abe14094e730089fe0abbe844d15008b43963626dffd8009bf6e27670ab9d00097308c5b78d9b81009b29953048181b100955bc9d906e4edc009933e25f735c0be009343adf4236f8c800970846b59b7793f008fd0bed12df550300932b098ff9ff0bb008b6f1305c267c5d008b1eec76c1c643400817df6206c0f723⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106075,0x8f83f2082e0da5d008f8e3378233d19c00000000000000000008bf2e2402054e73008d18c7618dea24700000000000000000008596e3a1d7c5c8d0087737317a3f6e6c00993757bd0a26128009378be7d1598f8b00977074667a3e9cd0091aee9b01c473df00957fe95ee38ab40008f953ab43782f6d009352ad23e2357a4008d2d497f44de1f7008fa1a084c7242950087f1516c72f4fcd008793d4cf60cb2cf007f0155c626f41f8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105491,0x8be8f79c4e4e287000000000000000000000000000000000000894d8dd981ea14d0000000000000000000000000000000000008321d13631c1fb40095797e2e7652de1008fc917aae8916950093c115673cf58eb008f07201508d6d300091d7c15e2e1c4ca008bf2d5e9024625d008fa46554c4fb1c20089705d8b8ece0c5008d027f1a86f6733008504f4bd38f3ad9008363fd91ebd8a1700770e84e4cc3ba1d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105405,0x91bd05c17fd36b6008d0d34ef37264d3009108489cd69eec9008b3501af8fcd9c4008f131c30a37f6da00891fcc99a5ef79b008bdc0b39b7a63be00858b7bccaa8e831008908709958d1c50007f6b19080547f0a007b8eebb7cb12f34006f7af4a4d722bef⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106751,0x8517c987051fe3b008525180181c4a2400852ca0c3d9e204c00810d8461887183a008150e3f3ede10300081720f417fe239a0075dba5ca8110af5007b15b1db06ea3e2007b7ae974b05d5e0008f00763dc99513f008934a00a65fd02e008d2adbbe9067f70008759cf127fb4f39008b2b4be03127df2008531c2fb7ee964e0087e0d3488a4c8c600818703a6eb5a05b0083c1ba9294b6b54007bb6c03a4baa9ed00736ff0782d8ff9500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108789,0x8124063b1bcaf7000813060a52d8299500000000000000000007d1b12797720dc0007d5eda6bd02c423000000000000000000071664727f8f675200771e59a35d19aa9008b16f50e5cddf0600854d0a7f1eb9c3c00893e765581f0be900836cd2226e98d2c0087374a888a6cd5c008138956a519108b0083ed9cde66a12fe007d88ad3fee23bfa007fec014a4632de60077c4fb0376213300000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110126,0x7d318a7227a0b78000000000000000000000000000000000000793ec0d94ebe25c0000000000000000000000000000000000006d7171edabc6fca0087233b6a9563ad3008159e6908f7169f0085487833900c89f007f762d6df1b230100833d0a235b31520007d3ba487f9c2b3a007ff1ee6b8fb32cd00797ece44bbda5e2007beec4229597f8600735653351db35780000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111211,0x8327f224da39934007d5e086ea7cf7dd008149d1e710e5957007b7554862c67096007f37cf32d805ea20079313465bb2947b007bd3faa12a0ece90075481fe8c02a6960077956b6489c72b80069b9a9bdfca2a6a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 84204060264042571049262941502089277584447224702097788452897781

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
