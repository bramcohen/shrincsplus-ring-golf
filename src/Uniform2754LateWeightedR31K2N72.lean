import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,31⟩
def factors := Factors.ofNum 4253 5065 4402

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33e2603b32053600d33e2603b32053600d33e2603b32053600d53e2603b32053600d53e2603b32053600d53e2603b32053600d73e2603b32053600d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨41,65538,0xd5d72243c2ac42e00d5d7e0a737185c70000000000000000000d7312657725311900d733ba637749cab0000000000000000000d754dc8cba2934400d768ac6236ef77500d91255b045953a100d50a95302b89b8c00d96e30af2e1f4f600d563fd467a640c100d9e85d5ccfefda800d5d8625d144e7f900db44f13cc86903a00d7355d3b0ce79ec00dba918db6dfc42a00d774cc63630907700dbcae9c40cc2d2e00d325ba35d8b533c0000000000000000000d71e3184a9ee04500d71ea73b97c17a80000000000000000000d7727038832171000d775a06aa004c840000000000000000000d79c2aa6bebfed100d7b4aa572cdad7600d5721b8175858a900d544134ba1634ed00d5edfc956c92cc900d5b0aa1233f643700d749427d222951600d71ef76e516f1b700d7b59417125310800d777a65855f7c2e00d91c5c9869fe51200d7c3a8aa9ff333b00d91fd78c870b66b00d338bc88431e629⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨52,65538,0xd73d844d4695fd0000000000000000000000000000000000000d71f4030028978d000000000000000000000000000000000000d529b2fa7a1694600db392fbbf8ae04400d71ffce9c456f6f00db55119c97fabf400d737af62efa7d5b00db65ad5c7dd7f8f00d73e7b47c69782400db5d5a2bf030d4900d72398313046d2300db18ea5da47f06300d55500e46f4a3c300d76a9eeecbf17ad00cfcb249de798c43000000000000000000000000000000000000d781b5e32391736000000000000000000000000000000000000d75c7ae35387cca000000000000000000000000000000000000d56555b0b51a19a00d7ab92955d9a44000d75e1d972fc8aad00d7d23de8d02b9a700d77ad7f8f0ba37400d7e9a9f76e4336900d782e74b467b54c00d7df5339684843300d761d9f648a741800d780a0c1923196800d59ae239535fc9e00d3d92d80977751500d10d79780d60641⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨155,68658,0xd7cda9ebcbce85400d767ff15803055500d7afba1304f289400d74b03492f358fc00d779e5b41dc11bd00d7133933dd85d8300d72a1e988f0b86700d58542dff9f02e600d570322c696692600d353251f053315200d14d8262385cf3e00cbff3b0bbfa668d⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨353,75406,0xd5155c80ba68ee800d51a3b1aaadc40900d51d6dd6156a39700d32664f0eb2da4300d341ea914d1bd6d00d3519911c6a679e00cd319fb35ae2f3f00cf5a3e1cdbc523900cfc33a34a0dec0200db19f352c4aca0800d5de4b5be554d3300d9db285de22786200d58b57bbfd6a56400d9703124a46d5d200d51f9ba20976fec00d7f6a8738909f2500d35b8c8742a642100d7010d2aec7d60e00d101bd4c8e0107500d112b356b175bd000c76eb63564ac53e00d5133d61b5fdb8100d5181bfba6710a300d51b4eb710ff03100d323897cabfe82f00d33f0f1d0decb5800d34ebd9d877758900cd2610cfa66d6a100cf5476ab018a5ea00cfbd72c2c6a3fb400d787132e2181e5d00d5db034bd3683ab00d74ab79235ad83200d5889881a7ce31a00d700f7de05f09a900d51d7c83050bc8600d56042cd5d6604a00d358b113037720c00d36929d3a01db1600cffdb32741c749b00cd6822e4208222d00c7589c936cd32af⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨525,80231,0xd1ef95de252e89a00d1f7db67f4b5ed00000000000000000000cfe68638afd82e800d1083e1d16caf150000000000000000000c9f600aadea93b100cbdfd99375da75500d9297be226335af00d3ed3b93d2404f300d7d61e65b018ca200d37d1ef672c788200d7524810140a3d500d1fd92f2b2e393200d5a8dd13f69dc0a00d1160f77308c89a00d3848b6edca112b00cd4bc92961972d000cd01a18c14641ae00c3d2fa19b5fdec90000000000000000000d1e6eb6b14f00cf00d1ef2465a01da4c0000000000000000000cfdaf8b1d85c5f300d1025a079df18b30000000000000000000c9c8f1f31d19f5500cbc78a85e2fd0e700d59e6290eeea4eb00d3e6104411da4c500d548c2f8181c31b00d3774bff19fb6dd00d3da732c1a8603d00d1f4d361d41664800d32b41e5191ad7c00d11018c6a58a35000d112a14d96fe3cb00cd3f1630daa332700c96011733b1d31500c379b3f05f98405⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨489,83759,0xcf8cb4c045c671e000000000000000000000000000000000000cd720dae3882fba000000000000000000000000000000000000c7bb36c9379dd6e00d70beb37de1b66300d1b52026092651c00d594a66cc6ae36e00d141c21eac0af3900d51320e27bba08700cf9240bfac9185a00d3411bfb4d85ddd00cd8d7decc9098f800d105e3972805ec100c9765e0576841d200c9487b68dcfeca400bff8495bddf4b86000000000000000000000000000000000000cf800407110c025000000000000000000000000000000000000cd61a65df16c378000000000000000000000000000000000000c7820cdbf96107f00d3764c1fe5056fc00d1aa4a6b08873d000d31bf34655d968a00d1391177c00172100d1835cccbc42a3400cf857c0e12907e300cfc68386115ec1c00cd7cb654c65d99f00cd74acd2c5dfc8a00c956a8624f4fe2c00c5c3eca993724ed00bf89f0ce450a2a4⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨405,86862,0xd12c93d01abd66700cf4bd8e132206a900cfb6fc6f870a4e500cdd1f661d533d3e00cf1c7503b2ccedc00cd0eb1591e43e4100cd36bfe789f265500c9d8531580723e700c9c4771ac7b11f200c53c6def8a51fb800c3110489fb1f29800bb64b168418049e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨273,89918,0xc94372999c9f74700c94d06c2909737d00c9535144bfc573d00c5afaf1824aa10000c5f2793d156c17100c70c43c3944e3dd8ebf189d3820b5b1c00c1361121186585000c19805171d3b90400d127e6ae791cd1a00cbd52f48d621a3c00cf9bba64da6f0c400cb3b3794910a46700cdf4098e981b14400c9579a7f4a55e0200cbf1013be89577200c71856d15646d7700c93502a9031e61a00c1d3f7c9811554c00c13aa6bead0512b00b914b0f5c52041700c9444031414880400c94dd45a354043b00c9541edc646e7fa00c5b130ca7a85e9100c5f3faef6b47f0100c70d049cbf3c2a68ebf1d56d6ea0268400c137a5d166879e700c19999c76b5da9b00cf77bef2f03558c00cbd62d9b01ca74200cf06fad329334fc00cb3be4675f1fac000cd40f6a1e18c5c700c9586816eefeebd00cb421a47376088b00c71917aa8134c4000c798d8765cf3a8a00c1d58c79cf376e200bf9cc2e000fa95100b9174a1f90d756d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨385,92163,0xc5958527248db9800c5a0a76db0567680000000000000000000c31b7f43c32724f00c34314008394aae0000000000000000000bbee3b7a6256a6100bdbf331f81cab9000cd8302fd481716500c92fc53c05ec0f800cd06ebc14b460b000c78e600f2fd4bad00cb386f8a40b757a00c5a8665e8d7687000c936297aeeb113300c35d6b2f63bca6600c5a21165c218df900bf341585c8f4e7300bdcc896cfc8229f00b5863fae489eb6d0000000000000000000c5a08df8bd4c31200c5abb5006369d6d0000000000000000000c3256f4b61b79ea00c34d137e154e0eb0000000000000000000bd0a926947dff1f00bdd5511732ff25000cfb0ca2fcdc611900c9371dc11c44b8600cf26055440756c200c7980e6048832e900cd5d647bd32f07700c5b3772e74c4ef100cb5ad993013cf5300c367747c882918b00c7d38504937660a00bf3f4aa66c9bc6000c1018187346037c00b57bbbc35b4adae⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨790,92951,0xc303728e53c41dc000000000000000000000000000000000000bf897a36e25c674000000000000000000000000000000000000b9b43f49210e64c00c9e7480a2147a9300c57d2089bf982da00c948dee1ffccd4e00c3f124826519e5400c785f92cafc15e300c308da76af6e7e400c585da363687e5900bfb45124414d84600c30bd143299eb4300bb624a4a9cb43f800bb2c43999f14cd900b1a6e2803974595000000000000000000000000000000000000c3123be7d074dd8000000000000000000000000000000000000bfa7066e2cce5f9000000000000000000000000000000000000b9fe6ea4d30d37100cd1075c3ca03b5a00c58f7bd81c6a3a000cb6fc57f2b56c7500c5050d46f52de4e00c9b41a0e00eb75800c317bb0281a2da200c7b3f76df02b28b00bfd269e17e6c41900c52b7f1be36301e00bb8ab7c41b0eaa100bd4fc7f8a2edfb800b314a4024559075⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨869,93146,0xc9541e217c0609e00c3002e5dca1d7e500c7ca0f780ac039d00c14f138c536bc0600c70e778fa82a05b00bf66e7af91876c700c50b01c27db108700bd2552c4682752e00c160076770014c300b7c56ac4faf0d4100b977388721b609e00af3e25a6f286c4b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98051,0xbbe0a13deee6e9200bbeed8e0d45772300bbf82f498a6d7d800b93d53c20168d2700b96a0ba8f22150c00b9838684b4f3e1500b1ef4eed5e34ecf00b3e8e3d101d182800b53d506ce362d8000c52803feb2d269c00bf9806616dd14fd00c37abbb980557c500bdf875fd130a7c900c1a93c1b51f440700bbfe8bdb5fc1ae900bf8f760d3bb9e4300b993b1b0c195c1d00bbf91e46206920900b569e925240475f00b52bed1ad3504b100abe3303e96be66d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨333,98964,0xb93ce537595b09900b9452a1dc37ad310000000000000000000b5bb063e739edfe00b5f24b908ca7ea80000000000000000000af95b9ec9e143b900b1625b54c24a28b00c1876b30e163f6900bd0943fb42a6bc600bff1186fc84995c00bb4617f8b6a944d00bf16e962890eb3600b94aead2c0bc44e00bd0a9fff463b3c800b70b80e1fd4afe900b967c6fd482896800b1e2a748be408d300b1a156d97c1c0ac00a93348fed28bbb0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨389,99106,0xb5ac87fa2491ca1000000000000000000000000000000000000b33f53f674ad304000000000000000000000000000000000000ad627ee9fd49e7000bf0309e51723a2800b95c140c09b1c3c00bd48fb0b32f7cdd00b7ac6f1edbb597a00bb72633d713844d00b5b4cf04b8a762f00b963be4c10a089700b35e701554a817000b5de2187162ac2500af19d4fe0e3d3aa00af0ccba7aa4034f00a5685b9bc4b1edd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,99480,0xbb5b38d2b5d446000b5cd7f8d6029fe900b9b6c96bdd1881600b51a5ed3ebe016700b7e97e7241aadf400b31c1778fb1e73700b5cbb9cf14c44d200afb32d65122fd4600b323a8d0bc8d27e00ab2ba5cb998e14100ab4032137c909e700a17fef7983ecab4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨336,100740,0xaf51722d9651dfb00af5b7fb7751833300af6219f171e955c00aba8e53741309ab00abe66ea1888106000ad04bf5b23873ae8ea52d2dc33a1a02500a7321ab107561bd00a78edcc0793434600b7d0fe405cc1f7800b330086cc9b7ac500b7215263c4d250700b16d7e6a20ad8cc00b53b62d176e993c00af66997baf9855b00b31df9f28cc585900ad0fdf4e3b0dc2500af568f0a9d9646f00a7c7a189d4a77b900a77fd8995a21115009f211482ce72a21⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨306,101750,0xabb5eb7216d9f3600abc18ee551be5420000000000000000000a9248fd54afd6cb00a94a1e63b7004760000000000000000000a3005766a6c01de00a3c0df94b57583a00b52ea599502e57000af86f6ce30ba67800b3758334a8681c000add2a303fb5108500b1961abde61734a00abc9a7e00ba626d00af7652b61ab3b0600a963141cc2b823d00abe2d3be0256a7300a5319de3645cde900a50f3432b09ad44009b81d77cb238d53⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,101938,0xa9247120abb5e4d000000000000000000000000000000000000a5a410ddb1159bd0000000000000000000000000000000000009fc761ebb66d5f000b18abb2237e22aa00abf9c5ac0097c6900afe712f8b86758100ab2e3401460e94800af09d710b37bc4700a92a3407a46e40b00abee0f45a0d459d00a5cde9d22bcf8d600a940b592191222e00a168779c967e56400a1655f7c09c13950097cd0926072babc⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,102204,0xaf04f810854e85a00a94b1d069ef2e5e00ad40f0e6eee0e5900a78a2b10fca083900ab5c1de7b9bc86c00a5814a6173b2aa200a93ddfe52c5886600a31ed31b1872b8a00a58919daf89ed3a009d84a697ea71d93009dafb13692c58ad0093f53eedb1c196a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨312,103284,0xa1c99129fcda9f500a1d7337227ca03f00a1e027c363fe9fb009f1a6e6f6a98fee009f42fd7bfad8c15009f5a199aa028cf88e97923ae8b89da0200999265fb4abe735009b055a9e67a097e00ab5a723781a314900a5b11f39625c6fa00a9a493170ad886900a3fbe7bc3e3550100a7bf4b240a94d8a00a1e64180f18533000a58c3879c022866009f68c3c2ed30bba00a1d1f4ea44d7b60009b2a2b51ba37978009b082ceed156bc800917f264b2437075⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨285,104094,0x9f2a378b608750f009f321bb0b76cdfe00000000000000000009b881b8e7b57427009bb9ce59fc5fcbf0000000000000000000955a262266ef0a300972a792d68d5d7e00a7c17c6b9289e8c00a315f7498e2313e00a70f38f9170206400a144780f2c49eeb00a52090043d7bb51009f37993a890b76000a304b4cddf753be009bdad44e11d1d8a009f4aef7096e220000979445bf6e1fb20009778f9949981b0c008f02ec6d1eb5f6e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨342,104108,0x9b90de984d55521000000000000000000000000000000000000991bc743e24316100000000000000000000000000000000000093357b66af3fd5600a52575b8aa7cdaf009f68701a53de7db00a362b827962f4f7009da60beed3040a600a17baa8183c1857009b98b3dde04ddf0009f5a8575215e8ae00993797bdadcc1c7009bbba54b77425d40093e397be05976990093f5436b99805fe008b393030def8dae⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104249,0xa1858f9ffb1dedf009bda45ae2f46ee0009fd5e6d5f05eb7a009b14f960b4c13a5009df48031a154cf800990a226af6681fa009bc1ac32deb0bbb00958709c1d50267d009912f91182b80ec00910995735872e8a009131e0e5c223f12008740026aef36da2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104918,0x9541eeb6636512700954af2c847e83ef009550f712790f85b00919164b806a69d90091c6b9f7ca5d5a80091e4e06e8945925008b1ba5e8089c706008d26d7bcfe26a2f008d7381fcc7e7de6009f0028c71c099fe00993711899a04f71009d324e8bd3389670097676c4cac7d5d0009b41b29c4ed2da8009554f319ae4fc9d00991a3476c053abe0091f7d31c6d6cde300954c13a7ef51262008da421d883ca749008d669e8c72b86180083ea31ec9d81bed⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105146,0x91a833839ca10240091b2e4449f0d8ea00000000000000000008f1aa6537866322008f3c208c400b0b0000000000000000000087f7e128c0f3aaf0089ba8f1e753d420009b48a3a0457a10900958eb91ab30f417009988f96f17125290093cd6fe9a79f60a00979f99c8d756d400091ba363257ad37c0095765a9b4d24692008f5204fe5a5e2880091dd9bbafdb5380008b2486a08f6d8ec008b02e0ada1dbced008152ee3d103fae4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104574,0x8f135d662bb8e350000000000000000000000000000000000008b839581230c569000000000000000000000000000000000000856f06f33071cf900979b7cb5fcf621b0091f38a76cad36840095ee7dc01ee1edf009122d8c4f798eba0095076ec365dd1ec008f18a7a68d4833b0091dea2b43cecacf008ba98c5062166eb008f2f586d0caf89a00873d17cfaae1b8d0085dab81660a09a60079971849438becb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104543,0x93f24f0a45a5cfb008f2e2790578f5e300932abca2aee4333008d5e868c7626b8700913b17c0f89a205008b4bee1de505db4008f15a2bed4ce5c80087d4934392ac650008b3dfbf53bcb0ca0081d1184f8efc8ef007f2b50c763f829800733606134235f2d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105940,0x874b012a23ceb6e00875a59fd71c6e750087630a80f30b86f00834976941ddc59c00839949c6ab5ed170083c096682ba989a007935707e4523ce9007d64e75bd21d1ba007de68dbe2e14e930091265e449db7f2e008b62ffff816a50f008f5a0b8dc86ce79008991bfd7fd3563c008d5eeff92f221d3008768f63e017db5a008b1f277863b2e140083d96a3a9429773008716cada732a07a007f1999d7b4a866d00772d67e3f5029c100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108017,0x8360f0809949ea800836f6765abae1a100000000000000000007f61c498b8cbbc4007fb2ec6a0ba763b000000000000000000073d22a7139b43e0007970072a74c2e80008d478b6b21ca1e3008787d16f050bf02008b7903d76a33a4c0085b143e67e73a1a008974f4faf30159600837904276c3af2400872cd4f1a0c5b35007fe50318d01ab05008334da116feb0bb007b22d4f6074294b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109393,0x7f77f78530161530000000000000000000000000000000000007b92e2daa7c783d0000000000000000000000000000000000006fe0b212cb62d9800895d4543843f0a800839f951b666654f00878cf45db69cbfa0081c5810454b100a00858358aa9e338ab007f83fdb1d7c1852008334acba1d04c6c007be05c7dc79a744007f391b75d4fdbd80075b7f8115d09e040000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110561,0x8569be8720f212a007fac7c6e66e72ff008395ceef7dec49e007dcc6c1179cddda008183237590a8c65007b7cd3a49900315007f25dada3cfc8690077a0e21ceb59082007b01d9eb60e84f8006d1f548d03760f60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 263045045331377018842609726993022472447323695408612130669207083

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
