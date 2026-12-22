import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K2N42

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,42,32⟩
def factors := Factors.ofNum 4883 8241 5434

private def p32 : Recipe := ⟨0,65537,0xd14386e0d30f06200d102d24d75a59e900d34386e0d30f06200d302d24d75a59e900d54386e0d30f06200d502d24d75a59e900d74386e0d30f06200d702d24d75a59e900d94386e0d30f06200d902d24d75a59e900db4386e0d30f06200d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨256,65538,0xd7849f9203618ee00d785c4a5db7eddf00d7868521ffdf1c400d7bcc447a52d47a00d7c5ea9d2201ffc00d7cb213e647f97200d72ae16ed1c19ce00d774b094ec7106800d79cbff1f278ec900d9f68c126d5a93f00d5e550a586b845e00db44a42a0b3af9100d73887eb88380d000db9b1665b2f3fd900d7870845814d05b00dbf629259ed252500d7ce7026ea3232700dd180e23e81102100d7b544501666ad500dbaa74d92c5f42b00d126cfde5e7d54200d784abdc0818dcf00d785d0efe0362c100d786916c04966a500d7bcd39d2b929d900d7c5f9f2a86755c00d7cb3093eae4ed000d72af35f6c2a5f200d774c28586d9c8c00d79cd1e28ce1aec00d9142c389cef98500d5e55f09fc2209300d9650e6d6d932dd00d738916cc0c040b00d9c47b481bedec800d787148f860453c00db147c83ae724b300d7ce7f7c709788700db3299b37b76bcf00d7b55640b0cf6f900d9b12c8135d313100d12762731607cd6⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨370,65538,0xd79051587e878ab00d792ac7532bfe6c0000000000000000000d73bc014c77137000d74630c485c4b280000000000000000000d35460c7fdac75e00d3f5cd44ff2548600dbc86cc3807def900d79e23f9c29827200dbd927d53fb528e00d7a944354d2c48400dbd1ced5174c60d00d7944894c4ad45300dba1b293e20643500d74ce638300284600db232acd189dbde00d534a0c3cd1bb1400d558e32bd2fa1e200cd5494178b69ab50000000000000000000d7902a046202ff700d7928533465301b0000000000000000000d73b2bcd9beca9300d7459ccc07c4c550000000000000000000d34e33a7b6f9d6300d3efa5ab520121200d9fc5892f2cb7f400d79e34f4031541e00db0800328ee47d100d7a946eb6245b2500db0471a6e7cab0700d794215f3c6a80600d9d47dcc5905b8c00d74c52719f1862500d9464f8da86c79100d5318ea7d62306b00d37095f2caf3c6600cbf4e558bda3579⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨240,71421,0xd5da8a5be5f0395000000000000000000000000000000000000d520c63f3b644be000000000000000000000000000000000000d109c48227e5dab00db97e19e41d439100d76131b5be366b900db6b76e703e420b00d735248edabf1bf00db2a7558652835200d5de29708ff6c2700d9acda84d169e3d00d52c8dc539239fa00d7bf3515e09ed7000d184ea44bf0d47c00d18c9dd8731270400c9050d545fb8d13000000000000000000000000000000000000d5d79c41a3b5a62000000000000000000000000000000000000d51c73619f43a80000000000000000000000000000000000000cfe9041e0f1820200d9ca872edb84ccb00d7609978e05448700d99a0129efb529f00d7343207083074300d951bf47224202400d5db3b0a9af6e7700d7e78dd30efe64b00d528373e4d630a000d5fd64233e9e18300d16f15e86cec67f00cfaee914bc7aa4900c7ab0192095d3da⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨353,78739,0xd90a619b551352600d585dd9f486f83d00d7ae6cc4566dadc00d530d5f68712b1700d739f0647070a8800d395fa7a72339cd00d5885d8dd33709b00d1a352712d4260200d3514243285b6c300cd6bfbe7df0624000cb82be3b8d6006a00c37b35ffddb7c24⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨402,84378,0xd1114539eff1d1600d11874123f5445d00d11d2bc5a555dd400cd985eb3ece8f7a00cdd3aa28271b00900cdf57333e11923952c5caa5fabb87b7200c939cbb81717ec000c9aa7837ffba68400d79b896010fd0f900d34eab3ca9bffe500d73206970c180af00d1e2df8bf909e6b00d59280e66127c4d00d12062920c8805300d3b713047c9a2e200cf0571c9da882d900d134bf4979cfa0100c9ef6d4ae71aeed00c9094d2fa531bb900bfa270468fffc3c00d1114b00b61103200d11879d9057377900d11d318c6b750ef00cd986ae96ac79a400cdd3b65da4f9a3300cdf57f695ef7c6352c5cb0723c26ea4b00c939db4921ca6d200c9aa87c90a6ce9700d5d404efdad57fc00d34eb133b0e8b1a00d55de54c77d3f0100d1e2e85d34be2ba00d3ce45c370ef5c200d1206858d2a736d00d1fc74e5617361900cf0577e499777ee00cf6b1da6e39a6fb00c9ef7cdbf1cd70000c731b5b7ef9ad5400bfa2a2305ea7cc4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨504,88360,0xcd68adfb9cd07b300cd71bd3cc01b9520000000000000000000cb0bef45f4d1ce300cb3014cf950b6170000000000000000000c361df6d7a1c47200c58e80750bc81d000d52fa202fdc8bbf00cfe4ec0ab9e2e0d00d3aeeb47a6477ef00cf4d235e02ddedf00d30d7a6413549f900cd78082029895e600d11abde04cb6c9600cb481aed3e2281900cd920d81bfca1b900c7246424214b9cd00c539ac886b9fe9000bbd675e5fed7ef70000000000000000000cd6890df4263e4b00cd71a04297ff4590000000000000000000cb0b989bca7f42f00cb2fbea2b3f59520000000000000000000c35bc732106685400c58c57f1fc2394300d35a6d77acba78b00cfe4f3c4705da0300d1ee69a03e39dfb00cf4d200b2de510500d136694f90af5c600cd77eb3d4dae64400cf47e47407808eb00cb47c50fdd9370100cbd6b79bc12492e00c723515a35229d900c36fbd99dbb994200bbc420b950c7978⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨544,90581,0xc9d047e32ebe665000000000000000000000000000000000000c762e57809f9883000000000000000000000000000000000000c1206cfc2e5679200d1982e2d65ab9e800cd42b6a4117ba6300d11aa176569861700cbb05710d3e44df00cf58384008dfa4300c9d98fe7bfc49fa00cd5f3dcd1ac611700c78a7a7f496e2ea00c9de3e87c2dca6600c31de229836adf500c1634ca22d584dc00b7d813f6144d0fd000000000000000000000000000000000000c9cf8dbca256eeb000000000000000000000000000000000000c7618e2551b52f4000000000000000000000000000000000000c1194848f99ad1900cfd285ee729913900cd429748aaf90dd00cf44dc3e15db90900cbb00467f03b77100cd8d26184ebe47900c9d8d5595fcdf8a00cb97e56f506363200c7891f1dd51169300c918481bcf62c0800c31a86aed2cb86e00bfa3b6687a412dd00b7b206834ea2268⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨583,92158,0xcd297c97412752d00c997947d392b6a400cb9690198f2d1e700c90afddd095c23a00c9e392cbb5ac0b800c7196ea40a9b53300c7da5de3050932a00c3ace05d703021700c526cf4399fdfc700bdb73039472aeca00bbab414e8782b5c00b355cd97b7f35df⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨414,94100,0xc3232697efd77d300c32d1c0a445d35700c333a67197392a300bf523f6adbdb00a00bf8ee4bd7904c5500bfb172db71743e952b738f03ee41e1c800b987ca8c0f6340500bb07df5e7a9e3c800cb39d27169d969800c5e87b4b18b43df00c99f5a52169804d00c53695f9231065c00c7d81cd74c1b3a600c3381b34243841d00c5ae02cdd72c8cb00bfc760492fd869500c1cb282a8d9d56100bb317998a99127100b93cda1cedf3a1500afd4d07587602f100c328a6c829556ad00c3329c3a7ddb23100c33926a1d0b717d00bf5bb352bdf82d400bf9858a55b21f2000bfbae6c353916b352b76af40833065a500b997ef4a1df06d600bb0ff1bd81e4d3000cd6d14208ff33bf00c5f002ed160e12100cbe331429ee8b9300c53b7ce9afce53e00cb129c869b1cb6600c33d9b645db62f700c7f43ea315e183700bfd0d43111f596100c50b1355006f4c700bb398bf7b0d7bd800bb709a7cc790fc200affb80d6bd5a891⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨761,95712,0xbf4336a01e76eeb00bf4dbed158613910000000000000000000bb87c356391481000bbcb55f821d94870000000000000000000b3dea5b8f0fdf4900b5fcaab65625e2d00c764cb35bdb5e9100c313b9ab19032b100c5d0873ebb042a000c158c8f4173187a00c5043cccabf858300bf55166979eb1da00c1dcec0d4922f2c00bbf8700aca8d44400bf19188b9c97f1000b76ff55271328ef00b584bf5afc044a100ad18c1412a9cdae0000000000000000000bf50759aa1ca59e00bf5b1e5c4e884f30000000000000000000bb9f3165aea230600bbe38608df95eaf0000000000000000000b5310441235472e00b718dfe08bce80400c99f11a674c22f200c31cc1ffceffeac00c90e332ad4f7e3f00c164b4faab74fff00c72ebdfad9ced8300bf628c24011c33c00c51568ad9a527c100bd088d9bab7156600c14701ddea1b81e00b78c055f5f12c7600b7c43ddc084dbd400ad5f132676b69ab⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨860,96231,0xbb7084e05a91b90000000000000000000000000000000000000b7eab68ca19b3eb000000000000000000000000000000000000b1839f0b1ef6d3a00c38bcacbf2b76c900bf312a0c28baa1900c300b81687b47e100bd7cae3cdec667300c11fe972c47aaf700bb79cb851992c6800bf0abaf0c5a7e8900b917941d3a99b4100bb441757e34809100b37050948a94f3f00b1bfdad4992301200a91a2d3e34df9ca000000000000000000000000000000000000bb89a07dd76e53f000000000000000000000000000000000000b90caa0b528f811000000000000000000000000000000000000b1f8e3efa58a03500c5cc6fdb624c02000bf419b267109af900c52aa627b5bea8e00bd92bd4d3ecbe3f00c34eefc3d331f9500bb93297ed4c079600c1364b9938f065400b92fc118dd75cf200bd790667ee173d200b3aa06e79444aaf00b5048061393304600a97d7c51afe4420⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1009,96309,0xc1fcf98720ef34a00bb6c70a8088480500c149c908b9b3d8900b9c92cead0a6afd00bf70b099ddb9e1000b7c9669522f04e400bd50f1b744dedd800b54e08816498d5b00b9854119978703900af93041113ef1ce00b104dc5d727f10d00a56a1585c09cb90⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,110344,0xb57488b2185e02500b5823ecb582056600b58b40206f2427c00b182eaac592bcac00b1c60bc20f51efb00b1ec4b95bd4330a52a9735be9e6e847300abae4417f0bfd0c00ad217f18cec724600bf5a283c38eb7dd00b9b1201726e4f6e00bd875809caa053d00b7d5c17ca5807b800bb7b3667a6eefd400b59162bbf510e1900b92b1fd201efd0d00b302489045e951200b526187ab5a0bbc00ad4f01ee169df9800ab963fa19c1b1bd00a1d030b1c21cfb6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨298,108973,0xb19a992f5e55bd100b1a871a473580880000000000000000000adc8a2098fc23a800af0a375c3543ed70000000000000000000a7094ec9148bdde00a910d993f4e8b2a00bb6b0dfb8ef22f100b5c267bb0466bef00b99fe5c911bd18700b3efcff9abee84300b79b5a716ad0f2800b1b21b3e0a21fc800b551a6421af9b8d00af237f05ce40d1c00b16f449c01c663700a98d4e96c4b942900a7d3cfe56f92462009f03de3daab8885⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨324,107946,0xadd8a5855e276b6000000000000000000000000000000000000ab1fb4a6f9522c4000000000000000000000000000000000000a39b45bdc4c8e5200b789c4e2a4eac5100b1e6fc7af3be38500b5c81b0bde1b05200b10f89e3a26440d00b3ca8db56dd3b5500ade49d93d03596800b17ff20e5a416f800ab4687edb5d7d8900ada987b441431ce00a584d2943d1b13e00a506d6e720b7868009b02faa52ce0b46⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨386,107574,0xb3b883bfa28dccc00af0eafd177fce1e00b1ff7dd2cab11c800ad2e7272df7631200b100cf4bba258a600ab0c6664f1e9d6500ada69f359a31b7000a75672affb55b1e00a9b6a5d9ebb67ca00a13babc93d9557f00a102d333a828b5f0095b96fe0ee035bd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨323,108531,0xa70b261282bf8ae00a714a576593a31f00a71ae2546756d4100a30edc11249bc3200a33f48ae6e2d6b500a35ae01a66d84f35299c080d8e94e4fc009d17d9966a03fe7009d799172bbf307e00aff1755ee4c169f00ab2dbd323f442ff00af1d36ebcc1f2b000a94beb675c7f44700ad17ec520050b6a00a71f2243c7dd08a00a9b97b0a3bbe62700a36c624c1bd55d600a59fd7e0667c72d009db55f5cf2cfaa7009d00797658475aa009319445392d1bf1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,109561,0xa325d491d1662cb00a32fa1a20d7b09600000000000000000009f39ce1b7370abb009f6fd29b69b86e200000000000000000009756c8aea5ec61e009965e0b5a11988700ad126da064fb8a200a7490892ea9d29c00ab3827866c7fcb400a5675bd89b01ce400a93182dde728fa900a33677c2afc9b8800a5eae2df1fa6d8a009f93dffedb4a9dc00a1ff33cb7fb2eea009b04714d27f7ac400993717be8b7c8f2008f4eea5a560b82b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,109773,0x9f4ed1e57477ec40000000000000000000000000000000000009b88478137abc57000000000000000000000000000000000000950ed4aaa15d5bd00a92eddfbf542dd500a3685e5dabb1b3200a7587ed563446c100a18a3a01adcc9c500a552f3c9fcb3aeb009f5757b1f6e44f000a313f83430ef5e2009bbf06845c7c286009f26e915b2aaa8f009700c60bff6b49d00956721976014c23008b5194601442867⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨354,109915,0xa5524a8e5eae23e009f8f614cf5459ea00a3801eed866526e009db40b72bca87ea00a1785f1aaa748d6009b78e5e276b08a1009f2d6026b0838730097d24ee8dd75108009b30206013173b30091a377e9f6b77e00091665a8242a825e00872606cd6b1ca30⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,110974,0x9775083187a19000097825e72d5d670c00978b20d56b5487c0093719bbbf487d190093b38c1699071d40093d91e48a269b70528b317700202ebf2008d77ae92ebcdaea008df988065d8a8b100a17b1a0b52d8335009bba010232f1e09009fa90388c4bcd590099db281541bab1c009d976075da05fa7009791188e3cc7fef009b398f9bb13ebf70093f0f5a54ab82ad009720dcbf9e1c95d008f248008e582d15008d65fbc1af2e17300837d0ddebb61f62⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,111914,0x9399dc4b3c849980093a79322ea516da00000000000000000008fad81e716c9ba4008ff72013b02b30b000000000000000000087d782f0a4286390089e47993701e094009d9f6c41ada7dc10097df33ada07fc88009bce9ab3fd45a6800970025d1662c7180099bb24c0aa1c58e0093b1243ac9d3d5700975ca2e0162457200911420e981dce740093644fe8f56beb3008b5ee67308bbf020089b5e0079556f34007fc97a316fc15a1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,111975,0x8fd3a080d921ad90000000000000000000000000000000000008d0d83568c0ee67000000000000000000000000000000000000857638ed40c872b0099c88e885abf788009505a198943c41b0097fd2f52e4fa53e009318a3c598a711d0095eb56c9bfbd656008fdf883b0206bc8009388b3a59238551008d32dd7d11f0091008f9d13a7975b61e00875da4ec91134f00085fc883b9fdc794007bcfa33a55d484a⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111974,0x95fd1744176237e009121ca534a3c7d500951bc9843c448a0008f36b318f87ab680093112c98b4d3359008d07fac780c9f5e008fae6304086ceb40089420aa74c7d4c2008bad0412ad1db050083229f31f11245b0081ef14c816b929f00777c1299900e19c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112640,0x890997efe6378d50089128951aaed3af00891881232cfa0ef00850ad8ba73c0443008536c4f006de61800854f99857f21446007bc7eafc8e8ad90007f196c918a710d2007f6d5117f6b43d400931a6e037b48272008d40c0ad098e4d8009138132224dbcd8008b53e77473b726a008f2784f1ad2cedf00891c74e8169efbb008bc2a0fc1e5f89f00855f34534bf00700087a07a74b9e1e3d007fa2867b1ee9942007ddbc9379a2af3600750f0370f30d389⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,112964,0x8526a6c35c3e20c0085300dc224408cf0000000000000000000813b11d7bc7b1c200816d59d7923a7d80000000000000000000795d99215056075007b739f04bbdbb81008f31737d75536df00895a79632c92dc6008d5141f92577d1200876f78e45626f8d008b41735d448a7b000853684cfdbc6aed0087f9038d47b5e4d00818e5b2018bcaa5008504bf674c2cbe7007d040ab67dca69d007b33b6f9d4fb2c8007151d1bcc2d1afa⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112371,0x814a8dff97d93d50000000000000000000000000000000000007d7f2c807dbc57000000000000000000000000000000000000075cc6e77dfc50bc008b46882608402fa0085729fff9d8dfe100896a9c0a0c6802e00838c0c24e22923d00875d515e0961d99008152b2c9ff4ce5000851741725083fa6007db2f2a5b10d1c2008126903cd4665d30077ea9d1f47e1f4d0075d873ae04981a80067a423820a3e4f4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112037,0x875934400d278ee008187d58b63615cf00857fd74fc749fd0007fa2f140a81924b00837059483eb58a0007d62741579c8bf7008120068596721b50079a84371bd4a717007d150627e71d0c50073172b967c066ce006d4c3136cf0ce5f005fa3f61faf16de9⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113095,0x7938ca19db6dd8b0079492d84e3b8aa900795274fa7ab867c00750373a2e4166cb00754bba56324c70000756f4f9022f0a750069609d5795518b0006da7be149067bf2006f21b15ae9079c3008368595683c44ba007d976097f8a495800818aaa4f7104c45007baaec360a884da007f6df5e4efc1a15007958c79177f1ff7007d0a5e755e74b9c007585ca5558f4fce0077a563133633360006f4fb34cca74f620063abf11f44e623e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114877,0x752e000bd69c12900753c626bb10badc00000000000000000006ff46f611dcbb8d007140730c51c1912000000000000000000065099ab20d13abd0069b4f3351bc0c9c007f6704ce6b3c6240079932b33c545b7d007d82977d282ba6100779ea52438dc3b4007b5f6944acd238c007545ecf76f60f5d0077fc0637ff4c94400716bbfaac40597e0073b687c852db18f006b5a52328e8cc050000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116024,0x7127609751fa2900000000000000000000000000000000000006d0ccd40c243cd60000000000000000000000000000000000006111e2017ac48b8007b5a2c35decccef00758315672524c470079713638bde900e00738a404a1cdf9cb00774ca621e439ad500713276b251e913c0073e0118066f7729006d4ce4d728ab29d006faa47cf0ee5bd30067052e8ea83b3dc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116851,0x77474c34be6829500716cda87033c7d500755a1ec3e92466a006f6fe48c194e76b0073333f59b0f1be2006d173e67e25884e006fac59dba5b66a000690eb573425694f006b562294c6cebbf005d476baf2c529590000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 454694961186924073056370621400817925895964971157905448828183

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K2N42
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
