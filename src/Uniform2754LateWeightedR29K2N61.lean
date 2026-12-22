import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,29⟩
def factors := Factors.ofNum 4277 5216 4447

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d347a21e6545d4f000000000000000000000000000000000000d547a21e6545d4f000000000000000000000000000000000000d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨54,65538,0xd577e747bf12d0000d54a07672cc133900d5f5b1e082cb94c00d5b894a700a8f1f00d74e4ebd1bdb2ea00d7241e3ae28d1a400d7bbe6cb450970600d77df9ea84c109400d91f9da7d28126200d7c944571e20d8100d91e71849e5108e00d3020dcba3ae57c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨45,65538,0xd77a5036698b86000d77ce5c64e0a06000d77e984509c5c7900d73ee21cab93f4000d74c62fefd0950200d75414ae71a985600d3071c66b344a5c00d505f4c5c5be10300d54cbb33807932e00db7e02d515a164700d75f120c286a3f000db9ea27d804d29d00d77a8491286869b00dbb0016d109f79a00d77fc049cab570100db9ff3d4946439b00d758f692b8a5d7200db40a238ed4d94200d5780bd48e1c0bb00d711a867eb2d07500cda77a2d9f99a3b00d7761f2d6184cc400d778b4bd46034c400d77a673c01bf0dd00d73ad86acb1c1ff00d748594d1c917c000d7500afc9131b1400d1f508ac7c3aa4d00d3ff517b1654ccf00d5466f2b45e589300d90c93250ffe77700d75b6caa5df4d1f00d923ea10c38700000d776860bcf1ce9800d930a2cf2efc22000d77b8f40c2aeb6500d92612846a527b700d754ece0d82e03000d7c4f632daeb7fd00d571bfcc538862100d36df2b278a74ea00cd8e25d9f79717e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨51,69184,0xd702607105221b700d704cf70245670b0000000000000000000d547077c52b750300d55850cf2f32feb0000000000000000000cff6d4517c425f900d19e7b7aeb1c1e100db9513d813562b200d76296b9aea5f8300db75e6976ea8b6c00d7424057476069b00db40eec3a91787900d7067aa6bb9fb5c00d9e8b902457976500d563884e54b514500d91747a7efbaff800d30fdbd18f652b900d32bc46baf1033e00cb1c84b0adbe6230000000000000000000d5f679bd534c80100d5fb4b5365182460000000000000000000d53a15b29c066a100d54b3595e107f220000000000000000000cfa5bc3bbbed8e700d173fee784af34700d91f9afc45a4f3200d75ab6c3b5cd50400d90a46a47d4ee5b00d73a9d18947c72c00d7ca721fa3e297200d5fe994cabaa1f600d75e86d758dd8b000d55652c9d4060b400d59155e8aa8a2bf00d1f40b2dcc1c1fb00cfa3fb4a85bfed100c976bc73af8ccd4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,76715,0xd503209f8d499e1000000000000000000000000000000000000d31de992c7b7b76000000000000000000000000000000000000cdea664df3afe2f00db0d5999a825f0a00d5c70ce55af2d0400d9bf0465415d48300d571a7dae5add9800d952fe5668f760b00d505a5697e5ea4f00d7c0385a508fece00d32c6fb1bb1de6d00d5aef627a5508d900cf68e3b5c2e1b0d00cf9ed5c9cc5c73100c7564bc2d93cbb1000000000000000000000000000000000000d3e701e4f1fe634000000000000000000000000000000000000d3042fc19bfbcce000000000000000000000000000000000000cd70274dabcd70600d7811ab1f318d6700d5b3fdcc2cbf15700d740d523c3a0b4100d55ffa8b92fb0c400d5e82d1d7fc881600d3ebec36edf7f4600d5444e177eb81ef00d31252b609817d800d338cd5022fbefa00cf26d9baff3070e00cd25e27118fa20a00c5a4ca306fa8c8d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨175,82306,0xd57fa1d83f89cf600d398acb9172b63200d52a84ceccfb52100d3309c08875087300d3a2bf5e582bec600d17e6403b10faa900d1f9c32e212d52100cf7111458c133af00cfad8f8b2a345af00cb2c81f16ac8e3e00c95e70e40ee0f7100c1a6fdfa9b92786⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨358,86661,0xcdee70107fc25ec00cdfbf813b24dae200cf026d9214ef21600cb66e6968bd3fc400cb9b16d3b897e9900cbb8d34f15d037a00c3bc4b691ca755300c7198dd98de2cf900c776940ef5e0c4f00d59186efea49eae00d1430d02511cf6300d52287176bab49500cfc4e515819480300d3728b26d204b4400cf0574904d0907300d187bb99bbc80f800cbcbb1eabe1c63800cf0c63c2fc9231600c7af828d642aa6000c726a361e0e2dc300bdd632e5a2ee9de00cdefa41698112a200cdfd2c19ca9c79800cf030795211687100cb681e68069324900cb9c4ea5335711e00cbba0b20908f60000c3c4ea8db72078400c71b0a8e789e5c600c77810c3e09c51d00d502785771bb2f900d143b90f97c65e900d3781c13a2d7e3a00cfc5d9e8495cc1300d1e1dd5fc4492b800cf060e9359306ce00d100dd518a8824600cbcce9bc38db8bc00cd659399e1117aa00c7b0ff424ee632f00c572f2438d4eef500bddc13b7f717815⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨412,89691,0xcb4523f438dc20a00cb4d7039ddfa0340000000000000000000c7e24de6f5f5aaa00c910f2116b3e1020000000000000000000c17a69404c7199700c37edf85f367f8300d31bff24752dc6700cdc2c096a0c0d9200d18d35f253a86e800cd310b5afb5c34b00cfe981d7e0854c300cb53347c22b676600cdfbe087a70a0ee00c92613ad3bd8d2300cb69df52a5fdb8300c50e73ee13776ad00c3669687bdad0d500bb297fe6580a6f30000000000000000000cb468ee48d5d9b300cb4edeb9f1db7550000000000000000000c7e483445ee9b0e00c912193ff287aef0000000000000000000c17ba072eb35eba00c380461b2efed8900d16e836ac12c2a600cdc4a696c28180c00d101c20d9f62fd500cd3254122f29b1900cf3ee2b4ab914b500cb54a569617982d00cd4d0c5eec5634a00c92742ca41676c800c9def98fb858c6b00c50f4b1ad21adba00c1dc94c60098f1400bb0edbf48849485⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,91138,0xc7a9e0b7c930209000000000000000000000000000000000000c54bb3dbc1cc3a3000000000000000000000000000000000000bf468776724e77b00cf79416ba82f20100cb297209551c9bc00cf03e0cba182f5500c98c9ecef38ea5d00cd3baf284b6a1a900c7b24bf12c8d3ab00cb438347cfc9d1500c56ecbfc8004e5f00c7c41552cc090ff00c1225a75009766c00bfb9b17dda2093000b73f43f2eaaffec000000000000000000000000000000000000c7ac352b6691d2a000000000000000000000000000000000000c54d1baa48a4095000000000000000000000000000000000000bf42efaeb2794f700cde76b9c2d3f1c800cb2b3dbdcc9212d00cd51a3f3a7998bf00c98eef1abf3703d00cb9b9f53fb2552a00c7b4a786cb947cb00c9a86ee3c125f6f00c5704b25de7bf6300c72b06e5c7a164f00c1210fbe6fb2b9300bf1ce44eafafba100b71fcb1edf49bc2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨529,92076,0xcf14012e06a662400c7869f95d996d8300cd77f1b3e88f46c00c700fefc20217ca00cbc0c9c23ece50600c512fbc28c8350300c9bd5e3fecfd74d00c1b4cb45b124b2500c72063b69fb686700bd129fc43156b8b00bf0f43abd7ddde300b32897b4f1ed2c4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93345,0xc12fee9a7fb867300c139a9a1c76797300c1400dab0dabff600bd83550865f87eb00bdc118f90932c8000bde44a6686287cf00b70637cdae9e24400b910aecd496c83300b965b1d4a324bf000c936860c814602a00c3e4e9aac5a5c4000c79fded2f67d94900c338d4b440bab1000c5e34f7d0770d5800c1446849e8687f200c3cbb09abf1f94000bdfa9f75d1c005100c1131cc9ed6948a00b999b8fc3d60eb400b9116752f72115200afdff1b83cb03db00c12fee9a7fb867300c139a9a1c76797300c1400dab0dabff600bd83550865f87eb00bdc118f90932c8000bde44a6686287cf00b70637cdae9e24400b910aecd496c83300b965b1d4a324bf000c936860c814602a00c3e4e9aac5a5c4000c79fded2f67d94900c338d4b440bab1000c5e34f7d0770d5800c1446849e8687f200c3cbb09abf1f94000bdfa9f75d1c005100c1131cc9ed6948a00b999b8fc3d60eb400b9116752f72115200afdff1b83cb03db⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94235,0xbd6d0eb53e2af8000bd77cc4785b2afa0000000000000000000b9ed45a2e07a2c100bb1ac36d7cd05360000000000000000000b395a855eacb55200b5784253ae453df00c5744331174692200c1217fc39bc880100c3ee51c1e13cb1800bf729a0d8753f7600c31e1a05c107f5e00bd7f47431ad436a00c114b576e1c941100bb32d2019995c8d00bd6aec4c5cf5ab400b705ca204aff1e400b5691edceb5580200ad1ddd38a4b7ff50000000000000000000bd6d0eb53e2af8000bd77cc4785b2afa0000000000000000000b9ed45a2e07a2c100bb1ac36d7cd05360000000000000000000b395a855eacb55200b5784253ae453df00c5744331174692200c1217fc39bc880100c3ee51c1e13cb1800bf729a0d8753f7600c31e1a05c107f5e00bd7f47431ad436a00c114b576e1c941100bb32d2019995c8d00bd6aec4c5cf5ab400b705ca204aff1e400b5691edceb5580200ad1ddd38a4b7ff5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨477,94234,0xb9c3bc7c6fc2e78000000000000000000000000000000000000b74c77915333957000000000000000000000000000000000000b151e0d2c073f5200c1bae8a8827683400bd586f34ab506ca00c1269d4f0ddb2f100bbba68467f1449200bf574ec132efe2a00b9cdc119f9a00a600bd50910b257d45600b772f3ac682714c00b9c1ca0ade5eddb00b31de5335994c7b00b1aff14d6db766e00a939d14157e7167000000000000000000000000000000000000b9c3bc7c6fc2e78000000000000000000000000000000000000b74c77915333957000000000000000000000000000000000000b151e0d2c073f5200c1bae8a8827683400bd586f34ab506ca00c1269d4f0ddb2f100bbba68467f1449200bf574ec132efe2a00b9cdc119f9a00a600bd50910b257d45600b772f3ac682714c00b9c1ca0ade5eddb00b31de5335994c7b00b1aff14d6db766e00a939d14157e7167⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨580,94071,0xbf091bbc73353a300b99ca0ffcaa909000bd611d0705b410000b90939a0a59b96800bb9ade7e0631cfe00b71384b1773ba6c00b98d9a24913772200b3a955f401e148a00b5f9fa67cfb5e0800af11ceea70e1e0800add9f8b106ae1b400a52cd27cbfa986b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,99887,0xb35ab6f9ce1b3aa00b365d08f688137700b36d1ad4dfa8f6700afa06b6d41383f200afe1ff6d3a4e67d00b103ae7fff366d878a902355074a88ad00ab12c5819f0ee8c00ab6b46b92a628be00bbd038f3654e33100b73d1a980c519b100bb2255fbe26c44b00b57e0c916ef44ec00b93b147f826f96a00b372124f491472b00b718863bfe8365600b10f897c220de7000b33e0f9e50bb9c300aba17120ef8f7e400ab2faba0b5be4c200a1b4aec59bd0426⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,100996,0xafa4fcb9fde56fd00afb13d4dcc8dbd60000000000000000000ad0c0cf5e87f65700ad329d9d00691100000000000000000000a5a4221fa217ba100a77d5b65e90fa9e00b91aec424c7f0bd00b37db7369704aea00b75eb0a062ff2f200b1c84fa2a084c8800b57b7aac0406c4200afb9c5d275c133400b357f08d1f5e14000ad4c4a12a6be18200afa87a7fce20edd00a90a8181835536b00a79622b34244cac009f16e3e6eae5590⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,101198,0xad07f13189ac4f5000000000000000000000000000000000000a96c586c7adc1b2000000000000000000000000000000000000a3607c4c9a361dc00b5593cf9bd630f500afcdf53fda1aa4200b3abe39d9c7b42700af1488438e461ed00b1d1397dafe1f7c00ad0db1287fe8e3700afaa211d8aae92000a995ab74810737000ad0a817ff7d3e2500a524ac88c8f3d4600a3eb9dd6e61b4d2009b365b511b55974⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,101420,0xb1ab956897688e800ad1b427223c7bef00b1083b99a2ca9bb00ab520d4976ca32b00af1db34941d07a500a946d3a8c5fc94400ad012f71af1e07c00a5d69362ca3fbce00a9315719375efe200a11fe75aa53ee8d00a114984206abf26009732fc5beb57ed6⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,102490,0xa569de925949acc00a5756f3d84f57d400a57d07b908987a600a1ab4ffa0c7541b00a1eddad0527eaa300a309e284079e4bc789b0afb46e6a6ec0009d180407729ee3a009d71236c9bd5b6a00af0a3703ca547af00a95b663fcacc3b700ad44b84c38d521a00a7983db65ed380000ab57f083450895c00a582347c554599800a92b8d3ef526f9c00a315ea1fe5ce15400a54ea93e8616fbf009da7aea2cf35688009d4458a954d909f0093c2413f740a20c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨285,103312,0xa1ba0eab1614d5000a1c6d663ee22b9e00000000000000000009f15ac6b475b6c9009f3cff2e5045d40000000000000000000097b7315a09c081500998890be300106100ab43a730b0036b700a5a1d753135ac5300a988629b52dc0f100a3e8b2cf8bb105f00a79fc247ce7301400a1cfbcf9df9bfa100a571cd7e26699e5009f572b569ad6dd500a1c230880b37065009b10f3f3952cd120099b541945a16045009121a8fb540fb33⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨348,103329,0x9f173a48b92cb350000000000000000000000000000000000009b7c7cbd3ec6aeb00000000000000000000000000000000000095728704a4fb35400a78bdf319b0c6ca00a1fb893245174e200a5e0c529789827800a129ce6d9ff235300a50068cab243851009f1d3f94f3bbe4600a1cdb8b95ea61e8009ba6d8748a6917b009f1d09d0b5648e100972f8a4413f95b800970ab697473b3ff008d4637000b2c237⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103435,0xa3eca7fa754e52a009f390a31cc7ba7f00a32aa7e916fc970009d6e9fe23fb87f800a13d2d24d86c728009b5c8dc2ad599e2009f19008317c90ff0097ef85c6a767e12009b49f1be99e688e0093300f0a3be966200932efda4d83a7f600892e1e2fbfe24fa⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104103,0x97892febb3c1cb1009794fec724dafc800979ce014b134b7a0093d5a78a9c4631800950c9e73f872c2500951fb8dccb0c07f008d1df6f4fddc4e1008f3e2b3358343fb008f95f0b136fba7d00a12fca607d74d6d009b81102b5b80005009f6d052dc788ba30099bde3abc14340e009d7ddb47d407b640097a218008389d18009b4969edeff3be900952bba3f3ecd78300977099d68424b18008fcd9bdd33f8c2b008f472fe6b3a0a950085be9e6c88fbb18⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104358,0x93e5929d7b4b3c90093f2f0144eacf3e00000000000000000009135cd0fddf398300915ebc9c295fe9c000000000000000000089dfc36fed780a7008bc4948a8edc482009d6d498a272ecdc0097ce8933d156cc7009bb6cd35f4b82fd00970c2bca35439310099ce3d19113b0640093fc1a82a916bad00979a0ea20fff8f50091798b59e9be9150093f67ad511065ca008d321a3763e82ee008bc343d793496e2008326f30b28b84e3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103788,0x912a719d666c7cd0000000000000000000000000000000000008d95bc1cc44c405000000000000000000000000000000000000874f99c7b1390940099af0bbe757e50d009511172a7742ff50099044b4d79844d000933ed3f3f9ce7fb00971499bbdadce05009130b9d81d012b50093f078d4c54c456008dc270a640489be009130969d99e0aa00089391e366e638390087814c01308acdd007b14eb94ca81eba⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103655,0x95f090af1cda59400913a68369885a4900952b8f14f29fc88008f6e39ef2906d8a00933bc23262e3289008d585c14baabce500911375897ac2b540089d992685c25446008d318cc5d4a6d7c0083a0e401a369f52007f86b359fdf4e8300736939bb78bac28⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104915,0x8947c4ac35ddfec008957b09e343c00d008960b46e721a33f00853ab3756e68ba600858b609129b05e90085b3187ac0e1e03007b0e1dde6cdd47d007f3e1999d07988f007fb2500003395f600931834baed355e6008d610580543b5ac00914bee3f778c1e3008b91b04f029f0e5008f50d60c8a86231008966d8edbec1651008d10d6c9eb3d2a90085cc3013a678d610087fab91902728a1007ff7043ecaf4db300774e042c15c2b0500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106861,0x85502a572b6ab4900855ec373b23ff6a0000000000000000000814472043d00399008194f02a488533500000000000000000007596ed39c9f88d4007b4803c8fc95554008f2b0c17aba7a18008975da328511f41008d5b3ee9b6e02d30087a02007eaa77b4008b582b2045a5f7e00856875308b023b90089137965a5a40230081c6986f031b5060085123d4e0063409007d039af5b4091640000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108130,0x815a83f64df08150000000000000000000000000000000000007d69caf1c6d923000000000000000000000000000000000000071a39c2d071c4d7008b32c835d1c356100857d99c47bf4bc40089601b6ec778bc90083a3aed347cd5f6008758e32bb2e2bc00081664b5d17a715c008511f274ac04096007db53d21ccc0c7f008111daa8c8fdb0b0077882257604d43b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109126,0x8732d85632a9b9b00817c2f7395b041b00855c48df7242a54007f9caab3a83e41a00834e9fe0d758e67007d561171a502567007ffd50dc90d6315007972c34dc4e841c007bbee126cda82fe006df5a25aabab5330000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 327465281934854957637145919414486464487671682834921334118250830

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
