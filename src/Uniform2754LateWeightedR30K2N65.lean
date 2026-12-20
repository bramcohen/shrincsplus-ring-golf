import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,30⟩
def factors := Factors.ofNum 4268 5156 4429

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d343dd4f202e73b00d343dd4f202e73b0000000000000000000d543dd4f202e73b00d543dd4f202e73b0000000000000000000d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨49,65538,0xd5d3a2e3288cb0c000000000000000000000000000000000000d730ba70a79b239000000000000000000000000000000000000d763f92b60d473d00d90fefbbb47a4e300d50842704d7a51000d96af9a8aba8cbb00d560df2ddc0d28700d9e3fe6c927bb6600d5d4249905c2d3e00db41db27eb3d0e800d7325d483d38f7b00dba447f88d1181300d770192c8cee03f00dbc1a4f25e71c7a00d301491f942bc27000000000000000000000000000000000000d721a92e1a5d5e7000000000000000000000000000000000000d779440acac6a9b000000000000000000000000000000000000d7b787f305b489200d5757684cc3c73500d54790ef2593fdc00d5f2726ab30e0b000d5b54dc45361f1300d74c2c9c9887e0c00d721fad1b13811600d7b933bb939fd2900d77b5346aadc95e00d91e29f9db9191200d7c6cb3c7f77b6d00d91ea63eba9976c00d3157a833ee0b8d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨142,65538,0xd79f4d304b5385c00d756aea1b49a9c600d7c41c2574c4c9c00d77224b5f6decfa00d7d96e38f88969b00d778a1398d2ee9800d7ccc1522f9918200d755916aa78dee200d76b524220372c200d57ca7d3f2e57c600d3829d24c2950aa00cf9daadb9a22e92⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68921,0xd5f384edf3a9c2500d5fa2ed79da134300d5fe8f3ca8beb2d00d5319c3bfe25b8200d549c29d3c5ee0e00d557853ff9686e600cf83db59818053700d19b08dbff07c7300d3086f4323fc3ec00db889f821c5264200d757c3ed54ca0b000db6b87325dee9d900d7398b7100819b300db395cb5cb2ec8400d700c546f520f8a00d9e08ad21053e3000d5604096940e68800d9194ddcacac59e00d32c7e14d2b165b00d38df27c625b6f800c9a0f5436b2d2bc00d5f035b884ec8f100d5f6dfa22ee400e00d5fb40073a017f700d52f17a50d6540200d5473e064b9e68e00d55500a908a7f6700cf7807a1a07935d00d1951f000e8438400d3057a552bba77400d9137e3d923841900d755b0ef5dad69200d7ffa63d6a1880f00d7379fe7e09eadf00d7ba3c2508b281700d5fe3b587b84be000d754592a88d70ec00d55dbbffa34df0900d58ec828ab42f2c00d3298926da6f9e400d104a849b50930100c986d6c886b4a08⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨627,76050,0xd3f51869d01a5d500d3fc2460fffe80f0000000000000000000d30acb150c1af7c00d31f1941a4739190000000000000000000cd1b97d727fa01000cf11ad89868caee00db031ee1118832300d5b63fc0b0b075200d9b08f8cf723d0800d5667a7b8f531f000d94ae397fe234f700d5007fd8bf6b41d00d7bb52ce6a5870700d32c6d1e7c6465400d5b1fd3c1fb1d7800cf7ae50f564ecf100cf1754cca417d1700c5f4251ec6492060000000000000000000d3ed7be8380adc600d3f47e13ad1b0470000000000000000000d3056363b1b93df00d31997b9a03a5f90000000000000000000cd051e400d8efc000cf0587984c4282d00d76e1356dc5076300d5b0a41ba0f165300d732b43e9e3484e00d561aa831b8095900d5d690cf1fa8d2100d3f952b7ac12ca400d53c93269aa542a00d326db310a8ab1600d336ba18258ce0300cf6e306dfa9b76a00cb81d71d8f1902300c59189c5d362adc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨492,81224,0xd1a5bddc70440c1000000000000000000000000000000000000cf98939057c68c3000000000000000000000000000000000000c9de418f58baaa300d90681137d209f600d3b15856a520d2400d798df92943589600d3494e38a6cbb1800d71f754b5f9799600d1ab16b0159b09a00d55aa72605618cf00cfb4ba2f7d08bc000d3228915ab7ffa700cb9ea815be451dc00cb54ef54046313a00c1facb2621e31b3000000000000000000000000000000000000d199eb0284b67d6000000000000000000000000000000000000cf88c40659eb436000000000000000000000000000000000000c9a54e7a515e4c400d57487175f9f57700d3a7dfe491c9af500d523690260bfac900d34179e2eb9087300d39b1d358c9022c00d19f328aaca52d700d1f2745be48d3fe00cfa491b3e48286200cfa3e205196c65b00cb7f09300ba191a00c7dbae945889d0b00c1922ef46bc0be3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨422,85437,0xd33d42ae6c5a42400d15c4ea5375251500d1d6b62219be3aa00cff14d101b45bda00d135fe6ac2aad1700cf26290b560623e00cf57267ab0216be00cd042ad1216c89800cbf45e69f4ca14a00c750d394621eb0100c511bc50763f7be00bd59011e6e1f2ee⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨289,89231,0xcb5e917ad2b101700cb68fa3a7aabdab00cb6fd05bf034fad00c7ce7144dafce3500c90c02afcb4e3f000c920f8f6e03150080c1136e0546f437400c33ff9fa44f485600c3a83e55e1bfa9c00d33c18265be537200cdf6be77db2ed2500d1bae7fc480cb7700cd5415e6a24234500d10e81b390f1abe00cb7478b622217aa00cf0d1434940e01800c92e46363463d9600cb48df1a535443600c3e80e47d7cffcb00c32ed7134288b2800b9ff7e0789a95a900cb5f6f02ba3262200cb69d7c2622d3b700cb70ade3d7b65b900c7d0114d837034100c90cd2b41f87e7700c921c8fb346af8680c11874f53c8c53000c341a2ebcf9859b00c3a9e7476c637e000d19528b5b3ee61d00cdf7cc3510146ed00d11d905f7cfebfc00cd54ced2c9c94ae00cf5e98af79ee93200cb75563e09a2db400cd603dbcce18e4900c92f163a889d81b00c9b82636cf1848500c3e9b7396273d1000c1914f25d6b45cb00bb0244e115633d7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨399,92007,0xc7b07187a06bb6900c7bc85758a8068e0000000000000000000c527f6da828053600c5530ae76fee0d80000000000000000000bdd98cf6a96f97200bfbf5410b4a576200cf9e9c72859bdfd00cb45a584a8d700b00cf19d5004dd205600c9ab08ed976381c00cd4e388eb4d5bf200c7c4ec98f0afc4e00cb4948b42a576de00c56fba115409c6a00c7b2951d57136d700c138a4f974cb66400bfadab11431922c00b75b7ac3a89e8c90000000000000000000c7b2437b7ce18c300c7be5c88dc5cb500000000000000000000c5292e80133100d00c554533a446532f0000000000000000000bdd50279c7ff56d00bfc02dce948640b00cf0a4ae92e371ac00cb470351918632f00cd6c3d7a0f59d2f00c9acce7e4e60d5500cbb1d7b477aa0fc00c7c6c729bf76d3300c9aebaa7cd9a84600c5710cf947d141a00c71fb90214a952600c13939e5eb1db5500bf1ecf59769c7f300b743df647e4f637⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨467,93170,0xc50ec170967989e000000000000000000000000000000000000c190e893dde0b9c000000000000000000000000000000000000bb98c8f1ba49cbb00cd02448aee35c0c00c7939d81edb7f7000cb5b649d060dda700c706148a74372dd00c9992c78d4f3ac700c5148fa3ad9f32300c79423e28ee20e400c1bee4a90679fef00c50ee7b8a7bc94f00bd597d9bae7d3d900bd0daea26ce5d3100b3909c4820f3186000000000000000000000000000000000000c515bd84a480790000000000000000000000000000000000000c19cfb016c9fa72000000000000000000000000000000000000bbacd1f0a410c6800cf23afa9684875900c79d5af1dc9dc2600cd885801d77665100c70c623f60a373b00cbce1e59f781b4100c51b9067de0ea2c00c9c86f073f9f0e400c1cb12ea72878d900c731f5746c70dbb00bd650e0f400bf6200bf3093db313d10000b384dec5b89c42b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨961,93589,0xcb65545e79e27aa00c5020807f3ed23e00c9de5565e28362200c34de515560448e00c917b26e1f300fc00c15e82920b9bc1900c70fd5f2362ab4f00bf13460112bb3de00c35bdfecca49e0900b97a58d7386733f00bb58c13532ace2600afdf4788b9403c5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨596,99172,0xbdc20eb5449b9f600bdd016f4192691c00bdd94e3cd0c970500bb18a3f6a1171a800bb42e753baa6d8000bb5afc0d89958c800b38b5c6e279727100b58fe8b285024e000b704f93aa8cb19f00c723630e27bcd8000c1906c38fdf6def00c56faf8fc30c05200bfe72e8e375722400c39423b2a7d523000bddf959a1ba498400c16f379f434e97a00bb6a43f781d5e7200bdb353ef400ed5300b72a515686878a000b5ce08fc628135c00ad678ea1e79d63c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨322,100288,0xbb1a929190ce2a500bb2273ef63f205d0000000000000000000b776568db73565600b7a907a5b116e7f0000000000000000000b1392fad2b7dc1100b31a0fbd25d9eb700c370bd1b66e2fe000bdf128b07be953400c1cd02e6fa2336f00bd2c2d00bc23cb300bff9b5589415e9000bb27f06f08d271300bdd434e9fbf0b0300b7cabef5b85af5e00bb2c67af9433e8200b38499e05b0730600b338870bd11e6d500a9b87b88d5564da⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨379,100449,0xb76dddfc6296beb000000000000000000000000000000000000b50513dbcc5c46e000000000000000000000000000000000000af0abdbbc3b38ae00bfd10af300fad9e00bb36dd6b17a15c100bf22c9aa60b901c00b97816cdb92d99400bd4086fee89369c00b775730e45a08bb00bb2b724b508cee700b520cbe8dc69dbd00b7829efcd9e46ad00afb5d2c8e0813b200af823d9e56b5d1500a5f2d924ee7ce3a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100699,0xbd29997e945593d00b789d88f9713d9600bb72ee890615e3600b5daa1f7ae0093a00b9962351b5d116300b3d27ce7a2fdf3f00b7742733c29eee700b158e7b86f3441e00b3c67fba16ae5d600abb93f4b130270200abbb2738e06079800a1f7d6e2874fa7f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨322,101846,0xb109c7a101b291100b112088be4b2d7700b117744010b94a300ad41855b0d3c37800ad724aeb541fb5700ad8e1505e62e1d880a5a4487531ca9a900a7b40bda9b42a6700a91e5199fd3648e00b97e18da863e05e00b3f1cd83d24df5000b7d58ebb0502b7100b327086acb36e7000b5f6ecebe9c4d8f00b11b25aefda571700b3bcea9a33b23ad00ad9fb760d24ed7100affe1b464bba55b00a9481dc17fd3b9d00a904680febedb71009f72cf36eb78218⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,102786,0xad4c3914c1e67be00ad55848bfe031ca0000000000000000000a9aaabac180c90800a9e4fb4310b0bec0000000000000000000a35dd2c0999641700a5361ce0746eaf500b5ddcba6dbc359700b133a96b1d549df00b52364284141beb00af6a60ef245621900b337952b022197e00ad5bfd0bf69ddaa00b118ab98cb823cc00ab05e2ad395654000ad5cc18463d107a00a5ac44b9711548a00a564bcde0219ab5009be2cccd7f6f26d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,102918,0xa9ac58d7a93042a000000000000000000000000000000000000a7292848d835489000000000000000000000000000000000000a12c28a93a1a1c900b32bab88279964800ad7efdf3d82c3cf00b16db25ba0f7a6c00abc401b0386a45c00af88ffc1865b48f00a9b5460198e2cef00ad658bbbc6069c500a748f14a92adb2100a9c0f277cfb622d00a1e5acf24148bcd00a1be3f1495ad3820099154d66fb0aaa6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,103122,0xaf7d9ec387da81100a9e32b2ff00077b00add07546773696000a91c3c12c46a67400abf05eb4690555800a71095d536ea3f200a9bbe9bace91a6100a3896b1406acc5400a709083f321118c009df3629475a52c8009f03225a63a186300951eedaa6c75922⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,104179,0xa3376af2529398900a34110402415f6c00a3476604ce78110009f72c4a9efcf881009faa6666da31b46009fca19265654c3c8097e851ba3c300f10099f31449212ad37009b46d56e472e33200abe86166e195b9800a730b77e448bae300ab256d5be30df3c00a56131a299140cb00a9336de5f59608e00a34bb6eb29b7f2900a70a7812d3afb21009fde367a541f96300a32d36580abcfa7009b76236a69bf8d1009b37d3cf0abf6ae0091ac68c75277113⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨273,104974,0x9f87b1aa4262955009f9293439e396ef00000000000000000009bf087ee5d105eb009d19aee0a5e08ac0000000000000000000959a9eb0be3fa3c009766a2d60877d1600a931521efa59ae500a3791c09db662f600a76ccd3b97fe2a500a1b335ecc771eba00a57e7b20bcdf839009f9a266daed659400a35278b4ed8151c009d2fe87cd61e3e4009f9f0c375e992390097ece2ba59296cd0097ae7681d3579df008f199fcb4594a77⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,104964,0x9bfcca6c9480d7b000000000000000000000000000000000000995c98a1f3a42bc0000000000000000000000000000000000009362605afe8465700a5803febf0d18cc009fd77dbbba49fcc00a3cbfc33c44fc8b009f110489e064c3d00a1e5754959c0fdb009d03a46438a31fb009fb2820f3f197d700998137ebc45e9f4009d0d6dfffbba5b400951b0966f59b23b00950f906c89873eb008b477c2427e9580⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105069,0xa1ebd964379797e009d2b38df4c5228d00a125e55170153ce009b59cde3f83fb87009f34c76763f0b4900994663402d1977c009d0fff3eba9cd9f0095d1681952c44470099416d9bda1884c0091283e67efc64ac00913e7de1d51bb9600873d5ff757d8401⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105740,0x957be2699a08595009586f108743c81d00958e520bfe82a300091c968fb124f880009304716b0082423009316629b82016d0008b26943a111ac10008d3df9269448fa2008d937d208f2b3b4009f381255318e17900997abcb20f7bebd009d71ab7f48e6c4b0097b0e4963b4b263009b7eca7255097cf0095933502cf349dc009948d2f5369db37009321a93426fad5200957445baa63c846008dc9ba033d57066008d651eea2ee0b7d0083dc3a8fb71c531⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105978,0x91e31050b0ae6d10091efd72e96932d900000000000000000008f36c8ee32cbe4e008f5ddaaf213d537000000000000000000087fb02b9985929e0089cf0421098f1f1009b82455f0f140b10095d4580900920e40099c9894e5d8dbf700950c13989b4e2130097dd2188ae7df370091f898c14f849770095a53c1977235f4008f776c54209378e009303dfbeb07c044008b35fde3b8c2dc60089f6825b7ed4d41008140c5c695fa011⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105395,0x8f3053b27909f850000000000000000000000000000000000008b9f78e9e753abd00000000000000000000000000000000000085690d1efb7dc8b0097d42c7bc25513600931c0339af787f0009716baefaab12b60091474582e8af8b00095250cd1f6e7547008f3678e56f80b9a0093055a3ffaa299f008bcadd0987d1076008f419f6561e7f440087453979732a9a30085bace4c57f59c7007950c468f38cd11⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105308,0x9513e0a7249fe83008f4e707b74109e5009347f711690242f008d8039cba41ae14009155b216a847fbc008b6626f38c301c4008f27df158f024e50087ec83fe3a1c9fa008b48f08be23977b0081c44bd1fa4b7a6007defa3799d97d290071d75f19d2c49ef⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106652,0x875c16f4e0c1b3900876ca62751d23d8008776066694b84f700834f8affb6199960083a37244644d64b0083ccc0e9e55381300792834cb0d8cdfc007d59e71bf1b7e33007dd7fc236e3d5d000913de231082bddb008b7f4e4b305d839008f72c613ffcd4440089ade0391513237008d73a4b3228c13800877c69e161c52c6008b2ac57eae4c30b0083e6d97743d2f96008717a11cc7dfef8007f11430e38cde1a0075c8bc931802c7600000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108687,0x836b3cc9248dd7900837a9ba47d2d72e00000000000000000007f6057afa303816007fb4becaaa43efa000000000000000000073be3aec74e1fdb007964af2327af844008d59aef8e19aff400879d882dfcc09d8008b8b010fccc7a5a0085c56849357a77e00898274198363909008384d187c512884008732a8062945c8b007fe8d330173cc5b008331e0b8370194b007b1a1fa1fd9587f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110022,0x7f7bfbaa26e57270000000000000000000000000000000000007b8cb5ee8481e770000000000000000000000000000000000006fcc237c04ab8d3008968d11fd5a0c4a0083ad68922814e9000879755205133ba70081d0f116472a086008589838531286eb007f888ce458afd0c0083354997abdc4d8007bdc76743dd2f24007f3391d4d65c23c0075aa685e4f6f0060000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111105,0x856e965eb575593007fb275240e95737008398ef2b00af657007dcfcf181c7dc73008182f5d4707cd92007b7b83483c21cd7007f22a5525cd99470077985a58e93d67f0079f807c1f06a35b006d130ae6103d0d30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 209376491350117217264777187056727085012172494923249652807787748

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
