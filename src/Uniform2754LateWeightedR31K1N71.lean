import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,71,31⟩
def factors := Factors.ofNum 4255 5077 4405

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33ee6f9f42500600d33ee6f9f42500600d33ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨42,65538,0xd5d686f8506408d00d5d7455bc4d02260000000000000000000d730b83a47946c800d7334c464c8b25a0000000000000000000d7542efcd16093700d767fed24e26d6800d911fdfbed1623500d50a403a22eb2c300d96dbb13fab0d1300d5638b3ac034a2800d9e7bd535ac8df000d5d7c711a20645900db447ff359bec7400d734ef1de228f9b00dba867018b9b50000d7741ed37a4066b00dbc98fd3b15bc7f00d3206a751635e500000000000000000000d71e91d4478ad5400d71f07d29aa9f400000000000000000000d772e1b5c1ceca500d77613d6e7b5daa0000000000000000000d79c6f3cff1b8c800d7b4fdc94d540b700d572855d9663ff400d54483e38b0fc0e00d5ee892ab70ed6200d5b13f9715b1ea000d7499dfd7baf0e200d71f5835f88a89300d7b6044db2f435700d7781afebf590ba00d91c90d2460c74d00d7c40534c14d7ae00d91f9c3e34f0bd900d33398b3432a9ee⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨54,65538,0xd73c661fadf322a000000000000000000000000000000000000d71df085a3aec92000000000000000000000000000000000000d526b60b071347e00db384c2543cd04300d71f2935d57b44b00db540990e8165ea00d736b96d0daa8b000db6478731a0f66300d73d5ccbe3080b200db5beab0b1b915f00d72247204c8a81f00db172a29a81211200d551f399142e8fa00d762d24051f60c700cfbdef345291d32000000000000000000000000000000000000d7815a8848ab8dd000000000000000000000000000000000000d75bcb8a6ad2c48000000000000000000000000000000000000d562ad8e74f4a5000d7ab5f4a23f31cf00d75e04ed47fd37e00d7d1f0657b2e31800d77aa8a5f592ced00d7e92d9c7a2143600d7828c489c3708500d7de81185cc3cc800d7612c22fe3f9d000d77f294c2a67e3f00d598464a979385700d3d00d75cfc973f00d106628c51e2d87⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨157,68688,0xd7cc6af1574603100d76700df74b478700d7ae4d04610700000d749ddf17af0a8900d778453b7cfe41200d711eb727478a7800d7284bfb1ccef0600d58269314eaa26600d56c722cde37a6c00d34e1ae16ec242700d143eda170c293500cbeb5c2d6f2ed17⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨352,75471,0xd5129b7edb4dd9700d5177431141d1ff00d51aa30ba45f95e00d3223820abe7c8300d33d8a29cec6a6800d34d1b44f94578b00cd283d80136cc3600cf52ad20551a97a00cfba19d0e8306ca00db1830d15f94fa200d5db28dee3c8a7f00d9d7b0097f187c900d588473caf893bc00d96ceaed4afd97500d51cce332be752700d7f0ee2089eb4e900d356fc132abf8f000d5f9d46601eac3400cff965c540e33c600d108977c2ffc7e200c7614d2d3471c6600d5108aa6014818b00d51563583a175f300d5189232ca59d5300d31f71c49e2a4ec00d33ac3cdc1092d200d34a54e8eb87ff500cd1d13543fb0ce200cf4d180a6b3c9d100cfb484bafe5272000d78593ffd2e6b5000d5d7f4d28ffb8ce00d7491b78072711c00d585996ee68e83f00d5fea173c0e8dab00d51abd5a51e191b00d55d21823c50f8000d35435b71d0215a00d3644db456a8f9200cff3d0af570541d00cd5be090e0d43ff00c74c4c29f131078⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨522,80318,0xd1e83a45c85940f00d1f06d414295d610000000000000000000cfdd5c851b7f69800d1036d3636a89c90000000000000000000c9e59f4fb4de22c00cbd3836065a4d5f00d9264bdfff2c4a400d3e7bf308f0613800d7d07d1a63d66d000d37859642b9b22600d74da3679f385c400d1f6180e50c649700d5a1ff22bc1118c00d1111783177b49100d37cc29b9fb9d8500cd44062c74bb60500cbf0aecbc43a7e700c3c05c38794b6930000000000000000000d1dfd5775b0adfd00d1e7fc3811850620000000000000000000cfd2355bcdb07bc00cffb7a4ff4edcae0000000000000000000c9ba66e53c8d08500cbbc2efc6717d7800d59af28bac03ce000d3e0c75d7715ce100d545a052d23922700d372b2306ed2e0b00d3d51a2fd6f799e00d1ed9eb027a44c000d32729ee4d2994a00d10b556326049fe00d10dd43b04e403300cd37d547d76e9eb00c954455c5b7cab500c36bb6ad634ea07⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨488,83848,0xcf8522518feb3b4000000000000000000000000000000000000cd69b35152ee177000000000000000000000000000000000000c7abbc6337a38bf00d707d76bbf8726f00d1ae4a832f05f9300d58dff786e81a9100d13c4bb7caf5ae100d50e2731422a37f00cf8a9bcaf1e613c00d33a967fd621a6200cd84bcc81aa6ee400cfff38a8cc322a500c96b845b1c1225e00c93b80b581fb6c500bfe22d1bcd127e8000000000000000000000000000000000000cf78e7b7b3000b1000000000000000000000000000000000000cd59f1db40c4ec6000000000000000000000000000000000000c775260ef11406400d37180b5049baa100d1a3cfad931d22400d317f88f48a9cde00d133e72dd34686300d17d4cf91b91da900cf7e4dd5ea065ac00cfbe665b6c3d51600cd749e404b685b600cd6cae82e7e2eef00c94d376e96ef31000c5b3358edfa80c400bf79b0327dfbf0b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨408,86946,0xd127775bec01e9700cf4583ef6521c5000cfaf04f9b8914b400cdc883819fc5d5b00cf16d68b29ec24100cd08b1f9bbc967e00cd2fe4a81724c3500c9cc5f68fada59500c9b88b13d84107900c5313f72211dbab00c30590839e7729100bb532e1b13e1db5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨276,90005,0xc93ae28c504d5bf00c944406096095e100c94a6733f26066b00c5a23c4e1003c1800c5e355cad5ceb7600c70436c7a387fc58cbf0bee4858f006f00c12a01b0e50512000c1887f8c4930d2000d1213fd66dd1ade00cbca752e1e6c35800cf9204821426a4c00cb339d946f948f000cde76e3b3ca65e600c94e981efe7121000cbe337cfc66bb2300c70ffb9dd77259200c92ac3693d6b5a300c1c253f1199526c00c12b5d3e414ae9b00b90587c62473bbc00c93baaa57734a4b00c9450879bcf0a6c00c94b2f4d1947af700c5a3b2a1febbcdf00c5e4cc1ec486c3c00c704f1f19ae40278cbf107c0a8c9844300c12b8757c5d567a00c18a05332a0127a00cf6fce45cab469800cbcb6d5b25fe1e600cf012329a86197900cb34460d76552f300cd395163248755e00c94f6038255869b00cb39a2e3233ce4b00c710b6c7cece5f400c78bff276dc740c00c1c3d997fa657c800bf895436a4deda900b9080013c71e88d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨384,92260,0xc58905819c78b7d00c593e05d3eceb630000000000000000000c3115559e905c1300c337cfc6b1c520e0000000000000000000bbd7e887954d74300bdac05cf7c94ae600cd78ce0b02678ee00c927a1335b3846d00cbff544a89d01ed00c783245975c0c5500cb2f3e80b28fdec00c59b6dbd2661e5400c92c3245f61048d00c3516be2c502ca800c5929f37c497d6600bf2767f9e64141000bdb5cfeffcc238900b57055fddfae1eb0000000000000000000c593a015db944c800c59e7f9211d86a40000000000000000000c31adc4e228b48400c34165bc346ab8e0000000000000000000bbfb6d12d44a3de00bdc12117a263f4b00cfa5ed7783e945600c92eb4e81866e6a00cf1e47dd4b7079800c78c759a36ca00900cd538ed4cbf1e9500c5a6101904ede7700cb50252b26cfac000c35b0b5dd2714ea00c7c2d618ca3aa5200bf321a57f0d103b00bfea3d9e91dedab00b56704d95b74a37⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨792,93059,0xc1f4ad1a2702540000000000000000000000000000000000000bf79dd9ac550d9b000000000000000000000000000000000000b99ec78a17eccb000c9d866dccb88c0a00c5714f66a2d3ed800c93e64350c97c5100c3e0facb4863a1700c778cc95361822a00c1ff2e2324db9d100c577a0f650ae96900bfa3657a65a825000c300de80002d05d00bb51fb9162d146d00bb1b8bbfd25347000b18d6a5d6854268000000000000000000000000000000000000c308797c4d64cff000000000000000000000000000000000000bf96063b0ed919e000000000000000000000000000000000000b9e45391062985900cd087c7716242c800c582eb47f96ef0100cb6484e506e1d1b00c3f8e4a3887de7100c9a5ebd4f45a76600c30dd04e5c3d41e00c7a49c54cfc7fea00bfc014f469805da00c51fa12504326a000bb78518f6123c7700bd3d803402db10000b303f764af0c39a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨873,93259,0xc948b0cf51e9c3e00c1ede44155703ca00c7ba0b6338942b100c142782f99919cf00c7047bb1779987100bf587aebbed23ed00c5006ab5cc57df200bd184d1baef1b5500c15074eeee599a200b7acf075da0bb5000b96123d6092fd0600af287b36265a2b2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98210,0xbbcb53b40634b3000bbd8fdfd08cef6200bbe1f78fe4054af00b92d7e1257bce5f00b9584408e7ac40500b970a32ca4e07b800b1d1b9c1c78f47b00b3cc890f5caecec00b52b3c47a1ddbd200c51cc1aae41edec00bf88237a18fec4400c36ba640c386a4400bde3d0714d9b1b700c1973e9f48c120300bbe814e234c958e00bf7d2b0c445807400b9801a4f0448c3d00bbdeead8e54c0fd00b55571bee2306f500b517cf03745dd5d00abc0c5a75d0eb38⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨331,99126,0xb92d422fd2d3f7700b9352d118f5bdac0000000000000000000b5a2c7f3866016e00b5d77c1f8f4aaf80000000000000000000af7b39711a467c100b14c746806752c200c176872a349b72700bbfb292ba424d8200bfdac1e9a3d57de00bb37150d0c3601f00bf09b290755758900b93aaf435af598500bbfa3c7657024c100b5fa7f128ac188d00b953b94970d0c4100b1c5ad4da01148300b183e9348abb77300a91c2d68e8846f4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨387,99263,0xb5956918faef6a8000000000000000000000000000000000000b32c9f6af47a870000000000000000000000000000000000000ad4a2240f3a0e3e00bded0e7c3d8cf8a00b94afad42459a8600bd38880232e196600b79694ed0deb6e300bb5f05b4ece911100b59d4d5003ab80400b95015f10ca8e7300b34a31c58925d7100b5c191bd140cf3f00af07858a5b385c700adf187e2452b84100a54bc3ddeff94ea⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,99627,0xbb48bb79eab751000b5b49598187d4fd00b99eba6901172ce00b50aa264b50dd7900b7cd9d04b6a70c500b30b81bc3d7516700b5b0397df60cfc900af97fbb7f3262b200b310da6a503170f00ab16387c5babadc00ab26e33319a67fb00a15f22576078053⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨334,100883,0xaf3c18aa04c7c4500af458ff6792720600af4bc7841a6608900ab8bee7a5dfe89800abc59f78075538500abe67ea36c030b08ca515b155259e60900a71afb817342ae900a7711b8cb1b365e00b7b60e3bc0f6da500b31e36372a91ded00b7101e6e201092f00b157723ffdbf1a000b527f62d1a078b100af5003d4a1ad45400b30b809fd47e7d700abfb5a9a6a05f4a00af3e95e77527d2b00a7a5d122ce8131e00a760b511e5b3052009f078d2f273a9a4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101891,0xab9844ff67d84bf00aba330be4c1c26f0000000000000000000a90f58a7776c13b00a93275a57ee9a180000000000000000000a1d7ba48cee12f400a39d6c7029a3a3600b51bb8fc4955c8f00af6e45b94f437e500b35d98d04460e5100adb46216456b98700b17b411004d8eed00abaaca0ccdddf1a00af5c80cb23a9be300a949cc5eb34029700abbf50a7b9eddac00a519f87dad5a26a00a3f11de3ba64c90009b5f4b7f18c0b35⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,102075,0xa90f7821c344dd6000000000000000000000000000000000000a5843836a2fa7750000000000000000000000000000000000009fa184676e55c0100b1704560c5a93fb00abd7997c3070f1f00afc5ba81fe0a81300ab194dcc5ea44b900adee3da136e4a8000a914dac0d14302b00abc9fc62862fa0700a5ab3bbe5e1f33f00a928060254bc54600a14b28785b7aeca00a145acd6931589f0097a23d83129ec52⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨430,102331,0xade4d37367dbea000a9336ccf59389ed00ad29b3dd0f45fae00a76d65b7253946b00ab424a92828315f00a5644fd0b8829f600a925877b99358cb00a308454af7bb78f00a5698397e51600c009d63bce6445aebe009d88a3180d7daaf0093c67646cb1cda8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,103398,0xa1a5ccbbe46600800a1b26880880972700a1bab068694687b009f038529e69a4bb009f28e3c27c78f47009f3e2eacf558d368c97712f668c0d99d009970562326f03ba0099de7528f6f5e8c00ab409e1b874173000a590b8e0d4e22dc00a984bddc2f4b43800a3d5438c0ccdf7200a79cbd4071dd4e500a1c054af7abf5e800a56cc708eee6f24009f4bb1a1a2ea1a200a1ab6f20674e99d009b10ed2677fc0500099e3febecb9b79700915dd0500babbd4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨279,104183,0x9f1240a4de1f762009f1988d890654c800000000000000000009b67bbfbdaa3e68009b9577ebec5e3760000000000000000000953db18b81d682200971169aac91bdf200a79e81288938e2c00a30058262d619e500a5f3c1de2f9447600a12ae9bba0f686000a50982c808f104a009f1e99f14b3809f00a1def7656799c2a009bb3dbf61242293009f2f4d82fa421b600977240f2e2c8d4900975933db3f8cfc8008dd96cc56044382⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,104167,0x9b700a4146896c500000000000000000000000000000000000099042f9ac63118e000000000000000000000000000000000000931bf5010ab41ea00a50dd32ca93c48b009f4b82a6449ba3400a345f2feb914c9e009d83e79f52c235800a15c949b9371f5b009b7740ecaee197d009f3dd5d71fa75b900991dc0f6f2bd280009b96765c8cd13950093bb29c920a06920093caf20346430ed008b1e9aa15bba353⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104275,0xa16556956ab7b52009bb34ef00794635009faeecb3191d9ec0099fc49fcb0232a6009dcad1b39b9e60f0097e82b055622587009b9c115328b987d00956678fd33150a70097f7d5f9475a0ba008fe757f129381610091182ffe3fdbe14008725fb315ff4510⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104915,0x952720e9853918b00952f65bf8d60852009534ea6b105eda00091701cd4f1e4b5f0091a1010b2ead4270091bca4b7868cb22008b047deb732a40c008d0ea3c9dfd3bc8008d54fac56ca41d4009dd54fc665cba1700991d295cf7036a9009d189b4abce5fb50097497ff923f86d1009b26b6efb16967600953891eeb96515400990291a71ae16230091ce036ef9b38b60095306cce1dfc063008d81979dfdd33c4008d493b40c1105c40083c2bdc26fbdae4⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105119,0x9172241ba37bb3900917bf15d04be2ed00000000000000000008de0b378719fded008f0f0bab07fa1a8000000000000000000087531875ddcc2c300895879a34e26bd7009b2280e9508fd2700956028226253c6900995aa285c831107009396813ad006d1100976cff56b107f74009182a788ce67a31009546467ebc6a613008f231e47b2b4f150091977fff40389a70089db3bd8d26dc78008939e168e2d4182007d0a77d637d025d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104961,0x8dc2e27bc8e8d710000000000000000000000000000000000008b2e9ef683d0c39000000000000000000000000000000000000838012e17e4213100975a05e6caf6beb0091a338e6a52979800959d8542776098c008fe4ec1b5cc38020093b3ec210058a1a008dcc4e92eabd33500918448484f060a0008b508742731a1a3008dd22cccf12f0570085aa09cb9615dc800818b048856cd8fb00759ba010508aaa6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105465,0x9398f6a0a4ee8f5008dee73ea005b4d10091e46dba71dc42e008d1aa45a3496129008ff43087df15a42008b03df26b5b92dd008da76eee94a147b008756033e93d10bc0089b727d7b31fb8d007fc5ac191a64e7f00798ea59a1152d1b00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107608,0x85e021b6978a2f30085f8298d7decc74008702e25f408b85a0081a01ae8b7dd20a00830a5116711dc020083270055614dd1f00771849c6ecf7423007b56c0173360c9f007bd5375225e1a6d008fcfc8ff02a20dc008b160650ce8a124008f0b40138457f560089333de1292f241008d060bd58471bab008707850f612a3c3008992bd908ad93cd0083391f7146972a9008548ee698ef8470007d0ffdacb97efb30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110457,0x81d57f6eb81010c0081eb2683e5b9de300000000000000000007d8f2dc64635197007f001d174751665000000000000000000071a63ff94dfd0770077616ef70c2435c008be6470c197eba10087204e738831f4c008b10485a82161170085349606da1a94c008901aa79fe8ba480081f985e06028d4b00858218aaccf58e7007f22f5e3da31b5c0081551fdc8f7521500791877f1fb960b70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112423,0x7dcc219cc886d3a00000000000000000000000000000000000079ab6c50b5129b00000000000000000000000000000000000006db36930f1adfe40087e16103c400c7000831b419535475f8008708d445276073a008129a352db9a9130083ec1b0b5456020007ddd15a3019699800816cdf0f6719d26007b0933230164baa007d4ac6d8bcbb3240073a6858688d02450000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113742,0x83cc48a8d0ca72c007f0d7b8d9bacbc10081f3de1d200e189007d16ff7ce647a50007fc75aa39ddd3b50079b26d0f6ec0785007d44f6375b6642a0075ada5b9199b6e6007908f1bb51eccc0006b044309dea819c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 744007437864462988158885358021913420408163733718227554322373974

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
