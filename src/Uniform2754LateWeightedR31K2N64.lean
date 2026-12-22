import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,64,31⟩
def factors := Factors.ofNum 4270 5170 4433

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d344be6e6c093d900d344be6e6c093d900d344be6e6c093d900d544be6e6c093d900d544be6e6c093d900d544be6e6c093d900d744be6e6c093d900d744be6e6c093d900d744be6e6c093d900cf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨50,65538,0xd5d24973dca9e7f00d5d307d751160180000000000000000000d72db91ab70218700d7304d26bbf8d190000000000000000000d74f7f83045cba800d7634f588122fd900d90f97eb9f51d1800d507ed5eb2c5c8000d96a83fd5b6a70d00d5606d128505d9a00d9e35ea4b501b4d00d5d3898d2e4c24a00db416ab855ab49a00d731effe5196a5a00dba399f99c14ca300d76f6f59ad3c8dc00dbc05b07d9f9f2500d1f86f09f7ff0f90000000000000000000d721abd803e36e300d72223ffa80ce710000000000000000000d77698fc6754d1000d779da1a1318bb60000000000000000000d79f03c408ffc0300d7b80578601d7f800d576012e2f233f800d5481efe049bcb000d5f32addd0b215700d5b60ab2ddff48800d74ca5814118c4200d72275dbfe7861b00d7b9cb994f64f2600d77beac46fd191c00d91e79199ee4bf200d7c7535ddae743900d91e8a5bef294ee00d3108cbf496f75b⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨64,65538,0xd734b2ee11fa307000000000000000000000000000000000000d714f6535bafe6f000000000000000000000000000000000000d51277c19c420e900db322229628341400d7196dfe82523c100db4ce6de3eed03c00d73014ddd3d8b2700db5c26b9950677700d735a7770211d9500db5212f7ecbcf0e00d719432c58e190000db0b4421924c9b000d53d4441555a18400d72eaaaa48f41f300cf67eb18220014d000000000000000000000000000000000000d77f7fe1cbecae2000000000000000000000000000000000000d757a28285ab531000000000000000000000000000000000000d551017400651f200d7aaa20da8981d800d75de52cdfd6f4f00d7d08ed0f9a266000d779f91c72da1d300d7e694faff43ab100d780b48923f88b200d7d99b2465d59f200d75d1001e840a1800d775b84340cc41500d58706d2b6e596500d392cfd4913684400cfafd79fce6522a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨174,68897,0xd7c48ccae9639f400d760bab9688fc3900d7a52e714fb14f700d74286380cddb7700d76dbd1681047bc00d70972ff337c53200d71c612ad8535f400d56fb1be894c9e600d553d218238907000d32cff1cafd05ed00d1062b44105dd3f00cb70b24a3209f4f⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨343,75925,0xd5009077d7fdeef00d50542cc40fb0ce00d508587421dd33000d306f7f99c2ae1a00d320f73d8da9cb700d32fc751e33ca6a00cbda91afba8800c00cf2250a8c08ce0b00cf7f7d9d611fb2e00db0caf6d977a6b700d5c6a6f0c87d91c00d9c0f7d98ff62e400d57434d93ec7b4400d957784c8bc796600d50a7270da6915700d7cb795551fc0b000d3392da3335cef500d5c41e8b460497100cfb883d274bdf6400cf93edeb3b2ac0900c70ec08f1d4d08900d3fdb9cad0a83f700d5038f39d1513db00d506a4e1b23363d00d304b98e72ab05a00d31eb8d26429ef700d32d88e6b9bccaa00cbc930ccb01367e00cf1df86ffdefba600cf7b25649e828cc00d77c9522b3da5b400d5c3f7d2da9661a00d73f2e29bd3679300d571f9fb4f7c20d00d5e9cf95b95fe5f00d508bede6abf46400d5491edc5f9823000d336ef3809dd13600d34506e6cafd4ee00cfb42b99b220d0000cd0f6c130affb4400c7004bb6f849e0b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨495,80929,0xd1b878636a9d86500d1c031eb6d9146a0000000000000000000cfa25a343c76bf200cfc8c6d745724450000000000000000000c97f5d7bfe49ae300cb858f192b8a44b00d911784676fb3a700d3c3ebe8941b53c00d7abc60ccf6eeb900d3594188b7519fc00d72f7351b05c13200d1c589559620d3100d57592956fa983f00cfe21cb954ecc6000d34add50216e4a100cd12b4f8939b79900cb7e3dbd32eb29000c3506e1c77d94f60000000000000000000d1b1cee0130e8e300d1b97e5582046370000000000000000000cf99b523851f85a00cfbff3b964974360000000000000000000c95f616629d5cbd00cb743a78f52b5ef00d58511875fb9bb200d3be419377bad4b00d53198055883bb200d354b3c3d3db05000d3b2d6e11181fdd00d1becee2e5f945b00d30cec0191415a500cfd92c62794c9e500cfde56f49aee8ae00cd09a1d3822882e00c90b30bdf726c8800c31603afada8d4c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨481,84478,0xcf548d3e5d7892c000000000000000000000000000000000000cd34909dce713de000000000000000000000000000000000000c74c2eb0c6c67dc00d5dae3bbeb79d2000d182157a092683a00d5630db93b2261800d11912c9453f1d900d3dc521d44602c300cf598e4951f999300d310e55f370ed5700cd4cffef8c62dcb00cfafca5d40acae100c927c9acc8240f300c7da2fbbfe6d5cc00bf5dc1fa83a6a01000000000000000000000000000000000000cf4b30bd896a9db000000000000000000000000000000000000cd28c7093bfd080000000000000000000000000000000000000c724eff8fa2648700d352cf578fd3ae300d179d947bbf5e6d00d1fd053a0899cde00d1128c0a2eb987000d156921c1adac1f00cf502258f48e45b00cf8ab8ba3acdff000cd40ed87f7cc77f00cd3a26818edf6b500c911e72b75af15100c54d9aa8024ad7300bf17add5aa3ea4d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨431,87544,0xd106e946bc9d99f00cf1ceae2942e0be00cf7c6076e145e1700cd8c1dbfcef260400cde67534f8542ca00cbc515f33b7b5b600cd04a95f602e98200c980f4e67a6a13100c96e239e86cf46300c3d8998d21ce4e900c181be32090034b00b9d851564cd40f6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨293,90623,0xc9051d9da24884700c90d21d44d310b900c91265aa1a21bd900c54ed22224349db00c585418f6f99a8500c5a445c6c51055e7ebd8352681e2e80e00bfc170f2eab857600c129de71069326000cfee0bd043d75f600cb866e8467686a200cf5490361e60de900cb039388cfbd67c00cd98012a15ac32b00c915fbef7ebc43e00cb8cf49151822a800c5b7f45a56e605c00c7d70d7e492169f00c156a2e3a25525a00bfa57fd479cdd6700b75f469659cba9b00c905c2fb036e96600c90dc731ae571d800c9130b077b47cf700c5500139c775ae000c58670a712dab8a00c5a574de68516637ebd8a5bd93d242ce00bfc3c3739173e8300c12b07b159f0ee500cf3d73c2033754800cb873f739f3882600cdb85da3a252c9d00cb042057edcc66d00cd0925486ee8b3700c916a14cdfe255c00cb049cc0f00a7ea00c5b92371fa2716000c73c7d549d45b7f00c157cc23f5b2ee000bf1845e7191ebe100b762b9887fa7bf8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨375,92960,0xc53b9755f2c558600c544b0083a6b0040000000000000000000c1a669ba83adeb900c1e59172e31f50a0000000000000000000bb53bdba16e034700bd398c79e373d7900cd38c7bc535ef5200c7e940bddd2ea2a00cba49e531b2b6e300c73d0b7dba76e0600c9ec2d899192d2200c54b04ed340721600c7dd65877fb2f4c00c307d1cf16b1e6f00c5349628db703f500bdb6712e5282bab00bd316d391b8b3dc00b3e88b678a7a9e30000000000000000000c543955eae2382700c54cb1e3ea975730000000000000000000c1b4865f84cd37a00c1f3c664734bd040000000000000000000bb66b53380fddab00bd48a4ed0e7078200cf61c96bf40d18100c7f41db6f145caa00cddbc354e06b4fb00c74425572dfc0ce00cd165a20f55c50f00c5530963d906e1e00cb0dfe1389b06d800c30ef3fd8ac1ab500c75d0b1896b526700bdc5c1aa546f5fa00bf59781ae837aef00b3e1e72d8cea2a1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨809,93844,0xc18563b52591983000000000000000000000000000000000000bf1bc3b6f37ac06000000000000000000000000000000000000b921a5d0ee6096300c97c49b397d48c700c528415c3d5178d00c7fb8cb4b02aadf00c37d803095a0e8400c72806838da7fd900c18df99f9a01ac300c5212158ac0f67d00bf3d2e2bf8ea7a500c17e71cd682b5ee00b9e3c750a310b0100b978e37a530c60700affd9be03f3b41d000000000000000000000000000000000000c199eacdadf03f2000000000000000000000000000000000000bf2fbc0d3491ff7000000000000000000000000000000000000b94def4baeb8cdd00cbae251d336c5a100c5355b640939e1900cb1f0bab9041a3200c38f20ebe08445700c94ed5de2cea53a00c1a2a2792c1108200c7470947dc1e2cb00bf518b2001e46b200c3b09598e6238e900bb0c17ba21bb1aa00bbaa4ccd0c8fafe00b14c5f9c8f329a3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨900,94084,0xc902d2bce26740b00c17d97f0e9fbdec00c758852ab5e6ca300bfec67e4a0bfa1400c59018f2a72ee0a00bf01ec975e9fc8100c381bc6c62cb5ab00bb966c35803533100bfe8e3afdbd2a9400b7211c8665750ee00b7c9dc8247709a500ad66481f24ffcb6⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨532,99367,0xbb4d7ea3767cb1000bb57d5b964d49a400bb5ea0411cfe08000b7a3a6b2a8bab6a00b7e21bbbb60b1e500b902d908a283a1e7eb12c83e6dd0cae800b32d152e24ed96800b38a618e470cd0700c3b183aca643f3200bf2891ddb45653c00c3111b9a1bf9b1300bd687253da0178600c12c2d5b795855400bb6340b40b6262d00bf11a514b71a20800b90e239455d33e700bb484b909739e3700b3c37afe0bfc3cd00b35f87b023c7e3600ab08d2d70bccce2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨322,100287,0xb7a5304193aee2b00b7b0d85f34cf02c0000000000000000000b518e2bb1be384600b53e8a0f6dcf3a80000000000000000000add43067c43448200afa61df498a45b600c1123c6b5fc119100bb710095d4f33f700bf57056ea7f7d0100b9bdfe9dbb8ddfc00bd78f3ca486587b00b7b8f5c2fd3966900bb5e49ab47cbed000b55793d21d5191200b7c429e4e712ce800b12411f071749d000afcf562fde351d500a7462c94446a6a9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨376,100391,0xb5119bc385f6e14000000000000000000000000000000000000b187734e02071ce000000000000000000000000000000000000ab8cafcf3a77db400bd5b4cb61e64d0f00b7cf7dccb2fe3af00bbb2ab728dadd3500b718a9a562d77a400b9dfd0c0bf57f8400b5173dda27d743100b7c111a5733fa6900b1b0c5fade0639300b52226ca941d71300ad467a8060a40aa00ad1dd5ae24c63b100a36dc76835c203a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨457,100688,0xb9be022fe1fc71200b5269182888bfff00b915fb55928e2e300b3630b895d8c24300b73065ab0ab813300b15cfd5ea756e7500b516c74275a578800af01b191f8beb9500b1536232c5beb4000a946d853d63276700a945868e263f5ae009f6ecb35b1681b1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,101919,0xad8cd1f942dbd5b00ad992b699d72f8700ada147c154424a400a9ddefc98f6370f00ab1368669f074b300ab282ba830d96fc7ea334cc7583e105100a5416fc4c7514d900a5a69d21508862a00b71ea4855bbae9100b1749e9a61a9cea00b55ff23738b927200afb9427e9eaa35b00b3787bde176248700ada6ce5a80664c300b14c4fe8481fc2300ab355887270f5d500ad7b01c1488280700a5e488fa9a8a9e800a57dd99542ec4b7009d0d27ad53af60e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨291,102932,0xa9ee4cf4897627700a9fc302d47fdc650000000000000000000a73bb8a3e17bc6500a7672ff4cc12e790000000000000000000a1005989daaaea500a1c7484b012dab900b365f258f1c209000adcbdf884db6b7900b1b3e43e99031aa00ad0e59dc299ab5200afd1167ef508ad800ab02eda2bbbb11f00ada1a57bbefb29200a7841ad41c494fd00ab0220a4efc1f9800a33b0416a168e3300a3046b96b6fd22500995d1ff839c4fce⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨353,103108,0xa73d697c33847b5000000000000000000000000000000000000a3b6172bfd1cd610000000000000000000000000000000000009db5cd661b54dd200afbfac5579698aa00ab1d5b9d08c2d0300af10982d749c55200a9500844a0915c400ad242e250d8eaa000a744107277333e800ab08e98fa10884900a3e55bd4127874000a74ae8e4da8cd9e009f6349ef57262ff009f435be8288e44200958f163dd713895⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨426,103333,0xad1bf1d74d4e37a00a766995915cd60c00ab58cdb3f6b100100a5a4e31ef029fa000a96f73cb6f01efe00a392466242faca400a74768f6274a79c00a120d1bd1111fc600a384b8ca427a97e009b6af0d1d6e7cf7009b759fea6bbbf6200919a30de6427bda⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,104404,0x9fc948ae4deb0c1009fd784d24c11e61009fe0de305449425009d0e97ed7d75adf009d376f2ef3e050b009d4eb4720aad9b77e955fdbcb4c45b58009769020fe602c930097d95be2243b1aa00a969c9d0b1dcd0700a3c2578e69375f800a7b1b51d6e8423a00a3045344f62e1d400a5c5091b4b69459009fe73cc61ec2edf00a3871f009de0774009d5d78b5da7cc41009fb743546315dd400990f0f2dbdab5fc0097c04a89ee1741a008f30d984b2b3f47⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,105206,0x9d1e38db32d1e98009d263982fee0b62000000000000000000099689d443b76bf30099998d457fdbfb3000000000000000000093272b2f17f503f00950249bb83bf12700a5c23bfc669586600a1155f0d5075d0e00a50c52c178e09e9009f3f455ae31077f00a31877e593648e6009d2bcbc306a18db009fee7548f0d47460099ba1a43b3e62c4009d2d643f417f869009563b231e96e01b0095341bd8fad9102008b8f68b818c6fb1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,105195,0x997213ba901ea3c00000000000000000000000000000000000095f84321c70f15c0000000000000000000000000000000000008ffb04c06466fad00a319ed9a8de7ee3009d591f14e450b0300a150aeda2b5e4dc009b8ea66bd184713009f6241d09dcd6d6009979c3f291ebf1c009d3be135e66a75c009716df0a197df1700998596cdb30c7c60091963c105120c4e009181e56a6f9af0f0087cdc073569df7b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105298,0x9f671ae9329880f0099b3ed7263b8eb4009dac22b2d19f9690097f681466d5f08a009bc079e7d53dc0c0095d899b8323bc2a0099898af879f564c00934f2c4f8ad38640095ce5617a88fb4b008da65326a036abf008dc202722af29560083bc87c9f917627⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105970,0x931195fc5721fc30093199750f7b7d2100931eeeefbd1d364008f47748dec739c4008f752b4113e1fb4008f8f030841e391b00879fda0f2dc29fc0089c340a0d83f697008b1e94e7412ab8b009bc57ea30401f490097128d484dc2f71009b0bf4041df82da009538fea960879a70099149d7f033f541009322789e0e9330a0095d9538eba5369c008f9f40ba2355a9500930a31255421f9e008b453e0ad4fc0600089f5abad7b6b64300814ca406feb3dfb⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106211,0x8f5a343f48eb63a008f636c095778c3200000000000000000008bbaca8db0a5f59008bf2ea492402400000000000000000000085644fd08d6e39400874733d2cf368040099174af254f497b009351da5361801bb00974a05c02df1001009181c26f33689490095571af7887e2c3008f69bd6d008531000932dbabfd4840df008d0bd31e7199e9e008f722496b48a1fc0087b6e7312e8d79400875fc05cd6bb3a1007dbe9198559fd21⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105627,0x8bb26d7d089772a0000000000000000000000000000000000008926f322592e59b00000000000000000000000000000000000081f9ecc1c98467b00955102b5c3f6105008f97f1d58529930009390539e573c111008dd4e0174bdd2440091a3a61b9ee618c008bbb42bd0c48331008f74e1f614b65560089460738c5df758008bc87b8c524c0980083ca71c6e00c34a0083344d89545e2d30075cc0fc963cf2b3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105532,0x918bb1b1730234e008bde98ddd6aebf7008fd553479c3f461008b123f06008feea008de7994fa2e8fed0087fd960b67b8f7e008ba4b8cfbbdcbbe00855cb7bdabcd6860087d150e8eef3310007f3c6b55025b81c007b535aa46557807006f3e2bcf1d0acb0⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106869,0x83ed87766a058520085028b89f03a7d000850937194d59ea1007fd91dcd248dbf4008127f6f360284330081453628aa7e10b00759da3391c0aae30079e3c668e02ab84007b4a17b488a2a80008dc660a159225db008911549775da086008d08687d7e89b39008731d0c25973c7e008b084e6a6bae08a00850dc29878993be0087a774de8ac22d1008157b0375da87fa008389e1289c50022007b7e3d26f894975007334d65c66cbee100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108900,0x8100be879497c3400810ba8038a6bda800000000000000000007bef421beb8dbec007d334dd5b25ca320000000000000000000713791c23077ef00075f2da8c6da40b00089ec8fd7e2d3a9e008525f72e0dad639008918d317565918600834193983b36195008712058b17009f1008112e79971c3dd70083b169b943f11a2007d581fdc9d0ca41007fae1606bdf473f00778a9e3d55a59ef0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110232,0x7d0be84658343c300000000000000000000000000000000000079165c2aeed70410000000000000000000000000000000000006d4147d564d54060087004f6f930648a0081305d6923b4a5b008520c35cf0e8ec9007f48d3ec624b84e00831644d7c9d1c3a007d14cf255503e61007fb4163527baf8000794eab13c727d36007baff684bbb4cd800732a2f1f9cc1aa80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111305,0x8303b7f9986e026007d3323d794211a70081212b8fcb18831007b4739d8ad83e4d007f1103a18f1368f00790b0c470a0be38007b990dd60767eba00751e50f1c69a6d7007761b00b216b2b3006980156596c016d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 71204153004161045948020203386203447201909039450981660039542329

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
