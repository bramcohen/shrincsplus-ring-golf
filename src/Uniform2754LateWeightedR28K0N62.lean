import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N62

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,62,28⟩
def factors := Factors.ofNum 4275 5201 4442

private def p28 : Recipe := ⟨0,65537,0xcf985d2538fffbd00cf46b0ea93fffca00d1985d2538fffbd00d146b0ea93fffca00d3985d2538fffbd00d346b0ea93fffca00d5985d2538fffbd00d546b0ea93fffca00d7985d2538fffbd00d746b0ea93fffca00d9985d2538fffbd00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨42,65538,0xd71508cf80c92a300d715c1c687d3bda00d7163b4154c22b200d753ac7fd6d073800d75972c6b0bbb0d00d75cbd13fc1f0d200d72cd2f6e62811500d75b67eef374e1c00d774b03948de4c100d950ede6b23c97e00d546918b692f2a600d9bbce943c9c72300d5adbfb2755857700db21db61f5ab32700d7168e04bc4fea200db75040afbd6f8800d75ed3929a5ec8c00dbcbb297609fcef00d7842951c0272ec00dbb70170283fd1b00d1936d241dd2e2300d711f4296fb1c3800d712ad2076bc56e00d713269b43aac4600d74fa310938a49300d75569576d7586900d758b3a4b8d8e2e00d727a31f712c76300d75638177e7946a00d76f8061d3e2b0f00d5d30764eb32f5b00d5431866477185800d733a728ee0813600d5a91abb971fe8d00d791ded57fd3fd200d713795eab3883700d90264777b85f4900d75aca2357189e800d93c5fee3107acf00d77ef97a4b2b93a00d919d3e249cfff400d15fd50bbc10d6b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨67,65538,0xd75020720c3f03f00d751cc187bcb7990000000000000000000d71cdc5c147945e00d724a1b9e671e830000000000000000000d38eeb8c200714200d50bad778b07bc600db5fb5a8f95290200d741ba28229798200db77b5ab9a1f8d500d7552231ab0bb3c00db80669bf1fec4900d752f039a8ebb1200db6af2b3e481d9a00d7299da6a7948cd00db12ddc6fae005e00d53aaf582d3680000d7019217f50ea5300cf43d886d0e158e0000000000000000000d746f218c7f110600d7489930053a0d70000000000000000000d712915b6be540900d71a4202c7eb39e0000000000000000000d361a55f2e5a24100d3e87bc2b53a7f600d7ed98a367350a500d73a662005b0cd400d9080b8a7cd5dc500d74ce50fef8e80300d90e9e71736beb200d749ba35fe5f25b00d9002e32ffbd77400d71f30cac8af3ba00d78384969cac58800d522c29a4d0906a00d35bae6ba04b8a500cd50d3acd53156c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨51,69994,0xd5c2e7e64cb7e1c000000000000000000000000000000000000d5289dfe7a5a59c000000000000000000000000000000000000d172cfcc1fc5a8000db6503d07d404e400d737a182a5720c400db46dc7eab03bab00d718e03c33c780600db166188d512acc00d5c5e2ae458d9dd00d9a61771d95e1b400d532a713c2db1ac00d7e8df57d9be50000d1e56146edc4f5800d3794889f0a04eb00cb2d158af7b16f6000000000000000000000000000000000000d5a60e390356b16000000000000000000000000000000000000d50c28e17205cec000000000000000000000000000000000000d1150bd8556401f00d7f9c8e303837c700d729d80ccbb057700d7d07a932c1e48800d70a9fdf8ee281f00d78cb2afead110400d5a8f59563df4c400d72de5312c2ac9f00d515e780b6f079700d55daf0f6e6bd6500d182722adc8338500d1009010350825e00c95310b5ecb4d02⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨180,77406,0xd745a85b628fe7a00d5625d9532ffc7a00d70ef0b2cd0df2b00d51b0c21492ca4f00d59c7b25777a8b200d3857b7847436fc00d513792ead9147900d1a8ec4219f472a00d30de2a76074c2800cdb4235adeb0b9b00cd100c161149b3900c55c6adc9340d77⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨371,82929,0xd11c9d3f604080f00d123815fed2b98600d1280800c26d4c200cdce6d306956a8d00cf0541b2626eb5700cf165ffb61622f200c73cf44fa09517100c9973a4b7cf2e3f00cb0f1e619708e6400d78f3d49936355000d346c879355fcee00d72ef58104004b500d1e25a1f234f4e700d59a6783f1c3a9a00d12b1d5e5ef355c00d3d4c32e4b0eacb00cf213cd2adb3fcc00d16a844e638d79800cb386ea3dde94e200c9c3f20cd94e49100c1668545d2e36fd00d11ac231952209000d121a652220d20700d1262cf2f74ed4500cdca52f9bc62ea400cf0334970bf4d6400cf1452e00ae84fd00c7312c4c47ab0a300c9915649d07ddd800cb0c2c60c0ce62f00d51e3200e1f8a2100d344efa2baf578300d3b4830b5052ccf00d1df95c230825d600d328da00cd9768400d129425093d4dde00d15579ac4563e1e00cf1f2fb7573a1d500cf0b09a0b2833b300cb357ca307aecaf00c73a1973c3337d900c1599afedcda568⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,86719,0xcd96cb5fcbb8e9b00cda00147a88c4d30000000000000000000cb48a0bd486e1e100cb6f349ef5f17170000000000000000000c50d1e10e9c58d000c713d973643910500d53cd2cab65c7f700cffdb8c44eb9cf500d3cbc7409c7e54700cf671a9928f327500d328f58a4e0d97200cda6653ff0ba97f00d146854b3fe921600cb88c95e85003e600cdf6662d4d0c3b100c786658568f4ca300c707902beedfdb600bdbbde63efc07950000000000000000000cd90c36476994e000cd99ee500411b000000000000000000000cb41bb061c0a5c300cb6824ceaee61670000000000000000000c3ef3a73668437a00c70830c8dac717a00d1c7a5fe3378e2a00cff798704f3742200d14c544ab86a52600cf628bfafa4082800cfaecd9108bb8ad00cda04acc4a3698e00cddc77dfb79faa700cb819ed77a6add800cb712b30c36373100c77a2eb7f5fa53d00c37d2156125f5be00bd77b204b196303⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,88883,0xcb199eb38292e37000000000000000000000000000000000000c7cf413d081b7c9000000000000000000000000000000000000c1d34518ab4b38300d1cb0f1ed8b4b7000cd6dc5fd17011c800d1452eaac43e26b00cbf6b1ec9d0f96900cf98e373833fdcd00cb1ea7621c3dc6d00cdb3f125b5db1c700c7fbab851bc3dd100cb3e99d9b3274ac00c3a26a5c671ae4600c343a8cad193e4700b9d7f534e385bcf000000000000000000000000000000000000cb122fce5a45011000000000000000000000000000000000000c7be108f4d4c312000000000000000000000000000000000000c19f2c79069041000cf4aa922cf4ba4800cd6654dcf8fb14f00cdd6ebd124898a600cbeb8dc320afdf900cd291867b70087f00cb172a24bd52ebf00cb3e9e916afe48a00c7ea02ca0ec554f00c7d528498e2debd00c3855127db8ecbf00bfccd0daf6f379200b97cfb0f975d40e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨441,90565,0xcbc5c5d0c8ec36d00c9e1ee53b67981600cb3ce1eac36bb2000c942ae0dd087ad200c984bc212ff32af00c75fe8d570d606f00c78e6c17ed18c4200c51b4204251b00500c50b7e84c4cf04100bf4e3cfb66fb0d000bd0afb5efe82e4900b540f50f4691864⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92593,0xc384f5ce3b5c8dc00c39169b1bc5c1db00c39997688c2c4a200bfe425e5328a5c500c11a20e1533c54800c130f36e58720167ab90db55a6d9648a00bb3c00ce211fd8e00bba3780d20bb3c400cb88848e40d943200c73379a95ec844600cb089ccd9f769c300c58f448a411265b00c934e1ce1eb9bf100c39f29d77f71fce00c72479f79fe2ce900c13f6ee780c833900c351b2fa10fd8b800bbe2ca776158ce500bb220c52d2a202c00b1db02c932653c500c38cb9c1cc1ee9300c3992da54d1e79200c3a15b5c1ceea5a00bff1fce1c2fc28500c1210c5f9b753a800c137deeca0aae757ab935bbe57c2081a00bb4929e6270e77800bbb0a12526a9dae00cd9918a782f670600c738a0a2633b53800cd13c9ed0ec2cec00c5960da291f013500cb41ed97a365f7500c3a6edcb103458600c930d45e655392e00c1465a65c90119700c55ff65940d540e00bbeff38f67476d100bd2e4c7812277aa00b30062b7729d2e5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94201,0xbfcbd185fe3521f00bfd9904ddbb214a0000000000000000000bd2d18e0e42fb0200bd5b39433e02dbd0000000000000000000b5c3e3cdd9c852300b7b5b8619b72ed200c7da4bcdf06683100c370e98e171bef000c73a9239012267200c1d739400b49f0800c56a4302b8c814e00bfe32303bd5d5f700c359872bab3e99400bd79f63b5e0623500bfb6034497e45c000b933038c481b62900b78dc4eee413bc800af30e5093e1fbc10000000000000000000bfdfdc1a5a6a26900bfedc8dada6b2d40000000000000000000bd3fd35d74630c100bd6e81c54d077a10000000000000000000b7121776548270b00b7e4ce7575eeddb00c9ee5421931dd7700c37df481fbae52800c947db86097eab100c1e8b849767c5f600c7798ff7463608200bff77ae2a0765d900c5681f31336a2e000bd8d98dc96bb1ab00c1c88347ed8eb1400b94bcc23921c60000b99e91d03b15d1e00af7fdfae3c96d66⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨709,94640,0xbd173f609583f6a000000000000000000000000000000000000b9903ba101722b9000000000000000000000000000000000000b38267bab6de8a900c517ed322d4670c00bfb29c1e638ef9600c3725072438d81d00bf15339fc7923f300c1ab674c9f4edca00bd1d999056af21f00bf9c83612d7cdcf00b9c0aaccbc57fdb00bd0c84fa53b8f2400b54df8306867fd900b3ead22f52d901800ab4fb5c0e6dfb4b000000000000000000000000000000000000bd2ba26cca4f3af000000000000000000000000000000000000b9b847406a8bb9f000000000000000000000000000000000000b3e74fd21721ca800c723bfe6dbcffa400bfcbdd403ba188200c581f4781707ec000bf267e14c2723d400c3bd74998bc961400bd322e287da335100c1adefadb838b3100b9ea104c465e62800bf17dc58266232000b5845cd1feb063600b5ff8d2ff288cbe00abc8ad06dda753e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨804,94637,0xc357ffd7041d13200bd1693cc593af2d00c1c705eabcaa3df00bb65e0c6e207a5000c1061c6274ec5f100b974b53c7dcb01500bdf470d2a9fd79600b7239d4680f123500bb383440f912c7400b199da36d2cc54f00b317e6addd3c1ae00a7e309e088491c4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨472,99766,0xb5df58d0b0dd9d400b5ee57624abf63700b5f8307234d540800b32a8e4f83fd23f00b3577990ccd25ea00b37111af2b2e6177aab9faebea5ccb9800ada3f66964d2aa400af14309b758440d00bf3c2a510d9d87700b9af141cc57fdd200bd8ca5d87ebd9eb00b904c669206cc8d00bbb1ad07d0bfcee00b5fee6076529e9500b988bbb2c9e9cad00b3814f6c7d2de8700b5d1fb8ebd91db700af3cb5c8308b17300ade4cad52b616bf00a5632777d13850c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100601,0xb32bf9974795f0200b33460a389b65c80000000000000000000af8be69c2792bd700afc1ccee91e36000000000000000000000a94312e05ff00ff00ab2465898a0492600bb8b3bbcccb98a800b7097797b78e0fb00b9eca79857700b600b53fa26b60bbc2200b90d70d2df6549400b33a3a46bb1aac900b5f1a43724b038e00afe5a64899a02c700b33dddabfb1798500ab96ae7d5418b2c00ab3ccb67ed25fc100a1b900580f4ef21⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨366,100676,0xaf8289e300c44a5000000000000000000000000000000000000ad11f2571faedb9000000000000000000000000000000000000a710b76c335a06700b7efd61de12d8e800b34a6d5d64a157400b7354d049a0354900b18ec28176bb5b800b553f1e1e0f32f200af8a9a3fb96231400b33c4e318d77d8a00ad2f5d9a58d513d00af94fd919fa9c3000a7c2d04be536b5a00a784b728be941a9009dedd5754d3768f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨437,100948,0xb53bc000e9bbd4200afa0b0e7c442af400b388772ba52dcdc00adf4a299f4af70600b1ac1365d2ea1e900abe9b1708c6fe7600af85f4ddc241bda00a966d7c833e959b00abd6c6a6111dfd700a3c1909d867cce700a3bc2a5870964020099f3a0cbef1a25f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,102138,0xa915422d2e7998e00a91dec3337db79700a9239cef3c93be000a54c633bcba516d00a57f2157dea3abb00a59c0aee35b2d377a9db083eb42d8ced009fbdea50fe107d100a1248a67f689c0300b1934663cee0c8900ad0611657d9fb2d00afee038184303a600ab358ac21073b2400af07683ac6e5d8b00a9277d65df6c54b00abcf216b93c9f4a00a5ae63b65e5364600a906a34a21f196e00a14f204317e7df700a10b13c5121b54e0097799a6611d6003⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103068,0xa558c84eb3fb6ad00a5627fd2dc321ff0000000000000000000a1b7be49f6980d100a1f43d7929999c500000000000000000009b695ba78707a9a009d3ec275e91f2dd00adf4c4632e40ea800a941f20bf94a6a100ad30807935b73be00a779f7716c6abaf00ab4455e89b6b9be00a56943b2a7fc40400a922b176abb479b00a30e3e93bd7bc3b00a566c2139c7d64d009db74c49dda9bf6009d6f053329b85f60093eef009435dcc8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨330,103143,0xa1bafedc3bac32d0000000000000000000000000000000000009f322cc86d71b310000000000000000000000000000000000009936da0452be98600ab37fd72d2edfe800a58e6b8614a080900a97bdec4aea7b1500a3d50e7cfe17e7200a79715b1cd9d41400a1c4499a160332600a57134210dcfd39009f5313cbe51146700a1ce35ed07bbc7e0099f4b450ed891b50099cd4b7198c859700911d9e2b2dd65e9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103253,0xa78b028ff0d14f300a1f4387f75484b800a5e02ac4a85fdb800a125e22861cc5f500a50039a50bf4f91009f19686b03cc69a00a1c9c8c9d3ec26f009b95cf888458542009f115f4a540e477009702d743065eff500970c412326f1eeb008d14261bcc28a72⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103887,0x9b35b645e561e6e009b3f3ecd8b1dd9a009b459b7d66a8bdf00976db1e87d04b690097a50af272e13ec0097c454ff6060f4e008f47c320691a2700091ce26033044e88009331caf6968379a00a3e10aa576377c9009f2f546c66a625d00a32131cdb4e6d80009d5f9b0cc165aa500a12ede11fb55330009b49d20eaeadfd5009f05a330650f05f0097d7feecc38aa5d009b23612cb3e83cc0093612ec834ada36009177293ee0cdd3f00853e2b48e25b00e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104509,0x975ff88b70a65fc00976a96a2b275ee0000000000000000000093a67eabc1218910093e819a08c479bc00000000000000000008b1fbc228f4fbe5008de349566b6be3500a1117d37364d9c2009b57a2f01eea25c009f4705b4937807f00998c5c3536476be009d55691958cfe17009771dfbcef428e2009b29b2e1c2bc6100095098cf3af8fca20097595f2c572970c008f725366be32a900089bb9b325a96183007d9097bbbb73297⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104776,0x9390ac41534ec360000000000000000000000000000000000008fee01394d963a1000000000000000000000000000000000000872140a0efea73a009d339eaee93b40f0097821432645a439009b6e9f63bf300250095bbb354c29369e00997c9dc51c5ef9b00939a276ce65576500974729fcc735c000091190d58e04dbec00936802111eaf0b9008b1a92babf05fe60081735d0c41bef5f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105666,0x995428e3d76d2440093a9683b3c0ab700097907683f8023cc0091e155a0d819cf600959560c25de736a008fac30891506eb1009348b366be2335a008d02b1b2678888e008f30c4fbeaafe8800835029fc57b879d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108114,0x8b662089ae13b33008b79ecb817dd47b008b852256fdaa625008707d0f6adb738400875ff4f646b7fe100878b59a439aef7800799f60d7136263b007dfbf1fb562ea03007f5bae86f8f526b0095666d91b2d4a49008fbbee165ecc7270093991bb65ea783c008de35352eb6bb8100918668eaadfbd60008b8cc5a42164d53008f19f74631493f20087a6c391ee5d7e1008970004c12d1520007f9314fcbed0b510000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111423,0x873a84a55ae8f4a00874b6137cb81e3a000000000000000000081a63e8643e7e870083245f6624b0e7000000000000000000007538e16a8cc3fe3007b05e37d63aca6800915a7193ca6355b008ba7908c62a1925008f7e40559b1be110089bbb386fde03e4008d5ca2c43bfbd5d0087568e0c915ca5d0089e2a67316e969000835665ef68aeca70085538608603c960007b9fa5428be88990000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114073,0x83122bd8f7e4d8c0000000000000000000000000000000000007d8f154f221e88d0000000000000000000000000000000000007142a1f408e6312008d3823007c944af008779ba997b0b065008b50027f528e2690085812a6c3988510008929a273468fef800831e76f03cd875a008592de7cf621ad2007f0d8cd3949399400812c2304ce834a000773914f3f1eec000000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116019,0x890be7fdc5f7965008341cb07a10051b00871b1e3154318a40081415e0765afaa50083e8e68d9da243b007dccc7d26b2f21d00813e676392626b80079781ac705d3a57007bc4e2b70db3c1e006d81b32ccb3a8190000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16359275659733215008387568567218370497392995471628221782960818155

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N62
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
