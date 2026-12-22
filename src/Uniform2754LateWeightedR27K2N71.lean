import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,71,27⟩
def factors := Factors.ofNum 4255 5077 4405

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33ee6f9f42500600d33ee6f9f42500600d33ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d53ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨42,65538,0xd5d686f876c506900d5d7455beb312030000000000000000000d730b83a618abdc00d7334c46668176e0000000000000000000d7542efcf47ec3900d767fed2714506a00d911fdfc0215de900d50a403a37e40a800d96dbb14171260400d5638b3adc9103a00d9e7bd538132e4a00d5d7c711c86743500db447ff373be20400d734ef1dfc1f4af00dba86701aec98dd00d7741ed39d5e96c00dbc98fd3e0f4b2400d3206a75d42e87a0000000000000000000d71e91d45f53e1800d71f07d2b2730030000000000000000000d772e1b5e1fce9f00d77613d707e3fa40000000000000000000d79c6f3d2aa2e7700d7b4fdc978db66700d572855db2cb09c00d54483e3a50e79f00d5ee892add6fbf900d5b13f9738d92b300d7499dfd95a7c2100d71f5836105395700d7b6044dd61b76a00d7781afedf872b300d91c90d25dd580f00d7c40534ecd4d5f00d91f9c3e551edd400d33398b42ea2de0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨54,65538,0xd73c66202d29e9f000000000000000000000000000000000000d71df0862928e7c000000000000000000000000000000000000d526b60c01535f600db384c25b1ade4400d71f29363d1c33c00db540991639ae4600d736b96d81d1d4100db647873a2addfa00d73d5ccc62522bc00db5beab1441beec00d7224720d25928400db172a2a3ad3f8100d551f39a11be04b00d762d2422d86b3700cfbdef387ca26d6000000000000000000000000000000000000d7815a88e5a0759000000000000000000000000000000000000d75bcb8b0f6c0be000000000000000000000000000000000000d562ad8fa92ac3400d7ab5f4aba2e84c00d75e04edc7e798f00d7d1f066242502d00d77aa8a684eca7900d7e92d9d353331600d7828c493943ebb00d7de8119258f3b100d7612c23a341aac00d77f294cf41eaac00d598464bcfe3f3600d3d00d7856ac1c700d106628edd5ed51⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨157,68688,0xd7cc6af50cd971400d76700e21a49a5f00d7ae4d07f81facf00d749ddf404277e900d778453ed0302d600d711eb74c1265a600d7284bfdfb2e9d600d58269351ee00ae00d56c723131a29e700d34e1ae69786c3500d143edaa784ce8900cbeb5c48ad8d06f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨352,75471,0xd5129b864ddb36100d51774389114db300d51aa313282e83100d322382b195f4e200d33d8a34814394600d34d1b4fd3162fe00cd283da66f2561c00cf52ad36744302b00cfba19e8a03333500db1830d78184d1a00d5db28e9969af7f00d9d7b01453f968800d5884745ff032e600d96ceaf6591126d00d51cce3ab45f53700d7f0ee2e7da517a00d356fc1e1d84ee300d5f9d478538904f00cff965ddf31eb1c00d1089799c07b06d00c7614d38bb9a3ef00d5108aacf8ab07200d515635f3be4ac400d5189239d2fe54300d31f71ce6493f3700d33ac3d7cc7839c00d34a54f31e4ad5400cd1d1377eba7ee700cf4d181f328449100cfb484d15e7479b00d7859408552820700d5d7f4dc857c2d400d7491b7f8ff341200d5859977972b78400d5fea180639c76c00d51abd615f2f24a00d55d218c03b0f8600d35435c168b993900d3644dc13f69c9d00cff3d0c6b15ff8100cd5be0ba43719be00c74c4c344e38257⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨522,80318,0xd1e83a66abc20af00d1f06d62560e9180000000000000000000cfdd5caf2f6ad9600d1036d4bc2a55540000000000000000000c9e59fd122998dd00cbd383a9c8c142600d9264befd03c30400d3e7bf4b8709d2b00d7d07d34c33dd3a00d378597a46e393d00d74da37c44d908900d1f6182f852a44800d5a1ff401c9264900d1111798f73e86600d37cc2bd4521a4a00cd44065422b710a00cbf0af4647e2c8800c3c05c5abe01a1f0000000000000000000d1dfd5952ae6b3a00d1e7fc560e97a7d0000000000000000000cfd23581ac7ccb600cffb7a76ca638c90000000000000000000c9ba6755598de8f00cbbc2f3cb7eb69b00d59af2a1b35835400d3e0c775ef072ed00d545a0653e1605d00d372b24480eb77200d3d51a4cc704dff00d1ed9ece43b16b700d3272a02ff7aa0f00d10b5576e04633200d10dd452eef16ea00cd37d56adbdc66900c95445b81cf27f400c36bb76112be97e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨488,83848,0xcf85229ae8049bc000000000000000000000000000000000000cd69b3a94d3772e000000000000000000000000000000000000c7abbd74266a51700d707d793a1ea26700d1ae4ac632e553000d58dffb7d7f816500d13c4bebff49a2900d50e2760228e8eb00cf8a9c1495de0ca00d33a96bde11984a00cd84bd21844b0db00cfff392a591360d00c96b84ee917c5d900c93b8199873b1b200bfe22d710981f2a000000000000000000000000000000000000cf78e7f8b5f4b74000000000000000000000000000000000000cd59f2295448837000000000000000000000000000000000000c775270b3972b3d00d37180ecbcbf1f600d1a3cfe917f97a200d317f8bbbca0f5500d133e75c295f3a300d17d4d3b19e272300cf7e4e1732149bb00cfbe66b35d1aded00cd749e8fae11f6e00cd6caedfd6f574500c94d37f6ac7d70d00c5b336e9597d3ca00bf79b283910a7da⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨407,86946,0xd12777ce851c58800cf4584666adcc0000cfaf05aac01a2c600cdc88434b853fa300cf16d7098a2950e00cd08b2728e8534000cd2fe548bd2f95f00c9cc607fe10377e00c9b88c51a30328700c5314126da219a800c305d2df648a00500bb53337ce595ef8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨276,90005,0xc93ae4113ca728a00c94441e9c8e773200c94a68bff41763500c5a23f64df5ac6600c5e35909154a80200c7043871ff986c88cbf0befcfb7ab65800c12a05bf8a3818a00c18884221f2f99700d12140d88545c6500cbca76d56c3350e00cf920603494fdc800cb339ec8a3dba9a00cde7704a81599f800c94e99ace9e70cd00cbe33a4bec9280500c70ffd4f54b8d2d00c92ac5bad69573f00c1c258d9ac72f0e00c12b635f96d15cb00b90599da6caa2c500c93bac306dbe4ed00c9450a08f9fe99500c94b30df252e89800c5a3b5c46718a7f00c5e4cf689d0861900c704f3a1c3775d28cbf107d98d62469e00c12b8b738bfbb9800c18a09d620f33a700cf6fcf8cd31d6eb00cbcb6f09caed6cc00cf01241ebde713b00cb344746afdba4e00cd3952b425af7bb00c94f61cc1afe33100cb39a47cb83cae400c710b87f1897c3800c78c022c5df51d200c1c3de8dae3691e00bf895b96f86976300b908123217e0a44⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨384,92259,0xc58909ed98d71f000c593e4d3db23ee50000000000000000000c31159f0875f05b00c337d48a2ab64fc0000000000000000000bbd7ef33cd0dbbe00bdac139d77e03fb00cd78d11827e4d9f00c927a3ae1fd7aeb00cbff58c333e1d2f00c78327e4ec0776800cb2f4182f94543d00c59b723b12238f500c92c35e12cd2cc400c35170c36d6654400c592a62760302c000bf276f8f0dad42f00bdb5dd19c58be4100b5705f3f886087a0000000000000000000c593a52745272ea00c59e84ae3f238310000000000000000000c31ae17e9f16c5500c3416b1a0291b520000000000000000000bbfb84d83181af800bdc13058ee362fd00cfa5f0e2346bd9c00c92eb7ce76acf6700cf1e4a5e2a082b000c78c79b475081df00cd539233506ef7500c5a6153c9a0198300cb502934ebd8eaa00c35b10d91b9048100c7c2dddd074cf0d00bf3222a7fd4938a00bfea4c5be39bec800b5670f7aaeb8c50⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨792,93059,0xc1f4b922a82a389000000000000000000000000000000000000bf79ea540220c6e000000000000000000000000000000000000b99edf8e342d34500c9d86f2362dfa5000c571562098ddbc600c93e6a444fb6e8500c3e10461a97fdb300c778d4b8581def100c1ff3a41b4139aa00c577aab2e71578d00bfa3728f981a83d00c300e790f2404ea00bb520dcbc3826ee00bb1ba316101c6f100b18da37b596ab8c000000000000000000000000000000000000c30880e52519101000000000000000000000000000000000000bf9615ec8235dc1000000000000000000000000000000000000b9e47b4bca5f4d900cd0881193bd75ea00c582f3a75e9660000cb648bae0de2a7a00c3f8f07e18d0c3d00c9a5f4f18b6b44b00c30dd7c38fadf2b00c7a4a73be391a3300bfc02509fbda9bf00c51fab4be5c2d1f00bb7868722ecb03000bd3d9a55ac7a56c00b303ff4f103cc1e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨872,93258,0xc948bce6bcb603a00c1edfb0032ba65100c7ba1cf9abea07d00c142884e67ee00e00c704876dda9e12500bf588f2389e3d9e00c5007893c9ef70200bd18628f651300600c1508dfd8a6e1d500b7ad2974fa7612f00b9616f5cd59294300af28e0420d2ca10⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨535,98207,0xbbcb81c3f2b65bc00bbd92cda46d5c8600bbe226f3faf34c200b92daa1dc35b94900b958735a58ef18000b970d45b947add500b1d27c7785095f700b3ccf97c524f83a00b52b7da82c24dd100c51cd003d7ead6f00bf883db5709866700c36bbc7383e13a100bde3f6790e4ad8e00c1975da11aad8d600bbe844a22a9386800bf7d50f9212e5e600b9804cacf3f4b0f00bbdf31c1bebb7b300b555b8bb3b7102f00b5183e3553d1c0600abc1bf993a2db45⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨330,99120,0xb92d742d09ab12500b9355fbe47ff6a20000000000000000000b5a32ae7644844e00b5d7e4ca67f5b7a0000000000000000000af7c0fc4040800e00b14cf5a4ab626d600c176a6941890b2f00bbfb60ea87c167700bfdaf2a85454dd800bb373d9f2590f4200bf09d4a06db1eba00b93ae2695e1a46f00bbfa8fdf354af7a00b5faeb7c747de7a00b954080e4f43cc300b1c6437a025855b00b184dbf4036906300a91d2478802a457⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨386,99254,0xb595d908c5e8d62000000000000000000000000000000000000b32d10d64bcb072000000000000000000000000000000000000ad4b2e80fbd38a700bded5aced14cfbb00b94b3a2b994bf6700bd38c17a62660ff00b796ef9f2be9ef400bb5f54274e90f8e00b59dbe4f250096100b950740b839b32600b34aa7c2681fdbf00b5c23f68503161d00af0822382672ccf00adf389e687af56900a54d5fe914249d6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨457,99613,0xbb491fc5d96f13000b5b5307cdbc1bc200b99f4ba708e454b00b50b0e435a5a76c00b7ce5c866a3abf900b30c04d83c9adc000b5b11745d9a6eb900af99052cb864a5f00b3119e2e133669900ab17890464e547a00ab28efd7be533c900a162840feb1ec28⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨329,100859,0xaf3d4654414163200af46c244683209500af4cfcde152849800ab8e10e3a6b193e00abc7e76ad2816d500abe8dbf9954409a8ca5193afeb82b42500a71d7d3408cc0f000a774056c4046c7e00b7b71108aceec6700b31ef70ca481c9000b710d50f6430e4000b15878972be976e00b528e0be079ea3700af513b420d1080000b30c88d104cc17c00abfdc5830c141e000af405bddf7003f500a7a8fac3ff3575f00a765aa8c43a0b5d009f0c5a1ec6a1c15⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨301,101849,0xab9a9ac301581fd00aba58f40d75a3880000000000000000000a9118411bee718700a934c37c1513c760000000000000000000a1de680e7d21e0400a3a2a9b27d7ac6400b51cb892be10da000af6fc00b867eefc00b35f02a30a42e2100adb6665e5db7cf200b17d137cbc2112500abad2e989ddcc6800af5e93c59b39d9400a94c30bd5935a9f00abc2f20be5ab29f00a51d0e5f72589ec00a3f91373cc225a7009b66613eef7b5f4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨359,102014,0xa91192ceee9b43e000000000000000000000000000000000000a5882fe1618036d0000000000000000000000000000000000009fa871fe421982900b1721bcb959e24000abda401e850911a00afc851b1d84578800ab1b1c576761f0e00adf18f715eb6ffa00a916fbe027677c700abcdba8dfeeb9a300a5af6861619c3a200a92b32f2446c81c00a1500239257512700a14c2ee3fecd90a0097ab2566535b592⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102253,0xade7e24dd84457700a9359641f63b44700ad2bd6a7a4ad30100a77051665f85ee100ab44fb6f02ea45600a567ac9eaf9ac0e00a92878806524caa00a30b65a2d4ae29000a56e24f285551ba009d698cb5be2f761009d8fb57c4ad28630093ab588c299e581⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102977,0xa1ada67ed23485000a1b9d5cbda81d9400a1c1f775fe4c894009f0e0d822d0b3c9009f3285c7b88c687009f4723c47883f300097793f59e2965da00998cef20703cef20099f54d1c56f36ab00ab3dc402a76ec8600a5922395a59571200a982e6b4c59171300a3d8e48bc921ece00a79d102ffcb36b000a1c75a012144be600a56f58ae112a1b6009f5418b9d2bb7ba00a1b308ccfb22f3d009b1bbf6f43a256e0099cca41915b2acd00914501ffc915b7e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103255,0x9f17874010634cf009f1eb106a6b4ac100000000000000000009b7776c2c96af16009ba4e939215f9f20000000000000000000954b781e1f39a1e009726d938a561c8500a793249e0d8d4f900a1fd9ce8db45bcb00a5ea95ec79f839100a12bf189757604300a5078df5d6f167b009f239902d8dcc8b00a1e13b06c325a42009bc2a3b69b91a0b009f359440e68192c0097876fb3ae2755f00974985f1ca13308008dbd6dec88a9c24⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102720,0x9b6703a9ee6cc2100000000000000000000000000000000000097fe37f66edfdac00000000000000000000000000000000000091df10ac9b9a1ff00a3f332d3ff2d472009f3baf7a5256fa800a3313343c438d7d009d75dccd34bb6e600a14a609c5f1049c009b6e08a7913279a009f30599d37473e2009918ae4172c8819009b85a8667e543630093a3998ee23096f009329f285bc2c5930085ff47413141a71⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102680,0xa12b589addb4aa8009b7a3b77e8e0964009f6d445144afa250099be5b384216bba009d878ebcf28d3420097ad0d351c876c6009b5e02f061b128e0095324af2a2fa181009794fac61274899008f2e4e241a4c8ee008b68ff5eda85e78007f7a6cb903829b2⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104029,0x93a7fea92f882d30093bbd50b8a094a90093c710715370905008faa1397761927a00910937a2b9e3c40009122e7f35d9f60400858ff1c49cbddbe0089cf62a6bd5544b008b3bf69cc5887eb009d5e84912cfc7430097b8764de3889f9009ba3749aaf8fcce0095fb34e230376130099b07262a2a08940093ceb7ae2687f01009766fdbe206da73009133228cb5bd0be00935f5cf3faab5d5008b6dc899e5972b2008360a5053c5120200000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106045,0x8fc0ba91488fce2008fd3531ee17722c00000000000000000008bc6100edb0ca7e008d17e2d444d5e570000000000000000000812d414d1a161710085ddd418c8dc36e009982de2c59a90a30093e23fae15c4cfb0097c567db9f28c5400930f5f7fa24ec190095c81a59256b093008fdfae4f442053a00937572c2bd0a9ba008d38813771827f2008f8395f3a3434d3008779ba1691a9c200000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107375,0x8bdb0d8187fe7dc000000000000000000000000000000000000890190d0889cf970000000000000000000000000000000000007d36a513902098200959976ea07f8bf8008ffbbc6c9684b0a0093d9f43eb93f51e008f1a0a49f8b9f640091d67e50051a2cc008bea6c0a820a5b9008f7cf333ab88e33008933d86dd1bbc78008b87da092ac1c3800831d9dd3228c4200000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108488,0x91a54ab6690865c008d040ee4eb73367008fe186d568ca0c2008b1ca111631e743008dd3a62d9c3be2f0087dee7ee2ff8956008b691410a18e64400850a0c12c2fa88400874226971e681e30079735e6735c1fb30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 20429842905182139146732170847235701172770910230824406371433999920

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
