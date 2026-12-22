import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,36,26⟩
def factors := Factors.ofNum 5217 9570 5878

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨474,65538,0xd5c31b1070dcd67000000000000000000000000000000000000d72534b54697ccb000000000000000000000000000000000000d75280e0097fac700d90676afd8017f100d3fe3afcc78130800d95e518974c31e500d554a473dec869d00d9d2e5f77b3469300d5c39cc64e12f9900db35f69edd73e8100d726d78cdc35a0c00db9256f5ebfe2ef00d75ea0e135993ca00dba121a2c0fccfd00d102d910926739e000000000000000000000000000000000000d9053042e091aaa000000000000000000000000000000000000d9535c302ce616e000000000000000000000000000000000000d98718f47cb5dc900d74e841cd3cee6e00d72797b886725fc00d7be737bd2d0cc400d78a96fa99bf58000d9296117b1f0f5c00d9057c06a2efb1d00d98a4c94597930d00d955457c261ec7700d9fc47ffce325c200d9954317db4a79800d9ea9cb4bed744f00d1fd671235fcc2e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨718,65538,0xd96a2e8ad10d5be00d92b86f3fb5848700d9889b511aa8fa400d941e357f5df1ca00d997bdc6bb65c5b00d9441fc54dd11b800d985cd866103f0d00d91eae843819b8600d922fdcf080786c00d71a4c1d17652b000d349830c5da0eef00cf0cc38b89e9b2f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69668,0xd789a1952adb1c700d78f5dace6eb63700d79321e06f8686d00d5be4a5293f0e4100d5e6d4329b59e1500d5fded5e8d071ca00cf4e395b4513fdb00d1e920a474ec40800d34bf36d720dcd900dd45a0fb4b682c100d91c29e75c4f88e00dd294971abee5fa00d7fe169b9929d9100dbf4e51ca39e97200d795b2c7d4df13600db70a2714778d4200d7064ad3f8fac9a00d989459c834a15c00d3816ebb13f67d000d3141ac22627d2e00c9384cb76d02a5600d78a6beaddf3bb200d79028029a0402300d793ec36229f25800d5bf744000043e400d5e7fe20076d3b800d5ff174bf91a76e00cf53305621a8e6800d1eb9c21e336b4d00d34d312c293307c00dba866d32799b2e00d91caa45783f57400db84be5ba802b2500d7ff040eaa215cf00db488f60eaa591900d7967d1d87f7b1f00d9e5f13aca53cf500d706dfcaaf0476a00d90437cdd0d5cc200d382ac79cb1bb7300d1547e9e85edc8c00c93f7c9719b0cb8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,77419,0xd564011209c05e900d569a63ed9185810000000000000000000d35bf1d81879c2000d37b5b01cad45f20000000000000000000cbdc87c48df3b8600cf282ddbac544d900db8cc8e7ace43d600d74d709afadaa5200db43fe6e87fbb6300d70a1882663413f00d9dfe442c525c3b00d56d8b207da481400d93208e019c6db400d39007ceccd375000d71299b9a336e1500cfb8e0e2980f24c00cdad624b96d52b500c5644c9b4a6a42a0000000000000000000d5658128432328c00d56b28abfb2e7f90000000000000000000d35db22d37f101b00d37d2748317b4270000000000000000000cbe463f4babb98f00cf2a86c6a7df6a400db04714996cce6000d74eb07dfaaf67e00d9ab2199b0d32f000d70b20ea57d875200d93d63767f9d4e500d56f0f25a8187af00d796e409a15bb1000d391dba93d7883900d56ecd29a1027ce00cfbb75b3685d88300cd1fef823fd154500c54723fde844104⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨579,82856,0xd310297f5acea9f000000000000000000000000000000000000cfe698f0052c309000000000000000000000000000000000000c980d9badc23a7700d96ef03dfb0890d00d52c8d9846c75d300d916df156e2e97700d3bc8a9b1ecf12700d77ae38ce1979b300d3141677703ab6200d5b2f7592fe934b00d1076cc79e9ac5a00d34df69ed5573b300cb9ea3ead6054c500c9eb4d35ca34f8400c13d0d5b9764a24000000000000000000000000000000000000d311deb7431477a000000000000000000000000000000000000cfe9d0ff092abb1000000000000000000000000000000000000c9824061c487b2100d7e3fbae296f09000d52e4f3349a949300d7719ef0edbc48500d3bf34afa9f600f00d5f80bc7ef904df00d315cf2cdc23dcb00d5231adf914df2900d10918800e49b2d00d1c230bbc2ab5a600cba0247f62b062b00c94cf5db7dc9b1d00c12cbba2c2bb41e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨651,87086,0xd578538a84f7c6d00d1cc5080b1a6d0200d5105251a2d1afa00d140b733d34c5c300d359ec6ecf5638100cf6cd426618f8c300d16a7318f76493200cd2d233e37d96da00cdd8abce66366c100c72b32f97ef78d200c53dd902ae13bfb00bbc1eb7c37c7ef8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨538,90998,0xcb8aaaf9b5104b400cb9793e5a0fd61b00cba00e79960651300c7d0f2c5b9172fd00c9130e91288046e00c92b51e9410316746bf8a6e411d2193a00c3060d6539ed47e00c362abe984a0ceb00d3840189675259600cf3236dbc0db02400d309983f069b44f00cd93700a97000fb00d1393686f504c1800cba5d546719591a00cf26484dc03109f00c93ab7684b66a9600cb3a1f8d57ac40f00c39b5af21e31b5000c18b700a0940f4500b91cdf83108a66c00cb8e0f8ece7a49000cb9af87aba675f900cba3730eaf704f100c7d6fbb8ce705b700c916130ab32cdca00c92e5662cbafac346bfa8de82f78b89a00c30b19dd73b73d700c367b861be6ac4700d36fd2901eb1ada00cf345a7e535addc00d1fad916f6d993500cd9656b8a5c65e400d12c8f6e0e2223400cba939db8aff8f700cf1db479d09503900c93dbbe1d6133f200cb3a6c2c4176f9700c3a0676a57fbaac00c18602ea027f3f100b9261ef86219a7e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨591,94097,0xc7b7dce4f9d9c8900c7c5ea1c80af9000000000000000000000c508562b4fc3c7f00c537614af24fb6d0000000000000000000bd2976fc3b2b9d200bf4cb48a8ff7fcd00cfd30ac0ed9421100cb6b8bfa7faf78c00cf34fe09f74113500c9ce1149af3c9ac00cd5f7f07020db3b00c7cfb43847f952a00cb44951217071a800c556caf09f4525c00c77a9a949cd04b200bfe69ac3315066400bddf7046541ea6200b55332e006e2c540000000000000000000c7bfb6374f183a700c7cdd784d3bfc740000000000000000000c50ee20e5f9adaa00c53e2b1c0130d420000000000000000000bd44bff0ec981d200bf5984a139517dd00cfbbcc9a39b3c4400cb70eaa6e601d8400cf27980f86efe4e00c9d534e5d3fb35a00cd51f59aab4a5de00c7d7af4fcf5a60300cb3afc6463f4a4900c55dbc0e0ecb61100c775e21b027981e00bff45e7e3c2aa0100bdd8e72ca2d662d00b5618c319eb5108⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨641,95616,0xc3f0dd0ed0098f4000000000000000000000000000000000000c145be5d6a417e9000000000000000000000000000000000000b9dca8232a8e56200cd08906d6977b5b00c7992008a9aeed200cb5909a79c0c8d800c700675e4af0f6700c98419b3f1d0fd000c3fd601a7ede19e00c76667c87c3312800c174f7500422cf700c3acc60f3991a9900bbd9f0242ac58b600bb0db41a0d1e63200b14e112a822b475000000000000000000000000000000000000c504964449b261c000000000000000000000000000000000000c15af68cce58b35000000000000000000000000000000000000bb19f664933099500cfb9596f85c143a00c7a9eaf490633f900cf1fcc5595e158500c70b625b7d943ba00cd43b7905fcb59700c50aeb9b7b9385200cb2af2c0f1d879700c18ab137c966f3900c765a493e2fcc7600bd039a98f154c2a00bdc1ec42b58281600b18e465a7f75f39⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1494,96270,0xcbe830d1e46ad4d00c3e38b08c26be4900cb3c1bb2180c0b300c32e232bf7c8d4700c96025f4a74636500c12b606560d151000c73eebffe83a91b00bdaac7b71a12b2a00c3688442740eabb00b7d5d655f3bcac800b9b72ec2326770000ad8e8611d06f59f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨871,115135,0xbf154c1308e50c200bf203de8dbaca7300bf276e132996deb00bb093a49966fd3400bb3a2dd3cf8d8c700bb561220bc6e34946b1c8d3cfaec880c00b50a21f2cd293ae00b566c1730d016a300c92813ac89a9bf600c3683e2c23b71fb00c7406b8b76044db00c17509908d270ce00c526d4fa23acb8b00bf2c53c461a0dc500c1b5cccae2ebe3e00bb67c51b454be4c00bd89e8358dd4b7500b59f7115d9ced8b00b3dd21ace70dd9200a9f043aca6eecc2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,112695,0xbb21bd16eb428c500bb2c538d61471fe0000000000000000000b729fa25604ae3300b75fe5102ba62100000000000000000000af31fe4333c6f1a00b1485d4166174b800c5223cb45fefa4000bf5d25df4f666c800c340d40c9bc881600bd71e77fbfc66e200c12fc41e509592100bb33b91881f43ee00bdd94e0720ddfd500b783e7299f9899500b9de85b139985af00b1e3097ea7b8a8700afff755061e9d2200a70c438e6b7a59b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,111152,0xb73e862f899acc5000000000000000000000000000000000000b36acd3bd2367e7000000000000000000000000000000000000abcd2372a35783c00c1281a60be57a0d00bb63c6345a6b90600bf4c6ac94dd063f00b97fa60e8fa832900bd41a96a1aef45200b7474b7c7bb471700bb0163fce736ff700b3a0abbe02304d500b70cac797d8a82400adc946126bd130300ad160dab75d40a600a1f9839c5ded294⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨356,110436,0xbd3a4f211fb582500b777bc7c6619a8f00bb62de705754c5600b5976becff24b1300b9586d932a3666300b35b54a44c8a33e00b7101da2acdd7c600afa361453fdc37f00b30b3e898e620a200a95a7a7d1255cf100a90b61a2652a42b009d94994c8d9edf1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,111155,0xaf4b05e98f3fd3b00af5750525ff38f400af5f62cb22b60af00ab3c957ce02674700ab77e309e42434100ab99ad4778eb5df46a1bdf07aa4719d300a52a705273dc1b700a595b1913a9a75200b952905527dde2900b390352e8fdb8a600b77a64b8f031b5200b1ac3fadbb158fa00b567c3b423af0c600af64e2aab62e20700b31092a2dbf736700abaf1e69627c8e900ade14b47ccd34c300a5d755a1408664b00a3ede1f6c61ba6d009b0529b7dbd5a42⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,112055,0xab5e71557b6a92200ab6ac94de8bdbc00000000000000000000a76021c5be0766500a7a11276a01eba400000000000000000009f4ddca7b51584200a173fa72021842700b566394fe9eaa3500afa2c1ff912cfd500b38db2a081602e900adbd8c47bddfd4c00b179a7c0d8a9b4100ab7366dd75f77c100af2412bbc16dc9300a7cc7447455b33e00ab1ef87bfa5817e00a3129ffae20924900a127a11d3ee33d30097310742f69a56f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,112193,0xa78122f127b7923000000000000000000000000000000000000a3aac30701f0f8b0000000000000000000000000000000000009d038ac05fd58a800b17bd81ba5d406a00abb8dcd666bdb6900afa60057d157c8500a9d6372c587c83c00ad9342b30840f4600a78b8fa417ce5c400ab3ca6187511c6100a3eb4cb670a6de500a74164abf5246e6009f052e17eaa0824009d4c6ae84f873670093230d03d7c60e7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112272,0xad981983c80bd1100a7d622f141af1a600abc4e7d02ba0d6500a5f4d4b5ce9a0d700a9af652478dbbd200a3a28809db24c1200a74d754dc5eca47009fecd054966978d00a33f8788eee637900998addd39fc9a400099337b414c8cf29008db4dffd70d49f4⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113016,0x9f9216810bb4d39009fa0443f5669527009fa9ba8e3dc625c009b815c6d5505c59009bc49336bd165e3009bea9290e206d1b00931dfe1ee5964b600957280a53197e0f0095e47cb2331de6a00a9b35522890d6a300a3f42285d2bc7db00a7de63380273be100a306fbc68de00cd00a5bf6c8dbd6d143009faffeaf1a97aa200a34d34ea4b8f36e009d0139ddedde7c3009f22b6b0541fd8900971664012d9aff7009513d15e84688d0008b32982bc69af33⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113445,0x9baa60849159159009bb8dbf3a3cc6fc000000000000000000097b0819eb0232f50097fbb28dbff3a6d00000000000000000008fa4abec015444c0091da5e606c3d8d500a5c3a1b124051ed00a1030294a22b86600a3ef67153ef8624009f104bbd747174a00a1d1b6aebd120a0009bc2d3f2dd9a769009f65001fbbdbbad0099168d20b3c7e69009b5e6b6e66f1f04009350f7ac16a95a200915a717749ac1cf008774f9cd88cdf21⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,112943,0x97cb87eb8b45e4f00000000000000000000000000000000000093fca174d29c76c0000000000000000000000000000000000008d0dcf7207f92a500a1cf83e84c25270009d09eae87047e8b009fff07d91016b6c009b197d851c1ff45009de56bb60eabc110097d7aaf0ed375e5009b7b37fd1d1796f00952419cd32cadda00977fc6a36823279008f3360a27eda14f008bfac8652e591d6007d7b16f69d30bd5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,112594,0x9dd7f6f4842765600990ecb23a4bd53d009d049c1933412df00971efafeff6888c0099edcc516073f100093dc96ebfccf51400977a4126d4b47590091132d1374faba500935eface774fc1900894463f8de60d87008329b4b5174db4b00754af6a80979d68⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113554,0x8f963229a6080e5008fac3b386a7ce6a008fb8b5349dfaf87008b44ba456d2dc9a008ba27bdea18cbf5008bd0a44e7c9798a007f96d150bf39d210083eba6f93acdb3d00855040d615c01120099db96c6c7cf2f300950fdf8a11f4c16009902f7d700b376100931ac4e9952c0150095dad81e2030fee008fc13585b0d3e700093530adee201aed008bedcd5cb835e6c008f00b15aeaa0a49008585b6954f441c000794bb9d7c52f57400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115200,0x8b7da9b2f0493b4008b90a0e4a2d33e40000000000000000000872f60cf71db8910087897e422aae62900000000000000000007b326eaab894dc7007ffaf9f75a7ae6b0095cb28ed066ae4e009104dc6a266ae120093ec5584cedc842008f0ab06d31c663d0091bb50b5ae3862a008b9d33a4ab2d107008f3b20082c362d80087c109283c0d420008b0604db43df045008191fba9df40c710000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116246,0x876c5771514ae4f000000000000000000000000000000000000833fbc36a9950a5000000000000000000000000000000000000773bfbc08b097440091ae602414c6934008be71a584c73710008fc981e5ef186ec0089edaae30905903008d98ce34b7d613900877aaa3f13aa0f9008b22b3a30e6bdcc00839109d7f0fcc2b0085f65b2d6b4d669007d2f0a124ff6b240000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116986,0x8d8c6e1b4dd3de70087bf7223443b1c1008ba23e0658e9bcb0085c17023cb59746008970cd4dbe569540083514a6827512610085fc4fb0cbd14e6007f3f0eb036f51a000818fbe8e5be978b007379c03b8b2a7950000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 796020521623836115603277533499202601834491084350846063963042731

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
