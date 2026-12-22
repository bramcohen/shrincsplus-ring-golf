import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,29⟩
def factors := Factors.ofNum 5280 9807 5956

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d53401118816ba6000000000000000000000000000000000000d73401118816ba6000000000000000000000000000000000000d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨516,65538,0xd755e51feee2e5e00d72e45d4f3f674a00d7c84cd0450601800d79381bbe7f950f00d92feecdbd8f5ea00d90b625cc20bf8200d992f40639858a100d95ced62161e31100db03a1780130a1e00d99e1e37d84a1af00d9f4174a8cab9d300d1e8e077702bbe0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨372,65538,0xd9488945ede109a00d94ae6d1fe0349900d94c7486bc5606000d90e33abd557e7300d91a8976590445a00d92190ba8364b5500d316761d3d26f9500d5776c10edbf92600d5f79d849f459db00dd503f6c0ca617500d934dcdc9478abc00dd6bb70042b0c3f00d94bb2cd98071a800dd7882e05a29d1900d94d837b136f0e600dd65a6996a7288300d926067a7a086bb00dd08aa69ac548b100d72309092f7ae0500d5f5be58d1d24bb00cd4216c9a6c759b00d949a16671a263a00d94bfef281c4a3800d94d8ca7401760000d90f41a66f78c1200d91b9770f3251f900d9229eb51d858f500d31cde48b25c5fb00d57aa026a85a45700d5fad19a59e050d00dbbc8b26711237f00d935cb837e59e8100dbe192b6df842a600d94cbb7cd8aac7b00dbf3669bf188e2700d94e9b9b973068700dbdbc54a563b2d900d9271475142945a00db60002786b96c500d724a3140cc839f00d53bb8d4032bf9d00cd4958a5697ff0e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨323,69720,0xd79b14e25c3a61700d79f54da61c21d10000000000000000000d5e8f58329616a700d7036cc2dc8593d0000000000000000000cfb69506e3f1a4800d1e4243e4264cbf00dd4fcedafb9f82c00d925307f2c6c85e00dd327e7ea266c5400d9070faf10b7b8900dd022534ff974bd00d7a23f264bc570500db7bb43000b4ae200d70d227895dc3dc00d990220700a7b7f00d35dc651fa6aaa900d1b0bdf8b41b3e900c945ab4cb4577ec0000000000000000000d79de9e1482967900d7a22d167a0e8780000000000000000000d5ec80915fed70500d7053d1c717ed9e0000000000000000000cfb9da21aca7c3000d1e6c36545a6bbe00dbc087ad70d9ff700d92711bb67dc7c900db9abc29624a0e700d908cbb4591b7dc00db5b13e8c10bc8c00d7a519974d15c4c00db007e6b298ad8f00d70ef9b0362f4ba00d90f1f8f2225eb800d35f63316eff4ae00d11de3a486adbdf00c9311b88db23d8d⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨306,77679,0xd56eb617fbf5784000000000000000000000000000000000000d3709b5b5af8e6b000000000000000000000000000000000000cd7098eab8b203c00db9a17df984e79600d7587569ae923a600db4d5b93e50891a00d71156da7bed92a00d9e93f9e459bcee00d572cb2f20aa78700d931c1567745a2100d387c63a103d66a00d703c5dce6145f600cf626151d6f32ac00cddc80fd596935700c534f4c32c9f65c000000000000000000000000000000000000d571ec0476d6fbf000000000000000000000000000000000000d37320705b238c0000000000000000000000000000000000000cd6c747c8a8679300db13e8676658e7400d75bb37629bba4f00d9c28f32e8f186c00d713de0ddbd950b00d94be1c18408dfa00d5760776577ee8900d7a14da80420f1f00d38a6a26ac114dc00d5648ef75553f9c00cf61050e6a554c600cd40d8035ec49c000c522d412a2c6ad2⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨478,83690,0xd7f422ef4d8908f00d530c797608e15200d77977a9ac106ee00d3bbe1b1b6f608e00d5f86fbaa96ec2100d30b7941902b98300d518a50b2d0a2e900cfdcc9c2ebd084400d18dea990e600e400cb197c5d7fda17000c934681fccb178900bfc97d2fc0c99bf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨532,88574,0xcf34609abce073800cf3dd79a617455a00cf440ef5901507b00cb8583ea5875f5900cbc8efa432bd70c00cbef59ff6f904ca42c35820c211361d400c5e0e4376f56b5600c74794e793be5a200d715065f80643c800d1ba110c4d3db2f00d58660a233d977500d12c820ce8f72ee00d3dd8bc63f0c6a100cf484b23b8b7b8a00d1d6573d3dd7c5f00cd03dd438c5f0d800cf108413e3df15c00c77ce8d97f6e43300c5677d4e3d55ec400bd0539c8e20cae500cf36fddf547cce200cf4074def910b0400cf46ac3a27b162500cb8a718028896fe00cbcddd3a02d0eb200cbf447953fa3c7042c3753b8e186035900c5ea5d90f28a2d200c74c5194555816200d70aa904682fc5900d1bd1fcbe0be51900d57a1940c32781400d12ea70c1379ba700d3d1034e01c9c3100cf4ae868505413400d1cee9dd92ce52700cd06540e7468cab00cf1336466495f2c00c781a5864107ff300c563ebdcf6acbc700bd1103cf89dc132⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨603,92203,0xcb67480c8630e5b00cb7205fbe087a160000000000000000000c7cae24c4ff99e400c90b8b0d7683e3f0000000000000000000bfff9139ddafc8d00c32b81126cab23e00d36305df764f1b400cf16af7e23652dc00d1e049fad87034f00cd6afc34f2b09e800d11942ebd519dbc00cb7980133433e7500cf0dcca5602f64200c924f4cd5fb508800cb4d8dd6fb59f6600c3bb24cf9abc58b00c1a243fbfcec70300b92a7b4948edd000000000000000000000cb6da836f40478400cb7875a05c0f45a0000000000000000000c7d61f76d110f0700c9115c34e08a14e0000000000000000000c11a6e207a1aaad00c33794fc9e0a6f500d356b64fe75389500cf1ac6feed5a6bb00d1d29cb3afe34ef00cd709263d5b675700d1128da51a3f16600cb7ffa4301ca08000cf099c8d770337500c92ae60bf54cff400cb4d489dbb0c22400c3c81d536ac2b9900c1a128906fc742200b937d5ac2074c0e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨641,94065,0xc7a32803171595f000000000000000000000000000000000000c51e764de8fe072000000000000000000000000000000000000bd979653f00f22400cfa5f3d1231817500cb487e8bf207ff000cf18194d8c4e3ef00c9a3f11c3df6f3f00cd4274647f1aa4000c7ad1579cf40c2900cb32545728a8aec00c5457d41f713b2000c77b09c6bb647ba00bfa58751bbdd71600bdd28244d9cb63d00b51e22e51280db0000000000000000000000000000000000000c7af00d692e4019000000000000000000000000000000000000c52908a9dfde93c000000000000000000000000000000000000bdc393fae2cf57a00cf97e6580e18bd700cb503ebe926615000cf107cb01ba0f8500c9ae6a4a351de3300cd3b08d34f45f3c00c7b90e2a1d9947600cb2d832d39d968500c5507d1c1709fe500c779a35637cfd2200bfbca15c8adbc7c00bdd2ef61619f82d00b5346a76642e861⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨857,95069,0xcf9ae38499c6cb500c78a67553b4bbe900cf0da0b735e86b900c5f32bc3cc9f23f00cd31535965b3b9e00c3f62571d8dd78100cb195baf6d5af5e00c16948bff8673dc00c7419b34b41ce5000bb6e84af08122c800bd7890e016e406500b10ee9ee0eec9e8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1208,96082,0xbff1a236b88b2ac00c101b3893246b9100c1078950dcabfc200bd1b53fab796f0f00bd4e6a769f1d1cb00bd6b8667b61eaf342b52635840e0a32000b74a6746d82fccc00b7bbdc9c35b3fc100c91db92c5ad96cc00c3b8fca605818a700c772244d56ad37c00c31202d3dde35d200c59a37c41be246a00c10b8304a4b708c00c36ca6eb6c734ef00bd7dff23e0afcf500bf80e61ad2b187b00b900a64c49d81f100b714aef5f22db1b00ad81a45ede1e05500bff1a236b88b2ac00c101b3893246b9100c1078950dcabfc200bd1b53fab796f0f00bd4e6a769f1d1cb00bd6b8667b61eaf342b52635840e0a32000b74a6746d82fccc00b7bbdc9c35b3fc100c91db92c5ad96cc00c3b8fca605818a700c772244d56ad37c00c31202d3dde35d200c59a37c41be246a00c10b8304a4b708c00c36ca6eb6c734ef00bd7dff23e0afcf500bf80e61ad2b187b00b900a64c49d81f100b714aef5f22db1b00ad81a45ede1e055⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨512,96903,0xbd0eb93831c880100bd17dde12dcf9fa0000000000000000000b9442d27b7f5be000b97cf86910fbc350000000000000000000b18fe7236e9ee7700b39f1ad00beacb600c5359ddb0e688cb00bfdc1c4950c2ae600c38e14c5adea1c600bf25cc33375c95800c1b7e1b1ace50eb00bd1e3ea576db8ec00bf8e5ee2f49bba600b9a2e1ceedee9ff00bbd20f66ac96c4400b52eb35864b35a200b337bbd43e47b2500a9ae8e0d71219bd0000000000000000000bd0eb93831c880100bd17dde12dcf9fa0000000000000000000b9442d27b7f5be000b97cf86910fbc350000000000000000000b18fe7236e9ee7700b39f1ad00beacb600c5359ddb0e688cb00bfdc1c4950c2ae600c38e14c5adea1c600bf25cc33375c95800c1b7e1b1ace50eb00bd1e3ea576db8ec00bf8e5ee2f49bba600b9a2e1ceedee9ff00bbd20f66ac96c4400b52eb35864b35a200b337bbd43e47b2500a9ae8e0d71219bd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨553,96895,0xb930370668b009c000000000000000000000000000000000000b5902f9d780181b000000000000000000000000000000000000af31b0923aeb81c00c14d591530ddb3000bd004eedcb3258400bfad6a6b9367eef00bb3d68cd3ca645f00bdddc4cf0376f1e00b9381cbb335d01d00bbb72ce02df5a8b00b5c973fbf67564300b907f390d562e8b00b125114188469bc00af57ba0f1ea5b1600a5a92f6a57659e0000000000000000000000000000000000000b930370668b009c000000000000000000000000000000000000b5902f9d780181b000000000000000000000000000000000000af31b0923aeb81c00c14d591530ddb3000bd004eedcb3258400bfad6a6b9367eef00bb3d68cd3ca645f00bdddc4cf0376f1e00b9381cbb335d01d00bbb72ce02df5a8b00b5c973fbf67564300b907f390d562e8b00b125114188469bc00af57ba0f1ea5b1600a5a92f6a57659e0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨744,96732,0xbd69036aa80d3ef00b915c747267380100bbd1960472d08ed00b75843fbb70918b00bb029010b3ae96b00b5509cce722ccc700b7d454d3ca64ec200b1d4976e05eb29200b509a513cb6cd8b00abd05f3ca7e155d00ab4242113e3829200a15277f2fbe0f45⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨397,117403,0xb33b657be7ea0db00b3482751e091f1d00b350883a366301600af1ccd12364b19500af53daa2ae6521800af7338f4c692d5e42a57b34e244306e500a7ffaab65aed95800a95c7c0c42b408400bd6f04daef4f6bf00b7b0dfc499c974d00bb84daa36a8452e00b5b63403cc2f14600b95c9d0ae4b17a000b3563d89de3abfa00b5f3a6e13dbfdd400af8720b5af3a9b300b1a3ce5d2bfc41500a9953015aa815f200a795a6feb391140009da50238b042d77⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨300,114810,0xaf3e6ea3bea582200af4a97a90742a9c0000000000000000000ab340092483ff0500ab6f8f3173e10510000000000000000000a313b24e439439d00a53aca87dea15db00b958726a401157c00b3966933b31410d00b77517c3814dbc600b1a51496d03091e00b557f91b222a0ac00af53173c09b506700b302680d0b19a8900ab975ea967f1af200adebb842c4b4caf00a5d38ddca5b5d2300a3d4d29f68529090099e57e3fd782d0b⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,113275,0xab52f71fc0eabb0000000000000000000000000000000000000a76e18563101d140000000000000000000000000000000000009fa812d94a1ed1100b553fd3e11e35b700af90a080c972bc400b375dd14dc19a2600ada653628ee842c00b16039d2f4cae6d00ab5cd010f740b0f00af10567c216399900a7a885e9cd0257900ab0ed1311d9240b00a1b5a9b87034c3800a1048f68d3c0a7a0095caaa9df156997⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,112499,0xb15d0598e95d47f00ab995fe52ca5d7700af824965ee3a0f000a9b269a9541f8d000ad6dba65ae481a900a767870d96a274a00ab18559b409cc3700a3a0ad0f950f13a00a708c528b7477eb009d40e506a6d6c85009bf3257804833da0091636bd8df251d7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,113074,0xa34dfc460b9688500a35ab52c41908a200a36310360e41fea009f343ecf85128b7009f6f2a7a8d85fcd009f90bcf26ff7e7f42959e30778fdf9e900991599e38b3b50e009978efb398700cf00ad6cbefb9abf01400a7a774731d7848500ab904bcf1a9444200a5bc4ef549d44e200a9742b348772a7600a368c1860b3a99200a71261c87082429009fa60ab03c46a0600a1d1de2dc2219b90099b5baf564343a30097c76eae3739f76008ddca777ba289e6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,113780,0x9f5af279d0f9ade009f6786224a143bd00000000000000000009b5189b814828b7009b918dfa0ddbb6a00000000000000000009337a333a6133d200955b05e3033a81200a977ca29160d94600a3b00cd6aeb919f00a79a88b15db739000a1c3d5bb7937d9300a57e5b1462f4074009f704e35bd68e5c00a320fb7858fc814009bbc562c2769fcc009f133561de908c90095ff6e4ee390a4d0095136b7e0ea2746008b188c30348a564⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,113714,0x9b7796400bc441e0000000000000000000000000000000000009795a2917106c540000000000000000000000000000000000008fe55cda237788900a585686d6db7807009fbd2fed013533f00a3aa9118c6e9c79009dd3c2741db27ce00a190e1ca358d4ec009b820c8fb468993009f34d6c2f4e29540097d4c470edae932009b326c6c1c65c440091e7c92e9fa8c9a009135b2b7500e21200870cdbda8ffbbf8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113587,0xa19a4f74a8ffc3a009bd24e4cd257750009fc1e6754151b030099ea7ab6aadaed7009da6a3da13a194e00979385244b4b76a009b41cf498d112700093d2a3cbc1dc43000972fa9896a09e54008d71411d6b4a099008d200bf2f89426b0081945574225053b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114153,0x93757eba136ac220093832a48929468000938c49b62e6facf008f58ddd8221c4b2008f9882c1c02131a008fbc7d7a1d1c0f300854fe2503fe7662008928b8732c419820089934fcce23fde0009da868eb75d393d0097e08f8124d2f11009bccca2c1f0722f0095f2e5e707096ce0099a89779a4515c0009392544e296eabe00973662f5c7591c3008fd319f78108154009305ba553a0398e0089d6eaad4b1db8000872095de57fb85d0077ddb5240360130⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114739,0x8f71cf62470f585008f7f74b7e88528000000000000000000008b5ae4aa7d55025008ba09041890c33d00000000000000000008106160ad587c1b00852a393a77f04600099a21a83fa38c530093d7c6a0a012dd40097c3e66500263300091e7f7592e83e480095a01e9f700ed48008f88db75a27b9d40093356b67e46962c008bce627e1112b49008f1b3f5c206b9b70085dbd602f7cd7d1007d7ff0f7eb94a95006f72acf77b18e11⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114775,0x8b76881b37d136500000000000000000000000000000000000087767f1f28da5c10000000000000000000000000000000000007d02cf7b50c96e30095999883be3163a008fce17e2e419bfe0093badcb8bad4aee008dde6f28d074ab8009198a1211bcf0a2008b817e9947bd9b8008f30bc1bba4ee4d0087b9effc62c1307008b1638ffbb4cf2c00815b029e2a1cbc8007376906c4f754d900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115086,0x918ff29a4d11079008bc2af5a20220e6008fae55225a3b0d40089cf76a04e3b0b9008d87dbb73ee530600876cdd9bc950a36008b18e2a1535b11e008375d7663f5d9430085bf77e52027d4f00792cc8ee2b229160000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116876,0x83187587919fde500832954308e4df6b008332e16dd516e71007d654d37d246760007de4acac0074981007f11b0f765213f1006f73a9907bb34030073c67cbb9043fc90075371728194f352008d7c4b8c0ac59f50087a9afe6294cef8008b901b60476e2d40085a92ce371ffec600895b41618e60ada0083396390c6764960085c1127ff2c6317007f257fce0890c41007ff0e35b590027b007568a900c5a90460000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119590,0x7dd128a41b48640007dec9ae6aa3444c00000000000000000007906658d9342964007979cf86044888d00000000000000000006b17f3ac4014eab006fd4a72da286402008953559a49276ea0083780b30aa22fcb00875bdb050b4ca4800816c867ba2927b40085235f25c3b7dec007dfec5718a0414500816c76c72f9adc20079c0d6983fbb67c007baf158dbf942b5007173e6c88fe9a4a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121928,0x797fab5195ac93b00000000000000000000000000000000000073cc5803bebb87d0000000000000000000000000000000000006720ad771ba089d00851eb273b6d9697007f3b006e07883b200831fd587e9b6d0a007d2a510a6ad0f99007fd58ce706c6fcc007992d8eb108e748007d1ea1801680df3007547a2d5fdee853007767d7be62eae72006d1821c91fe6d080000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123921,0x7fcfeef1f69d41c0079fa0e2fa18c19b007dc94ef28b04bd50077d5271060f54d9007b6afc47e0b1d9300752fe85c757a89a0077a89e97b80b722006f9ec0403fb587c0073044fac8dd71cf0063591b81508484d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 138693791204016432921105441911129830274667745751493216887885004

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
