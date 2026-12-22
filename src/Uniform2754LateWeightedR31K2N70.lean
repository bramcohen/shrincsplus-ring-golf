import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,70,31⟩
def factors := Factors.ofNum 4257 5089 4409

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d33fa7f03529ad800d33fa7f03529ad800d33fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d53fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨43,65538,0xd5d5ebb642897f700d5d6aa19b6f59910000000000000000000d7304a3b7e9e59200d732de4783951240000000000000000000d75381f5e6543bd00d76751cb631a7ed00d911a643cbc69c800d509eb40561c5de00d96d4576b69fc8500d563192d05ca11500d9e71d53953cc7900d5d72bcf942bbc300db440ec93ff1e4a00d734811f1932e6500dba7b5b4eeed38600d77371cc8f340ef00dbc8382dafc858500d31b2396a832ce00000000000000000000d71ef1cc38876d400d71f6811f0f23480000000000000000000d77352d231d193900d77686e260bc5cf0000000000000000000d79cb3a1eda4ce400d7b5510a1bfae1f00d572eea51261e6800d544f4112ad290d00d5ef14fcc1f64f700d5b1d490dadc20700d749f9017524f7300d71fb8a5f305be100d7b673f56a0376700d7788f445a0fc4500d91cc4da5b831e800d7c4618d90d564900d91f61623593ea800d32e78ca0c105f1⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨55,65538,0xd73b4910778bd25000000000000000000000000000000000000d71ca2ababd7d2a000000000000000000000000000000000000d523bf3cda39e0f00db376912a18a8fa00d71e56026b9714800db530243faeaa9e00d735c4323877e6800db6344ad00e30dc00d73c3f6e667052c00db5a7d0fd35272e00d720f7e032bd8a200db156d34bac395b00d54eec7be8b79b100d75b1c0568523b300cfb0f5860e3406c000000000000000000000000000000000000d780fee8b6748bb000000000000000000000000000000000000d75b1c7684dbc9f000000000000000000000000000000000000d5600861ee6575400d7ab2b39ebf2b7300d75debb06d61bad00d7d1a2301f0a19f00d77a78d39819eb600d7e8b0cd546b87600d7823100cb1351900d7ddaf1a541a48800d7607e9317b592400d77db3588ecc03d00d595ad4916568a500d3c6feda3be0db000cffeca304f96712⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨159,68718,0xd7cb2c738282a6900d76603256b4803900d7ace105eef5e8600d748b9946620a3800d776a6a7a1f1f1300d7109f60ef9496b00d7267c7194c00eb00d57f94d4d1aa4df00d568bb8a142faee00d3491faa4d0ab7900d13a85e6a91840800cbd812c41a86a11⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨351,75536,0xd50fe1a13b0ab7f00d514b473606cf6300d517df721b2d1ff00d31e193945965d900d339380b78dd14d00d348abf834a925700cd1f16a9454d21500cf4b4263dcbdc5c00cfb12453f06acd600db16715f068ed9400d5d80c1a7f0ff9f00d9d43ec4ca46a1000d5853d4d330652800d969ac9be4ce83600d51a07f8a180bf100d7eb44937ded9ab00d3527a41ee3175c00d5f1adfd086a94b00cfef7eb0de331a500cffd8a83b1c355200c754452df0216f400d50ddecc2ab159c00d512b19e501398200d515dc9d0ad3c1d00d31b67816b3583b00d33686539e7c3af00d345fa405a484b900cd144e78e24f60100cf45de4bab3ee5100cfabc03bbeebecd00d7841610bdc6a8100d5d4ebc8d7944d100d747814d1cab58900d582a0a5028969a00d5fb588495a7ff300d5180523912760e00d55a06ec77adc6800d34fc88a13d09be00d35f80362b2395f00cfea1a98acb439b00cd4fecffdb1a4f400c7405219be22f10⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨518,80405,0xd1e0fa1e1a54c2300d1e91ab870ba6f40000000000000000000cfd45b9ab6e400800cffd62c595660ff0000000000000000000c9d5ab12a1b2f4200cbc774ee71b56b700d923250f476eb5600d3e2531bb5329c600d7caeda4b8b6c1200d373a375deaff3500d7490f2888120c800d1eeb8e6b9e16cf00d59b3cd7dd2997a00d10c35132c34a5a00d3751f1112dcc5500cd3c6d4abfd4b4900cbdea3d24d688bc00c3aebe6cf5511620000000000000000000d1d8d943c16dd8f00d1e0edf64bb3da90000000000000000000cfc997fbf72ae1300cff267db4e2430f0000000000000000000c9ac3953443d95400cbb112f710b5f1500d59789e08b4f5d000d3db8dbac77057300d5428549a75c42400d36e2710561d45900d3cfd023e98361400d1e68408233599c00d3231f64d8f24ec00d106a612bce14e900d1091a82f2290f600cd30ba3a8e5317900c948c6f7afb2be900c35e27cab30eb83⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨487,83937,0xcf7db394237e3a9000000000000000000000000000000000000cd618655b771ffe000000000000000000000000000000000000c79cc05241cd25300d703d3976ed01bf00d1a79039f4037e800d587744dae7053c00d136ecb8320e6b500d50944016de784200cf831ac7d0bbc7f00d33431b672eda0a00cd7c2a8bd793ccb00cff2f4ccba1213700c960f8b31b63eb500c92f1b65744da9100bfccf26a71099d0000000000000000000000000000000000000cf71eb682280528000000000000000000000000000000000000cd52648a3558497000000000000000000000000000000000000c768984f691600e00d36cc4a018c75e900d19d6de9cfa9cae00d3140b9a265116400d12ed2281820fe900d177542f582a34000cf773fda28c10d600cfb66bf8a26dfcb00cd6caecedc6a33e00cd64d9dec153ecc00c94400dffbcb4d800c5a3302566d217000bf6a0501bb5b55d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨411,87030,0xd1227046d36152200cf3f4cab532115000cfa730fa723b9a500cdbf3f2e309d2b700cf11533eed4085e00cd02d25669b4dd400cd292e87ba86dbf00c9c0b20406b1b7400c9acec69ce0dc2500c52664b7100fcab00c1f51d3a7bb7d1000bb426614732e2e3⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨278,90091,0xc93287b98cb6f8100c93bb0589ebcd1d00c941b439f7038f800c59528a8d7e6b6500c5d49b6d9154a3200c5f8c255fb6e1198abf0004b7ee5b63300c11e58626c63bb000c1797a10d10dbba00d11abd22641326600cbbff62ef05b56800cf888591fd4f36f00cb2c2f600ecf07a00cddb1e4f3274c7700c945cd5626bd82c00cbd5c793c2dfb0b00c707d995929053f00c920d03e74504e500c1b1400656d261500c11d06635f0affb00b7eec0f837f291200c9334a648dbf38600c93c73039fc512200c94276e4f80bcfd00c59693ca3a5f4de00c5d6068ef3cd3ab00c5fa2d775de6a938abf0468caa5f265600c11fcf561b7d59300c17af104802759c00cf6805b4e54323500cbc0e843020834900cdf6d49a59aeaeb00cb2cd389c1ebce200cd31d6ddd918e2000c946900127c5c3200cb315ed1dc9cba300c7088f2643cc9fb00c77f7f6e640435400c1b2b6fa05ebff800bf7714e87fc9c0200b7f3738cf188023⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨383,92357,0xc57cdf5218a2b7d00c587746b99d54dd0000000000000000000c3077dd978cda9c00c32ce51732dad8c0000000000000000000bbc29532b9cb58e00bd999926c32802e00cd6ed932b4fcb3600c91fb10201bc48a00cbf12fe3debe0dc00c77833565278ae100cb264cdd14e5eca00c58ed160c32465c00c92285325d4bd9400c345cad51d7419f00c583af9cec6146800bf1b33028e2b77500bda0374cda2421a00b55bb14f368c0d30000000000000000000c5870f1c117ba8200c591a8b600f61a60000000000000000000c3109f392e9afdc00c336150549c7c0c0000000000000000000bbe3075075dc86d00bdadbb5a61088fa00cf9b50f6a27cf5000c92681e2979370e00cf16ba1cfaeb03900c7812a4e539f75f00cd49f95e41566b500c59908bc4ef968000cb45bc67a02af2f00c34f03ffd4d2e3d00c7b2adfe69e871100bf256773a218dfa00bfd2ab00e2f552b00b553775bab81308⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨795,93168,0xc1e309b01e6bdb6000000000000000000000000000000000000bf6acfcf871c5ad000000000000000000000000000000000000b98a525aec59de700c9c9f0aea8f2ae300c565d463840f9af00c93437dd990a22900c3d14c0a656530400c76c07e4aac385c00c1ed3e02f22f09500c569e088266c99600bf9311f0e5720bb00c1eca967508f94700bb425ec0e1b260e00bb0bb910836751400b1755e00397871a000000000000000000000000000000000000c1fe0ec77d20a5b000000000000000000000000000000000000bf85a2c47339f12000000000000000000000000000000000000b9cb8597139565c00cd00b991aa6eac800c576b727f745ed800cb5994432d7f25100c3e832df0824c6300c99828399a9689200c30436fcfad1dc200c795be07a754f3400bfae66421d24c9c00c51430a80f45bde00bb66b49945fc07b00bd2c2cd74bd4ef600b1e810da6a13f2d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨877,93373,0xc93d9c9649181b400c1dc068b874689400c7aa893e277d25900c1364b0290515ec00c5f5aac1da2061200bf4a94a9d3985d800c3ec6afd7132ecc00bd0bcd3c4df82e400c14184bb2d9bfe500b795add5b2511d600b94c3b481819b0d00af1430d12413af1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨536,98369,0xbbb6ddac02665b000bbc3ff8a71deca000bbcc9f85272391800b91e5f2e4b3d42200b94746b0264b62600b95e9535c61e2f300b1b5bae6219359c00b3b1ab66d6edd9700b51a17dfd46c2a900c511da1a932df3300bf78c9c7055a95600c35d12f011ba4b100bdcfe975e0a217700c185e954f412f8400bbd27fcd3965f0100bf6b9cd50fdbd5a00b96d5f59d7a1ce500bbc5efa1b8a31c100b542083108dd05900b5059beb70bb5a600aba098967d8e099⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨330,99287,0xb91e4ddd5e3128c00b925e2294bb3de40000000000000000000b58bb7a7e4a53ad00b5bdf654a4bf8140000000000000000000af62371e7843cbe00b137bf7617af82300c1663d287a8d82100bbe4ac4ec54962000bfc5444fbab959700bb28ac93c4cb9dd00bdfa0b774141ebd00b92b28393e5502f00bbe06bb4348f90e00b5df5849e8a729400b940a8cbfb405db00b1aa40b925d73d900b1684820b3754ee00a906a4281465dfc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨386,99420,0xb57f5f35e9116f7000000000000000000000000000000000000b31add3d058515f000000000000000000000000000000000000ad332567ac5df9e00bdd50c4d9c9cfeb00b93a98d6cf3e55400bd28c7b4908b92500b781b0aee2c451400bb4c868d0da729b00b586e4b729a076d00b93d5de3fa2aed000b336f76ef2b016300b5a67b5dbcf414000adec71a5cc0dfda00adcbec50e4e439600a530c028f8ef47c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨460,99776,0xbb37138a932e2ef00b59ccfd127863e300b987ca46296450600b3f749e91b5abc000b7b315101d71cc900b1f77ca7121ba4300b5961d507e1982b00af7e35e7443600500b1fe1a47195ef1800ab01fc885c6415900ab0efb9d715696100a14032f548d196e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,101029,0xaf27d45a4ea590500af30bcdaaca1a3500af36969f4fc265200ab707acd21eeb7300aba686d1f1e654000abc5526514b128a8aa3ff11d3e192c1500a70516bb242846800a754f348a58459300b79c697624fdfda00b30d3fb58eaa1d000b5ff84c09e3487d00b1427c0fa6ceaa100b5158365ab51f4400af3a930aac91c3f00b1f3f76f6e15af000abd8dd07584767600af27e47fe87cdd700a785d3852cb72b200a7434f787a3268f009ddf0f2b84660ea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,102040,0xab7c104d34a677d00ab864d97a77cd500000000000000000000a7f652a581a7c3f00a91bf56d9f28e660000000000000000000a1b052ef7023c3d00a37b9b1ff1099ed00b509b33208f447600af56c147da9548400b346d5a28bf415800ad97965e97f5bf300b161b70c840263800ab8d6da7150c97000af43f5b6557153100a931c2d49fd370400ab9d9230236dc4f00a50376f7e12036c00a3c535e35e25287009b3dc1762c2d641⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,102225,0xa7f6c06b718ddd7000000000000000000000000000000000000a5659cf0791bab80000000000000000000000000000000000009f7c47127bffefd00b156fafd1baadeb00abb6e61aaef9dd900afa5d9a50d25f8100ab054d0c2ae50cf00adca6e5d61bfedc00a900674cd32eb4f00aba77283ffa5c2500a589efed8133cb800a910500c5ddda0e00a12eb7d2b884fd700a12630f2dd607a500977777d2ac2717e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨434,102481,0xadc0ecd9208a4d700a91c7486796d50300ad13300448ab61e00a751738c2b2609400ab29340442ac58200a5480d9be3fcd1700a90dc52bb23533900a1e42d3f5f6dbfc00a54a569b0d81816009d4237e78ab6180009d5f7b0b606c8ff00939258b776207e4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,103559,0xa18176b50cc293100a18d127c3cc8e8900a194b2439ee4416009dd70a06cc8769b009f0dc09c3760338009f2141fcfa7bbc98a974872ae38152bf00994a4d1a24236bf0099ae0bd12a08f1200ab270581d1c769f00a570682f72820b500a9650a45ed442ed00a3ae83d2d0c13f500a77a0f106e2917000a199e3ff7ca1c0200a54ccf55a2b18d3009f2da29b57b144200a18314d631c34b90099eb17466d1acd00099ac42845eeb3a8009131befb93b445e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨282,104366,0x9df1864b2a1425e009dfeddee750580800000000000000000009b43bf607e54436009b6d77131088edf00000000000000000009518b4f1f0fa59d0095e5b0e342395fe00a77ae4dc393dd2c00a1d42590d3327e400a5c7dcce7c4473400a1104c52211e6ec00a3e2eb3686c838c009f041360459a28e00a1b1b41d0c4d099009b89313371fd9d4009f109a3204db60e00974a3f70f63757000972ea36cd1e596d008d99dddd2caac22⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,104375,0x9b4b3db283be58100000000000000000000000000000000000097d0ac82aca698a00000000000000000000000000000000000091f0fdb89f11e8000a3e9c069f922a5c009f2c7d4acf76feb00a3271d6e29f716c009d5eae3d89fe1c000a13a8e6ce367f06009b51cf6fbb18f9f009f1d798eb5edb570097ff1854cc8bc49009b6a331df0b085900938697c47c9c1e100938c918f56186720089eaaff9c3b3416⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104507,0xa141cf1f8103912009b8778eb554fa82009f83103e1df54230099c7c3dc8bf18a4009d9a97a4032bb000097b3a6bfa451113009b6ec8994a6a4a800953d57cf8101eb10097bc397f7713ea0008fa764da9288897008fded13332ac5c60085ede419df29d42⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105177,0x9504b1dd3b3493500950c12f90f45d65009510ffab47fcb91009141d8749762a8800916d209c6ecd27d0091859873b7538bb0089bb56964567c13008bd19c96b8c1590008d25ea6350342d3009da30d44694c72c0097fc7781eaa0e03009bf3a1fe571b5b0009724c92284196d6009b054477c0f5970009514428aa3c8e5d0097c79bb2eeb8778009194f8f8b4cf08a00950928fffdb73bb008d4cac95173b167008d152fbd7ebd4180083780b8015631b0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105408,0x915422dc28f5f4f00915cd2ce67a7ad600000000000000000008dc0cf4b2d74a0d008df6d947c2071d6000000000000000000087865b9953338e900895a7d5979034a5009b0a26e9fa1aa08009542a53b4d6f91400993d52fc41b765e00937429033e1402d00974e31c61ad48cf009162c5f65ea416100952b46da3014400008f0d18f0108021a00917a39b93f594fc0089cbab799936f7600898d4da920ed47900810216c6b695a13⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104833,0x8db5f0a02146e390000000000000000000000000000000000008b318c1771e8930000000000000000000000000000000000000851a8baa2cabd8700974a42711dad6980091909bdc3dba31300958bbf532f91712008fd0ffc43f3c11c0093a3fb3279b38e8008dbe7841483399100917b7ba91a7ee7e008b5002746f0a69e008ddcf683632e5720085edbde3326b0d0008568436a8440b8900792ad26cee053a0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104787,0x938cf3bfe06f425008de108684a730e00091daacd0683766b008d162f4087f15ab008ff2cfa5599e27f008b0633f125f6ae5008db543f0ef1049000876f5eaa1b58eaa0089f08caf739bc49008164dd0cdf51457007db7c5a422a6e3f0071bcc625680512c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106170,0x87039d3f7bcfb4c00870fbcc2babbcbc00871699fac79b8cc0083000bec057efb000833ea169abd3a4700835d7117d58ef970077d8a5ef15dbf7a007d11929d2d09f9e007d750d517c84f7e008fd1c079f885254008b18a6462053b0d008f1113fef681ee300893cb6a0c759818008d13f4fc76398b600871b47501d880c20089c142812b5deb6008370e826484eda10085afa8be2f7fcd5007dafdd1212f41440075b04aab1192efc00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108237,0x83132acf86d3a3900831e8b711e6f59300000000000000000007f11428325195f9007f50b2bb7f792c90000000000000000000736404c60bce9fd00791a198186c109b008d017a97cf8d88d008733ce872021bbf008b27ac9b1ea9a25008553756aadd4505008923814b25375af0083261ad210b571f0085d3ff083e1f713007f77d95fbb3ce6a0081dc8cf303fd02f0079bdf9a2317c4a40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109602,0x7f23a90f20083d70000000000000000000000000000000000007b363d60c26cdb30000000000000000000000000000000000006f6f1d84b6a579b008910efc204b91df008344904a6c4c9d8008735866229749aa0081614dbc8c4107600852d1b255b06c8d007f2d1325e843c380081ddf014ef7146c007b72a0cba14d41e007de20cb1eed232f0075513e5ed5a8f920000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110746,0x851930b51034b45007f4ce7b5851d96900833adaea32ee765007d64f7652926eca00812b9babe0f18cf007b264bf792c9447007dc563b38d0e86d007740906361e356900798c6f378d2318e006bb6e0bf68439880000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 191106459768252858257858456152562142671551540308309156620714970

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
