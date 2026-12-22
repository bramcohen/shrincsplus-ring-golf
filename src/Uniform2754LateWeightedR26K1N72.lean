import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,72,26⟩
def factors := Factors.ofNum 4253 5065 4402

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33e2603b32053600d33e2603b3205360000000000000000000d53e2603b32053600d53e2603b3205360000000000000000000d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨41,65538,0xd5d7e0a85124b31000000000000000000000000000000000000d733ba64360ba4d000000000000000000000000000000000000d768ac6338e970000d91255b0e00b86a00d50a9530c5bb1fe00d96e30affed5f9e00d563fd474adc78a00d9e85d5dea5e4bb00d5d8625e2e5ad6300db44f13d878211e00d7355d3bcba978f00dba918dc708792200d774cc64650300300dbcae9c56a7b8d900d325ba3b4bf5f2e000000000000000000000000000000000000d71ea73c46246b7000000000000000000000000000000000000d775a06b8be75e8000000000000000000000000000000000000d7b4aa586bdc82e00d5721b8245f2c2f00d544134c600f06000d5edfc96862413a00d5b0aa1335c02d300d749427de0a8e0f00d71ef76effd20c600d7b59418141cfa400d777a65941da59200d91c5c99186142200d7c3a8abdef4df300d91fd78d72edfd000d338bc8f007322e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨126,65538,0xd79ed98f9a9f5ce00d7561bfa6c649ea00d7c42fa366d363d00d77211f2776c3bf00d7daa231cb2f8b700d779aba5189b3f400d7d03d84bba304100d758e1256e1d8bc00d77379223ba1f3d00d58c7d29c762a8800d3bc5574fbf194d00cff483ab1be9b1c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨416,68715,0xd700c0d2140200000d704182246158ab00d70649e111450ba00d5407bfa828b71c00d558de4ba79ea4f00d566c315239afb200cfc6be459384a0a00d1c58221eed0a8000d3201f44a781d0200db8deed223102e500d75cc5b5131338d00db71e7232e7830d00d73f8b73976d2f000db40e226922368100d707c897ac40c1000d9f18b80b1ddfe500d56f9417938337b00d92a58820b90b8a00d345ae0ae115fd100d3e06b250f9d5c600cb00baaca51f19100d5fda67a7ab886c00d7022a8d6f6fce000d7045c4c3a9f4f100d53d84bdc3dfe7400d555e70ee8f31a700d563cbd864ef70b00cfb8720c12cb2e500d1be5c052e73eed00d31c8c36475373900d9123c10afdf34200d75a5ffc7f063cd00d7ff46b3919205600d73d51c7dac640000d7bca8123b38f3300d705db02d59b04400d759eb73b3f4e6700d56c9cdad4d7ad400d59ee241b5a888400d3421afc80e7a0600d134b41e719174100c9df85b484cf05e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨647,75675,0xd509204e78137d100d50cbb709655f500000000000000000000d320a536548c5d300d335a0031583cb20000000000000000000cd52a6833e77bdb00cf3699b1bab48ba00db0cace3328855e00d5c73c963aa6ad200d9c33c7fd170fe700d576e792e72adef00d95c395f9079ed400d50f3786c44a29800d7d8b76fa481b1000d3436283da57a9a00d5d96e227c7871a00cfa695eaf89b78700cf5780dbeb1c33000c73a610fea09a090000000000000000000d5048f37368558600d50824a455bbff20000000000000000000d31a0b4698f14c600d32ee7a4319e29c0000000000000000000cd362fa9229263700cf27446a587f40400d774bee85e9a3df00d5c09dcabe0a62200d73a26c504e7c2a00d5713063c5131c100d5e63022b055ffd00d50a9cd725be06d00d54b56a350519f400d33c96d4f93c61c00d34c90c9aeb265e00cf969424899ce6900cbd155d7344a3a500c5f1457809c1c47⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨499,80774,0xd1ca86ff9208fe3000000000000000000000000000000000000cfc5c049f52f66b000000000000000000000000000000000000cb2291a3b4882f900d91747813ef510400d3ce0bcbbb84fff00d7b5ecaed3d83b700d361ba7741ec1c900d736c446ef0291300d1d0230691b77d000d57bc91be2c9fbf00cfe37f7053abc4c00d345eee4ad5a01d00cbe1e2bbdb3bed200cbacb6e9de604d100c349ed3a429690e000000000000000000000000000000000000d1bbe4ddc75d63e000000000000000000000000000000000000cfb1d248d30c610000000000000000000000000000000000000c9fae6ab03cbc4f00d5852e8239f847700d3c28ea4b2a159500d53272900b692dc00d35827b842d96c200d3b455e22fe7f4500d1c16c352d92ff700d30c031972a721600cfcf259c8ac7bb000cfce210135b349200cbb8d79a160ced500c92560ca7b4697e00c300b1eea39e73e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨399,84964,0xd354179f81a390400d17b34ed5e6622700d1fc13bdd5be9ac00d110ad2a2d70fd000d151f56c5f9f45300cf46693381b4bf500cf7bc71979c6b4400cd26c8285cfec2b00cd1d419ac51fea700c79b14f6496263800c55f58bf70bd5a700bdd370696f3c2ca⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨272,88696,0xcb90f4ffe04b43900cb9c81e6a93b8a800cba417e8cb5a18e00c9118f2864c7f6600c93b3e4236fa9c700c952fe819f814d38ec168428662ed86c00c390f7eb1e2030c00c5081c61f31246a00d35ffb6ed5076f600cf18990f1ae1d2700d1f0c496025e03400cd7ec4f9b9878e300d132bc350b03c3500cba942fc935f8b000cf368b3c6cbb86d00c96210d0413c9b100cb8ae9ecfe2e7e500c52f0d08864304100c3968690c345ec500bb67913740495e400cb91f328a040d1600cb9d800f693118500cba516118b4fa6b00c912826fb918bb600c93c31898b4b61900c953f1c8f3d21248ec16e6815ffc235200c39305f05a06a7000c5092364910581b00d1be872f47a0f3c00cf19313dfdd60da00d13cf466c2ab34d00cd7f96f88a825ca00cf89563b0e5f6ed00cbaa4125535518d00cd92029e9b3936600c9630417958d60300cb04c3e6f60acd500c530140b24363f200c30a326e73ad5da00bb6af9d2a2d8ab0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨384,91362,0xc7fe6f00a36a31800c9060e57b8c19a70000000000000000000c56a80b94cbb5c500c59c3d94e0b9ce20000000000000000000bf3dac001f5420e00c120948f48a25eb00cfda443edb400a900cb75970334a5ad500cf4523c49627e1100c9eeb7134156e7900cd8691b4e01da9300c90acff0791584700cb88650fe97be3a00c5bd547a28803bc00c90c41d1670805900c18e296f246e99e00c1293a185bf5a8700b7f9b6221947d950000000000000000000c9003f1ff33c59400c90718e7a9541350000000000000000000c56bcbcc67068dc00c59d9c28f1b99920000000000000000000bf3a53e9f7b146a00c120ab282eab60d00cf2d7564c7c620700cb772831b92ae3600cd9fc9fdf916af900c9f0be4a1a4882800cbf58d2d91b2ef200c90bdc80f4a4fdb00c9fb8eebd2132f600c5bebf6e94907f300c75ec9fa52ca85300c18e719c773ff6000bf885181409119f00b7ca417758e2831⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨472,92430,0xc549c9c0ac1c0f6000000000000000000000000000000000000c1f9256a627b2e3000000000000000000000000000000000000bd18b1ac5f9d9f600cd3056c4fabf4d900c7dd3570206382300cb9d47ff381f79c00c7393e3ada5d40c00c9ed952d6562c4f00c550869d618c70c00c7f1406457f0ec200c317a60402c5bc200c5586978c05de0800bdc90609894724000bd83dca0593b12b00b528d3461e0799a000000000000000000000000000000000000c552ad05000b6d5000000000000000000000000000000000000c304470f42046da000000000000000000000000000000000000bd252334ef679f000cf54568877883e900c7e9777dd19b31600cdce2aab607af2f00c74136a5ebb53e700cd13fbbd56046e000c5596f33d119adb00cb1608e51b3bf1d00c31f69ca4edba4800c78126b290defb400bdd72353f0fc65300bfb1bd9130c917800b51f222288255a6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨937,92795,0xcbae421abe34d6d00c53bcafe86ca4f300cb22de6815c26f900c39d397cbf21d6700c95913a86b873ba00c1b9d3f12d52e2700c75653b9063e2da00bf65c9f3f92763a00c3c5da4402e59a300bb08e58e8d97c7e00bbf9590c4701fd800b17735072671949⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨599,98063,0xbf2431b8c649f7300bf2cf1ff84d2ec500bf32b158f8cf20700bb7c33d8c326c1900bbb2bfba89eaec400bbd1d42878937f900b5207e0f691b03700b7210f5cb92646e00b77634290a1078200c7695975f2664ed00c1f3cc03818c66a00c5cdeae9c3ac4ff00c1347954420294600c5027e84787a1ab00bf369bc49f5485900c1e213ab61f7c0600bbe58d05dc9121c00bf2b7d543f031bc00b7aa4ffb6ec508300b76571ccd84880200af205c8311974ce⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨336,99148,0xbb7d2f2b32ae39800bb874797e6a3ebf0000000000000000000b9077193c9e2dad00b928e0a085cf7560000000000000000000b1df6555717261f00b3a4383331f4acb00c3dadced07ff1b600bf423500b31164f00c32cc798d94c4d900bd8adb0653cf7fe00c15009cf008a85a00bb8e4ddcff7c28c00bf3f0c1805a2d7000b93f17c574f9dab00bbaa3985e57cb0200b51d6347e9a2a9b00b3f08fc4772d79300ab6cc1e2cc302cb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨388,99312,0xb7ffda4bf0934fe000000000000000000000000000000000000b57b25c060ee199000000000000000000000000000000000000afa4bade98aaf9200c13762b18324a7d00bba2dc8ddb05b5b00bf8a81505bee2bb00bb010e2f9018dd100bdba9d761f995cf00b904ef2d08845a100bba751ae5b49bab00b5a08daf38b366100b91b48d277f54e000b14ecbf775def7f00b13f97b71d4c52b00a7ae840322a79e7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨455,99607,0xbd9e646f2977d2c00b913c83450fc8d900bd057c6db65f9a400b750f8fdc25928800bb233700723003600b55259a466b527800b9111a54ceeabed00b302c648593626d00b55a8922806c86c00ad6536f2a25ba4400ad7f9f410c5447800a3cece78848f09f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨326,100755,0xb19251659e6078e00b19e4a742f7a4c600b1a6277edca853d00adfbcef598f575700af227f1da06902d00af3758aabd139868ea76d9e1495ed1d300a9705bc4ff7f2e300a9deefd1dbcd5a200bb148f8e654742f00b56a67a5ac5c08c00b958257cc81881000b3b3a536cc2547e00b7772cb44c2131600b1ab82f7a698fae00b55468ee93f31b900af4493af808726800b198d7a5261947500ab114e4a824d94b00a9d28cc1fe41a9000a1631c86be383ef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨299,101658,0xaf05deea28be06600af0cce6a1aa84ea0000000000000000000ab5f88ba17b490800ab8c4caf0150f7a0000000000000000000a53a80769eff59f00a7109781d1b29f200b767cc710cb62bb00b1d2120043f0d0d00b5bc8c0ba064c5300b1167a0bcdc93ff00b3e411cd2cc21aa00af11a1b765a15e600b1bf3c3f5a7e46700abaa0c125e5112a00af21c1823c4932b00a771b156de0208300a74cf521783d082009dde6474cfc8a41⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨356,101759,0xab5f51c206c1176000000000000000000000000000000000000a7fbb1d16040a88000000000000000000000000000000000000a318fdff8f6190400b3d6144a94f505800af2e23f601d776200b3229d569228d9f00ad69da8631fcd3d00b13e104cf95b57b00ab663340a238def00af28a6418cc4e0500a916dbda233394200ab839b60c496e5e00a3b8c5983b4e3df00a3bb74dae3b6544009b2060abbe800d5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,101953,0xb137cf8f388007400ab8d16728628ca700af8088b75c51c4500a9da206cc1a940000ada29740ffbb40f00a7d1745d844945300ab8022bfa41dc2900a55cfb389c5c07e00a7df2f92906e31a009fe1aabcfd5cf4b00a10dd1eac1106f60097263d4948366e9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102634,0xa518b6f754982e600a520994f5b0096e00a525dc404e7ddf600a164df243e9d1c600a19477f62ea263900a1af604acfdcb52009b002e1e1803758009d0ad93fabd68d9009d505e7c6a931b100ad9945dbd16ec9200a903e90e791f2dd00abf435c121192de00a732e974c9f84a200ab0c5dc79c81e1700a529583ce43575000a7e0b78c5f633f900a1c04945e9e450f00a5203f24fedd9db009d7c764d4cd67cc009d3bb22bf7a90380093c27b77b6d5067⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,102874,0xa15f2100ce652ed00a168759a5ffbbf400000000000000000009dd0b14d561dde8009f062bf0d4fe9fb0000000000000000000974c88bfc1ad427009952f97a8830b0d00a9f9d8d16db0d3b00a5406719d87664d00a934548f952c29f00a379cfae5f8013e00a74b8d2cd64342400a16ed93ebd5407600a52e76639b853dd009f19ad545604c1600a180fda727148260099d4182ad70f29a00992bf50c2e1d8d7008d0796a7faef573⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102738,0x9daac6439bc527c0000000000000000000000000000000000009b240b9275b736e00000000000000000000000000000000000093781c7d0f1581e00a72ca2517a3d5f700a17c9bbd69ca01a00a56f01670d16167009fc1ac2c95870a700a38b101e260765f009db3b9c4994015c00a167276fb4cf8e0009b44ef45a505445009db7b8a8b0e72450095a2e208e84e1860091762b705d990a50085948660a8bb4c1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103230,0xa3628babb80a61f009dbfef26b748aa700a1ad0564f3c441f009d058b5bba4df08009fc4657021beafa0099eb091184ac900009d86f92ddae77f6009749a51662e010200999da233fae6ac4008fbc22931902d9d008976ccb045e672700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105319,0x95c4ca92fb1bfe70095db7e9e20d10220095e8596a648fc180091903e649ec7b2b0093004774061490c00931bed2768475dd008712655a572e596008b4f8b83b46d1c6008bcb5a2532e5863009f914b96d938ac30099f6c7391103c81009dd87f963638e8800991bcc5c6d32b20009bd933f0d33e4ce0095f11bb2d313bf700997343207d8cce300932d6481186507d00953524d4eeb5337008d0a45e7665e9d00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108099,0x91ba1f85afcd01d0091ce8ef3b872ae500000000000000000008d7f4aa626c3beb008dec2f167fc84920000000000000000000819d5f8e483ae9100875a00e54e26cec009ba410f568d218000970443f9dc4c2c50099e0a51873399a800951c9acf1e6531f0097d09ba64f7f6950091dc1f596a8dcb60095636ccfa2462e0008f17a83eaaa19bd00914044513bbb75e008912928cef4cbbc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110018,0x8db0bc0643b963c0000000000000000000000000000000000008999fcdb40695a30000000000000000000000000000000000007daa41f1d69858b00979f3969d2ab9300091feab623a635700095d2d1b09a218810091121e5a7b836d50093bb0d2d688dc60008dc0b795c0c7ebe00914f72c6676e9a10089fd1d40db5727f008d3651c0527d16f00839da3a534d3d970000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111306,0x938c7bf4973da99008de52d879f1becc0091b7f9fee799302008d009d4d480046a008f997290cf452b300899818b4c7f7d09008d2a6e083f52ae800859bebc0906fc380087f0e4c1a6793aa0079fd94c79aa24080000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 178961609867003478293802819679422209811830410924626687556840194668

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
