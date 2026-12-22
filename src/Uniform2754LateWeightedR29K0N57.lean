import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,57,29⟩
def factors := Factors.ofNum 4288 5284 4467

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34be791d5b5a99000000000000000000000000000000000000d54be791d5b5a99000000000000000000000000000000000000d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨60,65538,0xd57adff9568f51000d54cf744700aa5200d5f9a6f97219c7800d5bc7dc9a9384ec00d750ea437c3c63600d726ad7fa4be3ab00d7bf3c69ea77d6900d7812ea70c0db8500d9217d39d3475a500d7cc6b54e6e7dc100d91eb18ad90406000d1de69ef259a5f0⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨50,65538,0xd77a6ae349538aa00d77d063f2bba00800d77ebc8c8c2a72c00d73db131f09574200d74b4f17ebbf57400d753114f8eb516500d1ecd533b07ceaa00d3fd0402c84e76600d545c556c933ffe00db7f00b56201fb100d75ff13e0f1ddb600db9f76536d4eb5c00d77b329223d02dc00dbb063dc3770f3300d77fe72951b651800db9f6138a226c1e00d757fdb16ccf39e00db3e1315939f7aa00d57162693666bac00d5f835e1a6c5f1900cd79d56dcc4287300d77694ef57eabd900d779304b3a5133600d77ae6989ac1a5b00d73a004780b5f1a00d7479e2d7bdfd4d00d74f60651ed593e00d1d5ee09c0b592900d3f1906dd06aca600d5400b8c4d4229c00d910ca27f9601f300d75c9bcc29489c900d92852bcafe762500d7778af9c5664e500d934e769394222000d77c1135604d84700d92988b240ac30800d7544cc6fcefb7700d7c7505ac7774df00d56ba89eba74e4b00d3558f4284d6fe000cd64652b330baef⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨55,69276,0xd5fd9e7671c43e300d7013eef5adea660000000000000000000d53f54c16296cce00d5509b88a5ec4f90000000000000000000cfc9b66dfa2a72400d186329b15b688f00db9239cf196304800d75fee233a1ac1b00db729160ccf287400d73f26ae9f4701f00db3d12d7ed1a26f00d702eaa77b0bf5f00d9e018ef6ccfcee00d55bd1f26ba0fb000d90ec5933ba338d00d3034a1fad438d000d3092454722256900c9e2c6059ffd4f90000000000000000000d5f0c57fbc4896900d5f5998d6e010030000000000000000000d533cfb007d140000d544f096bc9a1430000000000000000000cf833538fe6744d00d1612e8387c144500d92154a4fe9586700d758c9d3d48059000d90b61484d862e300d7383db492ede0000d7caedb6d2a50c800d5f8e941741a4be00d75cef94748d58100d5500ef76bf7d0c00d58a620cbdb282000d1e07bd73a0b14100cf789f89ef377c900c94709e7a3ebc1c⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨52,76889,0xd3f56c982cf7b73000000000000000000000000000000000000d3108bda4fe0253000000000000000000000000000000000000cdb3927bc8b55fa00db07c538147891100d5bd315bc8032b900d9b4404e297f8a500d5683d2ef36270b00d94907c7618d03d00d3fa6810c4033a000d7af0b21ffc454500d31edeee62f2e7800d596467d7c4854100cf4a602cec11d2900cf60b9bfd9d3b8c00c716fb39edcaa41000000000000000000000000000000000000d3d9ff449c2f1d7000000000000000000000000000000000000d1f48a31c208d29000000000000000000000000000000000000cd4ca8e8828ff7400d77e1d17253120100d5ac38a374f7ec800d73d4549cc58c5300d558960b1bd329c00d5e02d04308a40e00d3dede934bc228100d53c1cdc816bc0400d3083f907286eb700d32b02340de062300cf129a13969857600cbfb70529c3137e00c562effe45bb089⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,82567,0xd576845959c010c00d38bf16061628e800d521f086ac7820d00d325c9666a726b600d39377f5cf98b1400d16de28d67474a400d1e0e214ebc6b7700cf5bbf4cd216f1d00cf8d31786d95e8f00cb0b7ea01a04b2400c923020a5bea3d100c1548466e295524⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨349,87035,0xcdce8a3c809804d00cddb7cb9f42b12900cde3fd96b12e21000cb4715c836d093d00cb78423addfdeef00cb9446f4af6135800c37f4058af2b30100c5eb85bec98748000c74890ea80e67d900d57f278b9ef10db00d133bd5bb1f375900d513c6219c82c6100cfacd024c2ab7de00d35cd8d74d2981200cde9c8ab9a0218700d16bc40b51b6e0600cba60e82ab235f700cde357fd71edfbc00c77b3e4b85e4f7400c5e31b764ee2efe00bd7da38b06199bb00cdcfa972bc75fda00cddc9bf030090b500cde51ccced0c19c00cb48342680e593600cb7960992812ee800cb956552f97635100c3870e8240948e800c5ee23c1f964b7c00c749dfec18d535800d3f10a953cd925f00d1345fcefac696100d367c5c5783e0a900cfadb63ac2b660000d1c93c59979602900cdeae7e1d5e011400cfe105d2c68258000cba72ce0f5385f000cd45317b0c5d0ce00c77c8d4d1dd3af200c5335af10137cda00bd827a29b465233⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨411,90181,0xcb291d297d4ca9200cb30ee7f18452380000000000000000000c7acfeb4363e4d700c7e8051f473c3600000000000000000000c140e2c5d0c340f00c348b578dfb6d7400d309c486ecd358200cda4e27e6a29fb100d17148d9eeadfad00cd1ab2b8c1a2e4400cfc2a325309edae00cb365dbf25d620500cdccb028b73dbcb00c907a38010119f500cb3ff6721f56a6e00c3d476bf53e6f1f00c32860e2f9a4cd300b9d989853c0b79f0000000000000000000cb2a6e13b50b77500cb3242bb74f8cb10000000000000000000c7af11298fdff9f00c7ea2e89f30e0650000000000000000000c13f810f98bb51100c34a2d80a26c8cc00d159a08231a8d5200cda6a6ce94945d200cfe307d6482c78d00cd1be406d31a1cd00cf27e9ab68ca9d400cb37b43eb52396a00cd309e81a90a91d00c908bf7e2abd03600c9ab69c1739e0e800c3d62dedeae592500c18d307b590d8f600b9b549328fedc3e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨470,91692,0xc77cbbacf58130d000000000000000000000000000000000000c521c0a9e29d444000000000000000000000000000000000000bf0f5e67f2a705900cf59774b02434dc00cb0fb331969ff4300cdd896e22b115b200c967655b51ee52900cd1c27c02e3c8a300c784850698af58d00cb1f2c404f1447900c541da6fcbac3a600c7889a7130ad2f100bfeb76d997dc63f00bf61fed5f07473400b5f60dd8350bd4b000000000000000000000000000000000000c77eee356d02c40000000000000000000000000000000000000c523327aaaaf39c000000000000000000000000000000000000bf0c2210545f6c000cdc1cd8ff57f45f00cb115c06142d43200cd356b3f891a5a200c9698b12d9e4c2a00cb75793e4c766ae00c786be2fa337d5a00c97bd98f3430f8100c54361fc9d478bb00c705fa873984a2a00bfea88fa370547800bdd45b90dc74d7600b5c758160be36fb⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨542,92626,0xcdf224f07a6d64c00c75cd77330e24e200cd50e7f6a04afb000c5c78665dd8732200cb8e4a38ad34bd900c3e18b7cdc2ec6900c985f365664bd6c00c17712c17d1bc2200c5edd3f9981601800bbc256cdcf23c1700bdae8f27280fd4000b1c54734ad65b5c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨771,93883,0xc10439e87643d9f00c10cbf065b1c7a700c11257851abcab800bd43cf6fb42c72300bd78d915ca711d100bd971171b44290400b5a2d4eb674a11200b7b6388975b52e200b920d03115ad71700c910414ffa7f77700c3a8216aa1e760100c76a2d1d221824600c30f8be5b8d1f0a00c5a0dc32b00d41500c116277821b979900c386f169488f49000bdaa3ea9021443700bfc77ff51110aee00b94b78d23f705b800b7ad9b267af91b300af699f1d6f0208a00c10439e87643d9f00c10cbf065b1c7a700c11257851abcab800bd43cf6fb42c72300bd78d915ca711d100bd971171b44290400b5a2d4eb674a11200b7b6388975b52e200b920d03115ad71700c910414ffa7f77700c3a8216aa1e760100c76a2d1d221824600c30f8be5b8d1f0a00c5a0dc32b00d41500c116277821b979900c386f169488f49000bdaa3ea9021443700bfc77ff51110aee00b94b78d23f705b800b7ad9b267af91b300af699f1d6f0208a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,94783,0xbd321d5b9eadd0c00bd3b61f6b5ad5040000000000000000000b9936a608fff46000b9d0c174c934ed90000000000000000000b33b4baba56210500b5296950820ed1000c53fbe2d3ee925500bff01a144e3419200c3a5b76b5d9abe000bf3b1cec179ea1400c1e36b3aa19afc400bd41d6ee9f9328500bfcd1713d52f9c200b9f99fab2878f8500bd2748723ff02d300b5a15c17985c02700b513c7a1a4d895800aba892a69cad7410000000000000000000bd321d5b9eadd0c00bd3b61f6b5ad5040000000000000000000b9936a608fff46000b9d0c174c934ed90000000000000000000b33b4baba56210500b5296950820ed1000c53fbe2d3ee925500bff01a144e3419200c3a5b76b5d9abe000bf3b1cec179ea1400c1e36b3aa19afc400bd41d6ee9f9328500bfcd1713d52f9c200b9f99fab2878f8500bd2748723ff02d300b5a15c17985c02700b513c7a1a4d895800aba892a69cad741⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,94791,0xb9734c4b96d121d000000000000000000000000000000000000b70b3a1a9f74235000000000000000000000000000000000000b1028b55c1bdeb100c1749c3e0810d1a00bd210cead19d9e100bfec5538064480300bb706a91f04ed4700bf1c1623b1b34e000b97bcd6ed33d4be00bd12d4436acd63d00b72b820f3b04f7700b9679fefc84b35900b1bdf44cda1620600b14129f745ce8c000a7c7e4d4e324f7a000000000000000000000000000000000000b9734c4b96d121d000000000000000000000000000000000000b70b3a1a9f74235000000000000000000000000000000000000b1028b55c1bdeb100c1749c3e0810d1a00bd210cead19d9e100bfec5538064480300bb706a91f04ed4700bf1c1623b1b34e000b97bcd6ed33d4be00bd12d4436acd63d00b72b820f3b04f7700b9679fefc84b35900b1bdf44cda1620600b14129f745ce8c000a7c7e4d4e324f7a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨583,94619,0xbdb4eccc635ddef00b95332f5c39ef4900bd2109e90e598c400b7b0c607c66b7de00bb4d264aa8535c200b5bc260c3e078ab00b93e2f6926bdc1f00b3501c3b273880500b58c3422e58dfbf00ad9de832a51a23b00ad58c376c4abfb000a3a753ed1dbf6b6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,100614,0xb312efb26bf3f6800b31bf3cc7bea31800b321dfb1aaf424100af420c6d27aeed300af7623061dd0d9200af93d0e5480753070a77696ac7fd93aa00a998ea111ab707200ab0f862a5017b8400bb7ab392b42066000b701bc82e35b30500b9d5d5b80c2341700b533b3bd0a58ecf00b7f82c7d5d1090e00b325e8769a8543d00b5b9f109c01372400afa6a63b8addfab00b1e76e1fd14930900ab3891d11f6999a00a9b146bdc40014900a12d2d202f8a220⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,101685,0xaf46cc4dbfe4f6100af50986fbd9a8410000000000000000000ab95c8fa7cc88c100abd259c42d4aa740000000000000000000a5300c865e0a6cb00a716ff53707748000b7c34c8be4e6fb600b32f61d2820d48800b71589e6564f73c00b167898aef2f6b600b5291cee02b5fc700af576bdd7bfa48400b3095d2075a7d1900abfab13e263c14200af3fc2a9857f17900a789359c5de28e700a71f6ea57bcb884009d7edafbc5f8a4a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨360,101854,0xab91c2e8cdfb27f000000000000000000000000000000000000a90f3b1caca9331000000000000000000000000000000000000a1f639ea81f9bb900b50d4e050a2978000af6746bce11439b00b34b5585ed9cb0e00adaa9d12861ccd800b1649d61fc42f3200ab9acd4e2cf8f9c00af4240d72c10a3400a92f4b50e59815100ab8ab7005ba5c2f00a3a7081a9f3230100a3561fa2faa8ad10099a43e20a18dfc6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,102030,0xb1469d3b705357e00abafae44d66cc1300af90efff24ae33e00a9ff46e116e857900adad73f76ecc6ac00a7e872232436f5700ab7da913ea7553100a5590b64be04b2200a7bbdd1a6484f82009f969224b7f3d4a009f79ee3311005ff00959a3ec42920fc4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,103057,0xa5098a9f2e57c3a00a5122efef6efa1200a517dc05201867500a133b711473c74900a16481aceb9627400a1804ea74b02097709970a48b1d60b8d009b88d1d34909c01009d0356984d14ca100ad8f053b034fe5a00a903e34169c9e9600abe3acd6cbc90df00a72f402ef49d30400a9fbcc7016f5a9200a51bb9f4a13c75d00a7b4d872b8e17bd00a191f2d5210ac2500a3dddcec3361c68009d29d9dac35c133009bba9ac7f8d405100932d8aebac21766⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨259,103820,0xa13f88eacb1d19600a148f8e9ea05d1d00000000000000000009d8aa0aaad358a3009dc3d8469e170a1000000000000000000097314d209f22c7c009911c4bd84b30f300a9dc7a76d2e6fb600a5333769ed4bf0a00a91f3c87c1dae8a00a36512ae128246600a72dfd3bae329e600a14f8bf7aa5a1f100a509ce5ef7e59ee009de9f0e2ec4326900a13e57961bd7e7600997dcb5258f1a6f00992b607ae87ca8f008f86a12d17e3275⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨324,103754,0x9d8e6eb9be190a20000000000000000000000000000000000009b0be3cad2f3cd900000000000000000000000000000000000093fff0073a1dd6200a71e6bd4fa5f34400a16f24d914e4ed400a55a3e679727cfc009fac9dd49b4d50a00a36ef2a508c1f38009d97373a053718a00a1479db5109d921009b2a77a2dd4771a009d8f9a3472adec90095a566381d1951000956a47d2e79706c008bb55b953a9cb4c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103760,0xa35ee6f613171b9009dbe4a8d2e2bd0000a1a7f1d043d2cd5009d044baf4c26466009fbff9a40b82e3a0099ebbc894f81bca009d8a40085bb029100975a2b6a517106e0099ca550d5b296350091a2015f71870ed0091980af592f90b00087952fa226218a8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104348,0x9706e0b834c4cce00970f3507808c981009714c4068ff945500932e3ab8098ca4100935d715dac0bd7d00937822327de03800089f24c3fbc77fa6008d6d698e5b8754b008de61388a8ee32d009f9f6c1b9bff75f009b0723e5f6e82b0009df0aa3ee48b3b200992eeb381bc20fd009d0193c1731a2a60097187260dd014e20099b641daa3a1e08009388e84cacec23f0095d97e935b40db5008f194dae1c66fd1008d0f0077d47d697007fa3168900cbe99⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104933,0x93244abbbd1b45400932d655b29fd08000000000000000000008f560619590defd008f8d3ef6d8f1e43000000000000000000085ab290f763230200897aa482d31af0f009bcd3f1d089adaf00972321fa9475a8e009b125433a753bb300954da98f824e48600991be0f5ce7fa81009333a5a4cdf579e0095e865391fa8636008fb1761d8fb9a17009314a1b583c0e36008b24865f524cf20008523a8f2fce0d5c0077e929c6f2c9321⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105137,0x8f46d38c2fae7cd0000000000000000000000000000000000008b8b2bb7e9b41c400000000000000000000000000000000000081ab8bb1d29a7e70097fb6f15454e551009340009ce9f178b00972d13429a5dc4f00916dd0acff47b50009536514b06d9ce9008f4ed0afe7aab0c009307f45e8ca4a4e008bc3d7207772b7c008f1daab5d8523ba0085ba2ae0a4769b4007bc1d47eeca57a800000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105911,0x951336e05bf640b008f5a0bc42ed0d1c0093430c4881bd1bf008d8615727c1ba0300914553100ec355f008b587064ac0067a008f05c6377e735da00879aa06b24e227d0089df527bcb74cb0007df0e2caf7cfbc00000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108234,0x871c5dbd836937f00872c4a9feddec1d0087354ef84c77a8600819d5c8c9e8320a008314a241481f98a00833712b0833cd91007532fc8a73d074400797765fae2b4001007b00f4863a6510500911d8c1d9ecc0a2008b63becf7081f20008f456387ac538750089826a50a2a565f008d35631b7bc25a600873b73d45a567340089bc11812f047d300834cd47cf30c26b00851c9e99d89fb91007b29e61c7fb85140000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111443,0x81ee8dcf5821560008304be5f740fc5500000000000000000007d457e31a96b04d007dc602de5465c7600000000000000000006fce787107ed838007583195c05b41a7008d10aa00efa0aa000874f728cd8d9acb008b2ca55f7b9ced400855eeee26a8deeb0089117bedd60078300830daabd0914a83008578676d05fef9e007f0a90e4e87b15c008103a77a8315c4f0077332f1b4f73f060000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114052,0x7daabee170d9ca4000000000000000000000000000000000000792f9ed32bfd5bd0000000000000000000000000000000000006bdce29644c53fc0087e63f658496cb4008328182965f4f680087059ca90fdb4be00812d93e38bb563d0083ce35af354dac3007dbe3e21175c805008136be3ecd461d000799de8feda0ce9b007bc6803132be75e0071cec49e433ab790000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116012,0x839d18885099afb007df35262447fb530081b446a5244889e007bf1eb924a746f2007f7778f2d21a79c007962bc446ab0cc8007be5788ef880ef300751bfcd8946c0ed0077548085a3fd01700691d0d770b72a6b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2432122501106058145937107416009779625926116268958187242208388630

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
