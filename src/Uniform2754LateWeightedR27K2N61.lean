import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,27⟩
def factors := Factors.ofNum 4277 5216 4447

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d347a21e6545d4f00d347a21e6545d4f00d347a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d547a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨54,65538,0xd5d07906e6ccc0900d5d1376a5b38da20000000000000000000d72c7248d624c3a00d72f0654db1b7cc0000000000000000000d74d85b465f749900d7615589e2bd8c900d90e90a8fadb92100d506ee57e5157de00d969234b9dee4e800d55f1711853b26400d9e18004e4ef88600d5d1b920386efd400db401a7ad845bae00d730a92c70b950e00dba193c01cc57bb00d76d758b0ed71cb00dbbc8ba35250d1700d1da74f0ebfbe9f0000000000000000000d723526ad8de1f900d723cba42bfef3e0000000000000000000d7789c04cac99c100d77be48c191bcbd0000000000000000000d7a098ebea3d3bd00d7b9d395c721b5300d577e747d83a2f600d54a076743e7d3000d5f5b1e0a4e180300d5b894a7200cf1800d74e4ebd32fc71800d7241e3af7d86c400d7bbe6cb646d6ff00d77df9eaa1a2c7f00d91f9da7e7cc78200d7c94457454a42c00d91e7184bb32c7a00d3020dcc7806615⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨69,65538,0xd731771d1726032000000000000000000000000000000000000d71138a38ef9e25000000000000000000000000000000000000d50a25d3a443a7200db2f85e6a92131d00d71700fa087835a00db49e3739932f0900d72d47447c067a100db58a7491881b9f00d7326abbe2b585f00db4df6f82f2696800d7158154751c8fd00db065b03c2a772d00d534c2a6aba15f900d71998654ce5a1400cf4665f757d26bc000000000000000000000000000000000000d77f22a214aa4b5000000000000000000000000000000000000d75643e7a1b372c000000000000000000000000000000000000d549fb8badf92f300d7aac4969b1066000d75e3776688e27400d7d0773902f172900d77a1733e59b37d00d7e602075818dd300d78058de4be30bd00d7d8101f1fd8fd600d75bb878e6c39ba00d772306c15a818000d5803f40695a88200d379fbee017f9eb00cf8b57ecec6d215⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨182,68985,0xd7c1ba5a97cc94b00d75e799c21d04ec00d7a1d187a34b98100d73fcde2fc55ec700d769c083407f57200d70637ff6beb0da00d717c5281c2714400d56863f71d3c63c00d54a2c19770b44700d31ffa31c4e4aad00cfdcd6b03cf650d00cb443ea093fc04b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨338,76118,0xd3f3085c31d795900d3fc4fc15ea026800d50133ec6a01fd700d1f8aff3bcd305000d315d30ad22511200d32457cbe16498e00cbaebe838c4dfcf00cf0feef158b860000cf69142b8a24fbe00db083b73b1f6f2600d5beb3a046fbdc000d9b822c1220194900d56c64802bb176c00d94f1ad93a4143e00d503475d0d4437f00d7bcdc27512df2e00d32d8e50b8015d000d5af4ee75bdb80b00cf9fa2f37d0517700cf664696b8342ec00c5e1bf62c165cce00d3efea8820b78a300d3f931ed4d801b200d3ff4a04c2e3ef900d1f49bff586156e00d313c9109fec3a100d3224dd1af2bc1d00cb9f36dec19f0d400cf0c0d08260ca4100cf65324257793ff00d779abf9902563400d5bc39e0ff9ce6300d73bc39077e167500d56a575eafcd13500d5e24c250b9f19d00d501b87304b432500d541a75752dab5000d32b845685c885f00d3392227dd6749600cf9bc10a4a595b800cbe6a5380352fb700c5c95ede2c3469f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨482,81191,0xd1a5fa3ca629e8900d1ad847651ea8b70000000000000000000cf8bb49b313b01200cfb0eefe1f114e30000000000000000000c959a6239ca09be00cb6859135036f6100d9095b3cf2ffc0000d3b5f830e777e2400d79d7e01c577bb300d34d2b66e3fc48600d723bdf5215f9bd00d1b2bb670d4358200d5646fa70fc980f00cfc97db1fcfebf200d337d4193c61c3700cd0018632202ccc00cb54c298c2c0f0c00c328895df22fcb10000000000000000000d19ff8eaa69cb8c00d1a779eac1dc0240000000000000000000cf83fe4fb43faff00cfa90ed9c1c68a00000000000000000000c93db298278039300cb592d295effcb400d57cf8ba2454af800d3b0cf6743a81c100d52a1bf360fec8200d34909e7879f25b00d3a5ef523ba000c00d1acaa92922edd100d302fe3723447dd00cfc182ff9de2d1c00cfc72be32a9d7a900cbf0497fe06580d00c7e10acc2dfa5f700c1ee5850149178f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨478,84752,0xcf41fe25cf33833000000000000000000000000000000000000cd2079aff15a039000000000000000000000000000000000000c7295c46906278600d5c682921a719ea00d17109345d2058300d552878d4d4cf0500d10b89ffc58b60c00d3c3d059899afee00cf46d08064d188300d30109b5ebd3f0c00cd37e7995ce789e00cf91f5d64dd77c300c90ec24605b947200c7a24cd5fc48cc600bf2f7a2e9ca79a3000000000000000000000000000000000000cf39af9d62c48a1000000000000000000000000000000000000cd161f2711a9dd5000000000000000000000000000000000000c7078186bfbf9d400d3473b6ab0b793a00d169a51d8c1385500d1e9cb39687c9de00d105b544366e2c300d147f2c6e7fd9eb00cf3e7406b7ed7a900cf7741152a3423c00cd2d4bd2a93d9c400cd2740ed943c0c600c7f7adf17ebb90200c52920cae2456d700bdea4224213ae1f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨442,87806,0xcff54f67baff91100cf0d6caf72aa04000cf6957e1a6cd77000cd7527334d843de00cdcbc4fa5ecefa800cba83f5e6fd6e3a00cbe9177ad5be4f800c964be6d366a85b00c952b84c3162d1c00c3a68b466786af800c151a8dce389cd900b99237c41f5b81f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨302,90896,0xc7e240cf2f6426400c7f143fef74746900c7fb20174d597a400c5304e0928872e100c562c028f88734700c57f7e73ad744ff78bd4f8cdbb8cbf9c00bf8d4623db0dbee00c10809a97ffc04400cfce36ab09848fd00cb6cd2f70736d6000cf3d7d29a24831200c9e32486d7c074d00cd7a5a0b0de1da500c900ebdebb2050e00cb6d08e421ca3b500c591bbc28f5b2b100c7a9174edbd055100c13010448ebe2b000bf68bce398bd5cf00b7265c76087599400c7e371a754e751f00c7f274d71cca72400c7fc50ef72dca5f00c53162e0a6ee4cd00c563d50076ee53300c580934b2bdb6eb78bd55d4e1c8be79e00bf8f5635a8df52b00c10911b266e4ce300cf2a8973ac53b3600cb6d9517355583300cd9cafcc2f8db2a00c9e429610f5313000cbee608c3998be700c901844acde1e6a00c9e1fc1a56437e100c592d09a0dc249c00c71f84033ffa99900c131184d75a6f4d00bde292f5893b97000b7294cb5294b844⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨370,93271,0xc51f4f368b0f26300c527bfbe82df0840000000000000000000c179d29ed6ef8ce00c1b3dec164246a20000000000000000000bb25d77085ff69500bd11aee7912aa1a00cd2103b0a8899d200c7c3725f03814d600cb831994f77591f00c72332ea8c2562900c9c2389d03e4f7100c52d9fe195f16a600c7b0b274e02162600c1da8dbfa041ff900c51301005e2066700bd80eb1025be38d00bd046be54a756ef00b39759713cd682b0000000000000000000c5266096a25ee5e00c52ed4a4f0472a60000000000000000000c18633bb7e68b2600c1c0560fd8d55e90000000000000000000bb37a8c223a0ea400bd1eb452729eba400cf488731cf946d900c7cd215d4db453400cdb80614554aa4a00c72982755ffc96f00cbffc65a7b6d44c00c534b72ec4ce14200c9ebdadadac5f2c00c1e713238ca602000c7389a236afed4900bd8e2240e567eca00bf2806a5a3a37d400b393e6a31592ec0⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨815,94198,0xc15d7d451a4bba6000000000000000000000000000000000000bdf5373910e9138000000000000000000000000000000000000b7ee994408956ad00c95aae6d55c211a00c50da64759780de00c7cca451a36c03300c3597af2fb01cb200c70aec365b2022f00c1655e50eab3b9f00c5024add2dd877d00bf190e51263b06e00c1507a0397d3bd000b9a204b19972ee800b93ab36d8768db100afa2d0a693f8d57000000000000000000000000000000000000c16f57b74fbc891000000000000000000000000000000000000bf0bca442c93f82000000000000000000000000000000000000b91d4eb31565ff600cb8a1446487b9a200c5192b8dfcac21400cb05cf646661e3d00c368eabaf16d08b00c92f6a81c99587b00c17756ab396851d00c7259b196b1d10500bf2a958cfb963ae00c37e7ab21595aff00b9ce587cd03ce2c00bb65b9f580ec31000b110c2f4c14d2c1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨908,94458,0xc7d38be609a428100c1559d3d0497e8c00c735bc8b0804eb100bfb6749c1d1b0fc00c5655065bfeed6900bdc746fc911be3800c3554008af6329c00bb6172fc0efbfaf00bfa9c3ebeba190800b5e8453d1d80a6b00b77a7fd6218dacd00ad1fe3d34fd5157⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨527,99889,0xbb22861c19da97b00bb2bb1e1e9ca12f00bb31b7d51a60c2000b7671953342193f00b79d97f61be934b00b7bca4d7f81f5f678aff12ab083aec1000b1f5b309f3223af00b349c3568ec3dc400c3819d111a91d3700bf07115a5d7023400c1e2f60c77df37800bd3d9973197ddb400c1073a711600db400bb35d25a44f0cda00bdda79dead5e01f00b7d058eb560f44100bb172dc4d2a6fb000b37a0f04efa160400b31f9aa671f082300a9a5320af5b99b6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100791,0xb7692706ba501c000b7735e92312661f0000000000000000000b3d955a3ae8fe8e00b50d3ce3e11d7a10000000000000000000ad7def3a9f153a900af5b4dfc2224e1b00bfdfa136ea617e600bb41dc2d7989e5800bf2a42ac4a8438200b9828cdcce9bdf900bd45355c5a55f5200b77a7bd7dcab25f00bb2b0ccb65d7a9000b522e790f17fe8b00b77bb71d42eb69500afe3a0cdb953e3600af74c961e7a082d00a700a629d8d42ec⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100867,0xb3ce6c5e713ca40000000000000000000000000000000000000b145c52547e2f06000000000000000000000000000000000000ab3f83064fcf65c00bd2abe2fb07077500b78dc6d021a10ae00bb73e6ce12941d500b5dee25f367cb5000b9978e66b01613600b3d82bfe44789ba00b779cf9a637d46300b16931b3e12e41e00b3e11df96bb3bda00ad09f38adb3220400abc27aeca916d1000a31b7e82463909f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,101128,0xb979b41861a3c9c00b3f1eb93e8360d500b7d47e58dbb65ee00b32a6cbeaedeeb700b5fd8adb913352100b122d5e41c7f3ce00b3ce5bbcfa1976300ada7b2f70cdaf1100b1152e4e8b115d000a904ed91d71338300a7f9e8279ac85c6009f17609d99f1141⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,102339,0xad45c66dca8158f00ad50110efe81f0a00ad56d36872c23b700a98264eab3be04a00a9be4ed1d98bc2200a9e07225c662c4578a1e3f1c0465330600a3fbc86f6e7181e00a54ea9e0dad445e00b5de65286a63ee900b1366bf249e76f300b5244f0b9c009ae00af6da7b27e535c900b3369b73829a6e900ad5b6e48921219400b10f934400edacb00a9f61bcfc68191600ad307f1b7a8047900a58018c75e1142c00a528192a9f0afef009b98dd6a70a479c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,103331,0xa99051b19e1bf9200a99bc75ba8c61ad0000000000000000000a5f7bbc15c4cdc300a71f56c0c0c514200000000000000000009f8f1b40902768400a1642d346b88fae00b32656764703ab100ad79ab323a38ace00b164d5504655ee900abb9d0563330e9800af7a5355bc70e9200a9a3c22abc6616700ad50c36b185911700a736f234fac71f700a99a60137faf99d00a1ef2bb24ecf62900a18fb2affb61b010099071592aaf1803⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨345,103481,0xa5fb96f322e0b2f000000000000000000000000000000000000a359c5e3993eadc0000000000000000000000000000000000009d50de2ba3e1c1c00af6ad093dcb23b400a9ce1a948de9e3600adb80258bc8f73e00a90eceeab3c912b00abd4dd038e6439200a7033974f49b26000a9a5c1fcdcf5d7000a3800db152aea9e00a704323b6ad0b4e009f1399965c8474e009de7a96885b50dc009528574ea3408da⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103673,0xabc5bf126a423e300a71e59442c264b200ab1274543c4633000a54ea5a96acf3b700a922e65222a3d7800a33d9dc09bd0a1b00a7013fc5b70ddc8009fc2ebf3972a19c00a32d992b25ed702009b1496bb612be3b009b1533fd0d9ae82009113032b58dad30⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104392,0x9f671140cbfd2fa009f71d3cd67cab8b009f79020cd077620009bac2484a95a23c009be9a4a02c76e8d009d06348c2871315009504ae53c2dd0da009721b3271e38b2f0097718aa7d4d8d4400a918babe7ff766800a36155b6015199d00a75065b91e3e6c800a198129af5da3fc00a55f0a3f0bc9e8e009f7dc3652f339db00a32e248dd9c388d009d11214db8f5000009f5184ac6e758550097a42e50f8ab66d00972bd87269e6627008d96b7ca9750eef⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104676,0x9bbc2a3a0c44ff4009bc85c76e7139010000000000000000000991ad19279bbfba009940194e42f0e65000000000000000000091b5ced6e5ab61e00939c7715141166800a5525d30e129a1e009fa963f05492efa00a3953fd9164fa52009debd502c7df4a300a1a9b4e37c19022009bd0b994e8de81f009f78acdedf4bdf9009958830391824de009bcc9a9da47fd06009516dbf890831bb00939de15acdc00b4008b0ccbcc78f3f72⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104120,0x9911580b7daaaac0000000000000000000000000000000000009572c057f824a750000000000000000000000000000000000008f327d29cdac27800a18ffd548594820009bf72e9c9d0391b009fe190d76573166009b24d2a654de30f009dfe3707dea2f6400991715a1ac0e1ea009bc89d8ca67c53e00959b7f44bdb2dad009917758da60f29400911d8ac8c6dd4e3008f61dc613fcb18d0081fb20a65ea4e29⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103997,0x9dcd680aa2c08ae00992207a410f4353009d157205117eead009750c0270b96916009b238ab12cdd5c300953bb49fc58b4dd0097fb2c9740a95440091b1091668bd495009518927b4934558008b7cdb3f498698c0087685060d2705d0007b4bc0e1c55828e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105269,0x912cc8c091e313300913b6189e18cac3009143a551b4b3f74008d20105080b5c65008d69d59355509cf008d8e2724c4b90ff0081edbee1c4fdcd5008722a17b1d5c8d400878ccc628bcd6ba009b04a62d6f4be4c009545fe8b1885b0e009933bcbd24c0a19009371b81f7e44a400097374a56cc8373300914946f818340fd0093f6c8d1ce3238e008da518e634de5d7008fd1c88f03033110087cb9060f3b7c4d007f350ebc76eeed000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107227,0x8d34b901cd6017a008d421d169344abb000000000000000000089293741141c6d2008972d8008310e4e00000000000000000007d73e8ff2240c4300832bb07b946d2560097166d07e0d2d3900915988c46082cc9009542356a6910cb3008f7f527ac7935fc00933e50f6a8929fb008d4b01a386614bd008ffbffd295cce340089a04432573bb0c008bf864b743f48050083da5d04a7201c50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108505,0x893e6df4657a5be000000000000000000000000000000000000854b911c2dc89cf000000000000000000000000000000000000797f808af9adef700931dd9de9998a2c008d60f79e3f10710009146f6b6a95946d008b82e1ce910ee8d008f3f34226a0a5b50089493d9fe5fd9d5008bf97d403805bc80085909a0b50d27990087f7d5da2474aa5007f66459367ac3040000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109507,0x8f1e1b4179284c600895fe529a679326008d439f908e8c16f00877ca703b784c46008b35e28304ab3af00853a8029993c16c0087d61de130c0e50008153da4e217740600839b288ea6337c80075ca77cd99449880000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4818699592471534207692080141982696946991078243996847084204383349

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
