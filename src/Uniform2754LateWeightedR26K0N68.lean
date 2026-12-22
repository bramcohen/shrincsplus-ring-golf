import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,68,26⟩
def factors := Factors.ofNum 4261 5115 4417

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨45,65538,0xd5d573b41b8ac04000000000000000000000000000000000000d73202a6a9c7c00000000000000000000000000000000000000d765f95aa75fbf600d910f6c9735633b00d5094142b49e7b000d96c5a37b3a957a00d562350d47a770f00d9e5dd736baefe900d5d5f569f8c0e3700db432cd49db67cd00d733a57e3f6594200dba654c5a81555b00d772195bd3794f800dbc58fc39c85b0800d310b08c50885a2000000000000000000000000000000000000d72044660fc98c5000000000000000000000000000000000000d7779171e05f846000000000000000000000000000000000000d7b622da7d1e65d00d573e4b177939d800d545f3cf89b45b700d5f05c08942b2fc00d5b32874114e0f000d74aceb2ff1b36b00d720956375a0d1e00d7b77d9968c252700d7799c7c78060c300d91d48e7c989bcc00d7c54711f3e091f00d91f09c9c0eac3400d324625dab6b290⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨135,65538,0xd79ef5ff7212d0900d756507e9eb26cc00d7c3fac45b3e2d200d771fa343fa23d900d7d9c507d5e595500d778ef06595395a00d7ce1092cfd00bf00d756d8e55abd67500d76ea3c3e06db3b00d5833a2d016140100d39ad3491ba7c9500cfc1a6c891172a2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68833,0xd5f94113f13f36100d5ffec5dfea9a9200d70226d53d09ed000d537c600be84d6500d55003895c6e07800d55dd35d6faa77500cf9f984778495ab00d1aca6d91ae98a500d31242a5e162a6600db8abc621bf040900d759c41f9cce15700db6e1962608491400d73bf940b9bba1100db3c6e7e6fd348d00d703a4ccb487ab700d9e78c0f055de4e00d56697132d53fbe00d9205e7fc0fc96000d336f0d426aee3900d3b010f7dbd08a600c9c82a89f3223a200d5f5b708cae373f00d5fc6252d84de6e00d70061cfa9dc0be00d535117c44b4a9700d54d4f04e29ddaa00d55b1ed8f5da4a600cf92beef77ee31100d1a63a2d1abbf5700d30f0c4fe14bdbf00d912bfca45dac8d00d7578e27ab1fd4100d7ff1a99fbe04ee00d739ecc1f15d9ab00d7baee3b382797e00d701dfc72159ca600d756750db315c3000d563e28eb383cf000d5954c1b244d8ce00d333ba7e269819300d118951ae21c67900c9ab1230e3c29fd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,75890,0xd5009554a4c742000d50423eeb2ad1200000000000000000000d313d895793f7f500d3286db9d9883eb0000000000000000000cd323d5dd79ae2b00cf20e5f7812592e00db070f4a772fde100d5bd41ddb70d50800d9b8464c7b0f79d00d56d446baa5689100d9520f79028682700d5069777ab0371d00d7c77e22339584400d335ef0bee3732f00d5c24d3b5013f8900cf8cec5ea16836800cf316f01f5859db00c71438e6549ccab0000000000000000000d3f8eca2fb51df200d3ffff5d35bf2080000000000000000000d30df30d60d34e200d3226c6f437cc6e0000000000000000000cd1959a3bf37fc600cf1376cf55b1f0c00d770a17b34fb56500d5b739df1e1572c00d735a102afafe8800d568141b57abf6200d5dcd1c6bbda05500d5026fa600612c300d54290f1f93faac00d32fdc23d1fb2f800d33fab46212a04200cf7ee231ee2ce3c00cba23f557c777ba00c5b8706280cf2aa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨495,81030,0xd1b4f33374edb82000000000000000000000000000000000000cfab37869dd6859000000000000000000000000000000000000cb042db0a4e3c7700d90d72577bbfe0c00d3bd3912b4a4cdf00d7a4e4ddaea204e00d35368fe6b1decc00d72918f48a337a200d1ba67cb775fd2400d568567511b499600cfc806ff6eb66cd00d3311c7cfeef82800cbba3d14e933a9300cb788ee861cf19000c31c265bfe22d8f000000000000000000000000000000000000d1a7fa277dcc34c000000000000000000000000000000000000cf99bba1db23844000000000000000000000000000000000000c9c86e9564c9c0300d57b460e507cbb600d3b2eb5900933e900d5298694ce510c700d34add1999d6ae300d3a568c412c4e0c00d1ad5c0bb30f56300d300ea95b39258b00cfb62a61172b4b400cfb53253508e0af00cb96d055a49892200c9046fdb93b4ed000c1bf0cf338a54f4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨411,85233,0xd34699183d64a2400d16914fd1efa3f100d1e6015831f9b5500d1029398a19458b00d141725dd718c9600cf3377bd4f1978a00cf6626abb31dd0f00cd126a7cc14756400cd0886882c5976200c76f290ab2537e700c5311b80235daf800bd89cd2a85d2ca5⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨281,88999,0xcb7344f98a498f300cb7e2645df349b300cb854b93bd7257500c7f1137379288ba00c91f5794bd19a1f00c93573c19f3808786c1358998e6f1b2300c360d19cbe7768b00c3d279d2edeb36e00d34ae426fbb72da00cf076b182672f4900d1d117709dafe8000cd65a8ae2b024cc00d11d6809c09f7a800cb8a29deaa95e5b00cf1e172c7fc325a00c9437b80297186400cb63d42ce03b66d00c50c04794c21bb400c3584680091518a00bb28ac3796856ff00cb74300b188078b00cb7f11576d6b84c00cb8636a54ba940d00c7f2d09cc61345700c9203629638efef00c936525645ad65786c13b063a61f459400c362a3ec6bc17df00c3d44c229b354c100d1a62aa933cde8200cf07f9300677aea00d12a768dbea7aec00cd666c09ceb6e2f00cf7025075acba8200cb8b14f038cccf400cd74a49e7418a4300c9445a14cfe6e3200c9d96362f046b1500c50ceda122c6c5e00c1c5cec6fffc05000bb2b8ce136afec5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨389,91726,0xc7d05345c3c9b1a00c7dd0fbd975f43f0000000000000000000c5430602b2142f100c570d58b29965120000000000000000000bf0de5ebd35aaf100bff395c8edb952900cfb71ce21ef14f300cb59545741af29600cf2b9863e72b7d500c9c6c72cc27e0f300cd65496bd62b82d00c7e5ebb8d8ae4ab00cb630a45d386fb800c58f537a2d8d57600c7dbf4106b87c1300c15b2a65c796f1100bff066976f47b9b00b79a737dbd6cad60000000000000000000c7d23f44ab34d9400c7df012c18c7cf30000000000000000000c544472cd1af1c000c572288d73b34e50000000000000000000bf0a6cd279a9b1500bff43239783e7a300cf18b7b5e1ddb0600cb5ac798461439900cd815d651df784a00c9c8a83d4b7039300cbcd8c4a45879a800c7e7e0db70d23fd00c9ce1760cd7fb4a00c590b1cf4305ed200c739593c300d27f00c15ba491be2ba3500bf49ab52b79572200b778e72cff7cc94⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨470,92846,0xc526c1527c3c04e000000000000000000000000000000000000c1bb0f70e7d1c62000000000000000000000000000000000000bbd656d43b18ebc00cd15197a3ea0d3700c7b1ae54b296cab00cb764805a17961200c71af1a9c38391200c9bb8a3da89ff5400c52cf14a7182e0500c7b9ebfdfc10ee400c1ec621fa08260a00c52c8f7b6ab8e9100bd862f1553d6b7400bd3c8f9222fabb100b3dc266005e851a000000000000000000000000000000000000c52e839aa211e6d000000000000000000000000000000000000c1c87cb7f31398c000000000000000000000000000000000000bbeb8d93c64158800cf37915d8b5b24e00c7bc72d25e87e5200cda4d68b14c752000c721ed41b5b5a6700cbf2b637c4119af00c534b88729b36bc00c9f0e470dbe3a9600c1f9ec8d164302e00c751f2746cc759600bd92c47bf95efc700bf63f00df8849b400b3cd90236f674a4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨949,93239,0xcb8300da9bc582000c519816b76ad05200cb042b6943ac43800c36e1168fdde3fb00c93231c6eb24f6800c1836c7bd39c6fc00c72c4e9e0abb09e00bf34725cfa4e7a000c3866fe81edea9300b9b66c675dd7a7600bb97f025e070e2f00b1244c6db0209e4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨596,98673,0xbdf800d6bfdfa8600bf03b7f284c450c00bf08c96ae55886200bb405d6e1af798600bb6f90e768372cb00bb8a75e708791b800b3d36f782bd7e9f00b5d649b67ce031500b731bc6f359bc8d00c73f99aab8af97c00c1b8868d96945bf00c595a4724da37e500c10dbbdb655e26500c3c17f8b23f086a00bf0c3d6015ffb6d00c19d366d6760ebc00bb9b86e02b50fdb00bdf45fe654601d200b75cf063fab644c00b717a461691ea4a00adbbc2c213714f5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨325,99771,0xbb420275d4eece200bb4ac7f26d5774e0000000000000000000b7b3013caaefbe500b7ec2ce0cdd671a0000000000000000000b17af1b8f7434f300b350a08d60f7f2d00c39b5ef664bf67200bf162d45b25c68000c302b20e91d9e5c00bd522a8f6bd7e9500c11e2544fb25f3c00bb50e2ddee4d33600bf0bfa941d7cb5600b909177c973bd5800bb5e4af0dfd092500b3cc99f0682986f00b37f7b838eedb6e00ab14c5ab8ad46a3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,99924,0xb7a837a51ad3c50000000000000000000000000000000000000b5341f508e5fc63000000000000000000000000000000000000af48398404497ec00c1081f996d9d8f900bb62321099e3d0700bf4c4cdccfe224600b9af6212e841e5d00bd714e83e0b396d00b7b0c664b8ccf7600bb5cd17ab8497ff00b553b5ca47fa0d700b7ca1cb9faed13c00b108fc9a75d740a00afe6d9371fd266900a741a4263ed8dee⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨443,100177,0xbd587e739f5197200b7c95542c2b7ed700bbaff739bfd595000b71569bd088225900b9dce31150101d800b51385a98e48f4200b7b9fe16d2c604600b19e651d98c384400b5132fc05b10e1100ad143125f89a4a200ad203eace7e762200a3545755cb29ceb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,101288,0xb141d806468974400b14b97eeca303f200b151ff2c868ddef00ad8efd39a402e1100adc99651dc5897b00adeaf9bd235726f86a717894a6bf473b00a91a3c4c597684700a96fbb93dc1176500b9c38064cb57b9d00b52733aacb05dc900b9173ec54027ac500b3607e1f6fd453300b72de6c3ee3e4fb00b1565bfa5ad71db00b50ec4c7d5f005800af0014cfee1d92e00b13ec2392e3560600a9a40ec652123d500a960c68011d43bc00a10684727f4febc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,102143,0xad9c93216e0fece00ada7bc99e23ed0c0000000000000000000ab106c336af15b900ab33f5fc2e392db0000000000000000000a3dba9c8168e40a00a59ea9f1d628e8800b720831e5423ff800b17532ea2764e6600b5628c69714daed00afbb46e2305abe800b37f2e272d45ca300adaf812d30ac95000b15e7597e6bbef500ab4b95ff43c58a900adbf19a46d4996600a71a2a8750a24ae00a5f2262f3e532ae009d6033d4a103113⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨340,102183,0xab110bee1d3e1c3000000000000000000000000000000000000a785859ecbb2cd0000000000000000000000000000000000000a1a5cf80bb0f95300b372aebe2c2157200addc2007d5bdeae00b1c82f299dbd20d00ad1b9eaeea8e60e00aff01126d61542c00ab16837e4a0b3af00adcad183cb00ce700a7ace54684dd5d700ab2821bf6d91aa800a34d146f1026ce800a34799edbb000960099a49eca5cb47aa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102299,0xafe439a84c5cbd300ab344c3f394779a00af2970a81e6afcc00a96e89215999d8500ad421161be12d4e00a7656b8aa15cf5900ab257ab9de7387900a50949bed60c65f00a76a1ecd7436b80009f673b4d520276f009f8a6b481aba9de0095a9cc84dd0f943⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102922,0xa3955ea63aa2d9300a3a17a66822e98600a3a98f04ba52535009fee537f01a24a100a11b58628e5523100a12fccbebbac8640097e5e6544b66daf009b487322bee08c4009bb025d2ae5bc2a00ad2f392054236f800a780886b182714f00ab707cd264ac42400a5c3115f2aca47300a987a18e239602800a3aee8ec107f79100a7595cad51042d500a13ca78af29939900a38eaa636ff9be6009bf1eaeff64bd61009b231c6dbed0b70008f127dfdaa1b112⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103552,0x9fd73af847d4b2e009fe4fbf3b8feef000000000000000000009d23bffe3350901009d4f41635ed768a000000000000000000093b63885992aab900975b4cd1030447500a9612fdd435e13b00a3be3a625dc243f00a7aac016e43f40000a3045a59a39656000a5c3de6afb8e72b009fee6a568dba60d00a39193316605b4a009d6bc123a435574009fdfcef6a3f433b009907a5e36bae05200937bd678f7b6a05008775eb721532b2e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103871,0x9d1141a0bc0f6ab00000000000000000000000000000000000099597054bf20edc0000000000000000000000000000000000008fbae93a509072e00a59668e9720dcba00a100627b9f7f04000a3e907b08feec29009f29c9244f7ff5800a3010d3a28d4e83009d1782ad485da2b009fc0fcd0609a00200998727325f820d6009bf935b68ce62b4009396dec9cbdefe9008b59e84c8861e5500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104871,0xa1ca63ac1481f1c009d200588900af6300a1100d18d06e6ba009b48d50768b0434009f164b691b573cb0099284be340978ac009bc945d67407b7a00956ceb30ec9609d0097b00277b60edde008d015f2320215940000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107429,0x93f67c5a099935c009508f13add92832009510b2ef72ca8e0008f79b85298a9381008ff60d83fa9ef6d009119a1cfded333b00833e04e5c7a8d48008784e3be7a6b4bc00890a30946bf8a29009deac9c89f49bd800993142b1bd7097f009d1a090169bdb3400974ee532601ba6f009b0f9638c0a72f9009515fbf468bdee100978d0d19d55a87f00912cf79f2e0aaad009309c7f3e05830f0089349adc0f878ad0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110815,0x8fbe24d5e5bf884008fd5a890204432400000000000000000008b33c1c23fab7a9008ba6d62d2e4e8ea00000000000000000007ddf174ac16343c00839102c5e58fa4c0099e077acbf78d52009526e4f47c6a4d900990aaa33792ed67009336ffab2def24c0095ea6df6f32861f008fe53f05cbc1c7700935784136a231ef008bedb2b821ab204008df085c516c3c2f00853e3947db68d8a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113480,0x8b895a1211bdce400000000000000000000000000000000000087270756d5d401900000000000000000000000000000000000079ee060e4e441b00095b5c2e1ed9d3aa009109eb377604c940093da0518fa41a99008f10f9a847609350091a770812b6f869008b9aa1293f2fb87008f2244a31552dc700878aa5a09cfc7c10089bba7881deecea007fdf6634d52b8030000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115393,0x917bfad45e44878008bca415eb356245008f940ae964643ba0089ccea3fa49fa7b008d6005468bdd83400874e844ca5ac4fa0089d0bb216fe68520083184392b4ce89e00855136704ea61600077274c06312bab80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 500451709223043177247193497569090273225500817565511287289507028708

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
