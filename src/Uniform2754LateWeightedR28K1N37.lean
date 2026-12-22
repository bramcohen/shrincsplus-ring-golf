import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,28⟩
def factors := Factors.ofNum 5188 9459 5841

private def p28 : Recipe := ⟨0,65537,0xd17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨395,65538,0xd7b158e6b667ac900d7b2a94b7de847200d7b3863a878214900d7e722227d9496500d7f1a2a8f54889500d7f79e8b85b990300d72aefe1d4fa48800d77fa7b04839ca000d7ada2c5217bcbe00db1c53c371fd6ed00d7125a619377bb300db6db2751016e8400d75f940e617480e00dbcba1ca709e9b300d7b41cbfd2a18da00dd150c444a5b4a100d7fb6a9fd2c3cba00dd2c8827e567a3800d7c9c6c514db6f900dba75fc4eb33dd700d10c633c2bba33f00d7b28fc83ee859c00d7b3e02d0668f4600d7b4bd1c1002c1d00d7e8a1c19f8822800d7f32248173c15900d7f91e2aa7ad1c700d72ca55fe83b64900d7815d2e5b7ae6200d7af584334bce7f00d966c22539573b300d713116d57901c300d9cdcd1e2654bdb00d76085971f4f36600db227dbf5d582ac00d7b553a15b223ad00db5e78428a7682a00d7fcea3ef4b757e00db7a15413755b1d00d7cb7c43281c8bb00d9ed6bce76675c500d1196e30613e1d6⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨542,65538,0xd7ab6f70a6a893400d7ae10dfe2fa1270000000000000000000d74a19980ba6b1300d7559d64c835b790000000000000000000d3474c2f2dda95b00d3f2fd92977587b00dbf2f97244a105100d7c3c9181ed839a00dd00919db87d68800d7cbed9d112b4d400dbf3d4bc104624700d7afdd16e37493800dbb9acc8d08c53c00d75d049827d163e00db2ca59aa7aecff00d5379892ced0d9200d533fb8c551e5fd00cd1bc1d9cea1e0b0000000000000000000d7ae087bf5886d700d7b0abb74c1059a0000000000000000000d74c3f2c8d64e2400d757caa99dfa8f20000000000000000000d34a797d9548c1d00d3f6b1a24e6dde500db3f144ef0c7aaf00d7c64f84c889bb200db48d015e7238ed00d7ce969277ed51e00db40fea84e7418000d7b27927c3800b900db1c8a06aa455ed00d75f36be0565d4600d98320db72acf0a00d5399bd6fc61b9700d379d4c1d2cbc7d00cbcbf96c2d74aa2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨330,71836,0xd5ea36178facce3000000000000000000000000000000000000d52405d532068b3000000000000000000000000000000000000cfea0979976067200dbaf07b028740a900d77469b9d03a3f500db7d3cdd977908a00d7435540d6f6f7500db35ee303cc94bc00d5ee19d37fddec300d9b6eea206556d500d5308d8e805dabd00d7bd3e3ab93d9de00d174b9f0cba05b600d14cc21f32e1f9100c7a6363ec581f8f000000000000000000000000000000000000d5edceeb8088c11000000000000000000000000000000000000d5253a7ddfcdadf000000000000000000000000000000000000cfdb26fbe8f151e00db1634d02c37b0700d777812a0e9506300d9ede359898704e00d745f34fc34ce3200d992d4644fb66e100d5f1b83ff82051000d91ea10f13d53c400d531d2f48197c0600d72372bf82dc13200d16de15f98cf59d00cfa02a4563b716100c77a6929512184b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨435,79133,0xd93aa975c1e0b9f00d596c883f27832000d7f88f008feb1ac00d53c19a0295d96200d76bf4db33a698c00d3a0fd16e7b882300d5bf234150210ed00d1a7d62b61b608000d37354ff0cccf8900cd5d91aaf5d9e2f00cb6c170f06b865e00c345841deebb928⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨469,84798,0xd1127879e3c784b00d119d930dc5842d00d11eb1a509710aa00cd906a67d8eac8200cdcc59496509b6900cdee7f73749413d48c5a2151e036a2b900c928517542e2bfa00c994879e504172500d7a5c906bbfff4200d35661cde6c729300d737d8238479c9700d1eacf0c38e97f600d596b9948ae134200d121fec1eed126100d3b5e4b582af05f00cf0215751e22c4300d12b821f8b2b5cc00c9d6c192340a67b00c7d23beff3441ea00bf6794459ed303a00d1130442617892100d11a64f95a0950300d11f3d6d872218200cd918e609df788b00cdcd7d422a1677300cdefa36c39a0d4848c5aacb55bae003400c929b8e0db4b3ae00c995ef09e8a9ed900d71361b53d8cf9c00d356f346e73abe000d5996fa1cb9231300d1eba591ba8abf400d50c3dc9d049bd900d1228a8a6c8233700d3234b7d9668cbf00cf02a77180a924700cf9542e2e73a23900c9d828fdcc72e2f00c735bac40778f5e00bf6b9a2227099f6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨561,88833,0xcd629e3beb1fe2a00cd6bc79e4ebb0480000000000000000000cb012e1f110546300cb25388ae48c08c0000000000000000000c33bee2604a64ed00c5723ea30f304d200d5311f71f72fdab00cfe651c4019208500d3ae58e992b063800cf4bc07cb1e70d300d30ab2061063f4800cd722524de8e0f200d11425e461bb8d000cb3d30722ce38fc00cd7fee0c8d002b700c71219131023fe700c510f62dfef2b1c00bb911fe5b80c9df0000000000000000000cd63fc1db6dee5b00cd6d28bb9dfc6db0000000000000000000cb025aa355d33eb00cb2670c352d39ed0000000000000000000c33fd30ce9cd8cc00c5744b852a5831a00d38fbb7a0ed342300cfe800bba9952b700d31b8290651a50600cf4ceddaec227cd00d160d583102b12500cd738875f55fe2800cf6fe8dec773ee500cb3e7017dcf446a00cd02672cde5023c00c71341649f13f0300c36fe76546474d700bb904855e832bd3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨604,91066,0xc9bfc7794fc1f57000000000000000000000000000000000000c74f4ebd8b9ac32000000000000000000000000000000000000bffe4c64dd5afae00d1920b9e51b931800cd3d30ea2e6f96800d114a2a8137e05200cba5f1d72720fe800cf4df20c8454b3f00c9c9016c8f598dc00cd50a2bc4bec5ba00c776443d141318400c9c191af2c4ce7100c30637f306bb56c00c13182a693287d000b788a582490ce83000000000000000000000000000000000000c9c23a7bbe0d878000000000000000000000000000000000000c751412a5375704000000000000000000000000000000000000c1015e1f946dbec00d107d120e8f0eca00cd3eda9a8cf858900cf6d268728546a200cba82e105de540600cdba81f9d69e85b00c9cb7b3adfedbe000cbc1113fa6f939d00c7784e5abf8f50300c92ed4a1a24fd9d00c30791ce20deb4a00bf9ebd853aee51300b77c4b8c9b1ac7c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨649,92604,0xcd49fdfeb1922b400c98c48c2dda5b6900cbc056bbe9c550200c9020dd0df43ecc00cb0869b654592d900c70d85dd36f560900c9005cbe57c56c100c394d040783acc500c5383b69084542800bd8f88c073910f700bb9c8e46fc71e3300b32759e62753044⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨471,94504,0xc3124868ba2063d00c31bd1f8b486d6200c322158515ce80900bf3922a1cf8863400bf7260e0626131500bf92feaa40d63aa48b713f5e762f4e1f00b95fb600c4a9e5000b9db63bbe5a8e7400cb2cbe91887229c00c5d358f94c4770c00c98c1d7b89553b700c5278634c89366c00c7bf2364d4b866300c3265a01b1f2e9700c593395b9ee586e00bfa7b124367752d00c1a60e1e3388c2c00bb138a7d08f64d200b912b837e85795000af8b8689c5a623400c3177966fa53a6400c32102f6f4ba18800c32746835601c3000bf41fc5f128ce5700bf7b3a9da565b3900bf9bd86783dabcd48b7418c14e78bbde00b96e6c62f32ea2200b9ea1a1e142da4600cd6cce89788abb300c5da7d391c20ac900cbe07e2341ee2b400c52c2ad46a45a9600cb0f3133739426d00c32b8afff2262bd00c7e91dab6b165b600bfb08ae1797bd5100c3fff5501272fca00bb1ae5ae2038abb00bb4d3d05910d7d100afad24ba2a8e409⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨828,96104,0xbf2be1503be6b2600bf35dc7dcc591d70000000000000000000bb6465512c996ea00bba3af79df51b800000000000000000000b39cbd262b9a02400b5c1ba14eb2363000c750bf992a9940800c303d1d894563a500c5b45e5e772416900c14327d4b25b41c00c3e58de442e636800bf3cd234efcb30900c1b876d6c9f9fda00bbcdf1d7a88690b00bdfdb299e38004500b747c91f512f8af00b5479e321d86fbe00abd3ca6e4eeb46f0000000000000000000bf382e47a72aa8700bf424830d4e63460000000000000000000bb79e0cd5fbc77100bbb9e09b4bccebd0000000000000000000b50b030721b272b00b5f12816863cad300c9987ae942f435700c30c491f910b94400c908a90c433a7f500c14e4c515b1d13600c7267de2e52328100bf4952d81f8301b00c50b24f39d5803100bbe4963d1762be100c13522869d9ef0b00b760e31fbe66e7300b78d679cba6124d00ad246284ccfe8ff⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨931,96633,0xbb50c264c209e95000000000000000000000000000000000000b7b81b34f108a79000000000000000000000000000000000000b14a0e54a992e6100c36fee368a368d900bf1b3815d996ab400c1dafd7e3bb7d1500bd5f5b068f2bd2900c10875d0cd2178500bb5972e95210ba700bde50892ff7b54800b7f7ad10ff5c38400bb219e58ab28fca00b341c4394f27a7c00b1742c7e3ec64a100a7ccb5e93388201000000000000000000000000000000000000bb67b2099398301000000000000000000000000000000000000b7e21ff4f4268c0000000000000000000000000000000000000b1b32db1de115a600c5be4dec98577c400bf2a6b2d61916bf00c52015a6c3b028700bd73aa286c0ef0c00c340cb296f5381600bb70a0600c2a19300c1262d0747bb88f00b911a600b4681a500bd5f4f9b7e5e8f900b37496fcb89db7900b3c37398831577100a937a1b17d5dbc1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1103,96726,0xc1e5be3af8cb95300bb4ce8c4bdd215d00c13928a723562bc00b99f423690db25a00bf5b8684a47dcb200b79b7a66f181d2500bd3a35d7847aa9900b52783f41e3bfa200b9643191b672c3100af57815d98e67ac00afbb228287fb98d00a5207913a0626cd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨632,115300,0xb57e11b0f1b8f2e00b58cdccf74671e900b5969414f936d0000b17386e6801e77c00b1b690ee7081ba900b1dcc39f5e9695648a9391e0f9cd474600ab7d2dc299eb4a200ad01ee5cbfb905700bf9bb6c99ce3eaf00b9ed4fca8848dff00bdbd2a9df249b0e00b7fed6ba9dcf7d700bb9a6b647fa5fb800b59d32a4b4a886600b932ba41ed0aec900b1f500d44bcfc4600b51a050e7285dff00ad2b2511a330df500ab521d08d4d580c00a161dff8438f3da⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,112805,0xb1958973aaac53400b1a4040989733130000000000000000000ada835f7bcbd7b500adf2b76b2cfee330000000000000000000a5b41adffc8407300a7d88536c3308b200bb96f9412eae11200b5e4f052f10bfe300b9c1d4f1322177700b50119fdab781c700b7ab1d9286d71f400b1ae20bbbcc47d000b54f08dd2fc616100af1239daf9784c300b157fd566c0f0a600a95c2b07df41c8000a776b9f2f479a8f009d8d57621bcccbb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,111224,0xadc433582e30192000000000000000000000000000000000000ab04b989b822f43000000000000000000000000000000000000a34dc3ab245d19f00b7a58ab9dd11ad900b1f5d2b72f81b0a00b5d94ca296283ab00b10ed36668516db00b3cb29ab2148fb600add0576421dedf700b1715696aa8512e00ab2a42c8d3ad48c00ad852561a69bf1200a54afd5b38b451c00a3a08a35ed45c32009979cbe744abfbd⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,110538,0xb3c61297941713300af0cf1bc90367fa00b3003ed65f40c4f00ad23b4c1384e30b00aff2267d64aa27600a9f305e3fc2eafe00ad8ad4849ca88d100a72f6eb2e59d29700a985dada62381a7009ffa2ed55eed6fd009f94919a1a9db180095344572f885be5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,111323,0xa5e1218f95d3e2b00a5f2ca203b3da0700a5fe631a8ceb95200a1ce7c8528644df00a3122682c4f477500a32a992fe1990af48995178e8dd4a303009bb93abb8f68a57009d2af60217e56d700afef7c1538d8c6600ab2237b2d9a784600af149a42fff74bb00a9366446ce976fe00ad071bb88fec4b500a70324ec98ad34b00a98f7441ce479d500a33a1cb7f21deec00a56276620454974009d5ae8d704773de009b7c48b8767f34c009191738c0a8c7f1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨261,112286,0xa300ef5532bd46000a309ddbfaefd3f800000000000000000009f03a8a4c753a4e009f32d1ead3caa17000000000000000000095fec4878d39d79009915d9935d0cc2e00ad08e7c120c99df00a732f112a3d3e7900ab259c45b0785ad00a5462bbdd834a0f00a916b22a78cd7a300a31019528a0b81c00a5af7baa6a98e18009f5251bdb2429d000a1a9ffb39e0ac27009997d581a7bd4ca0097cb0ca5fb0a5f8008dd965b35b0148b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨283,112452,0x9f1cbf2fa965b5f0000000000000000000000000000000000009b3d59a0c607660000000000000000000000000000000000000938fb35701bb52a00a91b688df10605d00a346207aa3740e100a73a4469c29c4b900a15b50ed4c3475800a52c1caf4f1c3eb009f2457bb3cbc88100a1d7bdd260813b7009b6c6b4cbe43804009de1412f9cf305c0095895751cc171d400950465cd8b02d070089ca61c7dab8a84⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112522,0xa53302a1b014c46009f5ece59238351700a3541e41b254213009d753536c5eb20a00a143d70f24afc96009b383483460f2bc009df57d20a83ec96009771cb45991eb8d0099e4226be6ea211009131d25c166dba1008fe8f9df6d26e83008562560820b46f1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113236,0x972f75f32275b8000973a0992278584200974118804c4c62f009325dbd61aa354e0093584b5705acc73009374ce7acf423b80089c543f333893f7008d2184bde90706d008d79cc83a43763c00a14a862e4a6b825009b78af6a88e393f009f6ab7b89199fe800998bd026dbdc679009d53617811a4a2f009745c51b624b7fd0099fb4233f6a8e4f009386b9a25b501990095c0a06a975becf008db1ca50e4ed603008bc0331d232c9d30081f3e1ecdf427d1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113616,0x933c5189d3e2f36009347334610c42ab00000000000000000008f3d9f9e3a77a27008f766724ad94dbb000000000000000000085e73c39fdbb2b5008947089318f7a85009d544522d0e155b0097829fe7e48d631009b7440b9a711e3000959577cbc1f4c5c00995d214a1e2694b00934eb04bf6ca28900970b1adcff5c28b008f9bb33b40b888f00930492188e79b990089e20fa7ee471390087582a457da158100790acf192cab53e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113384,0x8f4c5a53707a7560000000000000000000000000000000000008b65b34d42cb95200000000000000000000000000000000000081fda72ccf8bc31009957bd06c16e69a0093866c5716427ee00977926b6efb93f500919b327eb13d3b9009563e76f3eaf8eb008f55698878e8d2d0093130d736b47cb7008b9e561821c3e00008f0da6659b3bff1008583fafd79f8908007daed3acf11198e006fea49ba265a1a9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113408,0x955bfd9cee7bfe2008f8b3338577f18200937cfb1bc6c5191008d9eb050050022e0091642fd950cf8ba008b52452142eb494008f0a4ef9e954c7500877569f77a71be50089cf7b2067eb2a0007f2943e8cb4eb2d0073ee7f2bb63455c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114894,0x87148dc256feb5a00872431a01e3ddad00872d0ca0a7d79bd00818f9c22928e3770083076b26de91147008326bc9aab3a10100756f5039a8a60440079c12b493f646e4007b337343be4ded80091592a3dba42c12008b85ceea19788e2008f729d1df64d13a00898ec7bdfbf24bb008d4c29c36079b3c008733155119f46b40089c65c2e9c3307500833a85a4f2505b500852beaef85247e9007b64709f24b3d290000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117197,0x81eb8568d7eb60b008302ea41f6b86fa00000000000000000007d52472c2bee4bc007dc921c65512f6f00000000000000000007114ad0f004d7f00075cf2b4c0fc3c97008d43788ce011cb900876a2efaf40fa9f008b53bff4acdb400008569662554f5a7b0089280d0e2d8132300830ba1543a0298000858d644bb599780007f092ade886563200811f7064db83ba800776f8cba5a1cedb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,118920,0x7db85b471fe88d8000000000000000000000000000000000000794dba082dc5cb30000000000000000000000000000000000006d1d4cb662d2621008921ffa33b4cde1008342a3d0b34d3e400872c18f6e1ac24400813cde54633ae790085014d5d2252ecc007dcb8d36200db8e008156b43648c237d0079b5b0f3da7b747007d066c9056191a0007314daa1bdd77b30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120161,0x83f8f1040238f1a007f179b7fffaa30d0083024118f3e28aa007d0f007ea000fd8007fb34d8f666bc1100797ec352a4fbee2007d18fd3a1c881f900754201894eec8df007794bfea51dce8a00695511b6869712c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 140538071325305767101332422303782775058571772642783942150083382

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
