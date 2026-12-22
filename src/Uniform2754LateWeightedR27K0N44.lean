import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,27⟩
def factors := Factors.ofNum 5022 8796 5623

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d514408c1531c0700d514408c1531c0700d514408c1531c0700d714408c1531c0700d714408c1531c0700d714408c1531c0700d914408c1531c0700d914408c1531c0700d914408c1531c0700d15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨337,65538,0xd5c72c0fd5064f200d5c7ea73497268c0000000000000000000d725f18068c451000d728858c6dbb0a20000000000000000000d7439273af0565f00d75762492bcba9000d9093a940a6452800d501c9a10e83c3400d962029c7b020c400d55836a24901d9b00d9d7de14f87cbb100d5c86c2926a88be00db3961ee74d95fe00d72a28640358de300db97591f57bd05800d763824a57e539200dba9abfda75e30800d1461bef416b2ba0000000000000000000d7e3779ff41dd2200d7e4440cfdbf6420000000000000000000d9380539fd2833600d93ac9f064fc9d60000000000000000000d95685611489dc900d96bcb296ee33dd00d736b360a5f1a4e00d711fa359c46ab600d79eaaddd1cd0ff00d76dbd758a4828800d9143cfc0c9404000d7e4cf5323a4e5300d96e6a059f56d3800d93c8ba99fc274800d9d90a09abe80c400d978d006b11d30700d9ccefb2bc01d2500d32894ef6d6c2db⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨439,65538,0xd7216a1b1de4d72000000000000000000000000000000000000d5fdb1aba6778b1000000000000000000000000000000000000d3c4070cbaadbc700db225bf82be98fd00d70acf96b2421e900db3ac4ff0ec24d200d71f43402c4fbfc00db4739af74d1b1300d7225909891248100db39b0c2cde0d9d00d7030c5a5eee16400d9dcfa1b354de4c00d50bb0425ade50a00d56c5cf2301498e00cd679edb810da4d000000000000000000000000000000000000d9335f77d91c489000000000000000000000000000000000000d90e605882dbec1000000000000000000000000000000000000d5db46b0f299c4900d9584548cafe29d00d91b92d10cf84dd00d975beda89f45d300d9313c6f386ceb700d9852ef428053fc00d93460041870b3300d97612e81e7761d00d912e329745b02700d91c0705d3ca52e00d71a62b0d325b1400d39ba5a92d5706300cf7128ed659ea8b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨423,69431,0xd96058502f3720600d9124aff1baebdf00d9447eb33f82fe600d7ef73990e2b12800d914d4b075e8a5200d78e915af56060f00d7a0978f1f291a000d7070e42032816000d5cc97e5c2cbcb600d370ad8c1cd37b400cfb9e8f6109d4a600cb03f0bf5100aaa⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨335,77095,0xd560357821b17fa00d56742bf956488b00d56be467704658000d34ca6e66341a0b00d371d983827749a00d3870b5e7e3ba2456cbc0520e4d242c900cf3fd3480736e5300cfb1f3c1f6003e400db8a4fee11b612800d74bd9dcd5b5dc700db434a2ced0e55400d709e9cfd8b34ee00d9e099960186fba00d56f0c2eeeee60300d932d1deb00374700d3947e6c21cbb7b00d713abcca70d2a400cff7cc7bfbe6eff00cf39f382809a56200c5cce8c2f4e733800d56095d7e947e3600d567a31f5cfaec600d56c44c737dcbba00d34d20518ec0c0100d37252eeadf669100d38784c9a9bac1a56cbc5a692b5dbb4d00cf40a742ce2719900cfb2c7bcbcf072a00d9dba1eb36e66f300d74c28bda4afecc00d9879e1b34f14ae00d70a2a801d2421000d9241ec2778636f00d56f6c8eb684c3e00d7771f0ae9104d600d394f7d74d4ad7200d55358ad77c7e8b00cff8a076c2d724500cd6d000b6d6ec6b00c5d092f2d79dc20⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨500,82496,0xd315e874233d41900d31b5355dff9ec00000000000000000000cfe9f1082d9290b00d10eb647c8671af0000000000000000000c964cca94124ab800cb96b4f730f0ed500d974133c258d6cc00d5314143988e07d00d91c7c1ce84a13000d3c6c211aac284800d786f36518f0add00d31f135357939e000d5cc3a371f12aa500d11fba675bde13c00d37bcbf06ca83ec00cd29e1bab1c5db300cb4e6ba30a2cec400c31276a83d9e8df0000000000000000000d3166e5c1ae843700d31bda5b1be0e690000000000000000000cfeac954339d70b00d10f274bc55c7270000000000000000000c961f2fa7fadaf300cb96aa6bc86189500d7c2ecf3891a58500d531d555cc5ed1500d75a6378265e83200d3c79dad1855cdd00d5dd9d960b3a48f00d31f9b1aed2033d00d51aa5d680b6f1600d1202e81ffb5d0300d1d53fc94ef658300cd29f06fe09062500c9a00789a56ec9b00c1fbd61faa7091d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨537,86031,0xcf90c4558c168e6000000000000000000000000000000000000cd556ce9c7332ec000000000000000000000000000000000000c72aab0c67c9f8b00d72b5366f812d1800d1e330e87a9ec5700d5b5fb0157792ce00d1577459d206e4b00d51d5496314dd6300cf974c2287184a800d33a76760d871dc00cd745e6af4fc3fc00cfd3d071fa4d0a100c926f225105f8fc00c7891f51b71151000bf109d2913b39ac000000000000000000000000000000000000cf918b17a3780bd000000000000000000000000000000000000cd559b87fc36bce000000000000000000000000000000000000c724fd24cdb455200d56bd37a39d438100d1e47017c3c802c00d50b8784294658e00d15845c6a7df5d300d35dd0e1fabadbe00cf98157203eeda800d183ddd61a1333700cd74960830a022300cf22a823b0c659800c924c0ad484ca3100c5ec68ec865795700bded93bcb5701f6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨577,88891,0xd3076d919a6348300cf5974e297dbf1000d175d136938a62f00cdd77ba9531157400cfd15f15f8244c900cd064c5ac6416ab00cde02ccea0f7ab300c9aaea36016841d00cb3af9c6183dd4d00c3d0f6df43bbfdb00c1fc5052e97b87800b99b925814240f3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨459,91832,0xc91e192cdf55b4400c927614a74e1e0f00c92d79db07a366000c55a9cd33deae1700c596fb23e26293300c5b960cc4b6c72356bd57a89f3e4c74a00bfa713b971f65d600c11b8149702dc0600d11d4f576a0603900cbc0a32cb607d2600cf837985d89326c00cb2548e4637e38800cdc667252be15a600c931a10ed1e763c00cbac7d0f547522600c5cf348d808826100c7dcb04452094a100c1478c937b1825400bf66d5a46b26f0300b711511734132fc00c920996b35e807200c929e188cb7433c00c92ffa195e35b8c00c55f1173d98c25000c59b6fc47e03d6d00c5bdd56ce70db5e56bd6f73010a1c8d800bfaf144fe23822b00c11f8194a84ea3000cffe9fb740c1a5500cbc3dee4fd264ff00cf5cf83f8b3a76300cb277225ae3eb6800cd9b763b8461d0400c934214d2879b6800cb8843bd44208c500c5d3a92e1c2969b00c7c01df1fa406da00c14b8cdeb33907f00bf4d2b4ce9343ad00b71bbafbfe05516⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨509,94165,0xc547f528c98e51500c5521d514bea14e0000000000000000000c19c03bc7bbe3a800c1e012adce9c87f0000000000000000000bb0f446bad4f48600bd170dfd656bbff00cd574aa3ad8a68400c90b2159e8d45bb00cbc6bd8239cd99700c754536677c408000cb0435ce664eb4500c5593094e5df3e100c7e88f272e3dd0c00c306bc84222a02800c52999c346d8c0b00bd902132cecdabe00bbcc0c03ebac0f700b3521c1e676f07f0000000000000000000c555a0f73c7f43c00c55fd7edf9987730000000000000000000c1b401f878cceb200c1f86c5b9fd2fea0000000000000000056bb4f7504123ed5800bd30ad3126602ad00d10e1fcb2add98700c9147220f619edf00cf65d1be285bb7a00c7608b3dfb7ddc600cd99802d31411c100c566f547d59614200cb806e246472c3d00c313065e8f9e4f600c7d457db301e5c400bdaa817d3c3749900bf69feb455c133600b3815f72681adfc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1122,95128,0xc17fabda0e8737a000000000000000000000000000000000000bf073a3cd8b58d3000000000000000000000000000000000000b7bd453b4c3964000c98c49d50e5ca3a00c5330f4e4c7006900c90444fb1cda82b00c3844b9ea1b5fdd00c7289275c6d661000c188df7b30d1ced00c51814e1df18ecc00bf2a23933bf98f000c15dc5b1f22cad700b99a059ef7a21ad00b90a00cd50fce5e00af55e79b58f956c000000000000000000000000000000000000c19edac5c68ee8c000000000000000000000000000000000000bf24a3c072a0cac000000000000000000000000000000000000b92a32a75b7451800cd37d358957d04b00c5476a15b55390100cb99980eaf0860a00c39f8609a11dca600c9d2b97d194a9ff00c1a84b6c2027f7200c7b8c5dcf5f859900bf484a274362db500c513393f34ff07d00b9e454d7adb301f00bba29e031cd3fe400afe87ea18ac9ca3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1232,95449,0xc9638aabd8e812b00c18286210e6e5c000c7d157cd88387b500bfeab4e5a47222e00c707941d7f8ea1300bdf4ab12aff17f200c3ea1362a83a32b00bb79e0b9769282500c122c2071b27a7500b5f14052ada835700b7aa1bbcb20f16100abf5a2deaa49b52⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨688,111086,0xbbc22eaf907889900bbd2825c4e08af500bbdd3b738f3c16c00b7dea395baf496d00b9177b74ccece2300b92e5dceda6d0eb56b101ed1dd67128a00b318489422713b200b376a5995d9f01500c5a50fa8490ec6400c105a08f5bd8c6200c3d9c3236f0cac300bf1ac01de19852400c1cac97895a162400bbe489a9d51406600bf6cb43c2e2b88c00b93ce34ed7e240e00bb718a1c562b49d00b3b065e58a2f0f600b31c7b6492adddf00a94e2443724bd5a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,109087,0xb7fb159fdc6211f00b905dc98ea8c5dc0000000000000000000b521c35e1f57e5c00b54fbdb7d35a1a20000000000000000000ad6d3b9026292ef00af67fca1e7c8a5700c1be41c305febf400bd12e2c797b7ba100bfff7301056574c00bb2f2285503441600bdfc404602d0c3500b90baa9adc396f300bba60d48986c1a800b56e6391995c6a900b7d76703fe117e800b103a53837f08e500af491970482563200a572d83052fce81⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,107757,0xb52a6a60b94bea7000000000000000000000000000000000000b1741744153df34000000000000000000000000000000000000ab1c43ee897d91200bdec2dac0cebe6600b92eb99aeaf47a800bd1ded90bf0124400b7530c9bbe3d2f000bb2174ad7a7a53f00b531b704ddf5ee300b7ea9207880d60300b1a3d785610ea2100b515dbfbdfad88500ad036816651e2d100ab74ba3f292ba8c00a179188937e2bea⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨368,107272,0xbb191f58c3442ad00b557f92a4145a6300b947b5767743d5e00b382444136d38ae00b74b7d17bbad69700b15a7130d7452ce00b513faa72485f7600adc2f84b06c9f8600b124c1b0874c03600a7b8fa2d6f9890b00a776df3d20c3147009d4edca28826f53⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,108188,0xad623cd01bf75ef00ad6e7f2c7bf9f5a00ad768c5c01c24d500a9710637993489100a9b0cb52c1e454700a9d521256055a7a56a14e19cc2eaf27d00a390d5dd4e6f0bd00a50cabe8be5891c00b744d52821f636700b1889999581f43f00b576212f47b9dc000afb244faf734bdd00b3722ddc4bb8d9c00ad7c08a1a17c75100b127f6c719f007500a9ec2fbfc8c64cf00ad1f9e5271e99fb00a536718435e399400a388e95ac1553710099bee66a2dd21ef⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,109140,0xa98fc71f2cf2a5500a99ca5736d3fbff0000000000000000000a5b84dfa429513c00a70036e2eb7120800000000000000000009f06f0e63b3cbbf00a106e4b6d9bc5af00b36e8ab6918018a00adb65f6f5b04ba700b1a318aaac7ade700abe1d5ade040b6f00af9de9b0bde401100a9a59e6a1db7c4c00ad517182445c1e400a7184443793b28500a969aadfe5ed57400a179aee21006199009fecba33a03948100970fe613936b880⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,109259,0xa5d3437c0d74a1e000000000000000000000000000000000000a319cac6f1d217d0000000000000000000000000000000000009ba79695b2d980800af9e0d9ef17d3aa00a9ec029ec107ac500add9d1a7c2983e900a90f1394cb1be2500abd6d88129f4dc000a5deac8985ccd3900a9853288f27de7a00a33ee1f8e3e000f00a5ab389c0e38b6b009d80dbdf9c12029009d231224d2c679c00931ea414d628676⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109319,0xabd99a2e3c331e200a71785ba2ba4dac00ab0eb568ea4eac400a533a0f268b0e5300a90c187960b4c1d00a30dcebf2c5e07a00a5b462eb1936aea009f56ea567c2b87800a1c5c9dc54b45aa00994d51370a275bd0099254d97b52bf2b008de3b7960aed794⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110015,0x9f0cb49681bf354009f15d8837817c04009f1bf20ff1d3309009b1275c83c994ad009b413acea513ae4009b5bab67daaaf59009159824490c0a340095166bd390028d9009576a37a487c07c00a907508d0bd920200a33580edca5e42800a7299f3399ef58e00a14fbb07c16b02800a520be70d01ed91009f1ffc2b340742a00a1c3cffe5e88131009b6c49240741cf5009dab7be3555ea180095b3a9fd40b720a009354e57d45b331800857d68c351b904d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110711,0x9b19c6ca1b315cb009b23532c236bdb700000000000000000009724c3e7195dc6a009759912f4f2384200000000000000000008d196a28be523ee00911b6dc426504da00a51415bd2a4b6d1009f433dda00a7a0500a3363c98b2ccc07009d5ccd3cd41a69400a12c23bb0d9de14009b29e4555f2136c009ddbbf3ed0e8b4100977c3f5261597b00099e092c9592c2100091bdabca5babd92008b223c435b71604007d6ea81f6b1e12f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110895,0x972bc2f677a4ab900000000000000000000000000000000000093471ea1b841d4800000000000000000000000000000000000089175f53454b00f00a11ecdf3e6327e4009b4f89b06401a12009f41cef7ecbd1d1009969a1d77c973a0009d36ef2376f892e009733c5f9db012990099eadb5bc4f772000937ba9c0ffa96db0095e40ba12709613008d4a3738fb82b7900816872aa57c7d0a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111459,0x9d2740759efd207009758acd6c2ca25f009b48af9c76f864300956fa4ac0be491e009937de7c7ba1b8500932fcff7f7c7d3f0095d57f305dbf32c008f4d1a8b64c25db00918d502a1c673dd008544ae798a4e5830000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113545,0x8de435268cb0d12008f0026971fd31f8008f081aaa6be3997008945f7e18df05dc0089b77614ee3c7880089ef56026f2d106007b9130a85e25818007fea985e467b55800814fce4d4ef482d00992568e081fa2cd009353d06878d217600973e3e715e859a200915ea5252eb727600951e6d34e6c2977008f0d8601943193800918296f0dd41d5e008b0951455f262c7008bc6f6632a6ee160081855053bb7fc0f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116560,0x899aed1d09b549d0089b23a3e59234b7000000000000000000083eeb8a6245803000855ed562c26dd480000000000000000000772e31809d2aa9c007bf9e2ed2f490e600950ef2d4c7dc36f008f364074ef9f47700931d4c1ab8d72fd008d357001b60bcda008fed411a99f8dc20089c1a8adede2f26008d404fcdeb53caa00859e85d7f8c0a3a0087944868578dbea007d9172bd8e8e0b30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119093,0x855a458daf074750000000000000000000000000000000000007fbf21a40bdcbbf00000000000000000000000000000000000073379cc3b06b78d008fd64c25c72c55e008b0ab9a6fb8e870008de3fc1d51b86260089035a860063b8f008b96ae3e95cc2fd00856ad69ca266e1c008901c3564a3533100813795f78dbfaaf0083595f63cbceab900792e63475ba427e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121115,0x8b85a80ae0c8e490085b6af3bd80281b0089898e335b67ef20083a1815770dd38b008741ec43fc01c81008118a6f92ef1b1e008387b862551ee3d007b9a7091ab8f44f007dfc7f5e8063690006f7486822b4a79b0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16257600455188440599727131455815969753369367801918400308974893968

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
