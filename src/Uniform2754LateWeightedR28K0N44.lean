import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N44

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,44,28⟩
def factors := Factors.ofNum 5022 8796 5623

private def p28 : Recipe := ⟨0,65537,0xd15950af1a7e30800d114408c1531c0700d35950af1a7e30800d314408c1531c0700d55950af1a7e30800d514408c1531c0700d75950af1a7e30800d714408c1531c0700d95950af1a7e30800d914408c1531c0700db5950af1a7e30800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨290,65538,0xd79b8711f6c5d3c00d79cbfe2a5e622800d79d8d5559d179200d7d32c756cf687200d7dcf08a37893dc00d7e2810d5508ac700d72e9832a6c517800d77d5fdcf3e615800d7a821e2dcb356500db0bf3be3e089d700d702a80be6f846e00db596f20ca598db00d74c53036721b8200dbb3daa71df7d6f00d79e194dc50634600dd088dc6e46134600d7e608ff156840b00dd235df6aee97ad00d7c24cf1831873e00dbadd6a1fa7bf2e00d13da1091a12d7600d79c2f3095eb5bb00d79d6801450baa700d79e3573f8f701100d7d3fc7d28ec2f800d7ddc091f37ee6100d7e3511510fe54d00d72f87f43bc082b00d77e4f9e88e180b00d7a911a471aec1a00d93a5e1132bbc1000d7030b66aa4df9700d99592afa541f5d00d74cd5bd9f2befb00db0016c453310a500d79ec16c642bbc500db3712ce558df0700d7e6d906d15de9000db54ae074dd86df00d7c33cb31813df200d9d27143925f02200d14505e8d820302⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨415,65538,0xd7a307f22266b8f00d7a586d6b0d7e1d0000000000000000000d748a880163412200d753a6765377b6b0000000000000000000d364a018e61eae100d505eea7504e91800dbe21192662e29800d7b500689d8b68100dbf218ca36bd09d00d7bf2bf9bd3938000dbe86d02f3fe47700d7a73b6bf65e10400dbb4057aca621ec00d75ab701f33bb0100db2eeceb508709000d541fff72ba660c00d577cd024d706b900cd7ac827d13b8b80000000000000000000d7a448f6e5d03f800d7a6c8d445364120000000000000000000d74963175dfc88700d7546538fdaa9580000000000000000000d36219741430cf000d504d04192a935300db1e96990f4dc0500d7b65e389d8460a00db28b40801b933a00d7c091f49339d1d00db238f75210e62200d7a87e130f0bbf300db05105ff5627c900d75b7869f058ea300d96a74b3516f4ef00d540f82a8abc16200d3ad13960ac616100cd215dddf8dba30⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨276,71518,0xd5f11a6b146bf6f000000000000000000000000000000000000d52f0622d416c53000000000000000000000000000000000000d11dab571725a3200dbac737df2555ec00d772cf8e5cf7e4100db7d41f71c8098000d7441d38070437c00db38bf2fb38b73400d5f4e657eb3fe4e00d9c17d6680d8a6200d53b546d52bc28e00d7d6ef5b325d68200d19da0faba1f2fb00d1bc610c907b07400c92e889b3db1ce8000000000000000000000000000000000000d5f1037240d86dd000000000000000000000000000000000000d52cb70964a11ef000000000000000000000000000000000000d10b340890612ed00db0112659a0ed2c00d7740c133e59e2d00d9cb15ef869c8c100d744db72d47bb2500d979c6cfef52c0300d5f4d217e2cad0700d910b7294aad49700d5390b921756e1d00d71e3bb35ab536500d18b1662765c63f00d101b223a8b06c200c7fc696f3d86409⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨385,78699,0xd92b3ef9597fedf00d59d4c782f83ef000d7e3ceb83c518a200d5439b2429dbf6d00d7617211d35a22d00d3b0788b6e3baf100d5bb6fe2e710bec00d1c280389c099e800d3813f2ebb9608a00cd9617ef98c250300cbdf8f0c248354a00c3d3f2c8e1dcb93⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨433,84196,0xd127c2e2f9649ad00d12f69ba14822c300d134703cb47d76300cdc22709bcace3100cf00ed95257922a00cf1313a82363b3b56c70cd2922ddae5900c96592cfb632bcd00c9e348587f62c6c00d7b8232d98a08e600d36641d8518c4cf00d748400260941db00d3035886c2ad95100d5b1e030012c83000d137dcba5ad54cf00d3dd8f9ccf10c5300cf1e97e38cdf36800d1570f47ef5b4c400cb181bdb343be0c00c94338c2c79f3c700c102dc589006d9500d12815bddd7b6ea00d12fbc94f89900100d134c31798944a000cdc2d7caca6163c00cf0145f5ac5362f00cf136c08aa3df4156c70f8f2067a2b0e00c9667a808ec2c9f00c9e4300957f2d3d00d70b1610ddc824900d36696e083c812600d5907c1cb04304300d303977f2fe0ed500d509d5ea39f043700d1382f953eec20d00d326f1e30be22ff00cf1ef04413b976e00cfade62be3d45b500cb188fb3a083e7400c7879d5ebd84dfa00c1046877fabe95d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨498,88052,0xcd8d60a56747cb000cd9722d2a86a9b40000000000000000000cb2d25dd987eef700cb54709f8f387920000000000000000000c3aa1dddc5a6ea500c5ce5aed3db6e8700d5491ca4428034d00d1073269e10c71400d3d51fc5fa0e23f00cf6b7544c8733eb00d3275a6bcef957400cd9de99e910209300d139259ae550f5800cb6e8a62931aecd00cdc5c7d4791126800c74fcc3e663dcaa00c582a3d2ad0542c00bd2bbd36b788dba0000000000000000000cd8e17121e806db00cd97db29dfb5f690000000000000000000cb2d99be6b06ec700cb54eb963374ca90000000000000000000c3a5d4e50c0bff500c5ce0605bf493c900d390af7e50f79a000d107b010e6fde2700d31f25500bdd4ad00cf6c1fe216bf99800d16af563ae73e0200cd9ea343f4fd53200cf8356a4595c46e00cb6f09d83365c9f00cd1b26144a6c3c100c74fb7a1277021a00c3e3874935d55e800bd1ac42b00b55ad⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨539,90187,0xcb0441267caf01e000000000000000000000000000000000000c7954ab6b64702c000000000000000000000000000000000000c16028918ab619300d1c19900b1cbd6700cd641b5d4aa0e8a00d138e730b0ec27b00cbdfd9dc07116b200cf7febfee74b05f00cb0952b3f32141500cd8bee36982c48600c7c0d267507287100cb127478d24dc3e00c350cc8141dbc8b00c1bf1e793846dc500b934bec45d3c3db000000000000000000000000000000000000cb04b5c1a1a32c2000000000000000000000000000000000000c7956750d4148ba000000000000000000000000000000000000c159e0471fc75bc00d1122639590c30900cd64fe0ab641af600cf7fb84e8d9d8e800cbe0ee66553489500cdd88ceeb8bb7ff00cb09c920665270000cbea6d7c4a66c8d00c7c0f9fcce9d8b400c956f223cd34b8900c34e7a2fb97ac4e00c1197e4ea35234500b9174032cba8197⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨570,91726,0xcd63a49e544727e00c9cb69a06e9d4e100cbe89ef713e358d00c92ed79dd79f6f400cb24d52203f7d9900c74297514a789f200c92283aa0debf0800c3f4e9774a9697d00c570c3e923504da00bf1142d6bfbc49100bd26e4fbe6026de00b3dea1457ad2a31⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨448,93622,0xc355323adb4b92700c3609c8728b061000c3681bcf4b5246200bf9764dec29bcbc00bfde39e10fe80fe00c1034ae8ff332e456b795b648a37fa2b00b9f0d14749b814d00bb4cffa7abba0cd00cb677a26ff059bb00c7186403c3acf0600c9deb06f8df6b1e00c56710a8d0e058600c9129205c344ed700c36d37674fff3dd00c5fb89366dca7dd00c110190cc14553c00c3180ecf59e7ba400bb80c4b46ededfe00b9a6787e067610300b141feedbc90edd00c35c5c303c0f2b700c367c67c8973f9f00c36f45c4ac15df100bfa3e84fbad12d300bfeabd52081d71600c1098ca17b4ddf056b7d911ced8ac74a00bb03a89d71f8b3c00bb583fa178d6b6300cdaa7bf3f3deeee00c71d3960ae19d1400cd1bf5716c9a83000c56d64abe76b8e200cb45c02dc642eea00c374615cb0c2d6c00c92d12190588ca300c1165ac53d6004700c54c42d21071e3f00bb8c04ae3bfb89400bbf53843c43a62000b15f2df6adaf8b0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨803,95165,0xbf836a58371049700bf8fa90b2e85c360000000000000000000bbe45572cbb394800bd1a1f5e682e8140000000000000000000b53cd796bf6a76f00b747ca55c02392400c7a0c607400a4be00c342e20ade9728400c7112f921be850b00c196fac7a0b292100c5354be73b4017f00bf9831a24b8105800c31ff5db878512c00bd34c65fd578b8600bf5db0d35e5933100b7d60ef76ab7bf200b70865a4ec7782a00ad84b88360262960000000000000000000bf9518a463d7e6a00bfa181c05b36e2a0000000000000000000bd0228ad0f88cde00bd2a9dbb364817c0000000000000000000b5902808b2ecf3100b76d9bb6f7d109200c9ee75f0ea0237400c34eb3903bb320500c9441ba8200c06600c1a6b1443772ed800c76ef3253d5372700bfaa273c454a6e800c555a2f78b2fe8e00bd459638c19952700c19edfa1449763c00b7fdff3f5b0c45600b939ae57426b69900adedbcafc38bf5d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨897,95617,0xbbc3c3e0a9bd7d6000000000000000000000000000000000000b935599fb32253f000000000000000000000000000000000000b3042590d24501b00c3d856a0d1e46dc00bf6d33355e2248500c334b393bd16c3f00bdcb8d122bebf3800c15e15d9a4a369000bbcebba857561a200bf498585fdc032d00b95e5b23f0bf99100bb9adc1d3a9016800b3e11b20413dbc000b3351e8eaa06f6b00a98fb58bc02c45d000000000000000000000000000000000000bbe62495b6f1d0d000000000000000000000000000000000000b955f7440a7c0aa000000000000000000000000000000000000b354075e49fd5e400c71831034e021ce00bf8333e6d1a642500c56e3e6ceefdda400bde9542845f276500c39f577c4e4bbec00bbf17485ed4ff7300c186f1e18fa4de400b980253f5cbe6bd00bde771d4cd52a2100b51a4127e140d7e00b56ebd58d1c872f00ab13ccf1bd92325⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1036,95667,0xc33ccfaf36e53d200bbc2299d1ccac8900c19dc3c9f6d032500bb1d15ab9c5e1dd00bfd3c6660d9393400b921d069496c1d000bdb23f0663ce79800b5b2cf20714752e00bb01504ba9e114500b1144e74e40841200b17830dcac7b15800a70e8178fdc0dff⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨578,111396,0xb702ed1cf15bd7300b70c60897201b7300b712958b96e795b00b30f1a7c2cea2d500b33d51307abfd4300b357a629cd293d956ab1387e4160353e00ad349ac82bd880400ad9d7955a17f85800bfeb5c356df00fe00bb3007ebc753e9300bf13828ef8b558200b9475c66cfe17e100bd0988fa1efd96700b716d02043d954500b9a2cb355e07c2900b3685bbe5d5a01600b5a05a5eefefd5900addda7a5ea3cea700ad325fab752b83c00a364a83fbdf0e2d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,109436,0xb320b2cc4066ff400b32a4a9e8a0bf290000000000000000000af44d69790c38a400af7966976824a010000000000000000000a78e9fc1cc5820500a98cebd4730e22600bd01b163f718f1700b73ced36283f2e600bb263a263a8d95000b55bf94ab63722800b922b9b1954634200b330fc45e0fc09600b5de9e4dc835d8c00af9c72dd59238cd00b30736ec70a846f00ab1eb5735e2ffbb00a9675b723937fa4009f93719553a5915⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨305,108148,0xaf50b723b84a699000000000000000000000000000000000000ab9ece146edf5e5000000000000000000000000000000000000a5381d4c99ba22800b919aba802b49de00b359d02842bc8bb00b745ea95b1756ec00b1817e42cd4938e00b54807e42e0b28100af5913170edcd5900b313d3acbf965cd00abd51158cb4d73700af351d173fd607600a71e527b3b17bc900a59a535865fd523009b9d4c5c8a6612a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨368,107644,0xb53ed4917084cdb00af855d65886062300b37241cfeb9933b00adb368335d7644f00b174af0a0656e1100ab842c9d55ee65900af346be63892c0c00a7f54242160a4cc00ab44d51cd1b018800a1e549c3aadce1d00a19db9a2d78eece00976fbac98ded905⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,108499,0xa78aa9f252adce700a798665a06e14d100a7a16bd371cdd0300a398da95a907ac700a3dfbc263ce3f6600a5040f9f4f5802b569b7108ef81306e8009db9a9a9f3eb2a8009f27f18d7bd369400b16d8a4f9b4c59200abb90fe2d23fb2f00afa3b7c4837b00400a9e63b3b4cbc54700ad9dad57138aded00a7a791415ca557200ab493b9cc970bd300a510e0082786f8500a73e1fda972652f009f55e9b0962ada5009db1779edf959960093ebdbc96e89977⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,109382,0xa3bbddafc383bd000a3ca3b8eeb97f9300000000000000000009fe6c5e7e0dad8b00a11b6ac4055c7ec000000000000000000099224ed10aa2292009b21d8260b330b500ad9a0b2f679550100a7e9b6b82b8820500abd3bccfb67e6ae00a70c73c3bc1927e00a9cca254cc2090c00a3d440287d47d4200a7765175d76968300a1361e2a33146a900a38f9a6612170c1009ba038693f7a562009b0fc0d9cf1543800912b7ff84d324ee⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,109442,0xa102cbabee6c3980000000000000000000000000000000000009d373919d0486f300000000000000000000000000000000000095d39e9d7c145a500a9cd36ab02e4ac700a511b4345eb3bd100a9076e0f60cf58e00a32d0819448bb2f00a7053aea0382fb400a109254975fda8400a3aee052c2b1d39009d605843693040e009fd7cc56e0d86c80097a86c64605e47800974119e53be3912008d3be9d045f558d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,109456,0xa706fa4405098eb00a1361d01a87452800a52c3ea41f2771d009f54d441966ff3d00a328e7d0b8e7f67009d2a6c75d8be7ac009fe28abddc24d9300997a9deba873202009bf51ccbfdb4bdc00936ff190f666610009343b0e0b712c7600890ae9e676e97a8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,110115,0x9928ed7890501cd00993309924c3b9a6009939c8bd59e745700952f0d2b492d40b009562b0b9ced7dfe00957fe203b09a3b1008b7d71022c69de2008f335acb44995ed008f9d91486df67af00a323d68b2f0435d009d56bcdc1ef060300a1498e1acfa5933009b736ba02b9e209009f3f6658200ae3600993e408646a8597009bf34e0d509d2f70095923a9cea6da6b0097d829b387cdf3b008fe0eeb9bde1cd3008d7876e9ade813b007fa4fedb53e0a5b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,110783,0x95374646aa852cb009541d453c0239f20000000000000000000914345dc31af1e200917d92c7362ff8400000000000000000008736b284f430023008b38e32c3a1ee81009f31a10aee69359009965910c9717311009d57370664c98da00978196b5592ce90009b4bd39d392f0f700954916be6d7b24c009906d67783ade810091a3dd709003afb00950967f66b23681008bebfc620e75969008540978ebbeebe5007794e99c054b2c1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,110946,0x914b1ca1baf41820000000000000000000000000000000000008d693680552a803000000000000000000000000000000000000833471cb31d33c4009b3d4db2c599046009572f8c92d3eb3b009963ddbf9292dae00938fa3526e4bddb009757af764ea871f009153f7122be549400950f2c3ec209e59008da33a9e3e80bea00910b53cc2bf3a0200876c89ad8c5aafe007b8e4ad9b1b588d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,111500,0x97468fa4395544200917cfcc3c00093900956b689b62df10a008f963a67ebbac3c009358b1475047ddd008d4f945a31013590091035ee8f8738fe00896fd321b75bac8008bb6dc3fbba6afc007f6677fa5609aa20000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,113582,0x890b6b6749cb21700891aef6c7c98d0f008923b86501cde3e008367f3eb3f36b0d0083e54695219b9c80085117cbd5c0c28e0075baf058483128a007b0ed2e6ef76892007b72c0281b1840c0093447d80318be18008d779530b65753f00915fd7a92fe4252008b836e284269507008f3c90fe4e013d3008929b4cc313dc8a008bab2445b821469008524f9f796001230085f68d526420b05007badd3a15cd58d00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,116596,0x83c5e637f6ca3630083dfa315de5270000000000000000000007f11283c71ddee8007f836a89c06ab820000000000000000000714da3ebe63fea000771743dc39f880e008f2ba3f281831d9008956e69865a799a008d3b69c0f171228008755e5d2e1cc15d008b10945f7cadc930083f0ae98192446a008761ea67cae4438007fc9be968a655110081be947d305391d0077bb394de9d4e200000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119128,0x7f7e7d22808be6000000000000000000000000000000000000079edc5f761bc3ad0000000000000000000000000000000000006d580a1ae595998008b040c6e2d4735f008526cb23543b92c00890b89aecdf51c800831e8fd541c31110085c17ae15f051c5007f90c9ad6a351a300831ccf4451f2cec007b581528647e879007d7d83756c7d80000734ddae0aee89730000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121151,0x85aeeb914d49db7007fe4da6347cc5940083b31aedc090901007dcd4f94a71544a008163cecab46de41007b3602f04dd15f2007db0d4c938a7a4d0075c542c44d82c9d007918dba6b988a0900699b4a9216039af0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2246383764749772279985675162676736297834800625205332643822867491

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N44
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
