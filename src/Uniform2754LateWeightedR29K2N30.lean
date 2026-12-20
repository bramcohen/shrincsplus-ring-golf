import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,29⟩
def factors := Factors.ofNum 5432 10352 6137

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5451ee98c8b941000000000000000000000000000000000000d7451ee98c8b941000000000000000000000000000000000000d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨637,65538,0xd766fadb275f7a400d73db79155eeb9900d7df1afb1d1a0ff00d7a81fcfd47b5cd00d93f1c6118d452600d9190755298bcdd00d9a702287bcb91300d96ea5544b0ff6200db106152649981700d9b2ac594d9849900db05323886ca8ee00d1c03dda391b844⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,65538,0xd95689898e9bf5e00d95905fc2d49f0900d95aa7fc590a95b00d918b4f65c6bacb00d925ab1b2d6cb1f00d92d0dbd3ebbeda00d306d38a9c21e1000d57b5406aacad9800d700f13432766c900dd5f3abeef349f700d9429b0aa75463500dd7bbf4d978758000d95a46382e1d1fa00dd88c2c2cebd95c00d95bc4c44c4811900dd7462123073fb000d931bd779a043b000dd11efa6adb0e7600d72a1df0a730c7500d5c95e6c17be8b000cd1c79834bb317d00d957dfbc98745fe00d95a5c2f37225a800d95bfe2f62e2ffb00d919ffa38209a6f00d926f5c8530aac300d92e586a6459e7d00d30ea96870ba6f100d57f3ef5951720900d702e6aba79c90200dbea2a69e262bf900d943bc048de365200dd096173853c2d400d95b88429b22d7800dd12f7cc5c3b30a00d95d1af756207b800dd0579d00910f5f00d9330824bfa235200db80a6e356a9dd600d72c13681c56ead00d52fcec6b7c179a00cd246cdca958c0c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨353,69801,0xd7a6eda7d9fd18600d7ab5cf627d31d60000000000000000000d5f250165a849e600d708bb554cfdf340000000000000000000cf8f21e46090bd100d1d906b84b5459600dd5b9093d07c66f00d92f57543a6ccd800dd3cb77d671196600d90fabcec40128300dd0a08447e511be00d7ae67c46a32b8f00db85591bfc0bbb600d712da53a96caba00d995668ffce4ed800d35c2cc0439dfa600d17bde7865e371f00c9163821b57b6150000000000000000000d7aa7abe9ce943100d7aeee01d2e97c40000000000000000000d5f7110b463988500d70b29111a5142e0000000000000000000cf98a57251aa5a900d1defd6ae92ba8200dbea12458208d4600d931a024e8eb96200dbc0138a059ccc800d911cc9e778a98400db79a00661fd6de00d7b1fb822b79f2b00db15b327b0edae400d7155078c1bf1a000d922179063d5fa300d35f86a17f407d600d109007b088d6b000c90b2268561ac2f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨335,77856,0xd572b2245a55470000000000000000000000000000000000000d36f52f80c7fcdf000000000000000000000000000000000000cd47d74f70f0df100dba302ecbb69aa700d75fa8e7e7e46fe00db5399de83a079800d7161cb68532e9d00d9f00c525be761d00d576e886678baa400d933793d69aab9100d3872e8af92427000d700675b61dfe5500cf50fff532d4cae00cd95f1dff0554ff00c3fc764ed6decd6000000000000000000000000000000000000d57733acd37ca6e000000000000000000000000000000000000d373ce10ffe9e14000000000000000000000000000000000000cd4b932ef2e29a300db299f4eb6df41c00d763c0f9f6b7c4a00d9e49e29ad983f000d71969200e0083300d9634e23a90362f00d57b72015a02bb700d7bb2e76e549c6f00d38bd21cba46d3900d573d0cc13443b800cf53fef2fea7c3600cd20d0e16685bf800c3ec8f5781374d1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨538,83950,0xd909d4ca792a28700d533adeaa31a73500d78f7d52bbdf4da00d3be1dcfe8b7a7c00d7090862afeac8b00d30aa0102e7830000d5234281bacf59c00cfd331cec9b0cc400d190dccf5481d4500c9f996397d8880f00c90bd5123d6d7fb00bf6a519c1d3e22a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,88965,0xcf2bf342444e40900cf356292655fa2900cf3b94e15f1420c00cb6e48076e9ca7d00cbb05877c8fc51900cbd5fcf1e1c58633ac3220df180b26df00c5a7f59611b9ab700c7223bd07a752bc00d713624bbc77da200d1b6b101a2f122b00d581f0b08c304d300d1284e16d1e507800d3d3e9dd2ea5e8900cf3fcd9f28892f200d1c585ed004ce4500cbeddfe8567525b00cdf7a489a56f01f00c7522030ab00b0e00c523d2fe03877e200bb9d6ff95e8412900cf2e771494fcf6200cf37e664b60e58200cf3e18b3afc2d6500cb72f33892f6a5700cbb503a8ed564f300cbdaa823061f83d3ac33bf5e2234dbb900c5b05c6312b611f00c7266f36faf35ef00d7138f29ca18c3100d1b9a6b3975ef0600d584a20c51aac4400d12a60f8454627c00d3d9cf34a73bcd100cf4251717937e4b00d1d06f476c244de00cbf28b197acf23500cf0967b883927e300c75653972b7ee4200c52d5dee36c2cc900bbab08bb33edb7e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨658,92761,0xcb53f8a4f6d531a00cb5e81c2499e2ec0000000000000000000c7a1a3e5fd000ea00c7eb1331a83026f0000000000000000000bfa72d11d18e2fb00c30331f391675f900d359b281009eba000cf0eb45c88d35f900d1d039cc9fb987e00cd5d8dc6d1c5a6200d10cb01c9dda20500cb65d7bc32135c800cdf9c61ce9420eb00c90e0c2f527136900cb2d34797c224c200c3837284d2b111c00c14e6ee651fb03900b7d73eaf017fccb0000000000000000000cb59f6a0ad2869a00cb648ea1693fdb50000000000000000000c7abfaaa79a062800c7f5c9c7d62c2830000000000000000000bfd709ac8b376ee00c30db3a1f47b69700d35af11b8b5930500cf129a83aa54b0d00d1d4fa1672f94ff00cd62db03aee27c400d110cb32013d90c00cb6beec0021931900cf031478af9c33600c91385e13e5b6e800cb39c327caa505800c38ebeec3324c4c00c15b09fb6f3ccd100b7ec7c37416868b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨696,94761,0xc781f2b8502fc6c000000000000000000000000000000000000c3fd84322459d20000000000000000000000000000000000000bd4cb1dd482bdc900cf90e4019e3d7a400cb372780e9dccd300cf07cc25ae750e600c989c78ec51eeda00cd2bbd57b9cc7df00c78b7d5189c76f100cb175cc843014c900c523be24bde603e00c74f0301bc682a700bf675e9137fa8cb00bd7027cc579b0af00b3b4cfbb1d53aa3000000000000000000000000000000000000c78ccc8e4299b6c000000000000000000000000000000000000c5083cad27f537e000000000000000000000000000000000000bd7396b9314251c00cf92f1d21d9fd0f00cb3e63192b5820d00cf0ae1ca64fada200c9937d8cc080bbf00cd309a025e332b400c796753c78d68fe00cb1e1e5c1c5323000c52d9e718857ced00c75bb6bcbd86aab00bf7b6d0d0427e9400bd7ef69ee63f9e400b3d5eee2f3e9565⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,95819,0xcf8b12ea1fdaf9100c76b2974c451a1300cf00e5710cbd78700c5c6f189f90d4c800cd1f1b8bf7428ee00c3c1f30af88509f00cb03b4230e255f300c13a9694914d02d00c71ff56d1443f9a00bb29a0c788ae2ac00bd2c0242e9940ae00af8ca90ca780cda⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1341,96837,0xbfb125e65c88e5a00bfc111ea4ba8cfa00bfcb86ecef4f8ce00bbdd0d40607d79500bd1b02b743a168700bd345b7e889de9800b3bd3d6a78c83d800b7065c234556c9000b7627e26f54d92800c9010dbea2ff53d00c38b719c302a0c700c749f842668a3cd00c1e6500e82b1a7c00c568d46aa6c520500bfd2a6c1356b6bb00c33a7fab001df4900bd44710a556139400bf3f7ede4cca66300b79ae0fd42474ce00b5988b05c6b5aa600ad0d3b049c5555500bfb125e65c88e5a00bfc111ea4ba8cfa00bfcb86ecef4f8ce00bbdd0d40607d79500bd1b02b743a168700bd345b7e889de9800b3bd3d6a78c83d800b7065c234556c9000b7627e26f54d92800c9010dbea2ff53d00c38b719c302a0c700c749f842668a3cd00c1e6500e82b1a7c00c568d46aa6c520500bfd2a6c1356b6bb00c33a7fab001df4900bd44710a556139400bf3f7ede4cca66300b79ae0fd42474ce00b5988b05c6b5aa600ad0d3b049c55555⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨563,97670,0xbbcafa50c7604d200bbdb117f7c524710000000000000000000b9090c5bab3e27700b939d87d7240c050000000000000000000b126f2474d5f80a00b342db65da929ec00c50f507af9b571600bf9fd600cf6ab3700c359a829e1f320400bdfbdc7ec86b75a00c178e0b02159dff00bbe64c21c59466c00bf4ecbf23b9469e00b95a70e805da7cc00bb7a6c31274107b00b3dc43fd572328400b1bb4340713cc7c00a9289978df09fcc0000000000000000000bbcafa50c7604d200bbdb117f7c524710000000000000000000b9090c5bab3e27700b939d87d7240c050000000000000000000b126f2474d5f80a00b342db65da929ec00c50f507af9b571600bf9fd600cf6ab3700c359a829e1f320400bdfbdc7ec86b75a00c178e0b02159dff00bbe64c21c59466c00bf4ecbf23b9469e00b95a70e805da7cc00bb7a6c31274107b00b3dc43fd572328400b1bb4340713cc7c00a9289978df09fcc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨603,97670,0xb7f6bef520eec2a000000000000000000000000000000000000b53fdf423350aba000000000000000000000000000000000000adbd66e0d52221600c11c7b6840a20ba00bbb403700dba8d200bf6b1a1a6d9812800bb0b26b66fdbdbf00bd8ea25a72500f800b9022f3910c533d00bb67a82c4a7a8bf00b57063d6f51362500b7a350dc5a24f1d00afc061e6d96b0da00ade05cbb9ea7db100a51bdca8f4877fe000000000000000000000000000000000000b7f6bef520eec2a000000000000000000000000000000000000b53fdf423350aba000000000000000000000000000000000000adbd66e0d52221600c11c7b6840a20ba00bbb403700dba8d200bf6b1a1a6d9812800bb0b26b66fdbdbf00bd8ea25a72500f800b9022f3910c533d00bb67a82c4a7a8bf00b57063d6f51362500b7a350dc5a24f1d00afc061e6d96b0da00ade05cbb9ea7db100a51bdca8f4877fe⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨767,97503,0xbd2c03c007262b700b7cc27be42a4bbe00bb7f65426d8a96b00b71a3228d5b4b9a00b9a44650f3676b600b50f390da0b1a6c00b775a1531d3675900b16eaa2620dd90300b39ab23ce6d2bfb00ab4e36c00e408b000a9b5537fa20ad80009fb359ff671fe27⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨403,120839,0xb30a481e65bf37b00b3157967779f1d100b31cd33ddf0e1b200adc54767b3fac9000af103bc091d23f700af2a3653af4d1ce3aa505a86343eb43e00a7737c9973042c700a7fcb0ae90a2eb600bd590fccb8afc8f00b78a403b0d93cca00bb62c13f30401e000b582938c218903a00b932e93bbd3b74300b321d55331f07c900b5a5858f424f0d700af3ab28b088fc6100b14bd169ee916f800a9285474d348cd700a7113ec96574291009d0d42739f2b244⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,117776,0xaf03d49cab06a4100af0e4211a96cb330000000000000000000a9d899a19b280b400ab1ce26ad5a32b30000000000000000000a174553d9daf2de00a3c0298d9330f4f00b936cca317b323b00b363c11ad23c0c300b747a947044bc2000b166167d97e026f00b52459241bd66cb00af158cbcf78626600b1a612737cb6b1600ab3d62a32cf8ce100ad7a854750096ca00a5507f468dbc0ad00a3357b8fff0b1f10099315f1f87ea1c2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨322,116034,0xab0bcb33742fdc1000000000000000000000000000000000000a71134b096eddaf0000000000000000000000000000000000009f199073f6c0b0b00b52774eea95e87f00af52025d5b846f100b33ca8538540e3400ad5aa8e6726084b00b1212c23654514400ab140795e8c8ff300adae9f2d526616700a7401bb7780318f00a99674163e8536b00a132218c96266fe009f4f524a681cd84009516c844e80015b⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨354,115143,0xb124aa40f56de2f00ab4d5e550f0ed3700af3bfa9e3c2e82700a95883616b3cd6f00ad2253917c9c0b100a71338d0a805e0b00a9ad2d9714ab25700a32f543098cdcf900a5816281259f6bc009ba2fee5458fd81009b349e2f7be9525008f849e79518052c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨315,115682,0xa1eca0c8a4e5c1800a3000d94b0a1dd600a3067309377d53c009dad90d54d36ba8009f01aceb375dc31009f1a1d758c037f43a93e83370a65d3ba00975f285d4e188b50097e0dc5a74ee30d00ad277b6a0aa7f9b00a74d16e703a6c4b00ab3c6d953179a5f00a5546ca0e73a18e00a91d780d87e989b00a30ace9f8d7465a00a5952352d9aaaaa009f299fa2a4c90c900a142c88bb64e15a0099181ebc45d42b7009703ac5028e667d008d000078ee29f5c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,116412,0x9dee4c44b784e11009f008f6ea9379b3000000000000000000099c379f293f24db009b0f91ebc71b338000000000000000000091641d2f53d38be0093aa09584a82fe800a9266bf1e241e4200a34884be50f25ac00a739cfc3dffec1200a14e98730e059de00a51b88c566f1cc1009f0722a010002fc00a19c6ba623d504b009b2e39a5fdaade2009d71aaeceb3578d00953f49735e0108a009331d77af40d3cc0089258425efa6e21⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,116396,0x9b0274fc5d0a3a000000000000000000000000000000000000097069c0f6dd71ce0000000000000000000000000000000000008f0f37dc70f026c00a526e6378e61b7e009f47081e5d3bd3300a33b0358c64fc81009d4e761722d47d100a11f05006436241009b0a16e048115cc009da96fbd1fb898e009732ffa0cf5454f00998ee1417352801009124495928a4904008f4d76ec3d727c600850d91d48d55cba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116330,0xa12c2469f1d85bb009b4aa5223beb4fd009f40bf7c832edb000995254ef9ec88cb009d23f3f8a882fb500970c15a2a19f5d80099ab51b0bc4191900932505d1ee2a17900957c415cdc6da63008b95062183332f0008b28ffe0692fc2f007f7161c498a5486⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116969,0x91e9a2c99bac9690091fbccc06420a8e009303f5f3ad6e513008db27a8bc97a679008f013446d5a6ee7008f17cc13127199a00851066a68b3dc0c0087718f19d33c9a40087e679c577a7f9e009d306b81d2c814c00974e97159796b26009b427c1b60b6d2c0095525a48dbe0c8d00992086ab2e09ad7009307f974438477e009596b20c1e26c49008f25fee903c9f0000914596596a741160089185094ad8fb450085f15a6baaea987007bff96be94a0e30⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117313,0x8df06c7cd1824d5008f0134178b7b1e7000000000000000000089d0596de2d7aa2008b13f9c48aa914600000000000000000008180e829421fea00083cc499dba4187400992d1abc353c20800934a86b938fedce00973eb1cc899517900914e7cef63d55b800951ef76f32b0188008f076676a57be170091a137ed7373bdc008b30c80ebbb35b4008d7a6cfadcfc3ed00854b8b996b0ec3900832fe3e863d8c0f00793096e64005a43⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116739,0x8b0147c6ba7c2d300000000000000000000000000000000000087084a0f96baaef0000000000000000000000000000000000007de1c4da7409a9b009527faba2f18ed2008f4515cbbbf1f2b00933b11ceb1965a0008d4b8202fc5413800911efbfdf1fb72d008b08923cab208f7008daa389cf7756a50087335d23e80c4640089927b30571afd60081258115d2577fa007da8947daf0c9e9006dfab005210e576⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116294,0x9122143d1f73519008b3ebb8edb7cf3a008f359869397ea8f008945c6245c3ca6c008d19be3a3527d6d00870243ee0ed6ae500899b75b14ea0b34008317cfc4d804f30008566a30122b413c007b1f9c1e9a2b1c30073a0bb5c6dcee420065811c477d42845⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117153,0x81a987343fe861d0081c1690478807de0081ceeeadad2338b007d3f871add539d7007d9edd069edfb0c007dcdcc84b134e3b007166eea3528dce30075b37790eacea82007729e85e3d44ee0008d1a32818fb3be300873514cc3e856fa008b29698a13e10b90085367fef86630d800890660206e505080081d825624c40296008565cc1b3219cd7007deb7353defbe7c007ff98d62f4fe15a0077594e5f074f3bc006990c950933970d00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118681,0x7d859154a81a6ef007d99bd22a5587800000000000000000000792165aaf04805400797c235382c448100000000000000000006d0e5ce94c163b60071c10a3eec68dee00890822b13af7aee00831fad80a1ae19300871287ec16e112400811c9783720d3a20083dcc787874a587007da71aaad8e53220081448e5fc16b3050079b40d741184697007bfa29ed5f08b83007364244d1effbd40000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119639,0x796b4afb4b46336000000000000000000000000000000000000752b11615113c3a0000000000000000000000000000000000006916ca311db2a730083e1b71187b0c7b007f05685bab93f620081f0e46d7d26a93007d00a588b5106f4007facb4d3b8c659700797a3c65fe290b0007d247787ecd30fa00757c15fd1acafa50077de4a4c82f5573006f0c6894b58c2170000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120315,0x7fb09dd32f4d6c30079d45f251133f3b007dbb40582c999c10077c82f5931a3ed8007b79e6db8c7b41400754967e36f818950077f506ae6cb508d007127901064b97310073792e2e5cb402d00654d496d071b7a60000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3997341580910391246011905214518871750390783861589112045436518

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
