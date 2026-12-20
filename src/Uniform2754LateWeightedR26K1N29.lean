import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,26⟩
def factors := Factors.ofNum 5476 10506 6188

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨688,65538,0xd5bee717d5c9948000000000000000000000000000000000000d7225469fd575a0000000000000000000000000000000000000d74e58aeb848f9a00d9040882275221d00d3f98a06d2e7e8300d95b14188af031100d551833ebbd5d3500d9ce8cdb5173f5700d5bf68cdb2ffb7a00db32fe559b53f0c00d723f74192f52e200db8e11a4875755500d75a78afe46289c00db9a21357d7697000cf976937a89c792000000000000000000000000000000000000d91c936ffa38ec1000000000000000000000000000000000000d97194208c27ec5000000000000000000000000000000000000d9a8f8dd44b515100d76bd53492318b500d7421958b70225400d7e59562229c58300d7adf96d06a4dd900d9436c4b4b5112800d91ce69cc05a2b000d9acb573dbc089d00d973ad47a738e5600db14026d3381b7c00d9b885a8c5939db00db086687e979eb800d1b625b35d719bc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨971,65538,0xd986db73f03119c00d94383efc7e641d00d9a74fd546bfa6600d95b4a26957e41700d9b6d93b1bbabe400d95ce58b0262aad00d9a1e7714f066c500d932d97dacd90cd00d93412c23c37e5000d724eb02d1efa5000d31578faf41748500cd9d2938e26ac2f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨453,69837,0xd79e6367eaeb35400d7a48fb42c640e200d7a89d9926a1ba900d5cceea68a2a6de00d5f8529a3242a6800d70885e17fcb86900cf20eee93227ab100d1de98db06d958000d349f930236008e00dd5ae89b4fee08f00d92e838b7fdbc6600dd3bb50538de19e00d90e8575f8e232500dd088f7b19e7e1400d7ab60b57285fb800db81aa35d8807b600d7105e02788994e00d99230da13f233f00d38177972b59b8800d1b2e5a8e12475000c7fb548f92914b900d79f8da772ba9a300d7a5b9f3b43373200d7a9c7d8ae711f900d5cea4805e006e000d5fa08740618a6b00d70960ce69b686c38cf2b5fa578d1fb900d1e22d220e928b000d34bc353a73ca2500dbf070c9f8fab0f00d92f3f417faa98b00dbc552c54d502d600d90f3404a401aa900db7d2a6e145373700d7ac8af4fa5560600db173c2b36821c400d71138ef627495100d9248ebe7705d4200d38341baaf3651f00d127d05e9f73e3d00c905e146be8030a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨654,77746,0xd56ce54a853984600d572dd4f3d088310000000000000000000d35c91a9f18115a00d37d84965c684e70000000000000000000cb92fe6548093e000cf180002162a5fa00db9e32dc10157fe00d75b90621bb051300db5075f1a14d38600d713bdb239deaab00d9ee75b612fea4d00d576fb923787eef00d93777c7a5518c000d39338a1f6bb11600d7111442fa2c54100cfab6a904dc5c9b00cd5e398265a421400c50b91bf8733df10000000000000000000d56f1fb296004e200d5751b2a1d9e18d0000000000000000000d35f41eafb8939d00d38046648c39d940000000000000000000cba2fa37946a86e00cf1c0761c29efa300db2a8d6a108222200d75d61ceec542dd00d9e726ec1e024c500d715413075cc50a00d96733a0761e3aa00d5793bc68c454ec00d7c6f7300936f7800d3960593574790500d590fa8fa688c7300cfafc84cf8b4f4700cd009605c8720b900c50b247819c3cdc⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨694,83291,0xd30fa079d66547e000000000000000000000000000000000000cfda3c67e694c9a000000000000000000000000000000000000c93d78f9fe2c8ee00d976066dc83a8bb00d531c450049402800d91a7f08387a21500d3c11ae1d093e4300d77c5aa193b5c4700d313afd48cf67a500d5aebe09022407f00d101cfedd9be1b100d3420dbd825e23100cb7bf941d558ef100c979dc0cad6519500bfcdff0525a680e000000000000000000000000000000000000d3124b81cdf318e000000000000000000000000000000000000cfdfe1a48053d96000000000000000000000000000000000000c94916020f2ace000d90ee4446e0b04d00d5345a2b8db861900d79b4025c3e5c2c00d3c51a5589eecf000d715e94e4baf62d00d316600a2850b9a00d53cbd58a9e971100d104ba5ad63419f00d1dd54ffd4b097600cb82921b7f2350400c9191914b48a19900bfd5997ed052942⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨768,87604,0xd59ac358423d7d800d1ca6797cd0d52c00d5272dd8be4db2800d13d0449934bd1d00d37301392424dd600cf63fca10a532a200d17e266fcece1c800cd1e8042fa13ed800cddf836d22f526d00c5f56708fdb988700c502397d44f57a700bb3594758e2fb1b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨651,91599,0xcb73d4164bd20e000cb806ce95d7e2e900cb88b2e2525b3ba00c7a1a0f0cb6a40c00c7f2a79c00828c600c910693fe160e7900bf289b5a0598ed400c1a8fccb83f061000c322199f22365b000d3794840ab17c4200cf28f96d3cbe9cb00d300301faeaf59500cd83a1423bb88d500d12a465a7a01aeb00cb8e55d833b61eb00cf120cf3c3b915f00c91f0f2bdc0359900cb134689d7ae43f00c35198873356cbd00c119a0016b706c500b78912567cef28800cb76f6c1ae5758600cb838f94c00378f00cb8bd58db4e086100c7a718e5015622500c7f81f90366e6df00c9132539fc56d8538bf41cf671637d0800c1b146133f24cae00c3263e42ffd08fe00d37e55d4dcbb8e300cf2af68191edc5c00d3055dca9087c1200cd865396f46b38400d1321d72f26da1300cb917883963b69200cf1cc5c3cc1c21600c921cb25f6f94a400cb2841e7b2aaa4600c355bd2b10f100b00c12a33c1f1858c900b793780292e192d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨677,94892,0xc78e5ed9c52eeed00c79bc64d750602f0000000000000000000c3c3519a0a05ffc00c50d6ce4241f0520000000000000000000bbb195e09f8bc6d00bf053ee7acf0bc800cfb8a74ce9f97ad00cb55d413abf041800cf2088351feaecc00c9ad38895f6525600cd42d31c79104e300c7a51e22947378900cb220d9b3330b7e00c52aaeb326aa46200c73f8630b7d01d900bf84dd3748617f300bd4c8496f24d38c00b3c808dc3a0b4840000000000000000000c79567b374a45e100c7a2e1b6ee3b4810000000000000000000c3cebdc1222691f00c5135b15c3fb7da0000000000000000000bbe18f39357b38400bf0fa92fd5bbaba00cfbfad0a92c933500cb5ab7546c49a6d00cf272ef4186713200c9b3b160e80213900cd4c0cc0f49a33900c7ac46316a2d36100cb2d5c6b7b8b86e00c530c080f91832700c752dd0251d666200bf900f70200088d00bd5e9f1d2f669d000b3dc626c0d3e17a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨704,96625,0xc3afbfdab49702e000000000000000000000000000000000000c10ba0bc3638813000000000000000000000000000000000000b95311c97113aec00cbe1c4f19fe25ca00c772e3fef5f28be00cb3635d9a6e96eb00c5ca191bce40df400c95636fd59b33d000c3bb59b3bb49dba00c732e311ebd258700c1368795b78073f00c35ce7171f36f2c00bb6a6cbf0b2924300b96eb860d8c8ab500afaa98c132e923e000000000000000000000000000000000000c3c3e5830a48a1a000000000000000000000000000000000000c11cb97162ca8bd000000000000000000000000000000000000b997451a86106cf00cfad5eadf82695d00c78119eac15635800cf14786e42a9fb200c5dc926bbc0e60b00cd30fe723b79a6600c3cfa31af3abc5f00cb11822f70d42fc00c14812f671cb86d00c736f454b369d0d00bb8d014e1f7734f00bd46d583103498000affe57fb0c1e5c0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1688,97419,0xcbc85cb0a8df21b00c3a2fe4f1a221ae00cb2366276ca898900c301a863320f2e000c93df40333cd60200bff0ba9935d9ab600c7175c31c88749200bd5136f5747b67b00c32bfe8d1bb853400b74a30c29dd7a2f00b92c73c7e9d414700abd558a6a799cdc⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨995,120736,0xbdf20e479f56dc100bf0387381645ad100bf0a6cac311db1d00b9b0dc7c0d2dc0b00bb030b6aee54c0b00bb1b5351280699038b1266f973ebc0d500b3795636df9b86c00b500fe45b0f106a00c93d255a3d11fc200c36eeea5b0b67d400c7469596cf1392300c1686ffcbc6a47100c51b3e6ae1e22e700bf0f1f76dbf0b8200c187f46d8cad8d800bb2abbb42e5477c00bd3e2d57202183f00b52acf02c4f23d500b32a3a3cb7133b200a916a541368f749⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨290,117580,0xb9ec48d4dc66eb900b9ffd041aa10bfd0000000000000000000b5cb6ec4c0db71f00b7137e91b310ad30000000000000000000ad7e2aa34c5af4300afc1d27e08ebd6200c5233a5704bd45500bf4cfed3557e40b00c333c532460ed2d00bd5044119ea4e5000c1140d0038d826b00bb06bc2f12ee2d800bd931c9a4b7612800b7321af30c13be700b97387635b9bb8a00b15190ef2949d2000af3160894a596ed00a52be72dac0c494⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,115666,0xb7011ec82c65d54000000000000000000000000000000000000b30c054f33cc1de000000000000000000000000000000000000ab19bac7e36475700c117585b0e7e3ab00bb3f7cd22ee785500bf2c9eb4742cc8b00b949574fe652a2500bd1480da2b4e3ff00b708e0874a8f41000b9a0996bd54cc3000b33892ce783ab8100b590cb2eba25f2400ad30d6fed81050200ab4423fb8e39f7200a10e889f4629862⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨350,114705,0xbd1809dedff055800b73efd90668c8fe00bb2fb61c8302a6400b54b6a22ed5c08100b918f47986717ff00b30b238005c0d9600b5a31db292985bc00af2a5906a28b92900b17c2cf0b64932900a79f25b3b4e405a00a729409db88c8bc009b73cd0fbb5a586⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,115302,0xade2158dfcf75eb00adf4fd7b934cac500af00b41ac1e8ca500a9a6b1e06a708e800a9fb123fb3da5a500ab1592ec517b7a7389fd81118d10d01700a359ad0828a801200a3da300c0dbf1df00b91dfbb155af11700b34259e825e211e00b7336332952d16000b14ad9b99df1b0400b516ba38c7c498500af04eeed4fd9c2900b18de6fdb0c22d700ab24d3e7320e65700ad3e6e7dd787b3a00a5146b42546b93b00a1f322e69aaacdd0097efe9ba0d9a07a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,116157,0xa9e53c716a40f6d00a9f798c02e7b74f0000000000000000000a5bc17497ab838b00a70b21cc537b16b00000000000000000009d57f2863974d33009fa1ac6f5883c4e00b51f488d41ebf2600af40751b37831c100b332eaae88b87e600ad473b74eb0235000b1161bd1e6236f700ab02360c2579fe200ad95a36af2d51bf00a72949d8da4119c00a96c2afbc55daa200a139eaad8eebdc1009f2724290a6920200951b8baf69e89c3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,116269,0xa5fbd08fc9c6b59000000000000000000000000000000000000a301f4473dd4bbf0000000000000000000000000000000000009b05cf87f01562b00b1211bf68866ae200ab406eac39c457600af352afd4e578ad00a94819fa1260d5200ad1a09a4c57620100a7056066f7bb78300a9a26092bf3888000a32d9ec65ce0cbb00a58805145a66e92009d1db92d9f65e3a009b40fc801f8fdfe009102e1ea8bf2d29⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116299,0xad26cd5de01686400a74489247c8294300ab3b1a78493db6000a54c23b175c767b00a91ed261e6f6fc600a3072450d5663ed00a5a38463b773517009f1f15d96f7cc3700a1742749c86fc250097867e66d58203a00971ceb232f4c79d008b5d9e23c9d8202⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117017,0x9ddf587e11bdb69009df12cb9b48d0d0009dfd12aa3f1a90b0099a7195742b068f0099f568bc65d8122009b10d6f8a87d05d009104c211a106d450093635da6da0ca900093d41690027164500a92b09803948e5400a348594aa992db700a73c9a73e350b9000a14bd06959d144f00a51af6fe2da8a79009f0279e40cb553d00a18dee3df6a4643009b1ec027f124d14009d3c48416e2582c00950dca76790b5ea0091d8711f7dcb13a0087e36cb2cf30808⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117433,0x99d8bac085c9a610099ea5a57522b4dc000000000000000000095adfc376c2f7b7009701cecf308127b00000000000000000008d0862f4c26dfa8008f8626de775fff600a5234ca3dbac71f009f3edd3fd35a50000a3336f1a974d116009d4194fbe9d351100a11371583d419050099f67fcd0cde836009d8cf05da0efc8300971df7dfa29983400995f94304efa486009124c146fcf7781008d5185be8674593007d870bb56cfe0a9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117197,0x95d9e0b7c5ea6ae00000000000000000000000000000000000091d2940d802bd2b000000000000000000000000000000000000890ff203009208b00a117b6df3fc806f009b321003c49e6ab009f28189f3ef70ba0099360d6f3429911009d0b219fae5c59d0095e7f6c7d00e9a00099861881c6ab186009312d23b592e6fe009560d77c0f4fc95008bcbb4ef141341100834b2e2f3aa3bdb00752761057b598b7⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117120,0x9d0d8f17ee23ff6009727066777fc267009b1d1e60f8352d300952a4c1488288e90097ff21f08dcabba0091cef0a5cb0788d00956b04c4e495c3f008ddb948d53cb6c60091275b02d66f23200853cba9c18c03a5007932d02b33821c000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118425,0x8d6b8a0daa0c39c008d80f18d25ab44e008d8d100f96549830087ec5190167687a0089472d7a4e1872d00896f1082ed6a5d2007b875d0ed0fa92e007fde942ae6bdba500814794af020f39a0097ff9370273d3d60093169d246b50200009709f78448da73a0091135dac66477610093ca8f650450c26008d95520c460601500912b22e6dea92010089884359c0b0255008b6f1a833407f1c00817bc73219ab8550000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120506,0x8939ef7cad7cce900894b8c57212f49c000000000000000000083912ea8ee18986008513950ff42467500000000000000000007726caa55e54953007bed7ed82eec0920093cdee112027ed0008df357232e4e4b10091d7263790413eb008be2e1a65d5069b008f8c5b89481a6f900895735a9e1ef2fd008bfd92fe426a198008541c243ca19439008756ef9553026ef007d879d85a4ca0660000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122080,0x8511ddb536fbcc40000000000000000000000000000000000007f80a13d8671395000000000000000000000000000000000000732ffad900409e7008f91514e072ec9b0089af592048ba948008d93ec3f3b6bc9600879b36b17fe5df2008b4ed493d4c19ca00851e728c348e0ff0087ab6ef0daa87510081013ba34e3c52700833271ec1e30567007926fb33ff6a0830000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123281,0x8b536f97154926400856b41cf2d03f24008951e16fc3877eb008355e8f810302910087136ba073afc52007fcfd4634d91684008355099c05db706007b6d66e7af8edc5007dd1deb87231f89006f6b66a556bb92c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 755956523306360349178685284201542336716182242747661366572867549

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
