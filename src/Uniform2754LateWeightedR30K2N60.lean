import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,60,30⟩
def factors := Factors.ofNum 4280 5233 4452

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d348b37b4161ca100d348b37b4161ca10000000000000000000d548b37b4161ca100d548b37b4161ca10000000000000000000d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨55,65538,0xd5d09cfdad4d1b7000000000000000000000000000000000000d72e99d6f910cd8000000000000000000000000000000000000d760ae4aeb5d23400d90e390b65e243f00d50699793cf96f500d968adf1127025300d55ea547be4177200d9e0e0dcaffe71700d5d11eb38a833ea00db3faadab06417700d7303cae8eaea1900dba0e865b86c06d00d76cce4c1776b3600dbbb4b7979a93d300d1d09d8d048c558000000000000000000000000000000000000d7247003b469c91000000000000000000000000000000000000d77cb0fb55cd6fb000000000000000000000000000000000000d7ba9152a59aa8200d578a6c8577576500d54ac456a21b87900d5f6b0e867e190500d5b990372d29cce00d74ef6c2661e2c200d724c2df68e0c6400d7bcbd9712b414200d77ec816e36363800d92016383c49a1400d7ca0ef6250210d00d91e816735579e100d1faaa5698e061a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨156,65538,0xd7a07e168494c9d00d757d050d47414f00d7c503b1eae432e00d772fce65f0f34300d7d99a027a2170300d778b72276ff2ac00d7cb531dc6e124f00d7540118d74e9e200d76678ab16f9b5c00d5727faba4ebe0300d35bfbcda270a3f00cf65ade5a8bcc2a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69066,0xd5eaf05cc6e9ac400d5f19aa9adfa54f00d5f5fb4fe66f63a00d5281778dc6e4f700d540218c524bee300d54dd40e83053ae00cf5894129810e0f00d17f9a39d9a5ef500d1f24afe772044a00db85c00584ed57f00d755016b138413f00db67df8f9dac05200d7360cf35c288dc00db34d5903a222e100d5f8f6cd8f8f40300d9d5e7dac1d5cbb00d5568529498d54700d90e5bba034f4c400d31c3e03a27cd7800d358faad5f95c5800c9654335d9d5c9500d5e7fffd35f7c7d00d5eeaa4a1d0870800d5f30af0557d7f400d525df43f435f8900d53de9576a1397500d54b9bd99acce4000cf4e5847b849e1900d17a7c5469c26f900d1ed2d19073cc5000d91599dee69e9f000d75327728d8dc4a00d90117096ec5bf800d73456e876c138100d7ba7e78f24ac6d00d5f6066dfe9d5bd00d751f59295b121300d5544cf46154fd900d585645e4d0e39100d319af10ea8b17a00cfcb3356985fb8900c94fdae1212abda⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨608,76316,0xd3e26fde9e2197400d3e96282ea8be1b0000000000000000000d1f978dbf8a866b00d3109f7c38a27d90000000000000000000cbf150b2018050b00cdf44f9baeac7a900d9fa3e1a1249d2e00d5ab8d2e4a06f7400d9a4bcf75d8ad9100d55c0d5afcf51e500d93fd5b814e4d3100d3ee2c937e7d9d900d7a87cbaaf6301d00d31daedb0b7dcbf00d598b624b67aa1f00cf5f0356b8e145f00cddf67fbca3ce8f00c5a621e92ccb7a20000000000000000000d3dbd139b4f116800d3e2bb2afcc89d20000000000000000000d1f0305334e24d900d30be47100e734e0000000000000000000cbcbbba49f925ca00cddff19c97d27f700d76b077863f913200d5a69e541fee10f00d72ee0a5682fc6d00d557d61da0cde5e00d5cdd5a5115813000d3e77f4e501ff7000d533d490e34f90700d318e55bc9c587000d32945fdf69631700cf5458e07f79fc400cb5076832b7e6d900c55709523481b2b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨486,81547,0xd18e34ed7ac738a000000000000000000000000000000000000cf7bc95d449b0aa000000000000000000000000000000000000c99e224f76dd3a300d7f78a790a4278e00d39ef97185a92e100d786467713ef67600d339ab32261efc900d7108ac374dfb5300d1936319001a3fb00d5457fe74bf876d00cf96ec0146e645600d30c1a6bea1b71600cb7478ae97a743700cb1fcf244caf43000c1a08346e1c1751000000000000000000000000000000000000d184265cfcf5964000000000000000000000000000000000000cf6e84bb1db1db0000000000000000000000000000000000000c96f8b6d601f4ca00d56abc5f338ba9400d396cd85f011d4200d51a6a2ab572b3a00d332f3621207cb500d38bc782b431f4800d1894574b7e10cf00d1db4ed90b8d82600cf895a91688bbd900cf89a0a2dd9ce6700cb5a8436b561e0a00c797ff73b298b7900c14fca5423d0a0b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨441,85782,0xd32f4222bb7fa7800d1489028c20078400d1bfb1b699a663e00cfd2a486b0102d300d124b2549dd0dc800cf11a4b54a05e9700cf4070371052cd700cbdc8f47f44f22200cbc8f3fad10ec3300c722da7781d561a00c3c7d3dd58bd16b00bd12b69a3bcfb00⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨304,89626,0xcb3eed626cbb10c00cb489c460e7b0b300cb4ef856510d27800c799f172d4dad7100c7dd54e7b2457e100c901dd465a0371176bfc314235d0611e00c30f0d5f3502c2000c36916847ebb1d600d325574f51366a100cdd1b71c3e557c900d198d86c91d761c00cd3920258ce665600cfef60957b7896200cb534d86a43e71c00cde64673e557aaf00c90e0c0b7776d6500cb202606c75d39400c3a030c959f90ff00c1e5ffe0699772000b98c6a0d782227e00cb3fb6467264bf400cb49652a1424b9a00cb4fc13a56b6d5f00c79b6555c89177200c7dec8caa5fc1e300c9029737d3dec1376bfcbbd1a8560ed800c310785cac0a2a000c36a8181f5c285700d17b3e8e04394ef00cdd2aea5ee94e1f00d109e99a2d4170300cd39c91741009e300cf43e18acef07f300cb54166aa9e820400cd413e0e558c2fb00c90ec5fcf15226500c985f030368b06500c3a19bc6d10078000c1452e28b4525f600b9906f9a1279408⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨417,92490,0xc78047870797f0d00c78b593d49675c00000000000000000000c3ff0ace5d8666a00c5266e2cedf0a900000000000000000000bd7aa1739c4eaba00bf72fd30ec7137200cf7944a22e3b37c00cb27abfeef77c7f00cdfda5ed5cbbb4c00c980e6a0e0f660500cd2b4792733629c00c7930d57ddeb60400cb227dc11f8f75e00c5405b0b933a2a000c774f425a3b6b9200c105d5c2f03295f00bf4fa2d45d6435800b70568616dfba310000000000000000000c781f0b952d71d400c78d0714d99172a0000000000000000000c500ab4df4f379200c527a2fbefd0d520000000000000000000bd7951daa014ffe00bf741bc4bb6056800cde8d59a426f1ba00cb28e9186eb78ed00cd4c3fbc8b09be100c982820e96fa5ba00cb87fc3d7660e5b00c794be59abd14c500c97f8af7dff7e9d00c54199503a265ce00c5f30295f89caed00c10687437beb30e00bdc44fd87a3543600b5f42472b29dac6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨460,93732,0xc3d6014fb2a7fec000000000000000000000000000000000000c152e08181b1488000000000000000000000000000000000000bb4205920bf18e600cbcbcd0153505d200c7665fd84cf351000cb330464033e49b00c5cd98860e55f8c00c965cfefcead6ef00c3e074e0b808aa400c75c14349e6f32000c17bcf9fa37b04700c3c70052cd9741b00bd195802cc62d3e00bb9ab8fa4b8368500b32a7935dbb20a2000000000000000000000000000000000000c3e1b8cf53a3c95000000000000000000000000000000000000c15cf7f160b5893000000000000000000000000000000000000bb540ff277a226c00cf05cf26b5344e500c76e9d6e2ae609600cd5da11804d186f00c5d8396ddfa635d00cb9779740f54f1500c3ec34ebb2be65200c98c63e28c0c90e00c18600b7039a79500c703138b25d814100bd234db6e84273600bdd3ba76c8ce7d700b325443d693e272⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨977,94197,0xcb394d686ac63ed00c3be98ad68fab9b00c9a03961ca56f1c00c31e7f7f9e3ab2500c7e173dedea4bae00c1288ba75a0238900c5cca1d6765a21200bdc6e4b8eef109400c31edb15538627f00b9271b8901f3acd00bb038236ea9bc3900af56eedbf673bcd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨590,100030,0xbd74adb5587327700bd80a6995984cc200bd888388127f14000b9c2023d6c1d3a200bb041f0a06a320100bb18215f5a8ecd700b32ae760665cb4c00b530fa8e32ffc3000b5906f629f553ab00c5f3d8276631efd00c155bd6034848f700c538428ad7f4d8800bf9b371e662c37e00c352836e780218200bd8ddeedd0f6bf500c12d96798bcaef200bb24d3d24ee8d0200bd58e833825d7b000b5cadaedaea07d800b5566531b28baa400abfa12444778195⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨314,101158,0xb9c7046c89cb18f00b9d433e537e511f0000000000000000000b723bc2f8bfc4ff00b74d330bfe5cbfd0000000000000000000afce39288b7858800b1a51ee58e849ea00c3337cab4826ad100bd9c9392eb8064700c17ca31c5f4161f00bbecb4b048fec5c00bf9bcdb044d794300b9dd62e908a185700bd760f622397e6200b768cc5329d74e600b9d16c850fd78df00b3252813db4cdbb00b1c0ddfb3c7b0f500a9303f2430bd349⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨372,101313,0xb71ede14715ee29000000000000000000000000000000000000b38de7df78d61dd000000000000000000000000000000000000ad80428e188a3ee00bf78dfbf5fe844a00b9f58a03992e09d00bdd2bb880ba64f800b92c1a52e24a58e00bbfba4afdb6d48900b725121eb1687bd00b9d1ebde7a5784100b3ba843a5eff52d00b724bd96a5d097500af411accd8fba0300af0b4f714bf5ec000a54ea3e91f60c63⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨452,101527,0xbbd4fa63ac83d2000b735007a33d6aa700bb2191047a9461300b5708f25446c9a800b9390d97a8e81dc00b3647f4badb1ac900b719f76fc006df900b1010641dff89b900b34eec8600112a000ab38265fa25eebf00ab29f90f82011e300a145c142dd25a25⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,102650,0xaf8ad0dbf81825200af976e4eb9704ca00af9fb75117952c400abd018c2e0dc55c00ad0c64a9c175dd400ad211a1dc7fc2de76a51c7e64451c92100a72ceaf3cbb66d300a78d8bc639fd56d00b924f5864ff239900b37c2557d22dd1300b764c7005a3f69000b1be0f7ded8462400b57954ebd367cfe00afa55c589e13fc300b347f14aee7ea1000ad2e3e3a7b88dc100af6c5ac54a5b21300a7c8aeea4e5a80b00a75985bdbad8a55009dd76dfef5d5127⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨283,103571,0xabe0d71bbf09b0b00abeec868bc683c40000000000000000000a92be2bed21efb400a956bbe0f406b1a0000000000000000000a1d24adcf5eb83900a3a27cfb92d73d100b5647bf114a558600afc97544423de3000b3af05bb358620f00af0ac5a8b5c159600b1c7446c0b7e76f00abf87e3c0c4c1a800af933cb7941c86a00a973417c73a199600abe76cc002cef2c00a5241e5ed3d439c00a3ce81d809f9a8d009b2d15fd69799f5⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨347,103678,0xa92e5ad0d90b1e1000000000000000000000000000000000000a598a752ecc59b90000000000000000000000000000000000009f864fe949300b800b1b33d95e16394c00ad153d7d3649c6100b10753f380cc51b00ab441baae5f538400af17abb9806f86900a934e96e0640faa00abf4d8d3237d7db00a5c6ac2daad743b00a9329efd8638c7100a141b08eb55f28300a1168b701e3b54d0097503ea3da58762⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨422,103852,0xaf0dd6338785c0f00a954ab1cf1ad66700ad45bfbd2533f2300a78d2b8e6ef70fe00ab582c8953d97a600a5775d53e76a3a900a92eee14a9b3fea00a3087aac875884900a56021385fd677e009d3ecb93ad42dae009d3a57c1975f98a00934ed263e8f38e5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,104904,0xa1a0d2c6ad74b2800a1ae1b23e072a7f00a1b6d466e96b6f8009de27578256329a009f16a0e10dbf389009f2bf018940c6647697290315dfd41560099368f294cf85570099993e9a5473ea100ab5050d6756b99500a5a2921c5111fac00a990dbc325fd00100a3e0b643144d9be00a79f15915835e2300a1bcc5e8894016200a561b9d60505e6f009f3975c7f1d8ce600a183a25230b3ae80099d5a40a10d2167009973770dfdbeb6c008fe999c51e16a02⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,105701,0x9dfe9f481bf3f50009f06aa08ce1c6ba00000000000000000009b3a70f9fce3af3009b66ba8e9c16f38000000000000000000093ed244a9d0bf5e0095b3fa491375b7800a7995e80085e87500a1f86d3bf0cb0cc00a5e52d40d9d115d00a120698c2033b6d00a3f6ca3ce1b53fa009f0bc8f857988ab00a1b5b48a47e4c0d009b8433dba1ef6ae009f05232a858618300972eeebf70c75b40095f645b6d5e1c43008d3c4d7525dd5d5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨324,105679,0x9b434cd494db66e00000000000000000000000000000000000097afaba4a799fd1000000000000000000000000000000000000919ef5c0b29d8ff00a3f550b2bed6c79009f32f41babc986300a329b0f7a622427009d604fa507ba9af00a136a47def9323e009b4a3e54c392bb0009f11c07aba5e9d30097df7696e82c351009b4b1a6ab0b4b7b009351927096cf8780093311eebc35927c00896529f95c1bba4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105759,0xa13842418875990009b7b4c146224c53009f72526fd2134120099b28fd508887e7009d80cf744d553d70097945a72ecd47e5009b4db50a5616e9100951989e0f9e3d3e00977febfb159d466008f546731362ef3f008f5b236075c96fd00854cf8d4fbd6b41⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106431,0x93c94a44a2a7e8b0093d6fd0d0db55b70093e0214d34f99c800910bdc730925ed4009132427ac6aaaba009147f7994c8f8e8008940f9b70f6aea5008b649d41f6dac39008bc6e08aeb10b6e009d81db5103424080097d3800f320c805009bc58cf6609b38d009708d256d9cceb60099d055e7d387e510093e62f16bdd0ddb00978848a85903a670091559bfa633dfaa0093aecb24a605468008d02999550ee9df008b78a2912310ea60081ec92968e05110⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106678,0x911b241e5b4fa03009122e808d2c21df00000000000000000008d625b8ce7f85d4008d90f3b01144f150000000000000000000870db889728725a0087fbf63561942e20099d1077065fab750095196fff6a70aea00991146f6c13f3bf00933f576882cfda1009719c69f889df8c0091283b4388aac4d0093e9a56bdcb506a008daf768a62a50ba009126345d86927940089575ee79f449b40089041ea7d01c9a8007f45aab561de0a9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106088,0x8d5ce094ef2c54c00000000000000000000000000000000000089d0e9cdbe337570000000000000000000000000000000000008379dc6c474c0c20097130da284f119f00914d291d87976c4009545085768ddf7e008f7c9f4e52fb80a00935212db573062c008d64313df32acce0091291a6e1a316df008b01f0ca5d0cd63008d65411f5d6981f00855fcade838eba70083bd4bd60052daa0077341e8ccd992d8⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105957,0x933d9794b1ac690008d806eaa455b412009176e48bedffa03008bb625b797cb0b7008f82ba39b607ded0089934c3377a51cf008d4a467fa455e2b00870fa604fb94f42008966e0d5d84960a007fd5a5b35af38f1007bc67ea6c7f5eb2006f93e69e1aefef4⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107256,0x8580895dadc2d880085932eeb37acb3400859dbdb84e77feb008169a49f975215e0081c63289c5d33cb0081f3c37f256b63c007730842f6b9e375007b6668bc51ca2e8007be953fbec45916008f6723178590b7b0089b07bb9428d88e008da02d1b45223e30087e17055805ebd6008b9d3de017c2ef20085a4ef5a930e56d008947a1ae5fb1cd7008308466d804669000852a12649656cc5007d1b5cfdf4e990a007386d6968f77f9b00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109257,0x818ae446ec2a61000819c017b15158f200000000000000000007d754ff15c96266007dd1b4ff07104ef000000000000000000071cabfceb48cb3b007771948df4987c2008b7fe92a3b02f760085cabb07a5b86b20089b40988ee96f140083f37841a6480b70087a6d042afd35f90081a75f0631259e800854b2f1fd178eeb007f055a924955ec0008142de936d5dc470079247d7fe35b6840000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110563,0x7d97796eefca0e400000000000000000000000000000000000079a09093414eb460000000000000000000000000000000000006dd90c42aed1f9600878a60f48051c220081d4dcf5e5b06df0085bab566aec5935007ff85db3038446b0083a8312db762f00007da54c20d969034008149acaee2513e30079f736b63aa969f007d42924eb006d780073b9d3230910b920000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111589,0x838aeae64a24f58007dd3a72585131500081b65ff69e5cd6c007bf072ed1464238007f9bf65f494395500799292e3599c6ed007d32b1d39ea58f20075ab067a42a8992007907443fe258afc006b1ac24a6663cbe0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 93091240870813692665799438664515993380121230701683198529519107

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
