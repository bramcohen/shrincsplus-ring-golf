import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,35,28⟩
def factors := Factors.ofNum 5247 9686 5916

private def p28 : Recipe := ⟨0,65537,0xd17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨436,65538,0xd7b8f08ca90999800d7ba490418bdb5200d7bb2b407493a1300d7ee21f4634c81500d7f8e2fffd910be00d7ff03a5cafc5e600d729eb5624638d000d780ab9d156fb9800d7afc12e5c0d0f600db2200e7f1f480300d717cb92cdc341800db74ba6056a4e8a00d76642e6f620ad700dbd3e5f3aa4d57a00d7bbc5627b9191400dd1969288ada2da00d90173871066ca100dd2fca55387a1b600d7cc921090c77eb00dba58afa93066ab00cffd01bdef6a85f00d7ba509182ccff700d7bba908f2811b000d7bc8b454e5707100d7efd40f757016a00d7fa951b0fb4a1300d9005ae06e8ff9e00d72bd8d154318ac00d7829918453db7400d7b1aea98bdb0d200d976b6bd3bc9bd900d7189a7b36a588d00d9e1ffeb1cf764500d767544063cc93200db2ed64b90e4dc500d7bd25675554f7300db6c94fccda359e00d9024c94997894b00db876c3171c796d00d7ce7f8bc0957c800d9f6e345b93829100d10d0d391a3f60b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨589,65538,0xd7aeb9a2a27cc8500d7b167138fe93d10000000000000000000d74b0ddc812073300d756c0557393d520000000000000000000d33f2adb38248de00d3ec751d1a89f4900dbf91c948fdeaa200d7c92ba3a2185a300dd03577fb3ded5200d7d0a99164bdfbf00dbf82fbe2f22a7900d7b33b814d6c75400dbbc2073c76655800d75e45be10330c500db2c765d44bd7af00d5350c344d21fb300d521854600038d500cd0383517deff5f0000000000000000000d7b1b1b2b84bead00d7b4612ca23b96e0000000000000000000d74d95b52a546c000d75950e178611480000000000000000000d343d227359fcae00d3f1b4693f19e0f00db4ac830a28aa1700d7cc04df2262e2500db5460feb93aafc00d7d3ac7eb5e5e0d00db4b9b4c893e61200d7b636fd518b7e500db25091d33a6f0600d760dbcf7bc221a00d98c440646079f700d537da5da741e4e00d36b9e54416709100cbac76f8a67e530⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨347,71943,0xd5e918d47f83520000000000000000000000000000000000000d52164e68afcad4000000000000000000000000000000000000cfd486f04f51ed800dbb09e6b79e6bb100d77598284309a9400db7df2cd064f30900d743b4aa22532d500db35ae3461728f600d5ed059553efa2300d9b4b1527523f6c00d52e039790b48d500d7b6d70881e18dd00d16a1b281c452e100d130926759399e500c77b824d48f3255000000000000000000000000000000000000d5eda7744da9404000000000000000000000000000000000000d5237e04131e184000000000000000000000000000000000000cfcafd1f968a01000db1df64b870b97200d7792e7a0ccd1d000d9fac0b2036f1a300d746d1b83f3dacf00d99c3c7b6ea27a300d5f19a995f2348c00d924157b00cda6c00d530304f4bde91800d72647324d2536d00d1661c489044bfb00cf8667139945bff00c75a5945c7b3d05⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨452,79263,0xd940b909de9e7fd00d5958f5d5aa8f2200d90086a4ef5a05100d53a716d5f6fea100d770bb09c83876c00d39d364ad12eb4800d5c2457df9ba10100d1a0f35460218cb00d3710ed3c057e7e00cd4e9801ed7040400cb50462151589dd00c32428bafdfbf9b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨493,84976,0xd10cf4d232b918b00d114446e249351f00d11911a64cc39ee00cd83654da6c45e900cdbe5ae8695ebac00cddff309ad5bd7a44c581d0fb7cc429800c91892835e352bc00c98025efd40201700d7a13f60eb8112100d3526d6e397de4b00d733b44ab9e810100d1e3b9d23c11cb300d58fc019ed5515900d11c571bc88391200d3ab928e748f2fe00cdf5445f335330600d120206ca16978a00c9bf8998c77663300c7a66207479ba2300bf40fae2452c1dc00d10d8f16af663e300d114deb2a14077600d119abeac970c4600cd84a59cb38bb0c00cdbf9b3776260d000cde13358ba2329f44c58b35829b5220c00c91a154f6dbda0c00c981a8bbe38a76900d716ff9034b862b00d3530e83198afa600d59dc827bfa879d00d1e4a72784e416d00d50e0b8c6af30b000d11cf1604530b6900d32364d7822486f00cdf684ae401a82900cf8fb93eac4297c00c9c10c64d6fed8500c71fc58d0f361d400bf450f2e46b05ae⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,89064,0xcd578184ead2c4500cd6083bbc9271490000000000000000000c9eb96dcfa84e5c00cb18fd19fc468f50000000000000000000c3207aee762986900c55afa5bf4baff200d52af027e02618d00cfdbf8b19ae60c800d3a44f465f3676f00cf4388b4551c1c300d303418db21faf900cd66c64953e997400d10a8b85400f88500cb3066e500b7ac400cd6debc6fc1a93100c7025d846e77c7d00c3ea999766106ac00bb686159c16a2940000000000000000000cd590745c6ae0b800cd620d0de7c8f100000000000000000000c9ee43b182d4fb200cb1a605b3408d8f0000000000000000000c325b3f216d09d300c55d8699a5d59b700d3911a63926805f00cfddd4139fcb31900d31b9d64357e63700cf44d6045207b9e00d15f56c3f29ad1400cd685209a55c0e800cf6bd08be68feb200cb31d24c009118700cbf8dd3a1c537d200c703c8185cac59b00c352d6169fbaa6300bb68b24b78c0d81⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨626,91331,0xc9ad0e4e9d10fcf000000000000000000000000000000000000c73d78df18e8fc5000000000000000000000000000000000000bfcfaf53a6b5e8800d185bd99c4a41e400cd331f98f04080c00d10b42601bc5f5b00cb96fbbffe4bff000cf410e7e3cd8e6400c9b60be110c05ab00cd416db6965377900c7633e7935a7bef00c9a87904b90a0bf00c1e7c702f98eefe00c112103df946d0900b757eead6522a5a000000000000000000000000000000000000c9afd78d6b0dfa3000000000000000000000000000000000000c73fca0c22d7533000000000000000000000000000000000000bfd68b73bbb507000d105ef4a146bc2700cd34f78e0babca700cf6956fee47f96800cb997b57b46d7e000cdb3c88bc80cd2e00c9b8dcaea0982a800cbb744208e598b300c765aa49939537800c9250479abc0b0e00c1eba0bdbf130d000bf7cf737cd3765a00b75325018a1c401⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨677,92877,0xcd44211effb107e00c97c09f15f0f13d00cbb6e7ddf07623900c7ed2053ccec17900cb019c31129b28700c5fff7a39e0985c00c7f020371e0674600c37c918b3fa079e00c52a774254580dd00bd6b83c567af3e300bb73e5e843875b100b1ff1a2c4762e72⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨494,94774,0xc3017edf2154ddc00c30a8dc8cc0dbe500c31080c7aa1158500bf21e13d60ec26300bf57b1d12ed20a900bf765b85e00ce0144b5e7c489390bd8000b93d1a7ad36930d00b9ada1ca78c62ad00cb1dcd263926fcc00c5bb9b2086b9b0c00c9772f3aeb98dd200c51772a975b613500c7a56e371d14cd500c3148e62f9c94de00c5792bc4e8ca80300bf89d0aa2fc55ba00c18439b4af163d600b9f2801ae541da700b7df08d47eec3bc00af52c36d42e40b500c30636749757b8c00c30f455e421099700c315385d201433600bf29dd08b5a243d00bf5fad9c838828300bf7e575134c2fda44b71c101743ceb1a00b94a0a18c99e89a00b9ba91686efb83800cd5d4c1a171986000c5c2210fb4543c000cbca89d922b073300c51bae7b2730eed00cb018789cdd566500c31945f86fcc28f00c7ccf75e48027d300bf91cc75847b79300c3da7a06b37c4e600b9ff6fb8db7733100bb24baf55a4f7bb00af6f01e09549dd5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨832,96392,0xbf164f7d17f02fa00bf1fb87f368c3db0000000000000000000bb457c94a99dd4800bb809ffbc5720620000000000000000000b3694b377681b6e00b5919d1339ffe7b00c73cb16e4b95d4b00c1e814cf708f58c00c598ed6acc7f44200c12e4ad2c79ecf900c3c4987d22cb57700bf264892e540e5a00c197413d4164a8400bba81fcc2f8350500bdd0104cdf9695900b7262d4816b461000b51a76dcd50e16500ab90ac92d19c5e50000000000000000000bf2159f3a1a8a0500bf2adee29fddd660000000000000000000bb588f6b03fb26100bb9456ac3a3d6f60000000000000000000b3d8604d1f94fd300b5bacc9d07ce30400c9830d59aca0be100c1f768c81a0106000c7f3c729e6ae0a700c13859c5428433c00c71492eef7f322300bf3181fcc958d7700c3f1bbdbbd4be5100bbbc3e762283d2f00c11b94f5f9e195100b73bfd2f7c9c41d00b759380524e397700abf21515890351a⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨940,96948,0xbb34f42f8f85d62000000000000000000000000000000000000b78dc28724c8daf000000000000000000000000000000000000b11f118b5d1e3cf00c35636ebdab2acd00bf0710992f50b2f00c1b81990b1f8a0e00bd44eabe77b3f8800bfe74a5b4bba0a200bb3d13a49f6039d00bdbb348510e1f2e00b7c8c6d611d1c4f00bb050904538bf2f00b31d3781219404300b13f04d15d8e60100a785d66f5cf9fbf000000000000000000000000000000000000bb4947aac4bc1cc000000000000000000000000000000000000b7b29671bb73c02000000000000000000000000000000000000b17c4cd514a73f900c5a23e5f80e91ee00bf14ad5a584d7ac00c50cf01f5bc15ef00bd570959cf82c9e00c329c6802a167fb00bb519ebf7d156c900c10ed5e8108112d00b7ef08cbc2d473900bd3f0765299baaa00b348f8195f8b97200b385e503613761a00a90601ecc88154f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1125,97058,0xc1c1f289a4984f800bb30cef7bb1a4f600c120ed38e11cfbb00b97a6713478ef7500bf3ec6ba3458e8d00b773f622561264f00bd1dd618a092e6100b507798679a3b0f00b93f8ae76fe8a7f00af29aee0d9bffc300af79cba21087ef100a3dca686aae485f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨649,116661,0xb55ededcceee7d400b56cb469c1131d400b575ca66f7e072e00b14d1153193eb4c00b18a34989c5503f00b1ad0a7a250495344a9084ef4bc504dc00ab4a5f42428988800abc06aac1ce5d6f00bf8ae43f75d3a4900b9d3a36688eecfe00bda5bc5ff51dd5c00b7ddea6ff93f16900bb7f13a4c00f0fa00b57bfb15414718300b9193da6197684c00b1c32571d2dfac600b3f82d2070272f400ad04549a39564cb00ab1ae6ebafbf88e00a121154758ce1be⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,113978,0xb16edfdd2ba30d200b17c4412a84a10e0000000000000000000ad76c319ea2227500adba3f7001403a90000000000000000000a56cd51b261a44a00a795812bb6a2ea800bb7f386fbe30c6b00b5c36d77c169aa500b9a2f0e110abba600b3d9109f983e9e500b788827cf96bd9200b1859f001407e9b00b52f045f3a165b800ade74ffa57d40b900b1303a0e3532fb400a92c7c1cb5cd31400a735ff22191b405009d4397500cfe0a1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,112291,0xad939831e8103aa000000000000000000000000000000000000a9c78c509f67803000000000000000000000000000000000000a315874dcfe714900b7865ff8a54f05600b1cb96fcda4f47900b5b1de6cb3c421300afeab54c8f253bc00b39fc68f08e464000ad9eb1b9270f1f000b149991b516d98a00ab058849727f00200ad547c0186db96300a519cf7d11097ed00a35612ee3972b6600992f9cca6297455⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,111535,0xb39e29d1088a42000ade55245bdccf3f00b1cf00520e20c0400ad048839ce678b200afbce5b772bdd7100a9b7b79f1c01af800ad5bbffd3374b9600a70655d7674693300a9509fbf8f43903009fa275cde1cd8b9009f4787fe6605a110093dafeb4fc86697⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,112291,0xa5a1ba441c1bf9100a5b14997263017600a5bb81b9543f4d200a188a569fb5605500a1d2d67c7a8777400a1fd1c7acd62a5744990d1e9779d2010009b68e910be562cb009bea729dde6a36300afbda05ce5c0afe00ab023a4fda99d1400adecef540cee6c300a911701e9d4c33300abcf8a2b0ed8d9600a5c2781403e2ca600a95ab6bbd28b1f100a30bf7dd457094600a52be95727b58d1009d1cdce18aa0503009b2b64ed0acfbd6009136dc93e2d70fc⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,113257,0xa1b7ec33861feb300a1c784bc017ccf200000000000000000009db1e4b72956650009f016e86914424c00000000000000000009594010174b28f60097c2293be11d7ce00abd600516732ceb00a70d6358dc9f85200ab020da5fd6286900a51b69b8a51b37e00a7e43fc4eba8d3000a1d26787d9cf6b400a571547794292e7009f1c7b4a1ef42fb00a164308160308a000994c2cc79cdde3e009767a562721e245008d6bf1cd80593c0⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨281,113434,0x9de0df8fac841b70000000000000000000000000000000000009b05f9c05636cbf000000000000000000000000000000000000933a16ed317f7db00a7efc77e4e637f900a31a3920a3e024300a7104f0e73b4f5000a129890347306e400a50107d2a35cb8c009dedffe287d2dcf00a18e2c5208b7279009b2e141c23a88b2009d8dcdc9ca30cea00953c14974054c0c0093940428067783400895ba2d2adf6a05⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113505,0xa508b53cfaef386009f2b4550196a39a00a32285432ffc9f6009d3b32c41215fe100a11172fc3827c7d009b0417c2575c6df009da16dac72c237900972df5c439cfc1200998abff9b2b2383008fddb0eca4a264a008f764d0ab0e53a6008504d6af464b89b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114222,0x95f1e7fa42ef68a009701c3a98419b46009707a4fc3522d7a0091d782a779ec30d009314f0613a2bdfe00932c3895d9bbfcc008959724b6a777a4008bbff31a9256163008d24ebe28fe205d00a118f9269368c56009b3cd4739fdaa95009f3176e374e1d590099499277dda44a2009d1a7e82d94161300970b89db739c72a00999fe4f524edffd00933ada48e66cc270095669d5c81810de008d50a68714e4e81008b4f71a336d25d400816e30a1fe303a7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114608,0x930027b6e52700c00930922652c0cd0600000000000000000008df6855661ee096008f294ddbe5b51900000000000000000000856e5825f1b559c0087f682b57fac858009d1d7ee1282d6f2009740f4eeb25dacf009b356be2c36a45400954d393dedeadc300991edaa6405438d00930f50d20753e370095b07a2aa9844b2008f478ef3ebf6bba00919c65a3bac8a16008973f1b0ccca4050085fadec8ac970ce00776f344a61fa344⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114370,0x8f0a3d1fcd0cbec0000000000000000000000000000000000008b189a69ed2dbc3000000000000000000000000000000000000817d9a14a03a49700991cff7fc0d12df009340489da18c800009735cf5928e9d7d00914dfa960dc05da0095210fb83e36269008f11a46cb9972490091b89aa1a32fc02008b463a6c35498c2008da7c99eded09930085298cfedfc8a59007d2c4a844ff4b3e006f430f7c60b0280⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114365,0x951d40723b2c306008f408fc24f14da2009335869eb388356008d4d313dd7a39b200911e54777c85e70008b0c76486cbdc4e008da6c8f79cd22410087235516b3d6b8a008969fde6eedbe99007dbcf5f2448f258007348b6d72818a0d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115808,0x85b2fac001eea020085cbcdf214c5f2c0085d9dc472aa077d0081354f55c00cfa500819892211debdc90081c9705702ad663007512e7f159dd9a20079502b34cf055f30079cc34c2571617b009118168841fa466008b39114b0237428008f2a3e77616e97a00893d73537081cb4008d08af6bdaea6060085e3701bd1cce5d008965d530c1190e90081e84fb02e91cde0083d008391fd0787007b0ac4a0c38078d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118063,0x81800003a1226e1008194c696b38edd200000000000000000007d0388435e0ee9a007d600e0329c73fa00000000000000000006f9e2449974c01100755aa5909f57d60008d044747d6151ce0087208063381eec8008b0f4731b49294b00851d8973475e8860087d484d54f290c50081a289bfb4e1a410085370a9bf544f99007d990966d76b2de007fba1eb3d1ee468007713153974a2b130000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119758,0x7d55e7fa580d45100000000000000000000000000000000000077fcc78789eb21c0000000000000000000000000000000000006bab0ccee8b0a360087cf5aa2cab2b510081fe66fed07708a0085dbf6f37851696007ff15c30fe9a039008394887dd44acea007d64fd8b0b3e0e900810a84c2bada2f900794f1edf8a63a74007b91b25a5185f8b00719e6880eb94a140000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120993,0x8390b898fb531fb007db76ad811e0638008196ee248eeff3c007ba69bda182cb24007f53fec23fc795000792768465969b92007bb25504a53bc210073e937cf06e74e8007734c9385308e1f0067fe874c65d57a80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 94949502858718809874741806282370479531190996648565624631849985

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
