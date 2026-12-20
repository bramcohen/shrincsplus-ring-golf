import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,29⟩
def factors := Factors.ofNum 5432 10352 6137

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d5451ee98c8b941000000000000000000000000000000000000d7451ee98c8b941000000000000000000000000000000000000d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨637,65538,0xd766fadb3639cf200d73db7916442be400d7df1afb31b8d2f00d7a81fcfe85514a00d93f1c61272505a00d91907553749eab00d9a702288fa549100d96ea5545e1083200db10615272579e500d9b2ac5967d600000db05323899cb1bd00d1c03ddc7c387d8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨440,65538,0xd9568989e1df46e00d95905fc80ac61000d95aa7fcac8177000d918b4f6b39e88000d925ab1b854b85600d92d0dbd96fcbd600d306d38cfd0d22800d57b5407ea37e9a00d700f134d63cb6a00dd5f3abf327f22000d9429b0ae9388cc00dd7bbf4de4b563200d95a463879480d400dd88c2c3258fb2400d95bc4c49fccdfe00dd7462128ea615000d931bd77f28338600dd11efa70c5e93900d72a1df14d7368600d5c95e70b0f21b700cd1c798c63fb8b800d957dfbcebcf1be00d95a5c2f8a9c36000d95bfe2fb6714c100d919ffa3d958ad900d926f5c8ab05aaf00d92e586abcb6e3000d30ea96ad2b45d100d57f3ef6d50b86e00d702e6ac4ba685200dbea2a6a402ce4600d943bc04cfd7a9d00dd096173bb0cfc900d95b8842e66135600dd12f7cc98d544700d95d1af7a9bcb4e00dd0579d04af032c00d9330825183d5df00db80a6e3db5caff00d72c1368c2dd37100d52fcec9e5bfafe00cd246cdd23552c2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨353,69801,0xd7a6eda9292989400d7ab5cf777fbf330000000000000000000d5f2501885d906a00d708bb5666605450000000000000000000cf8f21ee9fd026b00d1d906bdd6cc0f900dd5b90949891a6000d92f5754f3dc39a00dd3cb77e2db4ce900d90fabcf79f274600dd0a08453b3320300d7ae67c5bb07c5d00db85591d4b11d0000d712da54c52e6ac00d9956691fec478800d35c2cc32c0a72200d17bde87bf039ff00c91638246dfc0cc0000000000000000000d7aa7abfe4dc9b700d7aeee031bd97ed0000000000000000000d5f7110d511948200d70b2912237a70b0000000000000000000cf98a57a6b8c93a00d1defd6f621e75b00dbea12469b318a200d931a025a20db3e00dbc0138b1d4037900d911cc9f2c1936e00db79a0076c7d19000d7b1fb8375165b900db15b3289e10b4000d7155079cd485d500d9221791d08d74200d35f86a3de7742200d1090085b8cf83200c90b227d8ae0534⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨335,77856,0xd572b2276a86d8c000000000000000000000000000000000000d36f52fc494fcf8000000000000000000000000000000000000cd47d75dcc9058800dba302ef2b4581200d75fa8ea13c3e7200db5399e0b13e72900d7161cb86dad65800d9f00c5603f2b9f00d576e8897a9348900d93379402f903ad00d3872e8f46bff5600d700675eb5514ac00cf50fffd191ba1300cd95f1f658ea39500c3fc7658399493b000000000000000000000000000000000000d57733afc96b989000000000000000000000000000000000000d373ce151746445000000000000000000000000000000000000cd4b933eb1e52e000db299f506ff9ad000d763c0fc1972ea000d9e49e2cc45a18700d7196921ea94a4300d9634e2642cd72500d57b720452b936900d7bb2e7adc610e500d38bd220e19c7ac00d573d0d0de477cd00cf53fefb7cd3d3400cd20d0f2612766800c3ec8faa0d00dfc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨538,83950,0xd909d4cfc35f84100d533adf1614b62f00d78f7d5b5be92b000d3be1dda96c708c00d709086928c127700d30aa017c801c9a00d523428a43c1cd500cfd331e11b770ce00d190dce0673c26f00c9f9967385c855200c90bd54469d046a00bf6a522b507b00c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,88965,0xcf2bf359bdefe7500cf3562aa23d994e00cf3b94f94ac535100cb6e48372ccfac000cbb058aa1e5920400cbd5fd25b0fed7c3ac3220e146fca97600c5a7f60b2d872d400c7223c1403c9a4a00d713625a166041800d1b6b119eefb34a00d581f0c6a445e6e00d1284e29072963600d3d3e9fc3d55bc600cf3fcdb7330853100d1c586131e5e79e00cbede01d157573000cdf7a4d0238ca5500c7522079b39a23700c523d339694fa2400bb9d7186561714100cf2e772e342d6d000cf37e67e9a171a800cf3e18cdc102baa00cb72f36c600779300cbb503df5190ed800cbdaa85ae436a503ac33bf608345d73000c5b05ce00766efb00c7266f7e70b985e00d7138f381706f3300d1b9a6ce61ab1e900d584a2226e2e6a500d12a610c3be798c00d3d9cf53e22767600cf42518ba945d8a00d1d06f6e0ce3b6a00cbf28b5248ad40200cf0967dcac03f4000c75653e4208a04b00c52d5e25f39c21b00bbab090721dc15b⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨657,92761,0xcb53f8e2a7698cc00cb5e82009f6eea10000000000000000000c7a1a45fe31e1ca00c7eb13b11c8b77c0000000000000000000bfa72eaba41885b00c303328b889ccb400d359b2aa9e5584400cf0eb47f222a48800d1d03a0a55ac34200cd5d8df8b3a951c00d10cb0463501efe00cb65d7faf99e37600cdf9c67ebd49cd400c90e0c70dc060bb00cb2d34d069b927e00c3837331f605d3e00c14e92c3b2cad1d00b7d7423f1f45c8e0000000000000000000cb59f6e605db2d900cb648ee773e45ea0000000000000000000c7abfb3134a6f5b00c7f5ca5472b95110000000000000000000bfd73d4ce62bc4a00c30db43f03b1c5d00d35af1451d3916000cf129aab35c1d5600d1d4fa545ef5aad00cd62db3c492935100d110cb5bed952fa00cb6bef06872054900cf0314aa5820c3000c913862976760f500cb39c380f21eefd00c38ebf9f2bd339a00c15b2f2380259a000b7ec7fe395c89ba⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨696,94761,0xc781f3688ce2088000000000000000000000000000000000000c3fd85913deb0ec000000000000000000000000000000000000bd4cb4ef688076800cf90e47e5d922cb00cb3727e8120b46300cf07cc7fdd4776800c989c81f907f66600cd2bbdce18a934900c78b7e0300ec90800cb175d4fc89432800c523bed9630239600c74f03ed6c23fd900bf67606574e703800bd702a3bd5d123000b3b4daf2da1538c000000000000000000000000000000000000c78ccd58870b578000000000000000000000000000000000000c5083d73130fc56000000000000000000000000000000000000bd73b19f9482b6200cf92f24ef69276d00cb3e6391e69e69a00cf0ae22512c3eab00c9937e34d76bc6300cd309a79f89bf4200c79676081ba914d00cb1e1ee615d477500c52d9f3cfd3a5e800c75bb7af79f153700bf7b6f105732c7500bd7ef8e9ba7ffcd00b3d5fabb0279199⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨923,95819,0xcf8b1418557fd8700c76b2b027771e1b00cf00e64920d25f800c5c6f3a95da5fd900cd1f1ca430a463e00c3c1f59085ae5ee00cb03b55fac7b25e00c13a990b477524e00c71ff788c8554ad00bb29b403391ec2200bd2c0d9ef058a1b00af8cb95b073a5ae⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨1340,96837,0xbfb12ca1ea634a900bfc118bcb1741bd00bfcb8dce55dd82a00bbdd1de59f3f9b000bd1b0b6312c314700bd34645d28f829a00b3bd7576303a52700b706703ea95b5c700b7629836830385800c9010feb972501100c38b752dbbee27d00c749fb762b4163e00c1e65536d62442800c568d8e55d9f93200bfd2adacd4a892500c33a85b70de1bfe00bd447a0934eae0400bf3f8d23ac719de00b79afeb19ce172200b598be670df2b7600ad0d646a69a0a7400bfb12ca1ea634a900bfc118bcb1741bd00bfcb8dce55dd82a00bbdd1de59f3f9b000bd1b0b6312c314700bd34645d28f829a00b3bd7576303a52700b706703ea95b5c700b7629836830385800c9010feb972501100c38b752dbbee27d00c749fb762b4163e00c1e65536d62442800c568d8e55d9f93200bfd2adacd4a892500c33a85b70de1bfe00bd447a0934eae0400bf3f8d23ac719de00b79afeb19ce172200b598be670df2b7600ad0d646a69a0a74⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨562,97669,0xbbcb0b087f7017000bbdb2267c6b6fdf0000000000000000000b9091dae843914900b939eab699dd4490000000000000000000b127352c7ffc4eb00b342ff96cfdf80600c50f55d5e3be91f00bf9fded8633d75d00c359b031e03cc4400bdfbe97bef38e9300c178ebde9730b9400bbe65d2b89566fe00bf4ed9d8bd2f62b00b95a83b6973fd6600bb7a8600a95276800b3dc72b04e25fc200b1bbad055b8e71500a928f261bcdc3090000000000000000000bbcb0b087f7017000bbdb2267c6b6fdf0000000000000000000b9091dae843914900b939eab699dd4490000000000000000000b127352c7ffc4eb00b342ff96cfdf80600c50f55d5e3be91f00bf9fded8633d75d00c359b031e03cc4400bdfbe97bef38e9300c178ebde9730b9400bbe65d2b89566fe00bf4ed9d8bd2f62b00b95a83b6973fd6600bb7a8600a95276800b3dc72b04e25fc200b1bbad055b8e71500a928f261bcdc309⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨603,97669,0xb7f6df15e01cd2e000000000000000000000000000000000000b53ffe575d54ef0000000000000000000000000000000000000adbddf4707bf4ed00c11c868c9f9ddea00bbb415abb73ac0500bf6b2a871bd512c00bb0b33cdb7898f300bd8eb8541ae609900b9023f74ccaa10100bb67c1adf95f95c00b570847315e38ef00b7a37b734a0dbca00afc0a78087cc38000ade0cfc3dce4ad800a51c3dc08726453000000000000000000000000000000000000b7f6df15e01cd2e000000000000000000000000000000000000b53ffe575d54ef0000000000000000000000000000000000000adbddf4707bf4ed00c11c868c9f9ddea00bbb415abb73ac0500bf6b2a871bd512c00bb0b33cdb7898f300bd8eb8541ae609900b9023f74ccaa10100bb67c1adf95f95c00b570847315e38ef00b7a37b734a0dbca00afc0a78087cc38000ade0cfc3dce4ad800a51c3dc08726453⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨766,97501,0xbd2c186fee64b3d00b7cc4940352fa9100bb7f8302288e66300b71a499391197c200b9a46cb9069e60800b50f54d0b34569a00b775cbb4512ba6800b16ede3d2a29c8600b39af42aa69e49f00ab4ea3fdf137f6700a9b60bc59ec3e7f009fb46281d4cf0cf⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨401,120832,0xb30a72f79fa0c2f00b315a565fae638a00b31cfffd01a590500adc5bb0bc8cacfd00af107c0ccaf333f00af2a7a50b7bb4413aa5066ba7e5a589c00a7742db73e31eaa00a7fd8ea5144abe300bd5925d6e56c45c00b78a66856d6190e00bb62deff029cfcf00b582c1b3fabfcad00b9330b9fbfa433500b32202958fffb8700b5a5c7a247fe83e00af3af8df9bd8c4e00b14c293f43877a800a928d1293b128a000a7121dca0f5aa1d009d0e7c70d6f61ba⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,117763,0xaf0419bd092f1fa00af0e889f93e7d560000000000000000000a9d963f07cd8c4100ab1d508718287a30000000000000000000a17630e0d02bf8b00a3c180324a7eea600b936ecb5782913600b363f89fab8002e00b747d6960b2f70800b1665c3dc2bd49500b5248fb0f728ef700af15d448d71158f00b1a67f63cbda3b500ab3dd6ab257405400ad7b1df5298bf5900a55154974b2593a00a33742a1fd70413009933eb980ca9d0c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨315,116013,0xab0c4539445ff2a000000000000000000000000000000000000a711f4c4a010e110000000000000000000000000000000000009f1bda75b33361100b527ae9496f331400af52606acabe62300b33cf89290f6ec900ad5b1f9aff2ff0300b1218c959215cd500ab148343bcec20700adaf60e0af0975400a740e75f0468cc600a99787e5179079e00a133981a895a924009f5307a026a10ed00951b58bdbc4bff9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨339,115106,0xb125141fbd8dbbf00ab4e089754c000300af3c8d9a102393b00a9595aa3394d71d00ad230498233eb3500a7141a6af97af2a00a9ae92123fc157d00a330c7c1fd8736d00a5835da3016f111009ba83eec797b15c009b3b67486113ddd008f91723a1fdb8ec⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,115612,0xa1efd1cee03c43b00a301ae1380e623800a30818c645bfcf8009db2425e30f893b009f043a3a6ad2922009f1cc8b4ce272f83a93fba6b2ee49b72009767128cca957340097ea66979ecaf7a00ad28436cdfe216900a74e58f4b3b3db400ab3d843c7eab2bf00a5560339310e93100a91ec7fa6fe358900a30c77ef11a060800a597c4b839430c7009f2c5de13cef58900a1467a7eecd8b8e00991d632b424cf2b00970f81310200d53008d10b54944751c3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨233,116275,0x9df3770a5a23262009f03314f82bd9a5000000000000000000099cb5cbf3688265009b13d688b1fb34b000000000000000000091770715a24c5990093b7def1f1c6fb200a9278e3d843fdb400a34a753185c9cfa00a73b78e97b3564f00a1511b47387c00100a51d9b0278a8664009f09cd25efc4c1600a1a0b48f856f22d009b32b4fdb9bbb3c009d77e868be2ce68009547ddf083a52f1009344d020ee67a3400893c350c69fe4ab⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,116178,0x9b06692e30bf4af000000000000000000000000000000000000970cdf61f539fb70000000000000000000000000000000000008f1fe4e2ae2ca5a00a5289b82f38bad3009f49e8f27c7baa700a33d89523ae5315009d52397bd1578da00a1222e3dac307b7009b0e1a740988b09009daffc40da84fb1009739b20b7e219ec00999848a97ffc4bc00912ffc3f67bfe37008f655ce6ee7081200852673796891481⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116019,0xa12eb927ecaf99c009b4ed4c90848158009f448047040c892009957c5917f37483009d28947ebf7d9bf009711ce616e363290099b4ad27cb8ebef00932e2f79e80fb24009588f27ef056692008bb05ebafb8d6a3008b43410552e4682007f9ec183690584a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116576,0x91eba3cb7100a770091fe310070ab42100930549311e14c36008daffe42628c023008f01360da35640f008f1882b55b9c3f4008374b6161dd02000087564ac2c88e0680087d31a445e700ed009d3037bcea861cf00974f45e842990a0009b42f6eb6732b54009553c9b836c69120099218a17978769c009309629fb6c0251009598d54ee5a8c88008f2727344632918009145c6c6b83397000891121ae777548c00852cb9e91528ca90075ad8a531998ed8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117144,0x8ddb17447e6e8a9008ded44de17d2156000000000000000000089a7508e10a2f71008b00371268a6b6700000000000000000007f1e26b9deba2700083568baf0b56e190099241b27d3d7eb1009340d5375ab1104009734cea608c8eb900914413257652bda009514d50e9d39bd0008df9cd4e314415e00918e2b11872666c008b1d895b7d087ea008d5aa2a86ea954b008512cae07715e89007b659a09db214d0006d2cbaae2ab48dc⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117138,0x89d6f269a62246400000000000000000000000000000000000085c1cfa265628f60000000000000000000000000000000000007b1a1e80c44651b0095172df482bffb3008f32a177b6d5b4200932767e2fd345d4008d36409baabe2c4009109a46dcbce2f10089e54a862c24263008d80250bb098fbd00870b8c76abdd2860089509cb8181ee63007f8e71f99f67e8a007136f23c5aa023f00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117361,0x910a6e9deb12cc6008b24639ebd65047008f18d8034cdfff400892636dfcf9bb66008bf361687b13a890085c2b47c30a6f5a00895c2c7da87b2df0081bd08d7589f12e00850c4d25ebe10b9007747dfb1fda6dd10000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119044,0x8154cc59e731651008169a3082a2ba890081756f8ba06d58c007ba580a4a4eca13007d1e90e07712913007d43e4128d019ca006d952273105c5490071ef6b3121e1d690073531b85b6e2225008bf0cd5ce34e72400870eebc7830a041008b00649ad9f004400850933fdfa357ed0087b36956e8bbddc00817d79a97c7dd1a008512a37ac69f43d007d5b7895b2387d2007f267048436ccda0073892439f1a20b50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121632,0x7d17cdd929509cf007d289bc93e9cfdb000000000000000000077318393ea1ee650077ba95eeabe2af3000000000000000000069312a1ed1289c4006dfedc3cf311b840087b47430be41d900081d78d4fb79e9530085b7ae55fd72283007fc0dd20d2fc94300836929936025561007d33ba6b21fac81007fb9f550215f9cf00790777e1cd0abd70079f9edd80393002006f95652e952e6570000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123875,0x77c9849e12b53900000000000000000000000000000000000007308aa9b3494e14000000000000000000000000000000000000653aad170456cdd00836c5b8e588b23a007d867aa93d5d839008167e060d445fa2007b6b8bc47f03e3e007f202d69a78c9820077e0d3142b2163a007b58540dc0f7d6700737c18bbda6766b0075a238f410aebd7006b315c62d9014280000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125846,0x7f23ce147b74ae10079368587fa09fe9007d1b12fbe2068b000771b15de7614a790079b930d1b61aa2e00736704ab13fdd870075f8c04d68f3392006dd911d187d745900712c427af4540a30061783026cf57e370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 59162922306830640900439105767443929722246143823105719865142889

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
