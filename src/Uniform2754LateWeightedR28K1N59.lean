import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,59,28⟩
def factors := Factors.ofNum 4282 5249 4457

private def p28 : Recipe := ⟨0,65537,0xcf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨46,65538,0xd715dfa41f5ffb400d7169a502705ccf00d71714e9f6ae9d500d7541cd5b30579500d759f0c1291cd2300d75d42d47f23a0b00d72b24f7e064c1100d75a27fe211adf500d773ac040ad23e300d9527338f4b0c2e00d548042f7296a8100d9bd9adb186df8800d5af6f088c5dceb00db22d0ddfd839a900d7176870e8136ff00db75ca07bc3743700d75f5e41ec7ec6300dbcb91f7b9cbc9500d78349ab150016e00dbb44e3c1b5e70e00d17e6f6b6f3c48c00d712fa0050be5c100d713b4ac58642dd00d7142f46280cfe200d750515ba3523df00d7562547196996d00d759775a6f7065500d726463d4c47d0800d75549438cfdeec00d76ecd4976b54da00d5d979de9d3611600d544c085bb75dda00d737c285f6151e500d5ab1115c65c0f400d796f097ff74c4300d71482cd1971d0c00d90555b25bd0a3800d75b92c7dccb8ad00d93f3853adb882300d77e6af080e326400d91a8a3f6b2ddc000d14e2022849ae3d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨72,65538,0xd74e475ba9efa9500d74ff469b9c21160000000000000000000d71a3ddee99b49b00d72207c392ed1760000000000000000000d3819465d2d359e00d504f361e3a992d00db5ed830b7a7efa00d740dd258fbd7e800db766dbb1f7a18000d753dd89794966900db7e8a60046641d00d7511981be0cad300db684cf7b36799d00d72706afafeee2000db0f31ae2d73dbd00d533f8cd3139cf100d5e187ce6bf463500cf264d36cf096400000000000000000000d745b78da1bb65000d747605211f008c0000000000000000000d710af2e9adbaed00d718659ab4a34830000000000000000000d357f42afdbb38700d3dec685728de9a00d7f0f34c91281ed00d73a02f37eb306e00d9099733ba7bc0900d74c2ae20be619d00d90fd14d87fc81d00d748827e4885d8700d900b084d211a7e00d71d582bcba20ed00d781ef5be2493a200d51df32b85e4b6a00d347d674f6df04c00cd3633b1e5c766f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨54,70070,0xd5bb0799a3c60a8000000000000000000000000000000000000d5210c46a98f963000000000000000000000000000000000000d15c905a9a9e6c100db6105759cf4b5800d7340006782fd0700db429c9e46541e800d715079830b380500db11f25731c364d00d5bdfeef00c036f00d99d28633b7d31800d52b05eddc5440e00d7d899e0c251b9400d1cdcf91c5cdb2e00d3550700155301e00cb071b86b083646000000000000000000000000000000000000d5a0891594cab80000000000000000000000000000000000000d5071aaca83af73000000000000000000000000000000000000d108451ece997cf00d7f8ca3bd55781c00d7273e79f65501400d7cebbe14b8e18400d707e1aa050a2bf00d78a0eaa55bfb5800d5a36e4ce42693800d72a52d2e3c688b00d510cf1a37f619a00d55559ad782cfad00d174bf4d34bbcaa00cfd4524fa8efe7a00c92f32d66b10014⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,77539,0xd74194557aa4d7400d55c5a55f3421b500d70ab28c13470bf00d5158c473dd379c00d593fed23033c8800d37c3b6a1f346ae00d50b8faec389d8b00d19b501e39c201e00d3019fea8ed4eff00cd99fc785ad6e9100cbdfe6c5797f3c000c52e85bfebad8ff⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨361,83138,0xd111e252afd854700d1189c8d54c90f000d11d07a9b222e0900cdb669f9c3f584300cdf093804818d3600cf08dbacbeaf8e300c71cf8cff035e0900c97852216d2e57600c9f73c262c5326e00d784a0cb76b98ea00d33dc94026f6a0e00d725fdb0416397300d1d367dec343c9100d58c58eb1249c6100d1200a47f5486bd00d3c120345a4628300cf135f72a2b69af00d15575a8757e1df00cb227427ca59a7f00c98ceda8d1a025100c139f1298aa27ee00d11034c5cd952b700d116ef007285e5f00d11b5a1ccfdfb7800cdb2bc3d23c689000cdece5c3a7e9d8200cf0704ce6e9810b00c712a1aaa21117000c973268ec61bf2900c9f210938540c2100d51935c250efcc600d33c1abc736b60400d3ab9b7f457317200d1d0e48dc7d3b2800d3216ddd1d94a4b00d11e5cbb130542b00d14a6028e6e101700cf118894529f1d500cdfc5e16b55fad300cb1fde5e76d075a00c71700f3c8d21d400c12f28f46c82133⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,86999,0xcd81afe77fa213600cd8a964dce805f00000000000000000000cb32db94ff0daa300cb57d4b95c388dc0000000000000000000c3df774332b902600c5f73cb151e4a5a00d530900da2ebe5b00cfe95cf161d388700d3b8446fe433d6b00cf573d1990f34c400d31aba2552c486800cd90c367b7b21a600d1343cdafa0243000cb705bcdc4bb81700cdd36e8d7e1738800c766af8307af41c00c5cf27ce6d990b200bd817419a8ad7f70000000000000000000cd7c51f9a4017a100cd852e7104d7cc80000000000000000000cb2cca73b402d0700cb519dd821d0a6e0000000000000000000c3ba3148dfd530500c5e3246d6cd30f300d1ba28e7eb9f9bd00cfe3d9f24f484c300d14143a876a99b100cf5327c2986bdab00cf9e1b2eaae773600cd8b54c672e394d00cdc63207af0ba9500cb6a0cf82759a7500cb5afd01246bc3700c75c26a065d362c00c357d97b07e2f5d00bd48eb425ecc7ba⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89195,0xcb075269328ce67000000000000000000000000000000000000c7ab5362117ba71000000000000000000000000000000000000c19cd09459a68f300d1b344eb641e5c100cd5a509455d7fab00d1330b485e720da00cbd9b9ac96f8e4900cf7fd05f49c4b0c00cb0c20bc61f6f0000cd95e0d95268e6300c7d57b3ff6d98e900cb24b2ba02839ec00c379a7f486e13e700c3195d9fa1dcfe300b99379f07c4a7db000000000000000000000000000000000000cb00d02d8231227000000000000000000000000000000000000c79c7188b95bf34000000000000000000000000000000000000c17077f6162f75700cf3c7fd6bbed1e800cd53b76150f651c00cdc0e833ea10d7f00cbcfe51f9d1e1e800cd198fb49c4ead800cb0591b4eac4a2c00cb2b89c54f7476400c7c62f491e4936f00c7b35d4241f120c00c360e76127d131700bf992e15abc508800b948ea1c992b690⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,90876,0xcbac60bc1660eb100c9c2fb17fbf3b4500cb29ed65af1e85300c92ca0849fde15b00c96b5bac689d90b00c7458e9fdedc7d100c77154b56d3aa7800c502f7a49866ada00c3e89f04b762b3400bf26bac8ff9670500bbcc880b325e22700b50d4a978f098e3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92910,0xc36297a8fc3739500c36e1cd3b88363600c375adc16a0b55f00bfb2234fd10880a00bffb608b28ef88200c1128dcccfa8a6274b7cfd13f55312c900bb1367a7497c7e400bb6ea3fa70eaa0200cb6b159ae57749800c71c03b260aa17700c9e794f2c6ee4ec00c56f1fe7a3283c600c91ae74c5cde61500c37ad55f36f2e4b00c709784be4a6a5b00c11fcb57a2f8c8900c32caaf27a8107c00bba67a3e537428f00b9ec9b38597e0c000b18ae1d9b9111f600c36960e1c1d71d300c374e60c7e2347400c37c76fa2fab39d00bfbe1d66cdf5c7d00c103ad5112ee67900c1188ad84e1f49c74b90a01f86f406f300bb1e79d9a98555d00bb79b62cd0f377c00cd7b15a6a0e3f3300c7208ebd8545db900cbfd117b19c27ef00c575163f1b50a9300cb275ecdb2560e100c3819e97fc92c8900c9152b20fcd21dd00c125c863216f6c200c539eadaf9f707700bbb18c70b37d00800bd012837b697d1000b1a98f2b023a059⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94544,0xbf9d1f18146ba2a00bfa9b75940e2a4e0000000000000000000bd09a6cd748ce9000bd337b6bfe0e3420000000000000000000b57e6d3d92cc63100b778c6976fbf9bb00c7b0f0671707fda00c3503a896abd4e800c71de6f24b6346700c1ab5a8b46adc1a00c547224de462f3100bfb27d67089b16000c3350c8285d5ccb00bd4f5e4b4441abf00bf8111656f0482900b909d0c77e5739700b74b58fd08248d900adf5a8dd617af300000000000000000000bfae5b3d5d4ff3400bfbb1baadbb0bee0000000000000000000bd198af379e762200bd43da79add9f660000000000000000000b5d35897865576000b79fc593035513100c9c4047f2203cfb00c35b959445ef27600c92a8047a8c5be500c1ba8495926067e00c7558cc8e31b6f600bfc3fd1746d212700c542aaf7a64ba0a00bd600b56aadb04e00c1920971af50ed800b91e5b6808b2a8f00b959f300eea869e00af3a03f52603f15⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,95013,0xbbee94ba814f87c000000000000000000000000000000000000b95c9cc24842045000000000000000000000000000000000000b343b245b92e50100c3f7e3bbae9564c00bf8683e5e8bc52c00c34bc08f4bacc3d00bdef8657a7dc2b300c17c51a1bf9c20e00bbfa17c33d0281f00bf6b95b825db39200b98828ba17dc56000bbd210daca88ebd00b51c8dc33ed005600b393cdf8bc2c5ed00ab0f78a03a2aa7a000000000000000000000000000000000000bd088a6a81b953b000000000000000000000000000000000000b97e0ede9d595cd000000000000000000000000000000000000b398b3c634243dc00c7070c1e65ef75300bf9c2f1a340bbd800c55a5f239c3a78900bf0684f0a8b03e700c38d141aa855ba500bd0e76ab314ad9f00c17b9b692b464a300b9aac209861e51700bde69aa8eec5c4700b5491acfd0fb2d400b5a599645a3733600ab6f1339a857bc7⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨812,95025,0xc331a36d1a9f9e900bbeb7c8abb94a8100c1925b9bb0f2f5d00bb39e624674f50000bfcc638c0db48da00b943d7caa36bc9300bdb3491c81f242100b5f2e6a6f457f7800bb0b34a29d58ed600b153c608b83cc6d00b1c56ae4bd01d1a00a77be7d66e59032⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨468,100308,0xb59aa60602201ba00b5a7bdbc55bf91d00b5b0570b5daf6d700b1f5f9630656f8400b32189896b8526900b33780ab4b8e0a974ab50366b06c957000ad57371f36b76f100adc52bbc6cf98ae00bf14c31aee6d08700b9785a9554c867d00bd591004cd9ad2900b7c42eea49cdb6200bb7607501667d6300b5b632c80221c5100b94eb0d32f0c22000b34570e8421675f00b58520889b9a3bf00af043b7608c221900ad83753220a1bf900a513d245b016d5c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨310,101122,0xb1f949ba045367200b303e3b30c8b8d30000000000000000000af47431e716537100af75198c613380b0000000000000000000a9020a20c77f7cf00a9d71287408c9e600bb53bb9de3d5ed900b5c741e0cf8ed7700b9a4f9a74c43ab600b510447d2f0bf9300b7c8b8e751a9e6600b308ef73f75c69100b5a124d53dbbee900af939979c0d882d00b305d378193faeb00ab49ea782ec97d600a9f0e4ba6689e3b00a151747bf3638e1⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101170,0xaf404c8fec3c159000000000000000000000000000000000000abbe752213ac17f000000000000000000000000000000000000a5ac0b5d66a143200b7a2a12f5e1c8dc00b31658df9ec29c400b703adb9e09347600b14dd0e1b79df4b00b51b376dd6993ab00af47285bdbc6f5200b304d64ea24ce0500abf003f84c1b3dd00af48a7c6c1575a000a7668607ee3a70a00a728d74eae92465009d71808c44c1622⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨442,101418,0xb505e0273ed8e7300af58dc6a4e05fce00b343c24ae9574ec00ad9bdb435645b3d00b15e7fabc4f9fc200ab8f02ea6fa51a100af3bf8cb978cdda00a91fd111ce7abfe00ab76b1926631e9d00a35b9c26b1c9f8800a34ac09eef30a96009968b7fe7815f9d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨296,102620,0xa7ba7203bed6e6700a7c890975fd5e8e00a7d1d68ab8b5c0600a503be675821cf000a52c715d64547cb00a543a1f25c09dd1749d3e6c562de0b7c009f504fda7c7a0b9009fbbeac40aa839200b1486226b39411300aba9cfdf916e49000af9007f67ab1f7600a9f3c7dacd05fc500ada726749571c9d00a7d827e604a19da00ab6f9a6880a8a3400a5525916b62e1f400a7978e6f20a49f3009ffdc5b494a1136009f82e7dd800fce5009708030047858a8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨272,103592,0xa50d7f478ec35af00a5154e5fb7317660000000000000000000a14fe29a8512cd700a17fdbb8cdf7c1a00000000000000000009b06313af7307a5009bd57a679fef80300ad901f91b3cd79000a9009179dd4b1be00abe3adaaf08c6e300a72b296a92b75aa00a9feb2cc062262a00a51abe9c5e01f3900a7c40631454c17500a19fcab824f6bd300a510eca9f189754009d47246444e827a009d04349c09c28a3009353175fbf4ed53⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨336,103712,0xa1530f97bf9144a0000000000000000000000000000000000009dca52910e94dbe00000000000000000000000000000000000097b83c3fce94c4400a9e891da273ea3400a53714c6207789f00a92781afddbc3b200a36b8eb3195886e00a739bfa56d9b76000a15a68ab07a4f2900a518ddb932ec017009dfdda332d4414600a15802a16a96148009969c4b350749bd00993af2cdda2737d008f7bc4af2408192⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103865,0xa72ece916d582c000a17e4322241689800a56d881ec854ead009fbda7270a4fae200a3823d6ba87f24c009da547d85a7e4c100a1541c70e3b3209009b292640a57596d009d8c036d825b4d0009567f8322df34ec009563b5e2bd91b63008b5e92aa1346615⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104558,0x99d8b6fec4088340099e6fc94dee0bf20099f082cd270016a009717fb8de53364600974082a4974005f0097576be51b86676008f4f6a9990771d60091771bafbaec6710091df04e6a6bd03600a373c927ca40c3a009dd414c5ae8e42100a1bcad469d71da6009d0db67ea593363009fcebb05fcb9d9e0099f6d177888c10f009d8ca9920ddf0f5009765d1ebb1a65770099b7e7f4366f513009310764cad6b63400917e948742e2843008902aa6e04ad924⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104823,0x971693487595fe300971e9fc63c3557300000000000000000009357c043a247d9b009388b87a83573dc00000000000000000008b986e102f243ee008dc793e3ba861fb009fb064ff4d61a02009b0f77f9536af29009f01ef3fea99b780099387177a398744009d0d1f0f60b394f0097242505f6fde4a0099d70684366cdf10093a8caec12c2c8500971867adcb820a2008f4222a5f123e61008d5260c4654267f007fd530c475b1db8⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104629,0x934356c12c477630000000000000000000000000000000000008fa10edd21b853400000000000000000000000000000000000087bfaff69ebb10e009be7bb8d40264ee00973216a7eccae6b009b2397aa3abfb6a0095615c181b63c210099312c7b095899f00934ab349071639700970b4c934dd130f008fd54002a2947d80093359612031bc4d008b147a3875798e4008551363425b58200079326d533df4ffb⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104960,0x991207d2829bbd000935778de495ef0f009745874245a09a2009188f76511f864a00954ef04c5bf8885008f65cc5b3d6ac2b009318444d7f0e967008bca1e676c01f75008f19f58494904dc008506cf442f3d13d007d1c46970129ebb00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106857,0x8b3d3a58b7ded41008b4dc55ad9c72ed008b57233af791b6600870965b99abb0a000875770e6b0bade500877ddd062db42f1007b44bd1209c8396007f8d1b41d0c1a0e00810fd0680a47d6f00952987dcc117395008f72205ff50ebde009358b405e1e152f008d9a56c104f04b1009151a47e68f6901008b5d85181260ee8008f00bc25c9540260087962303462fae100899035ed4005f0000813b201c5e13db50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109511,0x872bc9315885bc500873a58401f8c3bd000000000000000000081e74ecbd87826900833e418db247025000000000000000000075e936b4d02ab24007b997bd99707bb900912c8c33ec239b0008b71fe4217c5f49008f52e30fd94350b00898deb6e10bf28b008d40d401ac8ed13008744009d59c6c3e0089dc230fea1651700836c3b1eb251aef0085940db9efb3ae2007d44f28f74f3a0b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111398,0x831c8989b1d91f50000000000000000000000000000000000007dfbf36a1a725d300000000000000000000000000000000000071f8763dc83f440008d1f8698439571300875f5dabf853f32008b3eaf8209df6c30085731ddfc2032490089284ea5109d458008327a7511c23f6c0085b3ab543acad5f007f40e2f4e2ccdb7008180349fa5739150077e98749bd748a10000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112666,0x890a087e9c8fcb30083438195d761a2b0087232ee4d25cff9008150dffd3bbbe4e008509c0e4f0fe220007f05153d099d20700817953d23b7f2490079f80eb3c11f85d007d3018a1ebdf905006f2d894ad8c69d00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2256377070361270259262544516448169913757436232754539278828455421

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
