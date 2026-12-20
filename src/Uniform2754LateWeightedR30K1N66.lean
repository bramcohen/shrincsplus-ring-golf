import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,66,30⟩
def factors := Factors.ofNum 4265 5142 4425

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d342fc2fd453a9c00d342fc2fd453a9c0000000000000000000d542fc2fd453a9c00d542fc2fd453a9c0000000000000000000d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨48,65538,0xd5d43d6f7b84391000000000000000000000000000000000000d731277c3c2f325000000000000000000000000000000000000d764a309ae9ef4600d910473d76f8ffa00d50897338190d9a00d96b6eed0b9b91c00d56150e22567bc000d9e49db56acc83700d5d4bf2558ba5c400db424b5a340410b00d732ca53d1cd06700dba4f6074392a3600d770c30adab884800dbc2f07d3f335cf00d30660f48aa9456000000000000000000000000000000000000d7212d9fa1d8015000000000000000000000000000000000000d778ad11b690635000000000000000000000000000000000000d7b70982739d09600d574eac879b49a900d54702071eec46400d5f1b889f51d0d200d5b48fb4e92379c00d74bb2c8714f40a00d7217f0a7921ec800d7b89ab33e29d7500d77abadf1a0365700d91dda3ecea9afd00d7c6422fec59a0c00d91ec203b4a595500d31a6837ebfaedd⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨139,65538,0xd79f28ea153feaa00d7568954dabd89e00d7c40903ba87fbe00d77210025f775f300d7d9827afccc64b00d778b43dc9378b200d7cd28047e9228d00d755f7baf4e4df800d76c64cfff9bc0b00d57ecdefd9bf3c800d38a95d9ac9fa3e00cfa971473dabb08⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨420,68892,0xd5f560a5516c21500d5fc0ae51da536900d70035c15d5e80400d5339f1ea128d4100d54bccbbbfee88d00d559937da99920100cf8cebc41f9c2a200d1a0cad23b932ad00d30ba563655b4ba00db894b2cac953b500d75866f6685c95a00db6c5a1708f809e00d73a532e0fa39af00db3a5a8d29c9cdf00d701b37d435cd9600d9e2d1e97416a5b00d5625171d7a65ce00d91b9ca6be14d3300d32fe8511b91ccb00d39917cbdee7dac00c9ad865c2479dea00d5f1fe25adb20c700d5f8a86579eb21b00d5fd09031702eba00d5310adad70231f00d5493877f5c7e6b00d556ff39df727df00cf80c2e0ee493c800d19ab660a2e9b4200d3089b2a990690400d91334d515cf81b00d7564879263a1a300d7ff64eefe4bc7600d7385cd244c744000d7ba66c7cfc9f2200d700023d717fcf000d754ff6c33e1ee100d55fbd2e0d7fbac00d590e11c9054a3c00d32cde184f3d11500d10b2c47dae40df00c992903a9e399a9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨630,75997,0xd3f907cc0af597700d5000ca9e3366a00000000000000000000d30dbf0d7f156be00d32224476c50d460000000000000000000cd22eff58e9dde000cf169fb4ce6b70200db04667c75c663f00d5b886e7a3a05a100d9b312138866b6300d568b037fa1104400d94d39bac7ad44600d5027c37c3319f000d7bf4a99fb8779100d32f86e6f9707d000d5b74e1feca4dac00cf80c23943217a100cf1fb88901912ea00c702804dd9e07390000000000000000000d3f136c9016446500d3f83e4be8fbc460000000000000000000d3082ebc204810400d31c797e8887b240000000000000000000cd0bb2b5372903900cf0a116002f9ad400d76eddd6b92ed6a00d5b2c7d839a053400d733a022e3d2d7400d563c0d1cbbd14a00d5d88fc0444934300d3fd1694429318400d53e8111b5a198b00d329cb5295384fc00d3399f4d0eb4b4200cf73a130ce96eae00cb8c42f95dd58b800c59e12ecd86e868⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨493,81159,0xd1aab170638d9fe000000000000000000000000000000000000cf9ea342cd47271000000000000000000000000000000000000c9ebddafe87159900d908c3e6c2b1b2200d3b536adc18417500d79cc9d7901b79600d34c98b464ef0fa00d72298d89d5a1c100d1b0134e7e0d7f600d55f1b1f0e7f56100cfbb00e43b8012000d32744e32932e6a00cba7974cd386ffa00cb606638f0c6d1700c307382fc79304a000000000000000000000000000000000000d19e7fe4059fce4000000000000000000000000000000000000cf8e4a8f3f39ecd000000000000000000000000000000000000c9b0b04a7fc0f9200d576b1d46e93e3e00d3ab791b624504d00d52561459518ad000d344890b6ead8b500d39e702caaf931d00d1a3d001692526700d1f76dac8d4e01300cfaa4cba80f333700cfa97c63ff3060b00cb86c1677c4a5cb00c7ea3c54513b48f00c1a092dd0c41688⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨418,85369,0xd34046b61b4d2c800d160770f7952dcd00d1dba7599f2f59900cff7c29f72150a700d139b241ff2d87600cf2a7cafc05fe7f00cf5bffe19b98c8e00cd08cb0368dfe4600cbfda1407ee677500c75a9f519c1670a00c51bd2d87868af500bd68872cd042b36⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨286,89154,0xcb654629c04baba00cb6fd61b59df0d300cb76c5fad14349600c7d9a06f7254eaa00c91241b8fd1f8a900c92797699d474bd82c11e66861e249ea00c34a8543b35401c00c3b5d1e925c777100d340e604295e02500cdfe908d18724c800d1c21ae54c5c77100cd59c94378c394600d1135640f6170f000cb7b7fdebd8112900cf1295cf5aa450500c93521348483e5c00cb519147fa23f0300c3f77cf36be675000c33c1d3c5f1abb400bb0cc4ea6a97f4000cb662808de08be600cb70b7fa779c20000cb77a7d9ef005c300c7db49cd0e959c000c9131667cb3fe3400c9286c186b67a4782c12393abf77813c00c34c3b6fea9505400c3b788155d087a900d19aab3cc0eeab400cdffa2ed9105bda00d121bde436fbed600cd5a8588b59dd0300cf6446e9066743b00cb7c61bddb3e25700cd66d6ac3dcaff300c935f5e352a43e600c9c2dedcbec7ad700c3f9331fa32778800c1a2258f0b61e5b00bb0f67c98af64ab⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨396,91914,0xc7bab92808dc90000c7c703bc84d4e970000000000000000000c530a832880155600c55c9eb8deeeaaa0000000000000000000bdee72173e666a000bfd000815d0e4a800cfa6893555eee8100cb4c02c6ac5c56100cf1f9297635eb8500c9b3ff371779b0d00cd55aa6bfe0009000c7cf90c3a446f6500cb5194bf84c100800c579e3bc323d05500c7bfdd0480c51ee00c143af8c649787100bfc2a650e773e2500b76f1f5f3bbbde00000000000000000000c7bc9379a411bb400c7c8e34747caf0b0000000000000000000c531e3069d998b200c55dea99fb4deee0000000000000000000bde9529af3bb2a600bfd0c7cccb30dcf00cf0ef3b726cd3e600cb4d676e17de81c00cd730f3e42cf9df00c9b5cd936be92db00cbbac7156a00e9100c7d173dd65f174a00c9b8d3e9195dc3300c57b3a6f324404700c727f32585f950900c1443c7ed79ae8c00bf2c4a3758b12c900b75488c409113c3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨468,93062,0xc516741e0964b19000000000000000000000000000000000000c19e5fdd2c14176000000000000000000000000000000000000bbac1cf2510b7e800cd08549941895cf00c79d4a7690fe8fa00cb640a5e53b061a00c70cc9650231cf400c9a435879f610cb00c51c61e6f47e86d00c7a03e8b40dd7c200c1cd6fc10a7644900c5185d4e0d2493400bd67a6dd9d8ae8c00bd1c4dabbf0ba5800b3a81ea524681be000000000000000000000000000000000000c51daecac0352eb000000000000000000000000000000000000c1aae007e6a6750000000000000000000000000000000000000bbc09e3e74c70d800cf2a14e6931797000c7a75b069f840c000cd9180713efff7000c7134e06c3771b800cbd9dd1d608ac0e00c523a159c7693f600c9d56487a8b5c3f00c1da0c2dd2cb66700c73c29b7f4722ed00bd738c112bf66c400bf409ad69d0072300b39b67993e86821⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨958,93472,0xcb6ed2f34365c9400c509888c690823100c9ebc21cefdf29a00c35829a0ea9b73400c920266c150b19900c16a42b7ef465e600c718e475e10ba9b00bf1dc8aaa88f02a00c3695558c700e2000b98d23eff7fe53c00bb6c511a1b8a32400afff3da2a2022dd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨596,99000,0xbdd2ece9e50484900bde165c34ae749100bdeae70079a0aa200bb25016ab2b2df400bb50d218bef4aef00bb69c935345303000b3a1a720d1165f200b5a5925d996115200b712ca764a3be8800c72c325d096e0f500c19cf2ab90fd79000c57b8e7a5bd266200bff7888eee9819500c3a255ad7972a5800bdf160c0544987c00c17d986851cb5ae00bb79a0c71defede00bdc78d41c13bfec00b739f663ac1ed5d00b5e9f23ba6116cf00ad81248432a4086⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨323,100115,0xbb26cb7d690dbf300bb2ef44396d19de0000000000000000000b789022a783971e00b7bdba1342b34f90000000000000000000b14cff536f18fb500b32aa014b91d82200c37e028aeaa868f00bf01c945919be6900c1de8cff816970600bd37fba08b835eb00c10731c8e901a4900bb34a25ae6847e300bde92f40314665c00b7e0c92bb64dd0700bb3bc0a852d8cd300b39a93603a86d9e00b34d7121efd5d0900a9d994c7cf14526⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨381,100277,0xb77fb2a4699d002000000000000000000000000000000000000b513530ed031590000000000000000000000000000000000000af1cbfca62ebbaa00bfe48147189e58100bb4431090b2770100bf2f8c3a67b763300b9890f6bbf66a8000bd4f7a157bdadc200b787955fc15dd2300bb3a81e91a5e61f00b5303eed7e0fdd800b7983a85793be1f00afd13608de7b89200af9f15e98bcb2d400a70d79e5cbe5c31⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨459,100535,0xbd37cb18ab1bc1200b79cffe75bf2dd300bb8557bca629e9f00b5f2bc97f6da4c500b9ab5e41feec72600b3ebb933686e05900b788f03cea35ac800b16d5cfee9d4ce400b3e28a15b08d34e00abd8917c6a8aeec00abded60098b39b800a3126ad1f38392a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,101686,0xb119c89e24475e600b1227bd664825aa00b128329c977556e00ad56e944050829900ad8a93699d76a2800ada8037d97c184c82a5c5fe3fe15ab1000a7d558378280dae00a933d0d3bf98ca700b99281f978cf96000b5066bb51a0353400b7ef8a3de3fae5d00b337b108cc42fbe00b70a0d9e7194c5200b12c1730a15698f00b3d86ef450e985e00adbab19d90a040500b1109a73f28d75700a9609482c66becc00a91a5fc59de510d009f95a6ee8f83b90⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,102625,0xad622ab6bc850b200ad6c0086f33c5220000000000000000000a9c99fed7b5975900ab03ca4632e83190000000000000000000a37b75f0945a18d00a54f705ad25193400b5fa1e31fe4e4fb00b14629399608d8100b535394f9463e1400af80f302d8e400700b34b7dfa49be7dc00ad72d932529114b00b12ba784f8e67cc00ab1864ecb048afc00ad767c7110648af00a5ce33e728e365400a58516fef53a67a009d097b47a0142d3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,102757,0xa9cb2203b4fc116000000000000000000000000000000000000a74049a5f031967000000000000000000000000000000000000a1478fd6aa2486f00b33f3f7ea5d1c3700ad98550c358612c00b1864a987e7abbb00abe2e27636c939300afa47ad5be704cd00a9d49ea4180f7e800ad7fd73ea82e2ee00a7622b27d5a1cb600a9e48d6f156516f00a307dd1789b7fef00a1eb3b3e92812a800993362d7b4be155⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨426,102963,0xaf98f809ee4200a00ab0319b508acc5e00adf2a3d42150bd200a93174f75f03d4600ad0b1f8899892a300a725e2a8beb6fd700a9df7a9c856f9df00a3aa6cf48d5b09900a72002cd27d3154009f11fbc5e78a7e7009f1feff025faad00095424d30a63ceed⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,104010,0xa3524e54b95dd6600a35cb496c5fa7b900a363891578728f1009f95bd198914b8e009fd209b3ec6e06c009ff46544c70f846829910a8e1ce2c7c0009b14844997d236e009b69548d07661b100ad075f1acaa7b5200a748f3d2ca94db800ab3d17cab63fdcf00a57e1fe3385fe7400a94d29e86b817f600a36830525da3d9500a721f97ae4ded9100a105194f46c428400a34a60eb643f93d009b9d3ca3060296b009b5e307e052f9550091e76acae0d9ed8⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,104783,0x9facbfaf78c0909009fb88a1271cdc7100000000000000000009d11fe47f14eb01009d365e960196246000000000000000000095cd94571eeea8c0097912a610975ba600a94b8afea27ffa200a399eefb853d28400a78cfeb15406cc700a1da4126589b72c00a5a18aaf2a25247009fc0bf107f0de3700a373289f2d3c01b009d4e8eb49e4cffa009fcaac4fabe25d30099127e05e33b5310097e7dec49a9f9c4008f434ad0fd4c708⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨329,104750,0x9d18a7d5c33da250000000000000000000000000000000000009983b837d86ce600000000000000000000000000000000000009392440bcb2e5a400a5a453a9ea306cd00a102306cfa58c0500a3f862b730ee7a6009f2bd1a678dfb2200a30b11a4fb0e2a1009d1e5ffa0051936009fe05f7982b57df0099abc657e0fb0e6009d2c4892936856b00953f005b947ba1b009538671c76dff89008b7c7f204c00616⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104833,0xa30f1d2473b207a009d4a53a7dc505f100a144db9087e4c30009b7ee2fb1d98021009f56981385bb00900996b22944aa59e2009d2f6cf8d108fb50097050a38463a5d100996a07a5ebcea90009152bd19f7705cc009172a372d94b3b5008777aeb6d544572⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105476,0x95aafb98e737ef00095b748e97b42e260095bf7e9b3bc8cb0009303bb79091a22900932755c8b4580c000933b764adfa3c9c008b57f3ad93468d0008d6f24be269f999008dd0ed07a008b71009f5afd7d874e7b30099a5be1e582546d009d9c4061ac975970097e3a99b71e4110009bacb4323f230250095c4ee6a0919df70099729272929cc810093481c64beebd1e0095a8673c0cc2981008f0778d246639ce008da5b3da360a9fd00851bb70eb73d96c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105689,0x9305ae35b9221d200930cd62959eb70a00000000000000000008f4b9ad43eaac09008f77ac8c1b14191000000000000000000087b4d089c07367b0089cafccfc271926009ba3994fed63f730095fcb8c9a3a750a0099f170ccd39f5f40095236d9baf6be390099035d1c63522aa009311bd56c9345bb0095c940228475558008f94824058c2dd8009316f0d47b21bb3008b3f8eccd8d1401008986fe25eae4bd6007d30b468694a809⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105508,0x8f392ca9aa170fd0000000000000000000000000000000000008b9bd4f3130862b00000000000000000000000000000000000083e87c711a896a30097e9d7832e54952009328ccee3334f7a009722e6d6f7da5d5009154e77db44502c00952fee9be1d5e59008f3fed421434c0b00930b638a0238c81008bcbde157cb88dc008f3ade4e22b6227008719b252a32b2830081c41ae0726778d0075bb134802f006f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105948,0x951c298ae32509a008f57bb31d0fbe8000934ed3d2916a977008d869b1218f651a0091571bd21182f89008b639f7c1b4f39e008f1f67fd6d807d40087cc774a33f82a1008b24dabde63277a00811fc851438e0020079abd062a132f2900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108016,0x8743905c045ba5d008754019ed95173300875d50eaf3129a8008312f77adbbae8f008361690562beb22008388078a4dd7b8200776398975fc83a2007bb2d72f3701199007d29a47f77007fb00913d28a18e51e10008b7c8dfd12c99b4008f6be701afd47e00089a26068af435e1008d626b4f1c86e5d008763a8d92267850008b0d8f5ab483c260083a06d5de6d9cb30085adeff5557af04007d5911c8ec8a7620000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110816,0x83386074e58bf1b0083471013b489df500000000000000000007f038b130bfe75a007f4f36d19213def0000000000000000000730bd99b6e858da0077c064dd80e5214008d48005f9cdf7e900878551a2656475e008b6de364871d11e00859ec40b930dafe0089581357260812c008350cf097d2ca360085fe6e5e9657a2f007f7ddbb5ca764db0081b988750256cfc007963d329fa21c1e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112768,0x7f2e8418c8036ed0000000000000000000000000000000000007b133aa18826fa90000000000000000000000000000000000006f1432d6324d3b70089409961aa571e5008379b132a02372c00875f6eb0df1e99400818b11caec0b54900854481978919c77007f39e823450f0e50081dca539b726de4007b57c0f1066535b007da92421f1fbd3600750c05ba009a7520000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114075,0x852ed3fd98cf117007f62fb6be318143008347b630caf170d007d6df35753af1c3008128d681a18fca2007b1aa436ecf5828007da437205915e08007713655c2c4a64b00795316c3f8376c5006b4a30666878b8f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 813095168650583718753476800285820154214381476116695527063954475

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
