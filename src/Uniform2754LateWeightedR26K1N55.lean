import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,26⟩
def factors := Factors.ofNum 4294 5322 4478

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34e4a9da399cda00d34e4a9da399cda0000000000000000000d54e4a9da399cda00d54e4a9da399cda0000000000000000000d74e4a9da399cda00d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨64,65538,0xd5cd98ba8531731000000000000000000000000000000000000d72c7cb21845d3c000000000000000000000000000000000000d75d71761fffd5400d90c825d049ea9600d504f0866c0fc0f00d9666289b19643600d55c6bb5f80528200d9ddc4f333bd7f200d5ce1a70626796400db3d7e17ea0d51400d72e1f89ade3a7e00db9d9746eba281600d76991774c1965600dbb52c28fcab9ff00d1a06c578a69dde000000000000000000000000000000000000d727d7010b63fa1000000000000000000000000000000000000d780eff59c0b3fd000000000000000000000000000000000000d7be941b8f258c400d57ca0c5bde53e900d54eac34b604e0c00d5fbfcf5dcc83a600d5bec3dd9facdb500d7527515894082400d7282b4581aa35d00d7c138c6dae719800d783102af8d171900d922a2bc74f482e00d7ce5531151243300d91f0a09a2ae56300d1cc083db6b9993⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,65538,0xd7a2899a279edf900d759a7e2342324b00d7c6dba44440fd200d7749b9c700027800d7dac628444cc6700d7799af41abd58d00d7cae8551a2438300d75334014592abe00d762840b036512d00d5695d03249c5ef00d337681ef03252a00cf3274ad7053525⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69207,0xd5e3a27b53415c700d5ea50d01d40f1000d5eeb41c0c5ead000d51f87729fe670400d5378305eb669bf00d5452d44f7f6e0e00cf30d6a2dbbc99d00d16685a89064c5c00d1d6627a70129bf00db83bec89e2815700d7530398bc3337700db650e479a02f2300d7334a68630e3d900db3113ffcb926e100d5f1b1676e3e50800d9cc9b75d5ab4e500d54dd9218d2423400d904731a70c9a7e00d30d6c39a49230400d328a6a18f7231300c93041ee8f6bc3400d5e10ccc161d67e00d5e7bb20e01cfc700d5ec1e6ccf3ab8600d51d973f82f0c4900d53592d2ce70f0500d5433d11db0135400cf2810ac3bc613900d16222ad406982900d1d1ff7f201758d00d918e8cf994507200d75160ec0feec1b00d9037857b66b92800d731c7f4c89222a00d7bcaf6b2ec895800d5ef1bb8311a5be00d75113f7264097e00d54be8ee702e77a00d57de698a66e9c900d30b3abbfc948eb00cf921e8059deb7800c91f2a8f54ddef0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨586,76579,0xd3d19b92d89ac2c00d3d8795d245f5a10000000000000000000d1dfe3ac48bf7ba00d3037830118c80a0000000000000000000cbb218551841e1500cdc9af1f5d65f3c00d9efb33ee9cc45700d5a21d8624765b900d99a3bc80ce0f4200d552c12f5407af700d935e986cf2bff600d3dd35419d84a4500d797725cc74ef7d00d3104c7732724a700d581c33c065544800cf45bd85912d43f00cd993545c5dc88a00c561dcf9b622d490000000000000000000d3cbe7ee19d69e400d3d2be11d1246c80000000000000000000d1d7ff1c467085000d1fee4084db3afa0000000000000000000cb930dc3012bf7400cdb8cff092caf2800d7699a298c1444000d59dd1b0028558d00d72c70002a315b300d54f18eee51580b00d5c74f849beae3e00d3d774bfec3c2f900d52cac9e1ba926500d30c39ac22a483100d31d9fa8340354d00cf3ce415949d0da00cb2476fe171d7ab00c523cb16c7a8ece⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,81871,0xd178e0641beee4e000000000000000000000000000000000000cf61b99e2c9a45e000000000000000000000000000000000000c964f0ba4b992aa00d7e426759562a8c00d38e5e6ab4a739800d7757279aea13a700d32b830b1e6134300d70307ba9f05ffc00d17de87b2ecbbfe00d5325886c358a7f00cf7bf31cb9083d200d1efc132646461f00cb4eae1fe5e378200c9e300dca04c1d600c153d873d31f24a000000000000000000000000000000000000d17068e87ee37db000000000000000000000000000000000000cf56b6a1ac83db3000000000000000000000000000000000000c93f57523adee7f00d562cd2e3f3fe5d00d3876342c6e50c100d512efcd05c43d100d325ce05c8960f200d37eba4656bd32600d17563fb00f53ca00d1c7382efa5556e00cf70ae73067b85100cf727d2286bae4e00cb39a7c992372ca00c75c97aab19465200c116cbd1c5d5f01⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨463,86131,0xd3232ce3489609400d136afaacea4cc000d1abb118683421a00cfb6e63f063f91a00d1158eeeaa003ad00cdfe3622e30670c00cf2c714d796321700cbb529afdc116fc00cba29cb11f4006900c5f4404c653d6a000c379b946adc53b500bbb0f669c5c532d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨321,90030,0xcb229b1c53f07c700cb2ba21202766d600cb318fd7b33659500c76b6887b30e3db00c7a939d226221cf00c7cc72db0f4756a6cbf6ef787630d35000c1c93875477212500c33209d592a69ee00d310d60179bcb6e00cdb05d17ed94d9700d17a343ed28e6c200cd20e46f5bcf25700cfc67086912be9f00cb3599e40078a9100cdb7f6fd157270000c7e2ccbe1e9874a00c9f86a08aba462200c3616cd255ee57900c182b5cd13b34e500b9302abf989a0e900cb235147a4f134900cb2c583d537725700cb324603043711700c76cb4c3f19fd4300c7aa860e64b3b3700c7cdbf174dd8ed16cbf76639f4c4a7e500c1cba1469dab0ad00c3333e3e3dc31b200d1643712e38808c00cdb14039a4286ef00cff0e1b5c07231400cd217ec816491cb00cf2c211b4a5212b00cb36500f517961400cd25b8b7c3f5a4c00c7e418fa5d2a0b200c9599e42f44788900c362a13b010ad3d00c105a578bb7688b00b933564e9cd1c17⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨436,92992,0xc755bb15f2e2d6600c75fe512899f4680000000000000000000c3b88148f50005500c3fee067e3001e40000000000000000000bd2cc028987030600bf3248e9e7d27d400cf57ee292e29d4e00cb0cefe9ee8aa2f00cdcd9060722662100c95b71b859eea0a00cd0c4fefb2b44a200c766f87db1ae8be00cb005977cda61c400c516e610a141fd500c73f715dd7c8c6a00bfb4bd8298857f800bf0416e48d4edf500b585cccb2b01a020000000000000000000c7573dea3768cce00c7616c1d3e5606d0000000000000000000c3baa5380d4d9a700c5008f7cd4973c30000000000000000000bd2d656169cf00c00bf338a62529838500cdc210a6bbe3ea500cb0e0f338b6533d00cd2feffe0a834f200c95ce67f1a28dc100cb63081932dfb4f00c768826721fb02100c95612656b609fe00c5180dccf62e6a900c5b083b3e53fea200bfb6391e4c767f300bd623c48538ae2400b57e669486a2f7d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨451,94325,0xc397d672c85a2fd000000000000000000000000000000000000c11dbec9c053b9b000000000000000000000000000000000000b9f7d63d73ce91700cb99cec7771da1600c73e8f9137c335300cb0f9347a8289eb00c596c6b31d5895200c938fc5ef51fc2f00c3a1425ac721d3900c72b943e295c4d800c1423639c93e5eb00c37d28a41cb9f4400bbc82cb21b328e200bb3c500f60e361700b1b8582c3c03c68000000000000000000000000000000000000c3a1a179d691ffe000000000000000000000000000000000000c1262222d58f840000000000000000000000000000000000000bb0bab7fb895b9700cdd72389b12140c00c74583ecc348ac800cd383802518332f00c59fb6585290bc000cb67d3a3eb2f13f00c3ab1526699144300c95869ddb6ecedd00c14ab112a071a3c00c5b633c92c4688b00bbd90a25a2ea77b00bd6ba6caae1369000b1b64c43290f8f4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1006,94843,0xcb132556a9de7b600c3828ead61ee83800c96a9d7933c58d300c1eb80aa43d160b00c79e99fb40751ed00bff52731f7d9a2000c58620bffc5b53200bd76bd29102bb8100c1d83c8c079762400b7c8fe0882593a100b983a72ff3c48a800ade58d4e56f7714⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨580,100970,0xbd34513bb453fe800bd3e888468568e400bd453e29338ba8f00b967ba310ace1d100b9a1f6f2ccfa95300b9c325c134825536cb1c00864988694200b3ce2bf19eaf09f00b5313cd5a1570d800c5ad9967d8a954100c1240bda19f7f0400c509866db7d148b00bf5b40d15a5a8dc00c31b9c99b7c642000bd49d0614ed6dc200bfeed414c6d2b1b00b9d83441104602200bd104f7a54a9c5f00b55e9e811ef19d700b3f6e46e3570b7b00ab6009585d4889f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,102100,0xb96dc2639cb35d500b978c952c6de3ca0000000000000000000b5c4fcc5282fde700b70456791d6a04b0000000000000000000af53391f37a4f5500b1387c5b48eb7b200c300a978d45d2a500bd56858133e71d100c13a5ed1897755f00bb9437773f3f81700bf4f226901af3a800b980785e5ff00a400bd2a4e00450b04c00b71ae195c76c16e00b96725291c3ea4900b1b7b615e3777ef00b13f21680b47e7e00a79fb35ec19bded⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,102242,0xb5c0f76a652d9bb000000000000000000000000000000000000b32e1627e896764000000000000000000000000000000000000ad137fc9bc3091f00bf317ec1ac173cf00b9947db22a64b1f00bd766eeb8d1310b00b7de81a7901151000bb9187efafab85500b5cb1c013814c7d00b969ae362928ff900b351e847d01ff2a00b5b9b75c20b494500add4ac91d67a10000ad7367dbd454ead00a3be4c2979168c9⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,102406,0xbb7170acbe1b3ca00b5e4a5f19070bb600b9c3cbb7629e59500b51deb2bd08e4c200b7e203c83c29d7f00b30fff26fed875c00b5aa7bbc365165a00af7e1b4319b178000b1ec7d274269ff800a9b8cba50d3330a00a99091e65bcf2b1009fa6b72edddd944⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,103483,0xaf255c32dc997fe00af2efc2bb0c8df800af354e6fdeba63900ab4f881d76fa67500ab85905ddcfec2600aba459cb7d431806ca37d8a1d328b84900a5a1b7cdeb1f77a00a71515ad44a2a2a00b7c1653717aeb6a00b3226c838a5548c00b70f25fe913622500b1514c435ec21c300b51b25aaa5b2aea00af399cf374dd74500b1e39bc9f3699e800abb7e3110dd6ec300af04abb3bc33e4000a73ed6e05351faa00a5c729e2f8abc22009d2bf1c7c3acbc4⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,104357,0xab5d32b8667f95b00ab67a762736bcbf0000000000000000000a7a80e04e233b2100a7e6ff80cc3fec40000000000000000000a13764ff1fdee3200a31db3b989adc8a00b50aa53dd111db000af54ee4d758ea1500b33fa5b34ddf88600ad89d74960425dd00b14da88c666d55600ab6ef03e382ca6a00af22d93f58db72400a90875bcc1b382200ab56b5bae4ecb3700a3920d212df725200a32d7ebe8f8015d00997c57786510f37⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,104406,0xa7ade8828e6667a000000000000000000000000000000000000a51bd7c538ad7980000000000000000000000000000000000009f01321ea15e4ca00b13da76a2fb93a800ab9373f0de8cde600af7d5724520463e00a9d3818fdac75fe00ad90a1a759e6f2900a7b79032edf567400ab619c0a1ed74db00a53d3972ebb3b5c00a7a77b6c2b645e6009fb13a3c2d9795a009f69b3c6446b3220095a38c4e185c8c3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104506,0xad807084e2409a600a7e44db9b023b0500abccca74b77ea6100a7180fb54305eb400a9e208615b01ccf00a5055953365595000a7a289a32f4d51b00a168e9f8322d2d400a3dbb55e069ccd6009b9f219bffcca40009b898c00d8050d4009175e91f5a0f7c8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105192,0xa11e08736bda2a000a126e3049c1777d00a12ccb9c6886532009d4a32255693afa009d7b6b9903661c8009d973f7577574ae009572c37fb9247990097a89053757470100991032f4f71ff5600a9cd55d6d41edc500a521d13bb96963200a911ef6677416c500a34b4a15409ba6500a71a19b97b35b5b00a130b54c22bd65500a3dc3c4ebf1287e009da8bc758fa5dfb00a10076310e279540099363384345c70000979ad1d645e3473008f10c2c2dec9174⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105473,0x9d4a12ba2c0b562009d53e5e597552cb0000000000000000000998ce27ca7147d00099c79c2a5d6640d000000000000000000091b9b158876b0620093fc6fb39aa896f00a706ab4699a658f00a14920ad110426d00a5371faba1cb613009f77b336d9541bc00a3413e65bee4614009d5aa3fa737cdf800a114fb5bf6050280099ee176560aac3d009d41bf31e52cc4400956a4bace9f252f00936273d7531bf7e0085c47ce4e823684⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105270,0x9978c5d65b0aebb00000000000000000000000000000000000095db9128ed835c30000000000000000000000000000000000008ddf922712b607a00a322c83c095ba1e009d6c387be3324c600a1594197899a40f009ba1254e35618c0009f65cf6876c9fb90099819c67f08ce10009d354b43679027200970cb5e5a5ef28900995f38388d9140c009133016b7f8d6fe008b468c7fdda0faf007f16ef96428c093⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105543,0x9f411694da2db21009991b7fd87ef50f009d7b113e189f12a0097c86a0e6e28a26009b82be2870d6f7b00959b28e546c288c009940050df533b27009302d98cbbf72c900953c86ebcab4396008b1918e5b6ea9da0083029c589de2e9e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107362,0x91679694178f31e00917a99307dcb9490091855cae29516d0008d277510e83918e008d7fa6a493e7071008dab1201dcdae3800815b55e39fe13420085a8bd38abf1799008722ba70cf6e4a1009b5770038d80aca0095aa978d5cca0b300998bc9d846bfe1c0093d61d1b92200a5009780d29bd39ec8f00918cb23746566b300952193b72a6b3b7008dc68028b5445d4008fb9b7eeb86b9a20087510daefa9ed7c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109953,0x8d50213d0dc8ce9008d60bb10bd1f9540000000000000000000890b650fa2d167e00895f53a38ab20ca00000000000000000007d05a0b94dd690a0081b5fa4d09b97e80097569799147888c0091a53aab8172b5e009580870fbe5ca3b008fc2a5232d7d35f0093699e1c75a0521008d6bbd9d7988d5a009109b4f71fe24780089930ba267c2c8b008bb9fcecc364c0400835b8f19e67d91b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111815,0x893bc43526d0f8400000000000000000000000000000000000085142ceb04f6a87000000000000000000000000000000000000790dc84e21753d00093441a82e763bdc008d8b9deb2a9190b009165ad02ff406ca008b9fc1a37af6e50008f4a68c76edffbf008948572bcc298a2008be12f2057a0c7b00855f195613a55070087a17571d11f319007f05cbd17ffc4d20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113073,0x8f28b22f442e0db0089686672d5ae214008d436435e443b4400877578ec9cc116e008b25538ef34e2c300851f065bdb1b27300879cde3fda7c068008110d2a43a728d00083490973e73508700754284ca942a4df0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 16845017701035521642837701543098751380484858031270317653971352487

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
