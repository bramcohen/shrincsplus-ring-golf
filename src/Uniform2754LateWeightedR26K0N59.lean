import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,26⟩
def factors := Factors.ofNum 4282 5249 4457

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨57,65538,0xd5d0021e78564a7000000000000000000000000000000000000d72e2d236f656b5000000000000000000000000000000000000d7600722ff4488500d90de126f4f46ec00d506445373996b300d96838398cd45ca00d55e3320a06de9500d9e04142c7484ef00d5d083d4558c6d900db3f3b06234e50a00d72fcffb05033f600dba03d2701ec10300d76c27242b5e18700dbba0cffe99446e00d1c6d31a178ec0e000000000000000000000000000000000000d725054bce52df8000000000000000000000000000000000000d77d69d0855264c000000000000000000000000000000000000d7bb3865b0e078200d57952b393f2bd900d54b7030ee61b7f00d5f795cea0be33900d5ba74fa5280ad000d74f8d621d8c9b300d72558685db877c00d7bd7d5c98355b400d77f828eea7df6500d920800341cdc4300d7cac2293173fa700d91e830b96157ab00d1f11eeb043c1a7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,65538,0xd7a0c389cd3baad00d75811774e2157e00d7c53b83d9e808600d773302e1c1f0a200d7d9ad4a843819700d778c42d6e9750a00d7cb1558d25ced000d753b9ef40474d600d7658c6ce148c8300d57086f032efd2b00d35471a3a234aa400cf5afe4af11949b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69094,0xd5e94a6bba812ce00d5eff4f3b52395800d5f455c0ba52f3600d526401a24aea6e00d53e45259040ab300d54bf4c9d89824600cf50470cc3abe1f00d17a53d76e82a7100d1ec685dba9eeb400db85367454f4f5700d7547cb1f5ead2200db672e4a8aae09800d73562e8a61cce400db33f7c6cae354d00d5f75158d28ca4e00d9d3db72444f53600d554a412e8f8f8000d90c3ef941e86c600d3191ce39d660f400d34ee0bf20eecff00c95a0c917385ccb00d5e66c87cc4e62900d5ed170fc6f0cb400d5f177dccc2029200d52416a7b97e6c300d53c1bb3251070700d549cb576d67e9c00cf4658c2f6f351200d1755cb288265ea00d1e77138d442a2c00d91612e33c0a5e100d752adee6ef3e2e00d901640b73c90a900d733b7585beebc700d7baa1350fbb64c00d5f47374e459daa00d7518caa2dcfb5100d5527aa07dc8bd400d5839cad7f8e4a900d316a1512a37eb000cfbf3a50b4824c800c9458717c790b15⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨604,76369,0xd3ded65d3207a5b00d3e5c42bd1bd6b00000000000000000000d1f40f29562723300d30dd6102deba6d0000000000000000000cbe406ed7d1783a00cdeb54eb3fc2e2700d9f7ed6a8b3c5d900d5a97cad7b6434900d9a274de8ebbaf100d55a0a386e1e83900d93db3c250b7a0a00d3ea8af1ac2609a00d7a4dbb27c2f5b800d31ad849537d16c00d593dc00f11553f00cf59ae924bb2ddd00cdd0889e8d1719500c597813599bd84b0000000000000000000d3d8684170d647500d3df4d93c1921c90000000000000000000d1eb10a6ba3fd0c00d309409f804c0e60000000000000000000cbbfd1a69cc7fef00cdd7b2bf1b66fe400d76a7dd2cf7ec2b00d5a4af3a97ee90000d72e2d1acb240ec00d555f05f9fe1b7800d5cc32689b6012500d3e40e91a14bb8700d5322aedd7f041900d31634c4b893aac00d326b29f9cdbe6f00cf4f65ac99a5d1c00cb471afd7426b7200c54c1eef703fdb6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,81612,0xd189b0ab07dd3cb000000000000000000000000000000000000cf76486be2787d0000000000000000000000000000000000000c9920a0465ddd7000d7f367aa7b01a1a00d39b6fb2dba5ef600d782b24f7b3bfff00d336a94aeb0a5a000d70dad48787267c00d18ed69e64e9d1300d54172931041f4600cf91390b4ad76d200d307d416af65a9200cb6c7af97b617dd00cb15e78a59d71c500c18fd5be413dbb7000000000000000000000000000000000000d17ff72ecdf3c5a000000000000000000000000000000000000cf697d641cc4ea6000000000000000000000000000000000000c9655f0af014a3400d568e095f6e00cc00d39382f2742fac100d518b3a5348d1d100d330274d74b9c6c00d388d9f70fe1a4600d1850e7b1f4110800d1d6e1eb43d447e00cf84238492dfac000cf849cbb4443fd500cb5393c5c45def400c78b4243e5afd9600c14392402c75593⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,85852,0xd32c961f20be62800d144c6e78fce3b500d1bb4d3d5bd4cbf00cfccc5d65c8ff0c00d12165a572aa32c00cf0db9a4a1c5d8c00cf3c1ca802b9d3e00cbd43c96cd4f99500cbc0b7586f6123500c71a3a73a567f0f00c3b6eb0619607e100bd0615d14c15f6c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨307,89706,0xcb38f196df00fdd00cb427cfbe7fc80600cb48c1bc5971d0700c790189032ea35600c7d24eba086111b00c7f808b2d49314e74bfb0fa848c086b200c30605489e6d21900c35d62ec30cbd9d00d321028d6e4d11f00cdcaabd222d600b00d1925f98db4748c00cd3401d3f146d6e00cfe6ba9f33766b200cb4d070ad7392a800cddc7c20c3d067600c907fca68d2864300cb188842fe8f18d00c392dae13a7a9f200c1d08243aa3cbac00b97827f5ade9b4e00cb39b67a437ecc500cb4341df4c7a4ef00cb49869fbdef9ef00c79183f705e50f000c7d3ba20db5beb400c7f97419a78dee774bfb95f25ed937c400c3076493bc0d60200c35ec2374e6c18600d1764f59142b7e200cdcb9f019fb558300d1062cd9aa0d12b00cd34a7a7925a75900cf3ecf69b7aa50100cb4dcbee3bb6f9000cd3b60c248becc100c908b259f6a5d1100c97c820fd2415ca00c3943a2c581addb00c1376e38b3f271900b97bfdb570212f7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨420,92590,0xc7774869243655f00c7822928c3f45580000000000000000000c3f016129a0574800c51e2a441374f4c0000000000000000000bd69ea13e44b5d700bf652ad48a22bbd00cf723bc3bd3d52b00cb2207a6b1f111900cdf37ef32dc181700c978fd9c42b15f500cd24bc2ed56a12b00c789bb4f684ff3a00cb1b4382699ae1600c53791b9080a72c00c76995d485a52d700bff92220c84b05500bf3f453296d5d3c00b5ed9bfb8bbc6930000000000000000000c778e98c9fd903a00c783ced9d2b84710000000000000000000c3f259c3f3d7a0b00c51f5aadea10fa70000000000000000000bd69010070aef7800bf665223e7d20b700cde0944c9413d1300cb233e76aa8c16600cd4639502161f0900c97a90e34c635e800cb80200315e86f900c78b641a903b1cd00c976b8f03dab21f00c538cb61434522d00c5e4d978e4dbec000bffa8ba8f84c1b200bdaf16fa44f649000b5daa8149e12986⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨457,93848,0xc3c8d6f63be53a6000000000000000000000000000000000000c1479675fe6474d000000000000000000000000000000000000bb32f863f7c1b3400cbc13f58d2650fe00c75df7b8283616d00cb2b872ba084a1d00c5c201e100487b400c95c53911ef303100c3d312caebc146c00c751caf1d2c68d200c16f937db5dbe6c00c3b74624667736e00bd0df2b345125a000bb853a0499b8cc700b3198da61d7147b000000000000000000000000000000000000c3d427a41346e05000000000000000000000000000000000000c15153112bf0121000000000000000000000000000000000000bb448cfa2256b7300cf003d25a560ec900c765f0c884b8f4400cd55af89fc744ca00c5cc487182660e000cb8d5a3423d627200c3de6bda3372bb100c981560a2bf90f200c179694d11b2d7400c5f519bbb6032e600bd179a593d34d5700bdbc02570f7b97100b3155c506b8e039⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨978,94322,0xcb3137d520f751100c3b1ed8272a2cf400c994dbaa4a66cd900c315e36a7e1fcf100c7d343cd74c776700c11ed06ae424c2c00c5bda5106e29ad200bdb5e09cf8fde0400c31409a4394e8c200b918e31fa8fc53600b9eae65d51c28f400af41538f3166d15⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨586,100196,0xbd66f60dfc16da200bd728e869c3686500bd7a2c21fee335000b9aed32c5336a6d00b9f27e9fd5e279a00bb0c86a52fb546b74b31b4863995c3bf00b52150bc55cfca000b57c36e55f53b9600c5e4a996f9cb5c000c14b11e9b74fe7300c52e34010ff285b00bf8d88621a38d4000c346becb422575a00bd7f5c63107375900c12202b032a900900bb18c26e3fab31e00bd496bf21ce335c00b5b3d86d81956db00b5435e2b87fb45900abd98f8a2036752⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨309,101320,0xb9b42d2b92142e100b9c0e6a6e4f90490000000000000000000b716098b40034ef00b73de09d2e30f330000000000000000000afb59ff5184af5700b18e95c79dd322a00c3289cf5a67768f00bd8db06d0d7e4da00c16e825438a30d000bbd9f51d66a14cf00bf8b83784c81dc200b9c9c3aa9f0ec4d00bd6603d4f92698a00b75866049f39f7c00b9bb0060932f3e400b315d769a1eddc400b1a6b6c27df7cb800a91d0c121c71d44⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,101464,0xb711f628d21a7fc000000000000000000000000000000000000b37a4e986e96249000000000000000000000000000000000000ad6b9a156d9835300bf69d7855abb42300b9e143e8ab89fe300bdbf5fc5dd7ea0b00b91f705d38b12b100bbe57e78e581e8200b717ecc4f30b09700b9bc4a61c93c1b200b3a50e0a1a6730200b715fdae835069e00af2fd77604b77be00adf7721cf19910800a53b0343610f5c3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨433,101650,0xbbc09fe0671871900b72788eea5634af00bb14a3fad7f805800b55ffd20880b72d00b92a91d1249d5da00b353c515cb4652f00b70c5a373f2f95500afe89538715feb900b33def4be4f0eae00ab285aa093a57fc00ab1b3d08e835ac300a1375d271b4e2dd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨286,102723,0xaf78cc86670c00b00af84d27156628ae00af8cb7ee58ddaad00abbb700f23a68fd00ad004360b0fdf1600ad13f23262b0f9174a5141674614658d00a72155be93099b100a77d12cbce7680200b917cb8c08b303a00b36b4458ab62e0300b75488d06eca26800b1a9f5f14951e2d00b567e634477224400af92192851b012d00b338a090c53110500ad206fa6975398800af5ba84ad739f2700a7b537d7dc8962700a75031671c9b377009dd0479c8bd0a69⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,103558,0xabcc7288f1ecca700abd9bf5e5bba31b0000000000000000000a9205fc4ff691cc00a949316d15433010000000000000000000a1c9f2a72b08fac00a3979b4e37dd6f800b5545593912cb0700afb55c1c87bf9c700b39ba45d90f2a4e00adfe4f6240a5a5300b1b31564f3aa11e00abe3029b1ffe89400af81e76ccab466300a9645c7fe6db28500abd44261c9f9f2200a51ad3e0472ffc800a3c8970a243cdc8009b2d3b189ee82ce⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨325,103566,0xa923048da9358af000000000000000000000000000000000000a58be5d2584dbfd0000000000000000000000000000000000009f83f8fae5bc14e00b1a01d02bfee1a200ad09a978549559800aff839f68b60bfc00ab3710705100d2e00af0c50b30a7bceb00a929496039f4b4c00abe21d42613680b00a5b7dfcbd1c01ab00a92932860a5f92a00a13c57784b5c10200a118622420eb73700975590f174fd197⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103632,0xaf02c4a461f472a00a947c006f8bb18300ad392f725dcdd1700a77f3126c850df400ab4c15c757f60d900a56bcf70af87f3200a925e6f508eb4ac00a30291c0ec07a0300a559566400525f8009d3f5b7fbd174ca009d40310b00119f00093420addd7f3a98⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104255,0xa189ec76c8d1c9100a1963fa282e56fa00a19e793cb8413d0009dc99e6fdc4195d009f081344cb03ba1009f1c03031874d0a00958671395663c3f0099199c88bb8510d009975cc9320a64a600ab3647f67fff34b00a5876672fb9af4a00a9737dc00a53ee500a3c374d95a982c400a78289a04a3554300a1a3eba20e2965e00a54aacae19da4fb009f288a7776ea72100a1698be227d0da00099b044cac0e2edd0097b2a43a5b20ee0008b5cb43930cc5cd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104867,0x9dba26a9908882a009dc7bb94bf7d9fc00000000000000000009b053cb27058b9d009b2eb7e8497e74200000000000000000009152032e62c614a009524e5067372dad00a75c2c3c550ffa700a1b598f824bd5da00a59e9f5bc1f8861009ff6578509c154300a3ae35441a09315009dd10e43de37f7400a173cf791975757009b49ea7f2ccfdab009da9064e491cfbe0095c30807bda5204008fe6cce9d60f1cb0083a4474550e45b7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105105,0x99f2353861ffce8000000000000000000000000000000000000972f5e64a2f1ec80000000000000000000000000000000000008d52e9ca4bd89c900a382c2835616d64009de59949826d88a00a1cb4411fbd596c009d15ddec19b1adc009fda4714432cc3c0099fe375c64e86ea009d94c1ee644136e00975a24ee980b3190099b8a5f3f807275009156385a273aaac008784c4fa14c827600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105932,0x9fa707858d6d3c8009b08b1d0641703f009df0967b04c24b200992a7facf30e22f009bf498e4ac5861e00970818d3d05912d009993a4e54e7a46600933c47fcb7ae30200957314a51ef2e86008989e0fe5f8d6300000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108314,0x91b67c1b0d0e0780091cee7f80afa7710091dcbbcb4ebd22f008d40191d0af037a008dabdc02e4a6429008de0e98ef03fe39007fe6b174f170b75008529938a6e895e80085975fc2aa0da94009bb9d67489f8936009711de9406d668f0099f73a2ab263ba30095296a366c546cf0097dea43c032c7d70091e627c2609f78a009558012189c6457008f0136dcdcc51ec008fbbbb87f85634e0085d84928dcecc060000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111571,0x8d7ee17f8c6b58a008d939845fec1f73000000000000000000087fb84253aa181e008960e41cd91e82700000000000000000007b6e9912ea3cde6008132d9f6655b3e50097a81965d3f3acc0093038b5a915639d0095d32d8ecd35a5200910f57a9ddb1c5a0093a8eb286856661008da1524eaf0b9f7009124c407318aa7a00899dec664953e02008b96b8b00d3963c0081e7019f9628e590000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114203,0x894bc9fc381d94400000000000000000000000000000000000083dc08fd1a7fed8000000000000000000000000000000000000777a063ba87108100937bd134a6f3755008dcc2de087d7ebc00919842714e8de8d008bd457422b7074c008f689c3eeca86a300895ad42d5f4a4b8008be59d88e42b6d20085433b5d37207d100876576d9c43949b007d6ed57570aa35e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116161,0x8f441090c965a3f008985b157e6f07c0008d55e8ab98e355b0087845a0fcb3d367008b264938ab653650085150dadf2ce62200877d3315a1b6f60007fbead16a3730a000830c9a1ebfcd5830073c3eb5fb8694920000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 135553671813945196373055895862005606798703705875773132590399558593

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
