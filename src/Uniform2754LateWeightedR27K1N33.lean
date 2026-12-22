import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,27⟩
def factors := Factors.ofNum 5314 9934 5998

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d537fe28a024ce100d537fe28a024ce100d537fe28a024ce100d737fe28a024ce100d737fe28a024ce100d737fe28a024ce100d937fe28a024ce100d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨550,65538,0xd5c08f5312b72c500d5c14db6872345e0000000000000000000d721645097bbe8b00d723f85c9cb2a1d0000000000000000000d73ce5893a2d42b00d750b55eb6f385c00d9056c675b4d34f00d3fc38bbc78ac1400d95cee62d17620600d5534d36aa7fccb00d9d108efe6149f700d5c1cf6c645969100db34b0216fb20e900d7259b34325075f00db907f158c2c02400d75cd55fe30d15f00db9e13906f8cb0000cfd59251438baad0000000000000000000d90dcc00e5db67600d90e3f70c31a5280000000000000000000d95beecd8e0505100d95f0f34e149f530000000000000000000d97c288dafe91d800d9942ee52267c9800d759dd0221e124400d731dcc8109d2f700d7cd98ca2fde5c000d7984c71a30ad6700d933752cb323e5a00d90e8e163fd27db00d9979bff9420ffe00d9610b1d2ec889100db069678adbd17c00d9a2e2f48e5209300d9f93b402c50a8500d1deabae6eb37ec⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨699,65538,0xd716a5e66f955a0000000000000000000000000000000000000d5e5cb576d390e3000000000000000000000000000000000000d392c8a5a442a0800db19441a7ab2d9100d70264f1edfc9aa00db306d6f87745b200d715b100e3f415000db3b7eb1172aeeb00d717917f73a9cd200db2c6a4fcf64cc500d5ee14bd12d310900d9bf34290e65c7d00d3e4dff841d849d00d3f5db616ecf00200cbaf3998bf5aea7000000000000000000000000000000000000d94f2b3bde8f7b9000000000000000000000000000000000000d923e7fef2f9c97000000000000000000000000000000000000d5e05979949d17a00d978a8f74c3f9c000d93705a40761c3300d998473312dd72800d94e2a3fef5a66a00d9a7dba03655efa00d95048ee3c7207f00d994bbc6e82a83400d928ee3f8c7a42900d92cf2834c9c25500d721f2d0e9caa2200d33fa97b19645f800cdf6380b7404a66⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨512,69716,0xd978e02dba7df1c00d92558af6e405bb00d95925ee7fe35a500d9072fbf084a66500d923a8f2578c34f00d7a231d9b37006c00d7af28d6cb9977500d70ca8d7a40314d00d5c85644639517300d35676bfa34259600cf2bf5ec22d16fb00c9412c0cfb3c659⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨376,77733,0xd55e4d48e45b72800d565b3765e9473e00d56a8f810b6f0fb00d33ab2a00993c7a00d360b0191acab1100d376558a33bb24e40cb55310ebe9936d00cf1518150a6fbc300cf7f1b2ee7baa4500db97481e93b1ce000d755c2324951aaf00db4a7dbbc610bf400d70ea3731bd031c00d9e3746517ca66400d56ddf0fb539cca00d92c7b785091a2000d38411f0aa8f8f800d5feed39533585100cfbffc89f6e2a6d00cd9acffcaaf7d6100c5320e2dd5aa4c500d55f26b8638c82a00d5668ce5ddc583f00d56b68f08aa01fc00d33bbea27a0ad1800d361bc1b8b41baf00d377618ca4322ec40cb60adcfd6438ab00cf16d0f444eca5900cf80d40e22378da00db159438dbbca0100d756760ae857c0d00d9c48311de95ad300d70f36a8a9dd61700d94c41b35bcdfed00d56eb87f346adcb00d79fa9ead48637500d3851df31b0699600d5648bee97f9e0e00cfc1b569315f90200cd124f69e58840600c5354aa9ed71077⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨606,83409,0xd3061af8889b3b600d30b912a37177f20000000000000000000cfb7c10b45eefb600cfea5368de7e4120000000000000000000c7fe6e1c92fd69400cb4e0342c20de8c00d96f311d7ed178c00d52bffd658b48f700d91517027cc2c3400d3b85ed21a591ec00d7759dc0f208bf500d30f599b3d042c100d5abcfdfe74633d00d105e791203b10e00d350e8c36f0177900cbf9dbc338a60d900c9bfe655894d91f00c15482094003acb0000000000000000000d3076b28c501fc900d30ce3de0eeac610000000000000000000cfba7a3cc73d09200cfed2216e7f144f0000000000000000000c905ba51e6f2df200cb512f627839a1300d7f6f95a331e72200d52d4f1d3ec29b900d77d6f09c740ab200d3ba5e4fe004e9d00d702148b653bdbb00d310ae05910f0ea00d52941feb72705700d10755b95d4ea6500d1d785e58499a9600cbfd5afea9cd65800c93a9388e02ac4500c155550634dfe33⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨645,87044,0xcf68340668aad96000000000000000000000000000000000000cd253b1e1a236e1000000000000000000000000000000000000c59c4612401425d00d71972c20bc094e00d1c44209955d0b600d5963ec7efeba5100d13c9d3973c37d700d503a720ba3a67700cf6e80955e2306200d3169c6068d3f8300cd42921cdd0a4b600cf8bbd03bec8d6400c7cf12feba13bb000c5f3553e49e5c4c00bd3672c126d72b8000000000000000000000000000000000000cf6af30cb781562000000000000000000000000000000000000cd27cfaf67f9a97000000000000000000000000000000000000c5a57b27b78caac00d582ae48364765f00d1c75b746aa1d1400d5188d7e7417b1100d13edc13b72247100d367fa62b9f021f00cf7145e746375e800d184bfe1c2d048700cd454020b07407000cf167be7bf4192b00c7d4326ab8fed2800c5625831067b37c00bd372c1eb08a864⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨706,89915,0xd30b012d4cec37a00cf36737d5ecd3cd00d175d274bbd559300cda1985f60b1ad200cfc8589beae3dc000cbc5abed1ef9a4700cdc93fe3d2112d500c961b056443e4e000cb1aba6817dfde800c34582e7aaa0ef200c15134fc4f938e000b7b9b267fdc68ef⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨585,92918,0xc7d42a3af54f15e00c7e437f6e6de0ce00c7eec31ecc4c24900c508a23417fd21a00c53aa5bc44c3fe700c557250363f85d340bb9c708787968e200bf19b518a07228100bf7e78c4953b46d00cfec326ad6cc39000cb812345ef212cd00cf4992c9439fad500c9ef82d8020046700cd7a533d9b01fdd00c7f5f2097faa11600cb5886a0d9d6eca00c5693a55bf659b500c7601c2b1b49e2c00bfbc23ef051f7f800bd914f34991412d00b51d581eb6ac2a400c7d82db6064649600c7e83b71f7d540600c7f2c699dd4358100c50c1774017ebaa00c53e1afc2e4597700c55a9a434d79f6340bbbd4feeae3901a00bf1f26b87dc9f6400bf83ea64729315100cfdfbbb31de17b600cb83c91202625b500cf436598a87c0c800c9f3077b71e1d1e00cd7562233048faa00c7f9f58490a144d00cb5822ac037280000c56caf95a8e734500c76b35a4a078f0100bfc1958ee2774dc00bd97fdb4e1de77800b524cdc7e7a4789⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨557,95448,0xc3fa20f6467112000c5058a2754effb80000000000000000000c124e5574b9e58000c15b79812efdd220000000000000000000b93a981d4ada87800bb615a770b7e50e00cd19ffbea2ba73700c7b46be5d306e4e00cb6f7d5e05182b200c710c6a1b3d318d00c99a0bd983550f800c50b72c02cb731000c771dc56dc3d41500c17ff0f84ba114200c3a073b3cee669f00bd0412eb571e3c200b9f373de924b9d900b1513722d8665550000000000000000000c506bf48a93749100c50f44d6303d5940000000000000000000c135370913bbe6400c16c122b83508c20000000000000000040b9930160043058b00bb80d24de0c227a00cfe2f6f00dd233400c7c1fe6ea6115be00cf3ab0a2daecca400c7199a4a6aa8fd400cd5f21d5aaee7ed00c5153587123f70700cb3cb866816894400c190b6abbbd280200c7649e1421545f000bd145231ba3178300bdabb160bfd6b0400b1850de6366d79c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1244,96642,0xc116c4e21769ce0000000000000000000000000000000000000bd622539240f755000000000000000000000000000000000000b5ee767fecacebf00c9343c2be9108f100c3da8838901bf2300c78d5392f46d19700c325966e8a6c2f900c5b81982d13a22100c11e1f712e4d06c00c38ea3a0475145100bd983b10d39e80200bfcfb24831c4e0c00b7f216ce35bbed100b70cdd9a74a5abc00ad44edf4d17b8b7000000000000000000000000000000000000c12b495846e3169000000000000000000000000000000000000bd86e4ff26f967b000000000000000000000000000000000000b75206f1e30bab900cd07f2e6b9fc26200c3f68a9e3e2299100cb543d68ff3ecca00c33809d37dd640300c978de187d9a7ff00c132cfad21c5a4400c7555d2de8121fe00bdbe025367db19800c38d12f2c25e4f400b9236c5b2b6024b00b9cc78c737267c200adc986c53d59853⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1410,97110,0xc91b9d7e58ea7de00c1164f5770c8ed100c76bc369a8b240200bf59144a2cac8ef00c59001aaaf4de5700bd52393eabcb7d100c36437be7c55d4700b9dc4bebe49521300bf88e9a81f79cb300b50dd924660b97b00b5b9084a2d44c7700a9a8a4ef4709c44⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨823,117836,0xbb47c7627c15bf200bb54d8a7074785000bb5d6dba8779cb000b733992fe980ec100b76c479411a0bf100b78c9366bf76bed40ade77958750276500b12e9cc59176c3300b19afc4f795598600c57dff41eae5d9c00bfbf58e9640936d00c393d8a33c2154900bdc461d6d91e58700c16ab7657c0071b00bb634694f83cdb800bf0741b89e4799800b7a111dd8709a6900b9d35827d36f18500b1dd4f96473c12500b101122abafd39d00a5fc7b736127e8c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨287,115029,0xb754feffc4ab5e200b7618fa03735b610000000000000000000b3587a76c4bff2100b396f3065891e630000000000000000000ab4564614d7253a00ad6f1b513aa8a3d00c1710565eeabf0100bbac4647e59613f00bf8fa99a3032da800b9bc895dc6a261900bd72c3c4a1d6ad500b76a571dd45e62e00bb1b7082fc7437900b3c0ab1d9c7f4bb00b719bb3e8f8f70e00af1136a19bcfc0900ad10338f414d74b00a31602525a8148d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨314,113246,0xb3755200ed5a3c9000000000000000000000000000000000000afa05f3e5924896000000000000000000000000000000000000a7e89d88b29b31900bd753ee18b360dd00b7b120ca9bd0d3900bb9b467291a8ef500b5ca6c68556b9ec00b9868d26acf587a00b37faf1bc3139e700b732a808ab663c100afdebf6a5d3c1a700b33917a147df6ce00a9f99bef2f6f51d00a927d089898500c009f00cc15e15a253⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,112452,0xb989946758cc15800b3c6ae7a4fd63e200b7b44bebc3b257c00b1e3f74279a00ca00b59f633f0e5f45400af944ec135aa84400b34145714cf46e600abdbf1182bc13a200af323f38a559b7d00a56d61082f0c21800a5173dcf2e58745009980d80807843b2⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨301,113241,0xab7c97466d4bbad00ab8ae5d45f1fd8200ab944b4a64761fe00a75ed4855668e2a00a7a2219bd8d5c8a00a7c87a820dfe981409dc36e14ee247a400a1377c770487b3900a1a89783f84336900b5a4bf08b4fad9e00afe0b3be922fe9600b3cd515d003638d00adf8596409419ac00b1ad698fd8c0da200ab9ab21d75b216d00af3d1a99cfb465700a7e0cff5d451e3700ab0c2b48208d08700a1edd03f5900507009ff0fc182b03e8c0095fae5c0e518e70⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,114279,0xa78c918847bdb9c00a79ad3d8cdbecbd0000000000000000000a37e5642e88946900a3c75babb0cdad400000000000000000009b50384b7c69370009d809fe3354e1b100b1b835d6e2ad1d900abf164ff348831700afdecea6721540100ab03079f3ba0d3100adbc362aae3b42a00a7a4c81eb03d2e600ab4e04240b9322000a3f829426ebb5dd00a73b1333547714e009f1d7a7e7479044009d29617bd4741670093267525ee0b6b7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨277,114524,0xa3ac8c259648abc0000000000000000000000000000000000009fc8a730d2b45060000000000000000000000000000000000009903c4d66e8e97500adcbbd1cb111c1400a901ee344a05ba800abf3ea575402fa900a70d03b44d54b1500a9d232ef50ba9ef00a3b875ab1aa50de00a763c93584cfcee00a10843be450377400a35c1537e0fb570009b0bdfae73b138200994ab26c7501a56008f1549a2d454be9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114639,0xa9e55d591cf7a3500a50e647ea46c9f800a9078cb8ce7b1a000a3199ef15f7bc1f00a5e9f53c9c400c6009fca165aee2019c00a3704bfd7ee02aa009d0470887227929009f54c8ea015a8ef009588be94d764c4f00952e70d993ffa5100899316532733b54⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115396,0x9bb0395fd7e7c51009bbfbe2b5633625009bca1969b200c6400978f8fddca097bd0097d69a910e20b7a0097fec3e254d9546008f15367135c772e00916ce3cf5cc9cbf0091de430b5941ba400a5fcfd353bd4a4d00a11ac6f3218984300a511ad35806025f009f22c2307e5cf7400a1f3988dd38728e009bd0f5264006901009f69afb29d4984d00990c00989c75a82009b2f684e99481af0093131572db0253c009108bd79a3c023a008719934ec201998⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115818,0x97b72a74d6c0e040097c6d741a5fc824000000000000000000093a3d4678909db30093f2b6569b6673d00000000000000000008b22060798860eb008d96977812ca23f00a1ff1d3912db00c009d1b10c65f48afe00a111e5925ff0b99009b226938702a28e009df512d6a0704870097d1a2a079919bd009b7373af0f29aa000951347a4d10ecba0097596247a8f67b9008f2e36fe4717ddd008b897aeb2798de8007d08f79c661946b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115596,0x93c3909d4b682e10000000000000000000000000000000000008fd0e1fb202cbb5000000000000000000000000000000000000872ce4d9f182927009df88a5f7ac83de0099174df94837d11009d0f26243082e1300971fc5cf2ac71f00099f33f0785775760093d05ee4b7f4600009776660da8e6ef900910f44eb2a09cd80093606d04c1c9bfb0089e0b6089f2ad380081b8e1a5d2074bc0073bde4df93b4866⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115577,0x99f3668151fa34500951477f7c44932200990bf84174d20c800931c07e52d674930095e97786789e353008fc3136f05c4c7200936402a0951c280008be00259a017595008f2b347c8c5180900835eb6f1a507b980077cbb666895dc4f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116986,0x8b6a12a1394aca8008b7eedb3534754a008b8abcb31be98360085f9ad37eea055800874e9c74afa6a84008776de94ba2f1e90079b15b8dd495142007f08f7346907b1b007f6abb1c676a7140095e570bb2e5718600910b576e970cc0e0093ff7c49ca6d328008f0c18a6f5bbe8b0091c079fb963fea9008b92c8828ba03be008f2aed58be6bab60087904d7e8d43bdc00897bf060a71b39c007fa48772d8a53000000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119200,0x873d875ecced77500874ee51fe30f1bb000000000000000000081a490884704fab00831e56ae9163d84000000000000000000075466c601d176cc007b11396b500e2f50091bf4a71440da47008be8aa6871569dc008fcd9696bf45a470089dea54e7930382008d8a21b905e763300875a65ae4eb494a008b023ec97459bbd00834d2d4b2b1b2f6008567dd1a53a304f007bb1a2ef721f6ed0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120868,0x8318fb1a8f7b76f0000000000000000000000000000000000007d9988b88cebba1000000000000000000000000000000000000715098f92ae1afb008d8b467675abf300087ad36f0496e495008b9228eaf43cf5c00859e1130278d76c00895213a70f59f78008325873b272cc640085b7b99abe62088007f0ef7f62a913870081455b62af98332007746a22493523db0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122100,0x895392cec2ee44700836f1579788d86b008755956b5b2e49c00815d8c2b1a8286c00851a4f4068c27d7007de29d32ffab87d0081640dfc353561c0079886582f756ce5007bf29039d274f25006d92650784ef0fb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 538900788162773651715102734101973978096967361886130834109679950

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
