import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,56,28⟩
def factors := Factors.ofNum 4291 5303 4473

private def p28 : Recipe := ⟨0,65537,0xcfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨50,65538,0xd716efd6c8815fc00d717ac6e70d5d7700d718284b239057400d754c47263b88e200d75aa7b7098185f00d75e02892b8034c00d7297b3255a3f5b00d758fa0890308b800d772c14180bf9d700d9544ca8419641c00d549c77f013d26800d9bfcfd59c9cd8a00d5b181fe42eef6a00db2404897d0b69b00d7187cae10071fc00db76d3592b5c31f00d760238341da31800dbcba91e222925800d7828808f02f0ae00dbb1a2543f704da00d169a9b896e871600d7143979327c57700d714f610dad0cf300d71571ed8d8b4ef00d7513743e5cf6f200d7571a888b9867000d75a755aad9715d00d724edfbd526dc000d7546cd20fb371c00d76e340b004283b00d5e0f8b24f7223900d546b99d01d205300d73c89b8092cc8200d5ad6b76aa685e300d79cd8b1bdcd1a300d715c6507a0217800d908c64a112e81600d75c9654c3f112800d94295a811c7b9200d77dfad26fb1f1300d91b8f1301f466900d13ca6aa59b115f⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨79,65538,0xd74c9b1804a766500d74e49e7d1b66aa0000000000000000000d717c091e82a81b00d71f9061d6256140000000000000000000d37487878b21b0800d3fccb1b41e6c2a00db5e37015981a8200d74035dbf5a93b500db7560a2dfe1d5100d752cc922ce595900db7ce446de730a500d74f70344c72f5000db65d58d42f890900d72493337c057c600db0baad0f48d58e00d52d746bcca45f100d5c0f5d485f0bd200cf0a5c0346c9f140000000000000000000d744a886e3c2c8100d7465353086eeb00000000000000000000d70eeb3986f1ef200d716a8d086f099a0000000000000000000d34e70b6436dc3c00d3d54d62336d93000d7f53023825663f00d739d52377db9cc00d90b9699a4a6f2800d74ba3c2403ccbe00d9117466e620fb200d74776e36043bb500d901964c3a9654200d71ba011fa5dc8800d780e70fd6b978d00d51947bbad5bd5e00d334a7ab0a6cc8b00cd1cd941efe56d4⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,70149,0xd5b37936063beeb000000000000000000000000000000000000d519c54d6ee365a000000000000000000000000000000000000d147580ad9fde5600db5d3e73a3c2e4400d7308ed4f5485b100db3e90cb94b237000d7115c243607b9800db0db3a7b3628c800d5b66d85118f67f00d99495489071a1f00d523b0de9bce9d900d7c9072001bbc8200d1b75405c0b714300d33322d0295ed8f00c9c9df296d63506000000000000000000000000000000000000d59b41ed9a5dd1a000000000000000000000000000000000000d5023ba86a97ca7000000000000000000000000000000000000cff7ee54d49e2d700d7f8931609d31d700d724cf9a0c3777600d7cdb1dd5b33e9b00d705494b6d56b6a00d78804ad5d6349e00d59e25699483ed600d7273a5cecb170200d50be7299c6425d00d54dae778552be900d167919d7fa666d00cfaa5a38a0fe11500c90e62f20bbb8ae⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨190,77674,0xd73e094bcbf3d6c00d556987e9b8988300d706ebed28e2cbd00d510463fc8eed4c00d58c498eb41a1cd00d3735b7b059746000d504441b2f5268d00d18e4954f59410100d1ec7c267401d0600cd8144b9e739d3500cba6333bfad32d600c505f5239a16f67⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,83348,0xd107abccb447c2300d10e3dd4d0d2c1600d1128e8aa71b12b00cd9fbd98bf4274400cdd80f900885e7300cdf826b912339f600c7046996e5870b000c95bb38628df0d600c9d2f6bea1b4a1900d77a796ce0e88bf00d3352e109b13b4700d71d6bbb3e5daf000d1c5219fd6cbec500d57ef2454f2c80400d1157f2c601da2c00d3ae7d698fd404100cf0641e2713a13d00d141aba90559a1800cb0dfa0d8975ddb00c95bdd4ce253d5d00c11244b6752d9fb00d106290efacf20d00d10cbb17175a1ff00d1110bcceda271500cd9c74b97de172e00cdd4c6b0c724e5e00cdf4ddd9d0d29e100c5edca711c13ebb00c9572f4e61dc8b600c9ce7286dab21f700d514bacd7e2566800d333a7d85162b7500d3a384cc814aa7000d1c2dbf09e9011d00d31a9e112fb701a00d113fc6ea6a501700d1401b27de43e6800cf049d72d08993100cde47daff6fa55000cb0bb7f1a5f49cb00c5ef26a9250ab1b00c109569d883dd5e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨408,87280,0xcd6dd1a1b4bb7a700cd766c3c5cb83090000000000000000000cb1e8de976fd54300cb420119edddf430000000000000000000c3b378647db18dd00c5cae18ec657f9d00d524ebb429b473100cfd60c1de98724200d3a5c9db7c0b67c00cf483acfda0302a00d30d4c7a183d3c500cd7c65065b10b2600d1231598aa589e000cb59881709b01a200cdb2f22d348de7f00c7497e5889cf4c900c59acca8d52c9c000bd4de3cdc5463890000000000000000000cd691041066588e00cd71a1ea2e5e56c0000000000000000000cb193dc0afc4c2400cb3c8f3c45928480000000000000000000c38a3ddf3f002e900c5b9a58b269045900d1adbb7b72abf5700cfd11c3495a1ea900d1370b65a11e12b00cf44962ac53c6c600cf8ea7ba5908ac800cd77949c5a8611a00cdb19443ceb70df00cb5400d5cd997fa00cb468721d24d6e300c740735c2ca725500c335a331c8552f600bd1f620bd3f6779⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89511,0xc9ec959d1729478000000000000000000000000000000000000c78a305eb59fe58000000000000000000000000000000000000c1704e2bdd46df500d19ce9cc60bb07800cd480c20308206500d1220cd2652791500cbbe9e7ef6b30b100cf686b376cf13fc00c9f5c4054eb5d1e00cd79fe4367afa3100c7b237d91c44bc500cb0cea443244ed500c354b7012b695de00c1e81e6ab5b999100b95825d058b4b66000000000000000000000000000000000000c9e13c3e69c8a7d000000000000000000000000000000000000c77d5cf15113e8e000000000000000000000000000000000000c1467b39be53d6000cf2f691b827e9af00cd4238ceddbc20100cdac916c2fee86000cbb5fb90d76e48600cd0b39d5ec6914500c9ea53eb290c73f00cb19f9e108096eb00c7a50706801e41800c79475af998e0ef00c33fc43ea66949f00bf6a89848fe632500b91b496ec1c3c7f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨465,91191,0xcb95016d7f4018100c9a6310d7adb7ea00cb18829b29960e900c9182de565f653f00c9541a01c35476300c72d3f159f1769a00c756c9b2e30204300c3d97eeb5bf0a7c00c3bee82285ffe7700bf037521987150700bb8d394f96da91200b3c23db77ef1bcd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93232,0xc34348b7fb7defa00c34df1a8b8bcefc00c354f1f2f5ae66000bf85252afb042a900bfc819b5f58381000bfee4028844c99b6eb78ddb58a4ac76d00b9df3dcd5c8cbf600bb3ff00858ea22a00cb4ff9011394ea400c7066d6e0d19cf700c9c15786e29aee000c551a6e6a2e2af400c90327e4942c4ff00c359b70633e4eff00c5e1e808e3b817200c1033acc3dd9e0000c30b84db2f1b65000bb71179dc02149500b9a112d7cfd403100b1473be6d66a34200c349340b180096400c353dcfbd53f96600c35add4612310cb00bf8f7d38e26dc2a00bfd271c3dced19000bff898366bb631b6eb7c7c05f5d7f9c400b9f1ce086738d1f00bb493825de402bf00cd5f6f2ea8439c800c70a6d12e5db4e900cbd605560fb89f300c556e19e99c79bb00cb0f1512911dfa000c35fa259506796900c7f8157e8c72e7f00c10866d3318eac000c517d490655e5fc00bb7a5fbb457752a00bbb4447dce5c7ce00b160056f72c8c41⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94894,0xbf7320bca4c2b9200bf7eaba1f10e1d60000000000000000000bbd46591ef2b1e700bd10212377ffc650000000000000000000b542e0877bcfe6700b743ca2d3ce6b0200c78b490a58754e800c33281f651131fa00c703e3fdd4aacd000c1839de8444b7da00c5276c82c864fb600bf86b67c5cd684200c3145cb1218eedf00bd296d11a857f3300bf523aebe5fe50c00b7cb948224c6d6800b71339f751c9edf00ad9b6ee8f262b010000000000000000000bf81ebd0f27e1e000bf8d99c0f043c350000000000000000000bbef4d783a29b7f00bd1dff3c79bd3f30000000000000000000b58de9f8bc2f61100b763f9ee447d57c00c99d79feda5774d00c33c607fc4a2f7600c90fd9d3db1c49400c190bc83bc2187700c73504f92d2de1200bf95bc7b0865f5700c5211495286249d00bd378e8638c3f0a00c161cbb2112bece00b7ed842e728598000b91fe47a3b8580e00af00475a76cd686⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨712,95397,0xbbb5d736959c6c8000000000000000000000000000000000000b92f5af864a4536000000000000000000000000000000000000b30e85d36c94f4600c3c591e2787e5a500bf5eeb8990c22e400c3293575c21225f00bdbae0917aa0c3700c1525de3a821d2700bbc045e039c371800bf405123f5c21d800b956809a25327ce00bb94149ba9013cb00b3e421e8e71d46800b34b44c92a5a7b600a9b5bab88b985f5000000000000000000000000000000000000bbd2f8bc9734e53000000000000000000000000000000000000b94b3856632a0ba000000000000000000000000000000000000b3563ca8273d8d000c5da71812c99eae00bf717a6d39b520a00c536e2f395688bc00bdd4048fbfd3b1e00c361f045ca36a1000bbddb0fbfee81b300c14f0edfe56974600b9735962158c76400bda6ad2e72e053200b51673a0cb056c300b55a838b8c5575500ab25b3ad119a968⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨820,95424,0xc30f927e66789c400bbb187567f5a81900c163c4eeab2e38e00bb1344b3fdc39bc00bf943bcb8228caf00b919416bf681c5600bd7a6c4b32a0fff00b5aa5b3231a516700b9c8f939a90810900b11934efb057bd700b16e53087df8fab00a729abd48b1e3a5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨464,100891,0xb560002370fa07d00b56b71790de6a3300b572f5603d2900d00b1a5faf5aa7037600b1e8259641d40b800b306ec7e2b336936eab0f0bc30e1a9bd00ad18409386ad81800ad73722d7b5f08f00bde5735f7a578c200b94918375c8f90a00bd2ca293b49778000b7887f894250dad00bb42eb403261dbf00b578141e42c0a3400b91d5f433c7636200b312e2b568b09f300b544e5646303cb700adab41e1485e63e00ad348f276c47a7b00a3aad6d9f02bfbe⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨303,101674,0xb1a9d4b08ec10f500b1b65608d48dc860000000000000000000af0e8f80926249f00af358b751eca9570000000000000000000a79c1ba7e2aa07c00a97b6a6a393f73900bb247d79487903600b586e335f45a6dc00b968326b575793500b3d051f686e66ac00b78378af628b55600b1bf0c25dd3e00900b55de2b1c3192ee00af4f7ec47f4430e00b1af6447000f77c00ab0b919aa00544600a9857a53df4447c00a102311825ae124⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,101686,0xaf09b3c26db6e10000000000000000000000000000000000000ab6c24048401993000000000000000000000000000000000000a550a6d33ee37db00b76203ca8f8e65b00b1d5a51d9abec9700b5b4aa53a13ce9500b117cff04b8710f00b3d88182ccb482e00af0f8a5b2b5f0a300b1aea9c69cc35c400ab95e4c660a7e0500af0afcd61b2597200a71d8c1c53f580700a5ca7f052370d2a009d15bed55333301⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,101896,0xb3b35e4fb88b94f00af1e117107f28ca00b30baee4b6fd8c700ad53999f26e6c3d00b11fa5acc862c3200ab45eab7a02718b00af00ada0eed56b800a7cf0ee8e9d3bf500ab2b3d614e08e5500a30e5b6fc4bff5000a1f1c8dc3aa9784009908e15a5ad611a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨302,103086,0xa763198110421d300a76ea1ee0d550c400a77634ffa8ba20600a3997d94525c82900a3daf84894253df00a50023b8c8fa4c06e9bdac69a1dbd881009f018fd4e9d4769009f5540b8d4205a600b10c808c04b7da000ab5b7a5d815c09200af455e1cc32981000a9956bb2ac6a04700ad55974f0d36ceb00a77b5e12bfd33d700ab258ef108ae1c200a50bfa2238c9d3800a73f0aad85ce1ce009f8878eee367534009f1cb6e1974345e00957a7cbf663e65c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,104066,0xa3a9a8c17987a8b00a3b6454194b9b880000000000000000000a104532a415be3600a12a94468c8ae4c000000000000000000099855ebc2e4d9b2009b622124ec4678700ad41fc4e48ae91b00a79c0c3bd4701bc00ab8329ec89af3e100a5dd954528c8bd100a995b6ee4d1c70e00a3bf0e41da3e9ba00a7635115cb07dd600a1440dcc08869d100a3a5791a1c440c0009bf11bd7e6d24fe009b7b7e8b93204900091e2925d5fa44b5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,104186,0xa10795aba4f27f40000000000000000000000000000000000009d5e3af2223f97a0000000000000000000000000000000000009742acb8964e3e500a982b40d2b6a0f700a3eb769af5aebcf00a7d151a6db79f8100a31d7a92830cabb00a5ea5eec761c61d00a10d715092aeaaf00a3b2813ea2e5ccc009d86f040c360bc700a105b9975dfa22b00990da2d117c20810097c74286ec17961008f0abe130eb98ac⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104330,0xa5d7519fb6c0ed300a128fb8fe499ee600a51b019f31dec7c009f583791c26607d00a328d8d781b7dcc009d4252b74cb171a00a102b1692362ab70099bf971ebfd2424009d27e2f6ff199130095052b4106f7ecc0093f440385b997d50089e00810f052e9e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105030,0x99631a3500b532800996e0593be828e80099754f110bdcea100959cc5881aa59ac0095d9d152ac51e9e0095fc54094b4a206008dd76c7a7a08e9900910c54bb1c3fae6009157b8bb0ba01bc00a31c944d81e85bc009d65a9192c94a8c00a15292cf77b0312009b99b16c76588e8009f5d9b3ecffb57f00997a2273bf38321009d284bf16851314009709021cafcc7d3009941aa28f270c0800918789aab2477c9009107383cc732bcc00875f20a817abe0b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105311,0x959c1daf8d7c1cf0095a849086939f22000000000000000000091f2fdf033e60ce00931e0905c3612ec00000000000000000008b1a689b9b2d8c0008d427c0c50decb4009f45e842a3658690099987d2a7319a5a009d82bb60b2097120097d3454c40f4189009b9064449c8a1020095b0a2acfc8fa9700995a9416a36f2ec009335f9aa298292000959543bfd4d12e8008dcab1f123f9989008bc92bb011c0298007f2a0475ec2b7d3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105110,0x91d88e66888852b0000000000000000000000000000000000008f2bf4bd9e84d3400000000000000000000000000000000000087335b86fefccbc009b6aa018812969c0095c6572245a56ee0099af526159f9e79009504b4f5e570d900097c0235b32b398c0091e38d4dd020f87009584b6af5ae1103008f52907662ce20b0091bbb4ab654a8bd008985ee381f02d1c0083adc3039006d69007774f8a44d3dc45⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105399,0x979251c878976170091f77640cfad3520095dbb3dddfe442300911e81d5532679a0093e6616f1da706a008f02cf684d65ec00091939ffe0e14384008b474c5aa62af50008d90f60214281820083687222488244f007b59f25412a1cfd00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107240,0x89c656ae309da6b0089de456434fd7e00089ebd25ae67495700857701c3cb55d440085e68599a43456b00870eb61e0c7a33c0079bd61c5bb71c62007f10514dd6aab6a007f74cba79e528ac0093b010f23fdd5ff008f0c602589ae9200091f2915dd5012d9008d283110cc06632008fe5a61586b74480089f50e095a49bbe008d6e67b09fcf36a0087200da34daa59f008918fb598bba7af007fb0328b25dec610000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109851,0x85a9e657666f7370085bed78b63aaf3c00000000000000000008154a309e3b15ac0081bee1cba50b6ae0000000000000000000754f7b0520103f7007b18ce2e64684f8008fb07278f7a5d91008b09de7f649faf4008de5e7587b3c00e00891ccabbae7c209008bc9b10d0d1950c0085ccbb600f092de0089511d2910bf0160083002d0ccb1621d008519cd32b65413c007bbdab2261cf79e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111721,0x8191283f2d09bb60000000000000000000000000000000000007d60a8a49fb40720000000000000000000000000000000000007159efe31cf8fc3008b9a4f8c84708bb0085f4daceaf13a440089c542c1206742c0085077bf3dd75b0c0087a35ac814effc90081a10d82a707646008532126ab94910c007dbf9d4d2bb33c100810aa0555822d8900774fb24781c72d00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112983,0x8778a71b7682dc40081c986ae719b4b900859aedcd5a79ad0007fdaa6e7f2f36b0008375456c5640e5d007d6d87040712f5a0081074080ffcc73700795cc980d598fab007ba4c301c7e76cf006d9d8f4fdea1d220000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1398588483083341892387831473157560703769510803934514432894353023

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
