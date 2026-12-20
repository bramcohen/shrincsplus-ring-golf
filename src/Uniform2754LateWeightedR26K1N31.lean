import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,26⟩
def factors := Factors.ofNum 5390 10206 6088

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨613,65538,0xd5c01a72fbd914d000000000000000000000000000000000000d7232633b004d43000000000000000000000000000000000000d74f85fc9d7122b00d904baa75c7e1ae00d3fae1ab448645500d95c0172ae243c500d552685dc99b13800d9cfcb082e0de9700d5c09c28d90f37f00db33d7195a9816100d724c90b45a2a8400db8f475e8814d2b00d75ba5fdc98ab2e00db9c15e65ee436300cfb6368bf954d52000000000000000000000000000000000000d9150c79212def3000000000000000000000000000000000000d967d8f95c63478000000000000000000000000000000000000d99e09d7888330d00d76263b45d7f2d900d73991eb95743fd00d7d8fa4e8157d4400d7a29680c8be80500d93b08410b8b59d00d9155d45e2d240700d9a19e26c3fef1800d969e2c9d25999000db0cf33e4d0598e00d9ad24f6fe6449d00db022dfb2e5453800d1ca5c1ee34f735⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨886,65538,0xd97d90a4cc3eac900d93bbeaa594deed00d99d599010070f300d9530cc4afc7c8200d9acbb88bb64dde00d954d679ae9031100d998b75fe946a3c00d92c3cf3e0e70eb00d92e5daa0bcb2bc00d7212657ef304f900d3240e7d587b75a00cdbee28cc583ac1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69789,0xd7975f7e0a0120600d79d6749cde426200d7a15d35966f52500d5c796a6b99844500d5f20b4482fdfa900d7051e0749f472400cf2d127ee68b96a00d1e05e415fc484000d349b144ada20d400dd53e6411d7d23700d92875cd6bac57c00dd359a8b1e3dd4e00d9096120d657ed600dd03d4c9c89ccfb00d7a40ffca7a2fad00db7bccdcbe8f2c200d70ccae3b5bdf4f00d98e9feaba26dc900d38078e9bbc0c3100d1d2c05cc6b50ca00c90d4f5151f3c8b00d7986d5acdf77c300d79e752691da82000d7a26b125a65ae400d5c922fd312fb8a00d5f3979afa956ee00d705e43285c02c60acf339caf07528e400d1e39fd23bb992200d34b520d1b9c94500dbd87fa1119494100d92920341591b4300dbafd586ac9e19100d909ff43088ea1f00db6b9fa096126a700d7a51dd96b9956b00db0b16c2079d47d00d70d910ef189af200d91992753a1cdc100d38219b229bb4a400d133f40a7a224c500c9155747b9d0e98⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,77655,0xd5697038edd282200d56f4c8359bbc8e0000000000000000000d35b84bdc14724900d37bf1003458fa40000000000000000000cba6cd80da4effd00cf1bde068da9ef600db982be3c182cc900d756a532fe65ab400db4c0c30566a4cb00d710498e0f916c900d9e90d50ccb4f1d00d57357940f33dce00d93521bee4b05c600d3914b3522efc7100d710d0da28942af00cfae2263f7eabfd00cd73759369567df00c5227fa24ea981a0000000000000000000d56b7441423a9a000d57153aa786468b0000000000000000000d35defa5c317e3500d37e6bcb5be05b80000000000000000000cbb30e22333a5e700cf1f6d71e760c2d00db1dc86e2eb843700d7584c3c9426a6d00d9d2fad0eabacaa00d711a917c4a525200d95913783e2527000d57560db63b350b00d7b69082ce7bba800d393d015281f48900d58501a734f9a5900cfb200608d6a2e000cd08e51ea04788b00c51b2205d805c5b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨656,83168,0xd30f182d708bea2000000000000000000000000000000000000cfdc88051b27176000000000000000000000000000000000000c94f79ccafdc18800d973131e6ba211200d52f84a1666472300d918c21f85a776800d3beae1e89cd24200d77afb5ff101e5200d3131b0d6d673dc00d5aed903ea40c4e00d102be8e0566e2400d34493f6a56d03200cb84af4436551da00c9975a496cb1a8200bff5ca118b6d64a000000000000000000000000000000000000d3117d5a6c2f378000000000000000000000000000000000000cfe180d230db49d000000000000000000000000000000000000c957b9298a8d6ae00d9050d8f10fc29f00d531dd76cd4657b00d78cfe668ddfdf800d3c24baac27296900d70cf4927175edf00d31584e9b5bb11d00d533b27540bc66500d1055066bf9d0bd00d1d321a121f222700cb89f25ae328f6e00c9269034be4f1b000bff849f4ad45f90⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨731,87457,0xd58eb0aff1152ee00d1c9d0d89ba19de00d51f1154b8dd98000d13d4775e25f55300d369e581c99ad6f00cf659a195b9e0e000d176957c21d5f7300cd21ea0b1de943900cddb3db0e6129d900c70742816d3a02600c510b41be821e7500bb58588980a8b64⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨614,91428,0xcb7947f38e3c10400cb85ef682de88fb00cb8e3efd1be8a2d00c7ad997d615e2bb00c7ff97465fba15500c917277beaeeded3cbf41b908da622ba00c1c2956590302a800c332c925115006000d37b603f99eeaca00cf2ad7e71e42c6900d302331e7d5ab3d00cd871bc892e1c0c00d12db7b7fac23c400cb93e87ef3dbae100cf16fd2525bcb0100c925fa148d4c55700cb1d3160873775200c364a922b95102000c136655c19bb34300b7b5798e58ed65600cb7c7bd9c648a2a00cb89234e65f522100cb9172e353f535400c7b336f6cfeb19400c9029a5fe72381700c919f638a2355593cbf5c47c0b4bfc6300c1cb5722138117800c3372a0352f87ca00d37881d17b2cca100cf2cdf853959fc700d301f511274aee300cd89dc12efb95dd00d12f34b228190a300cb971c652be840700cf1bcf20ba052b000c928c8d14492cc300cb2c13635802de800c3690a00faf978700c14182598c8929a00b7c112d1fb53909⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨649,94666,0xc798caa67f56f5d00c7a657f68fc98590000000000000000000c3d72ee6be8057900c51828ce8851e4d0000000000000000000bbdacfa7ffc9ce500bf179cd27e5d2dc00cfbeebcd9a36b1400cb5b073d4ba702600cf257f937419b0400c9b5423ecbd3a8a00cd49f04068c87a700c7afc9d5c3af42e00cb2ac8e30c6ef7600c535f165def6a9a00c74eb0ab9fb14b100bf9e07a1a31f77f00bd7192bc4fca7b900b3ff8819aed35a30000000000000000000c7a00a21ad3314b00c7adaa6787736540000000000000000000c3e30a2c50d796e00c51e50106c5a24b0000000000000000000bd064044612716d00bf22a1715d2934700cfbca3477621aa800cb600b99d0710bd00cf2605a4eb55ad300c9bbe84dd45affe00cd4c47cec9ace5800c7b7293195d559b00cb2fe107a9c811600c53c3d3848b03c800c75b2202d868e9f00bfa9df8bb200db000bd7da84ec4cfbf500b50afddf20369f4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨683,96336,0xc3c05ba0d723930000000000000000000000000000000000000c11a90aa6f668b2000000000000000000000000000000000000b975ff6e1093b7800cbed9bc48daeb7800c77c79e8fa1192600cb3efc112571c3b00c5d7ec568041dfe00c961de4e0d70e0f00c3cc2e8bfcdc58e00c7400eb154de4d200c1468c3d18963ec00c3716300cd1765000bb86ed1b3028b6f00b99a2df6b8f5c5000afe4ecdaa4caed4000000000000000000000000000000000000c3d596dbba7e5d7000000000000000000000000000000000000c12cb954c90cdb5000000000000000000000000000000000000b9bf15e405c294000cfaee2113b8d9ba00c78b5f334cb552900cf16731917a7a6f00c5eb5058246bd8800cd34e686324ba0d00c3e18e8a9ea737a00cb1762d35c0d6d500c1592b7b035820b00c74272641b0784000bbac3a1c031e24700bd660e4f76c4c9d00b1225dd079cef37⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1624,97086,0xcbcf3f11a999f9800c3b37853a10ff3f00cb28fe26525c89500c30d07e2fb2f59400c94605d599f6f2d00c1056d5828f615700c7210303e73947300bd68213a54467d300c33b1c7b36100be00b76d60e5139a5d800b94ea488802ec8a00ad11fbc36baa369⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨955,118920,0xbdfde9fe065cb3400bf097f3a599b04700bf106b5971bfe2300b9c884805e3233300bb1059aed53602000bb29791b9ab164c3cb14e223e6f80d7500b39fca30bf01eb500b51a504d8e981f200c932f4871297d6a00c3690fac48b5d2700c7411f0eb0b1f9d00c168a720d3db39600c51bc0512385c5400bf1522af127515600c1916b37513fba400bb396a426ad70d800bd506808997039b00b547dbccf7c28d700b3558695aff2ea400a948214ee731b9c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,116001,0xbb0037141997ada00bb0a21c3b1e6cc80000000000000000000b5ece60e87e70eb00b726294bbc58b610000000000000000000adb55dfc6fd4e1300aff48ffba3bd05300c51f7735936087a00bf4e37c5c591f4e00c3342a05d5403eb00bd56abbbc13768b00c119298e6a87f0000bb11108adbee57000bda300a06a8bcaf00b7460db34a4354f00b98d77278a831cb00b1756fad9d45efd00af618bd332cec8300a5635b9ee31f2ae⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨324,114209,0xb70fc544a6ea7e6000000000000000000000000000000000000b32341ccb78ce62000000000000000000000000000000000000ab44b0f8bed4c8d00c118ed34c3377b500bb4686e2e3b888c00bf3268b0ce5ec5b00b95570433ddc43900bd1e608dc6f02d000b717bf1f857606700b9b7ba56302f6e500b3520ca9eceb76d00b5b1f4d266bf16000ad55f9ea12b59e300ab7af62fd79b94c00a144f9d800029c7⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨352,113326,0xbd1e895ae126ed100b74b97a61cf336800bb3ac29006c9f6d00b55d373367f114c00b927a1c7b3071ff00b31e81054d5485f00b5c1103a7b9154b00af47e7280fdb2e500b1a18a4d9ebe76000a7e172af383004600a760d55f0eabed8009bd4802c21d8626⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨310,113961,0xaf06db3ce229fa200af10fea10487b4100af17a7352869f4500a9d9a1e95d3154700ab1b2f0a2ef068900ab359a73a24b4c43ca11ca90b0849a9000a3953b0ae6b932c00a5152215153523a00b929660857fca0b00b3547c36ec7f9e200b743a8a6d065c7400b1622064bebd8d900b529eafa98760a600af1c3086930a99f00b1b158a3a710dca00ab465e45371d7b400ad6597851af0c5e00a542bd18b3b64a400a331729ac6ac2770099364321d3d35ba⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨258,114830,0xab0cae5abe7bb4000ab16a0927034eca0000000000000000000a5fa88431d9a78800a72f2eb370c569300000000000000000009da2f7d216ad911009fee9829b09643300b52f82ae7629adf00af57cc83f2d628100b3483feeb78d18300ad63aff5d2eee7000b12de390ae28dd800ab1d92c24ad61e000adc08ec64e86acb00a7508e8b7cb5fb200a99e5d17db023e300a171919702064e1009f6b4a24a977d4d00956566c8d42337a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨284,114947,0xa71d73bdc4d8a91000000000000000000000000000000000000a32a2f890caa7410000000000000000000000000000000000009b41341d4ee94a900b13654b4f322b2000ab5d35990ec2ff200af4ff07b365852e00a96a427700d637f00ad37072f3fbf8fd00a725a2ddc19dd7d00a9d5d7ba5ae46c900a35ae85191ffaed00a5c3ad808e6e35b009d553032fe9d3b2009b8f5cd3caffdfb00914b0ca59b1d149⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114985,0xad418aa3c24776f00a767536b998f25800ab5bdf6003c3e4800a5748646f53197800a9414ee457a658600a32c3f39a46d31c00a5de6d464314e17009f4fc4c35fc560e00a1b3252106fab500097e22bd3ebeadf200976766de9015d5b008bcf0c79148338f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115702,0x9f16202f56d3d30009f204c191fd73f9009f2715d1a4c35360099f850dfbc464f2009b29f3edf59eaed009b43d7764e4be3a00914a8a4b397a77c0093bb13e72c4cc7600952321d2189147500a94b4d14686c96400a3714554e23cfaf00a7630799388854b00a17a078cafd5ce900a54204bc3b3f225009f2b9497904f27e00a1cd6265dd98efc009b541c8b4d2bade009d7a104a0e1367900954f45742e52481009331c7361b28352008941ab0605cce74⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116115,0x9b1633becc1865f009b205c49071bb59000000000000000000097045cd282303ce009736cca55a2669e00000000000000000008d542833f9c1050008fe9d241d38081200a5476b917886f33009f6bd0d6756dcdd00a35dbc66e818f53009d73aa74f9ea8f300a13df26211abe03009b275be65f48165009dd2a2436a09152009757f64bb36aee30099a908a40717bab00916de8eb02657fa008dbd2f6a6d4c551007f17c0ab8a0ac48⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115887,0x971a450b3b7937a000000000000000000000000000000000000931d45d46310e87000000000000000000000000000000000000895f4650ddb2a1300a13e8f834a0a001009b61d3e5229e05f009f5545f8c537a8a00996b0a96ce1bbeb009d3856303f5aaa4009722794a622d4c20099d024e28cccf1800934e89c8afd327a0095adf27f6a285d7008d2104b32773eaa0083d18e09531984e0075bd308e2f1350e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115838,0x9d36ee32e3b7f7e009759679fde68dc9009b4cb75c9f06a030095618f5fe3d9a0c00992e533d664cc7c009316b36a33d132a0095b467da592136d008f2492280fa49e500916a51d4ae149910085994305ac90ef90079c87db4680da7400000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117185,0x8dba54e21de6a88008dd41a75356dc01008de2b206a6470920089315dd63d9a7290089950ca91d7ba250089c6200e5572e77007bf9b37302e5cf100813532bacaa9a830081a748b6f6cd1a200992a757a2e52af3009349e61576cd0cf009739c5b1d833a9c009149defdf07e55f009511fa2e6a6abb8008deca35dc6deae700916ad9f6d20d2470089e5210102fd45b008bc6e6949eaa7800081eabb1b14280610000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119320,0x8980c9b9cafc5280089961d6bf6ae87f000000000000000000083f6840cfb2da8c008557bbe872bc4ae0000000000000000000777cea587fc790b007d3ed5e263cd1c10095101d6e1e1911e008f2a6c6d92f218c009318696da9e73b0008d23b867a3b122b008fdd63ef567dd9b0089a43ce4fec5b9d008d3723a09232c8b008590ae339d6a87f0087abc1eacd200de007dfa06bf2a6fe690000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120933,0x8551f40d09a6dc90000000000000000000000000000000000007fe5620a4d71a170000000000000000000000000000000000007388c9bf2ff1689008fdcad6e965d277008b03d81bc57aee3008de4829d90a1fa80087f4948f2114f94008b96391e356c17f0085614546ee1b37d008906d52b07c041d008142f3a240cdd2e008380641ff15def000797d2916c19e5540000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122144,0x8b962ccfdca84cd0085b8e0b60b016300089983ef8b8764cf0083a33a8884cca350087508bdada66bac0081201a8dba32b480083a65f4f76ceb7a007bcf049dbf04d13007f254d99411e145006fd591b2249d15a0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1103721120294956154368894962514035548105131208269972993550781389

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
