import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,26⟩
def factors := Factors.ofNum 4285 5267 4462

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨58,65538,0xd5cf67be2961488000000000000000000000000000000000000d72dc0de0abd430000000000000000000000000000000000000d75f60f05100f7d00d90d897e126748d00d505ef69a60370900d967c2d5e8699ec00d55dc14e091b64700d9dfa2275311d6c00d5cfe97406976ba00db3ecba03bed10400d72f63b5a05b17100db9f92e147e6bb400d76b80f17d1a87f00dbb8d162ee93ca800d1bd1f02c41e9a1000000000000000000000000000000000000d725b6f6733bb4b000000000000000000000000000000000000d77e47abf03d266000000000000000000000000000000000000d7bc0ac64cf7bb800d57a22f4b47703f00d54c3c1c504ed4900d5f8ab38946956800d5bb8490e7a0b5e00d750445c8f835f800d7260a5bf8edbb600d7be682e584709600d780624187f109900d92105da84fa2f800d7cba22dcedcda900d91ea13318fca7a00d1e7ce5787def71⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,65538,0xd7a131ff0d6adad00d758746fa30ac5100d7c5a015c7c0f6400d77388145e169fe00d7d9efa09f6203400d778f6a672c82ae00d7cb05c3af43ef400d7539511f82293400d764c58e73f92e700d56eb6545fbfa6500d34d1a62ea9d16700cf509ee617a441f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69123,0xd5e7d97c4f0d79000d5ee84e8e65674200d5f2e64c10d6dfd00d5248b332b695b500d53c8da358395db00d54a3bcb70a5ab900cf4840e0ae53cc700d17547c44919ccc00d1e6cc77eaf5c6e00db84d4facf3468800d7541b31961924600db66a284d2c125800d734d95d76f3b2800db333adea93577d00d5f5e24a7426ae400d9d2032776458f200d552ea234037de600d90a4378e1ff85a00d31622ee0b669b800d34517b41b6a20500c94f49e4ce04fb100d5e50deb313ec0100d5ebb957c887bb300d5f01abaf30826e00d522705751ec49a00d53a72c77ebc4c100d54820ef97289a000cf3e9ebbeabc43800d17076b1e74e08500d1e1fb65892a02600d916c320f7df92800d7525792b4ce41400d901e44a56e2bed00d73338356b05d1800d7bb1c7166e02c200d5f316b95657f5500d75167e9822c6a500d550cf4766baccc00d58225c9973b10300d313ba64da80b9400cfb3c2d7260310b00c93ba176926e55e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨600,76421,0xd3db79156993b1100d3e262cb99115370000000000000000000d1eeec7fd1caa3000d30b325974ef5270000000000000000000cbd73c1871e68ac00cde2ba1d74390ab00d9f5d603a0fe3d400d5a79cf761df56600d9a05db9dfa8bdb00d558301724c6ca900d93bb8a6310ace400d3e726c9124579a00d7a171eaf28cce700d31828dc24034f900d58f3ea9ae8d47f00cf54963fea2702300cdc24600f3033cc00c5898458eba91c90000000000000000000d3d53ab5b559cf000d3dc1c25d2a160e0000000000000000000d1e63672c1ddf5600d306c1b940c84980000000000000000000cbb45c49696a08600cdcfce67539f01b00d76a3e1681c5ff200d5a2f08804bca5200d72db7bb7512fbd00d554333cefea23d00d5caef4d5bdec8800d3e0da8044bf79900d530c2ff072573a00d313aa87014775f00d324626c8c35e1100cf4aac2be12591700cb3e3bbc35349b000c541b03417792cf⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,81676,0xd185672923437ad000000000000000000000000000000000000cf7107a10104c82000000000000000000000000000000000000c9866c0b8e7f62100d7ef861315f490000d3981c674c3cdc400d77f52bc971c6c500d333d26395206b400d70af6a8bd14fa200d18a858361b75b700d53d97c7e1b5a8b00cf8bc99cf9de3f400d303bea1806b7c200cb64d2b2a26e88f00cb0c6e3b818ee2800c18053087ca8114000000000000000000000000000000000000d17c00bc9d253c9000000000000000000000000000000000000cf64b2c29c8fe1e000000000000000000000000000000000000c95b9b2d19adebc00d56752412b90eda00d3906daaa36f2d000d5173a69806463900d32d851e3f359eb00d38644748ed6d8600d18110dad8e353900d1d2e30ea11b01800cf7f2c82f411bf200cf7ffc067f3665600cb4cef41af518e800c77f2ff26b84c1700c137e9af423bffa⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,85921,0xd32a2f5f775615100d1412f5b3034b8a00d1b75177f75720f00cfc7312f6a21b7900d11e5fef8ffdaf600cf09fd85c7b49e500cf381b9be33551c00cbcc47d86081b3400cbb9017ca8931c000c711f4d664940ca00c3a726bc153d36600bbf42e8d20f685b⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨310,89787,0xcb3337017a5857600cb3ca0912dd37a000cb42cf191b140a200c786a6e8b85e94f00c7c7bd1071fddb300c7ecd2eed53460d72bf9fd4fba8705a900c1fab7f957370b200c3522a1a7be838d00d31ce0061889f4700cdc3f197de98ed900d18c305d65655ab00cd2f1d2fef94f7700cfde74aa41ee1f800cb4705440c8827b00cdd31bbb125b4be00c9022db36718ae300cb113ab7063400300c38610e01af0f0800c1bc30fde55126100b9652947fdaf4f500cb33f83f89d6ec400cb3d61cf3d520ed00cb4390572a929ef00c7880a87ef39ff200c7c920afa8d945700c7ee368e0c0fcb172bfa7fb592ce75ed00c1fd60d314c212a00c3537e875aadbca00d171b06ca53f7c300cdc4e0d6ae08b9600d102aa6729ca9c500cd2fc02f6b2c57200cf3a082b26e466000cb47c6821c06bc900cd35d46318a366f00c902df83028663400c9738a01ff17bde00c387654cf9b674400c12a7a6a0531f1600b968d31a72995a1⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨424,92689,0xc76ea41fc60b45700c779560d0c797ef0000000000000000000c3e1b59e3c5d8a400c5163910987cde00000000000000000000bd59cd26e08fe1600bf57e64ba0efb2600cf6b7c2b6c640be00cb1c9dc3cf79c8a00cde9c0c45f41c0e00c97165d4b51397300cd1e73a93e5fac100c780c7bc6ac1fde00cb14529ad48dcc400c52f20ca350ff0400c75eab8ac2c0cfa00bfe758009135f8d00bf2f965708b9f7e00b5d1ca2c27bdc520000000000000000000c7703de7d0cb0a600c77af44d150bb5b0000000000000000000c3e3f231b97336800c517659bab2f3b70000000000000000000bd59677bfa2a8e700bf591687f815f8000cdd8c3d0e7ec8fb00cb1dcec6a01243f00cd4082dd55856b000c972f19c085571500cb78a83ddddbdda00c7826907d82079f00c96e52ea4f34c6a00c5305661037224100c5d7560866ab46500bfe8c869404115200bd9ac8d7ef9336e00b5c2325101cc3d9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨456,93964,0xc3bc28a63e8a6d2000000000000000000000000000000000000c13cb60603295e8000000000000000000000000000000000000bb2469c47c0938900cbb715e19e51cc700c755df37c2cc51200cb2451040c05eaf00c5b6d8f59ad23bf00c953311fd9c0dfa00c3c62f06bd60cb900c747e382aa64ef600c163cae3d19f87900c3a8232664efd5600bd02f8642d5331900bb71cc1a3991d8d00b308f9da5c4454b000000000000000000000000000000000000c3c714e795f25ef000000000000000000000000000000000000c14619de62a8dbe000000000000000000000000000000000000bb3596396aea6a900cdf5d9aa568b4df00c75d952d2525a5000cd4e19f8b81de3b00c5c0c7307bc0ab500cb83ad6d7f4949b00c3d1238345d390b00c976c2301ff04d200c16d4788b6bd0cb00c5e4c3eca9ed7d900bd0c5222fed6c6000bda6a85f193c89d00b305b7115a5b7c1⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨985,94449,0xcb29742b763f39a00c3a5a8f10ee92bb00c989efb342668e100c30d8d527d2cb7700c7c59ef64e7477900c115638db098c4100c5af3750e7ecd6900bda560f3b4f6fd200c30998da87641e300b90b076625c51ab00b9cf3915c8fdc0800af2bec5a7cc65c8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨584,100384,0xbd59be01a224dc100bd64faf76862ef200bd6c5c78b51cb4700b99c217c697116e00b9dd5794191982c00bb013fd284b1c5672b30b9dfa69b263b00b511d24c53cff0b00b5684bdd11d109300c5d66327817151900c140f36c30640d500c524acd8627da4d00bf8076c6786210500c33b81e9531c3f400bd7163c756c2e1900c116dd3de37429700bb0d09d49451fb500bd3a5acc5f8ca1a00b59d383ce1bdc5400b5303492e44178900abb8b08849cb99b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101508,0xb9a1ada730dfb7700b9adf5f7ee8bcc40000000000000000000b7086745355f55000b72eac9717326e50000000000000000000af9b344b122a09d00b17799c5a95142f00c31e2ef91f62ea100bd7f49b5792d70200c160df47d7c7ded00bbc7b5fcb24a9e000bf7bad466cdfada00b9b68459db49d5000bd564a29668146200b748278683ff99000b9a4c50329dafc600b306649d352e76b00b18aae4974b97fa00a907fa4f4af8ab2⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,101651,0xb704e7de0fe6857000000000000000000000000000000000000b36615b4f1bc568000000000000000000000000000000000000ad53f821cfafb5200bf5b105fe6cf2db00b9cd1f650bcffff00bdac350c1da39fb00b912c4c70104df700bbcf5f16f5f05b300b70aa2b241019e900b9a671faf39bcd800b38f032733dba0800b706ccbdb28ac4000af1d4428c271f6100add2c4ce8b0b1b200a5221bc81c180a3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨432,101829,0xbbabc78b8f61db400b719875bd6912b600bb0742f3b416e2500b54e90d35c872d500b91b5c1ecd97eed00b341d9a731490b600b5fb7f404648b7d00afcc52aa82c430a00b32adb9275c9d2b00ab14137d742ed7d00ab050c147c11f2000a11c640f64b44ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,102898,0xaf62c8f9301c23800af6e2c8f5a2407d00af75a76f103ba1500ab9ef4b3e073ad500abe00c6350e4b3b00ad02919072ce04d72a3fb9dcc6494c0800a70c229724af01a00a76198b0560364c00b9094588144310800b35817783026f5700b7423aeb7bfaf8c00b19298c92c08eec00b553a12a1adcaa000af7ac0064b41a8600b325e5802a71f5c00ad0e5613400113000af449d74d643f2000a795e64462116ca00a733b972be272ed009da5494321655ed⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,103732,0xabaf2d2b7f0bd0e00abbbb9c11ba7b2a0000000000000000000a90c5390a66500700a932abbbb6a2d4b0000000000000000000a1a4ff5c9b6d57000a377d7e2481f5de00b540e29ddda927600af9bf9f00f1529600b3835e963d8195400addfa7ba7e36dcb00b198549feb9f41700abc4774b832817b00af68d7615711a1c00a94c32126279b5900abb333138940cf800a505681675ddace00a3a148ec7d8206a009b1107d0c62ce46⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨323,103737,0xa90f115125134d2000000000000000000000000000000000000a56ea134788a6150000000000000000000000000000000000009f62e02b00a58bc00b1861433692880500abf1aab9c2e1c2200afd7c9d381e450600ab22befca34018b00adf4cc808842f0f00a914f4ed18515d800abc0573af4c5ea400a597cf4675ebb3400a912d7572b28ee400a1228e338975c80009ffc91745f9934c009733bd695fdb116⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103798,0xade2664c71cb6c700a931440de759bc400ad2363794fa473200a7642c93858a7b600ab342f8bb14ec0000a5510ff634e6f4900a90fc9777d02c7c00a1dc986d7452d4100a53d7856dcddf85009d2300fa4c7237b009d209c4bae1877200931fd36706666cf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104421,0xa16afc8397c99cd00a17667b613829e300a17e06818efe9b0009da3355e418fdd8009de435e258981ae009f047a8e4cf462e00955fad7369955700097ff2b0bc856ea300995396464e913e200ab1fc04c5a126b200a56ab46574b354100a957e33483ca94900a3a17ed8159090600a764e43f67bc1a800a18312622fa3c6e00a53030353312202009f10068c663de8400a14a66337f9babe009988dd908442501009783f2e5da2ed0c008b313431c835556⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105031,0x9d95bf51be0707f009da2494cf92acc0000000000000000000099dcbc23a5653d7009b148002c88f2360000000000000000000912f12cd9ebef310095095d94067939000a7417a3a4496e2b00a193be1669db45200a57e260c0d515ec009fce8c13f62573600a38b8817f6b16eb009daae505deb806d00a154aebe9d7a7e6009b2d81323fba41a009d835a12728b09700959946d9c04c02f008faaa7770b42a8300836a852ebede320⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105259,0x99c7a240973446400000000000000000000000000000000000097142e5c4cf49e70000000000000000000000000000000000008d2fa213c6086be00a3639fbc6b36a3d009dbe30527b5f61200a1a599f0f837f3d009bfdb3112ef49b3009fb26d68b2d35430099d2af0f779bac7009d71b3b93425efe00973b6b098a5502f009990dfceb14b0fd009135f9d0b04748b00874f61c06d6726d00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106066,0x9f838f885511c420099e4b2c15213388009dc651fe86edd83009910e13f7b4ac64009bc92868549a6620095e1c68f66ee96800996fc5d41ca9ed800931f8119ddd3aa000955101865639bac008960e07fc547e790000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108427,0x918ef5e5074db490091a53c561fcb3230091b1d913d43788e008d2241fae5ef389008d8436e11aad4e4008db470b4fd2b800007fb4078cc750a8700850a996ab61629400856cf7a1d700b74009b939a66bf8222c0095f41211e2624b80099cb27d6c505a8700950f2f9df3586eb0097b40e9bec00bd50091ba71137b27a19009538c2373bdb218008dd2e834c647170008f91b6c9cb948310085a71f32483d0a40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111668,0x8d5bb6256bc968f008d6e944b5015162000000000000000000087cac90653afa0d00893f72323098a9700000000000000000007b486f9713eaf11008112e8aa9cdddc10097828093700d6dd0091d8d9637270df00095a95ad827d9ebb008fedcf33d17c7a50093825cef83dcf5d008d7b1501345000f009109af1a4087e91008976e338199a0a5008b6f6a2780f6da60081b44f5f0f439260000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114294,0x892cba7c90bd19300000000000000000000000000000000000083ad3de54bc22aa0000000000000000000000000000000000007752ac3f224e01c00935975ef1015613008da25e3a815a70e009172fe5853e8233008ba9578ded330d7008f474094bcf856c00893a68c3e9a4410008bb7c4d9c2ef4a3008523f89c15339f30087424c5a6de8e62007d48a5b06778e9d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116256,0x8f262d349edfa5000896197179cb2788008d36148471362f100875ffb28febed68008b0a81005109d100083f531ce012dd5e008758702a04656ba007f922efab0deb600081e3b325d088ef5007394e02787a57000000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 116709576740917130553941423455784167879917382711990691626154705257

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
