import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,58,31⟩
def factors := Factors.ofNum 4285 5267 4462

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d34ad634f999b4700d34ad634f999b4700d34ad634f999b4700d54ad634f999b4700d54ad634f999b4700d54ad634f999b4700d74ad634f999b4700d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨58,65538,0xd5cea958c08753000d5cf67bc34f36c90000000000000000000d72b2cd0b2171e700d72dc0dcb70dd790000000000000000000d74b9119073a59e00d75f60ee84009ce00d90d897d04a3a1100d505ef68968333100d967c2d47a6227100d55dc14c989bf3500d9dfa22561c4aa900d5cfe97212298fc00db3ecb9eea22e8a00d72f63b44cababb00db9f92df7d2cb1900d76b80efb01a2d000dbb8d1607fd230400d1bd1eef38808ca0000000000000000000d7253c8c6fd9d1f00d725b6f5317c3290000000000000000000d77af6eb06cf02400d77e47aa3b710470000000000000000000d7a290f3a6c9a5600d7bc0ac3fc2bd6b00d57a22f339ef7f900d54c3c1af3301d800d5f8ab3692ec0f900d5bb848f0dc7d5d00d750445b32b581a00d7260a5ab72e39300d7be682c7e6e29300d780623fd324e7a00d92105d9433aad500d7cba22b7e10f5b00d91ea131643085c00d1e7ce3e65c6aa4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨75,65538,0xd72e45d435d9744000000000000000000000000000000000000d70d8b980f41b52000000000000000000000000000000000000d5020aa1574649600db2ceeca2c9267f00d71498f35652a8800db46e746013a36d00d72a80bcc5dd3d300db553299f29e9f200d72f38893d1398600db49ec08fcba8ce00d711d025440486f00db018f0945d5db500d52c784526ceecd00d70547e320819f100cf26d21dab15843000000000000000000000000000000000000d77f1de3e7e8b9b000000000000000000000000000000000000d755383be8128a1000000000000000000000000000000000000d54359a73a7a5a100d7ab45a6d8dcd6b00d75ed81d3167b4e00d7d0c7a306afe7400d77a8ada41b5f8500d7e5de0f515840d00d78055fc1023cd200d7d6f56cc18cb2900d75ab5223b5ace400d76f0b88f5dc4be00d579e8834ee7dda00d36207becb0644400cf68d145de670ce⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨191,69073,0xd7bf5590a845c5e00d75c8ecd8c2ecea00d79edf50f036ca700d73d688a850f39f00d7662802437d97500d70348045be87c500d7138346403bbd500d56194f9873378600d5411d5c9359ce500d313af4751fc92e00cfb0764f4274f2800cb1c3b3b7ef287b⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨332,76309,0xd3e5d46f05101f500d3ef013820ef55900d3f507d59df796800d1e4bc90b4ac92000d30b5e1d2efdcec00d3199ca68dcfeb500cb86a89e75fbed100cdfdcd435acc86500cf543db5738a13200db041db4cbb6db700d5b7566c3585d6600d9afec955f205bd00d5651d50feb699c00d94749dad2eba3400d3f922cece7eb0700d7af29494e8a89700d322a69caa1db3c00d59bd38b5808a1000cf88784d48b8dfd00cf3d04509f2b83e00c5ac0cfb72d0d8e00d3e2fc2e396f46e00d3ec28f7554e7d200d3f22f94d256be100d1e10b029a503be00d309855621cfa3a00d317c3df80a1c0400cb78d409c66c9d700cdf6e2f90304de700cf50c89047a63f300d7777d4777da81300d5b50ffb58ef45f00d738fae7842826300d5633beaffd7b4900d5dbd08996ed57900d3f64a8e02ddd7f00d53af5cabd6b31c00d320cdd59cef88c00d32e375a653e5da00cf8503281cd50bf00cbb3a4eee19d33600c597a38c515bfb1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨469,81454,0xd194af0d900bbae00d19c0d1f51dd38a0000000000000000000cf769c175d156a500cf9ab78a3bbc2e00000000000000000000c9374f7c667689600cb4d80cf1e0f78900d901c3717a6fc2d00d3a8e8f74251caf00d7901fd2ca2946000d341db315ae6c0e00d718c9e825fc03000d1a125c1ba9001900d55470517a6c03300cfb28ba5533e40d00d32627d0f3aeca300cbddd770856a5e600cb2f679827f654500c304c9f65a0f5110000000000000000000d18f49ea690944600d1969f908b8b5500000000000000000000cf6fc0b99121df400cf93b64551b928c0000000000000000000c91ef9a43b091d700cb40453f40a510400d575c62ceaffa1f00d3a43a3e587d2ad00d523612f0589d3c00d33e1f1bfeb734700d39a36d1cfb8e8100d19bb27657d105400d1f3d11acd62ec100cfab7253292267800cfb1e76b41ad61c00cbcff5050ed61d100c7b0dd7e0415e9e00c1b6fa074627fea⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨474,85027,0xcf30c072789a003000000000000000000000000000000000000cd0de9f7c09d05c000000000000000000000000000000000000c709d9907c9907c00d5b37beaf792e0f00d161207f94d432900d5431ffea1164e200cffddc01072820000d3ad04a2f5908c400cf356727e56d46000d1e4ae010b04c5800cd2467815a98e2700cf7680b26da576000c7efda9a9d74c9900c7704c7e8a1c05c00bf06ecd7dea1550000000000000000000000000000000000000cf2967e6bf554d4000000000000000000000000000000000000cd04da596c2e6ed000000000000000000000000000000000000c5d991eb4c6734900d33cac97828609300d15a840da42998700d1d837bf6c7080d00cff3798bd2e55d600d13a8e10c00e61500cf2e020ec98e9b700cf65695b37fd51f00cd1b1da149d480a00cd15f8910cefa4400c7cf4b31fe22bbb00c50954f24de22de00bdacf98c3c5d988⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨454,88070,0xcfdedd99761239300cdfe14da16ef54400cf57eac8815db3700cd5fe02ea34112b00cdb359f3975518300cb8d9cb990a846b00cbcba8a911cc13c00c94ad5741f0a29300c939d0dd880ab8600c3795eed867561200c12748deea8c03200b95575afab5be91⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨312,91172,0xc7bda8fb668bd8d00c7cbbae23d19c8d00c7d4f8828003e7000c514a0e7fb7b92900c54369163b6cd2d00c55e10f381b38b372bd2213bc6eb182000bf5eb8218d6144700bfd3897d5a6bde100cfb0d9ac7ef7da000cb55384a20467a900cf28400c65829c300c9c207e02d8961f00cd5f251eef6828000c7db4431e6f3cfe00cb4fe50e82839e800c56efb217dab36700c77f92338ef151300c10d83e8b4a5d3100bf33e63f95a064700b5ebbd4fcaa7d2600c7bec22ca6f1d4900c7ccd4137d7fc4b00c7d611b3c069e2d00c5159de9b40fe2400c5446617f40122800c55f0df53a47dac72bd27adef1a2986b00bf608cb9cf2988100bfd55e159c3421c00cf192a11b70e29100cb55ecc8a170c7000cd834d632d961e000c9c2f9acc2d2b0900cbcd841ca26f15000c7dc5d632759cbb00c9be37cb2eded7d00c56ff823363f86100c70552c6a5d4b8e00c10e6e34d589f4f00bd9e8d596a4038200b5f0bb915b31fda⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨376,93589,0xc505ac28c7541e000c50d8259fc927250000000000000000000c151d0296d81a4e00c187329984fb3740000000000000000000b9f62247e7b932d00bbdd135d1e1e13200cd0b457c910177a00c7a0e38722e2b8f00cb648398916df6a00c70ba4a16f2d6dd00c99c14fc484e81300c512f751695249a00c7884bfdc5a27b100c1aac9bdb93d01900c3e9eb828bb055700bd517eff6f9eace00bbb694a1b63830a00b34f39ac6ec15300000000000000000000c50bea716bd78b800c513c3e2f4bfb590000000000000000000c15ca81ef50b0a300c1921ed7ab21d0b0000000000000000000bb0b89b96a5ebe600bbf37a972843f0500cf3179f3575bc5700c7a98306bc3c14a00cd9779c82877c6700c7113ee6e7192cb00cbd6fc9c384479f00c5193b1170854a400c9c05f9a941aacc00c1b5c2daec3ce2a00c717f9c25e6c09100bd5cdec73f6ecea00bdf545f0b3dc48e00b34e202cbca96c9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨817,94562,0xc139ad9b3cb0a1f000000000000000000000000000000000000bdba454b2757d6b000000000000000000000000000000000000b7a2628f6e4004d00c93c37bdeb6118500c3eb1cc693f1d6a00c7a23efb69c9da500c338f82eaffda6200c5e175bb3b0873900c140e9f14237e1700c3cd67c8e24625e00bdf1c89fb3fc3de00c127bd2d007226200b9685b5a723304300b9047dcf274778900af55ca5533f7f6b000000000000000000000000000000000000c1492d17140acd1000000000000000000000000000000000000bdd7c469a29a447000000000000000000000000000000000000b7e3516c15221d900cb696b55b93e81700c3ff5756801c46e00c9de082c29f10d000c3467702b07f22700c9132413bb4058600c15083e60102d8b00c707ae2b60af2e700bf07f1c38df90a000c352035fa73a77400b98db8f0dbc4cc900bb29ba2afbccd8100afbc3c129f20096⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨919,94847,0xc7a68fd946d3f4f00c131d121c04add300c716975155aaa4d00bf8652a56fe01d100c53f27fdbf51e6200bd918c5280244b000c32dcb7f65325ea00bb32e448839b20800bf723b343ff052b00b59935ad23c7fdc00b736e0618af496800abc8f61efc264fb⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨524,100456,0xb9f98b3ca68b78b00bb04e7f64be03a500bb0a3f95f95bb7300b73222bb508125e00b761a11a6456bcd00b77cb0c6f949a6772af977c1267ca8c700b19ec9b8b451f4900b311a744920e7ce00c3574dc8426e71400bdd2e2144b4093400c1ab3064aa0c4f900bd17cba8d31609200bfcd7ac901bce4a00bb0de356b716b8500bd9aab470769c1b00b78ddcd4b1f237600b9d896ec491dbe500b33a3466f4bdc6700b1d1a4f3726a12000a94aaca5775093d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨311,101356,0xb734bf00ad6c73f00b73db1cc6ec002a0000000000000000000b38c8c16e42e08000b3c4c5a7efb9f7b0000000000000000000ad3536854fc248b00af1b46e571db7af00bfa3596290dcbeb00bb1885324785e1600bf031c8b55e931100b94e806d8863eba00bd180979bef485000b743ed6051f060600b9fce2ace251d7000b3ea30e25f8c3a200b73cfbe0b0aa4d300af8d21aa2302b6500af28380d46b522e00a58ddfc0df2a4fc⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨365,101417,0xb384db04a6c0b55000000000000000000000000000000000000b10d201ba322d9a000000000000000000000000000000000000a9fd1e150da88d200bd00806e8cb9fd200b75484cc03977e000bb3d59a78fcb9cd00b59726098fbb98a00b958df5ccbd539700b38d464540fc66000b73c315f51bdc3800b12b6541dd43ce800b38bed78460b4eb00abace11be8a52d500ab5daea951d855a00a1af782626b8a4d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,101648,0xb93e91965965b8a00b3a2d1d549a8a9f00b788d933d55234d00b1f2cb817f7948100b5a7e3008ffc22500afe1436a53b131600b37c81a5e619a7a00ad5904aa0233f8f00afc03ce6703847d00a79aaf11c863d9200a780d4e9ef1c2e3009d9d8d9c2ec3c23⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨307,102849,0xad088b40547de0700ad110f17c73569900ad16a6c0205d21c00a933dd7493cdba600a964a71c9d361f900a980738c2f1436672a16dab80487eea700a388527d347504700a503b9e5abf2a0800b58c820f3a3758400b1009a77083ba9800b3e1c6116c7ba2000af2c51cc4582b1200b1fbd0c0a52326400ad1a7621159106200afb6f36cc40e54e00a9921761f0cb3d900abe2084fb50c5af00a52aa0e55f4fad700a3b950c342006d9009b27be0d1f66883⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,103849,0xa93f8ebec67487d00a948ec6cf0cef990000000000000000000a58a2d1b28f64af00a5c36728750c93600000000000000000009f2c75225ac50b900a10ea57f369c83200b1dfb07ec3d5afb00ad32e9ef269a74800b12117f9d0fccb700ab64b7ed10f752500af30066bdd2c9b800a94f7274a9122cf00ad0b95aa39af52c00a5e98148a9d8d3c00a93ff83a5be755400a17b57f3b16cf7300a1272740c1cf49b00977a4136cd477b9⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨337,104000,0xa58ea6281545942000000000000000000000000000000000000a30aaf4f564004f0000000000000000000000000000000000009bf3d93ac941c3c00af22964fea8daa100a9713212b03286200ad5e648d98748ec00a7adf0f65a338a200ab726374f386a8400a59767793587daf00a9498dc32c5152c00a32941175bba7e400a58f910998ebdff009d9e1bb47d2648e009d62a0eea3350d00093a4ddbed86af65⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,104180,0xab6578ce055dcee00a5c23291dfb8c7500a9ae09aa24b58ac00a5056d0aacb640400a7c445691ab028600a1eb5cc2fb833ee00a58ba3e0f9bf57f009f573a4c587161800a1c7997c1a17d8b009997861105b1a6200998d6861a9a9ed2008fa4a93c709b813⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨270,105215,0x9f0f4253d604193009f17f3e9643baa2009f1da99c9a79744009b37c90cf4e1ca4009b6851e42726f3a009b83f965594188672937b44d41380c1e00958e7b6ededc1bd009706512721c4c9c00a7ba7651c90410400a312cef763effd400a706d98a67aade100a13a80611aada1e00a50f0c908c4eee9009f218d754b8c7e200a1cb7ad994238c3009b9585cbb2d671b009df38539aca2d7e00972ceb84ad80ae30095d9643428ee96c008d36ef7c3b1dbdf⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨238,105962,0x9b4b117bb44a0bd009b54a85e0b068a200000000000000000009795bb0a43d76740097cf1a505217d200000000000000000000913eaea3be8d71e009318cf675b01c4b00a50b9fc7e9ae32d009f494f47c6829b100a33c5d357cb299d009d7783768ae7b5400a146c8f7194a185009b5b5622da80856009f1b60315e12d240097f549af0803fb4009b5077663e9c9c10093858936d22d958009343c155dd6f3f50089974339481395f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨302,105864,0x97a251b06335d630000000000000000000000000000000000009516971796146af0000000000000000000000000000000000008f0d2e97e05775900a145f2053f8a583009b8eed201a48911009f826be38af81390099c90074c30b10f009d9260d22669d4a0097ab5827baf602f009b61cccc3a8ea6800953581799d02b230097ab1b56c139b98008fb4451bcae533e008f8c3b9e181a5dd0085cef5f4f91027b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105853,0x9d94619805d04560097eb5b4387ffe6b009bdf2f74a6c46fd0097193c2fecf6ecf0099f182bd506ab2a00950574bbcb67f070097af3acc425aa3800916c16c85cd454b0093f09850dcb34d4008bbace7497b5611008bc498f6f6825390081b7131c5a1578b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106446,0x911b4d9cf55d70c009124291bd969d7800912a12524748d98008d42f6ac215884f008d749efb7ec6fb4008d90b18392c28a300850f337cf744135008786ba52e3c1f08008903468880416940099e4991a9c3b3b300952542f54e1f51300991c26a500655cf00934b5733450555e009721a7816d2c20900912dfc6b0e576c50093e5c7058137d98008da255e64e7dfb3009104c546104c16500892bcfa863572d6008734b8a243267e50079dcc542cb65236⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107037,0x8d3e6654c3f9bd7008d482a3b9f1c9d9000000000000000000089714f7a967221c0089abc77fb135c4300000000000000000007fd5e57c5cd95af0083967e78d49dc4600970ffa44df07939009148047e7e3233000953d597d4fd0c60008f70faf24a916df009342b877c23e2cd008d4ede3a72f048b0091117d1786518c30089d21d03920d7db008d32d8ec40d4204008538e72ad164fac007f5aa7632ab4cd50073207c5819497f9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107260,0x89673509853d1ab00000000000000000000000000000000000085ad38b2fab06e70000000000000000000000000000000000007bd73b3695e9b9500932e678cf6ee601008d6c5e38ba6aff400915fe833f8a99c2008b98acfbff9df71008f6436d736430d200896fd936776094b008d2a1167642c2670085e9911e330d48200893e4f594f1f98e007fdaf9afe9ffc140077161e5a8239bf900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108102,0x8f4b2258d78181700898dacedfbb72eb008d7cede710a32510087b781aee3847c7008b785ff2dfb810500857d2fe0921fcd1008929806f0c472da0081bfaf985c4813300850c2bc4bd47231007911d409e25603a0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110539,0x813cb2cb14d11d600814e52a35175c2d0081584d42514e9ec007bc54ea12ace210007d2eeb8019c6600007d54779f7f7183e006f525a88d11cd3900739dc174b9b38fb00751b35d320b9bef008b5a32b4bb8945500859bdb44ad862900089825fd4c3b99ce0083b64b72587ef9900876827983d9442600815f19ed10ff44d0083fb696124f04b1007d6c30195bfb701007f40dcc33f5d506007548566553241f50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113872,0x7d14abb483e578d007d23a04ceb45cce0000000000000000000776793814eb290b0077f3e9fc92ef50e000000000000000000069fdb9813904bbb006faaa6e5725ece700874c8caffbcdd31008186988970cb767008566ef53340a6da007f901f36697a1d100833fe81e9464c31007d2d897581c5ed5007fb0041e01fe99e007925284f5dcc474007b263921c8185b1007152924459a4e100000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116564,0x77dfb48ba8dff4300000000000000000000000000000000000073516ff5afbe0010000000000000000000000000000000000006706ce59affc0eb008329fef9062a2cf007d5a753b534012a008139d46168c79da007b597a7bfcabf97007f0f9e20b8c2c350077f56e513720aa5007b6674245a128220073ca16de7281ac7007702afd9fad138b006bfe0d770b70fdf0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118565,0x7dfcc09a96b27c300792587707cb6e4b007d06f28a367939300771e9aa9070e45a0079bb85b12e40597007390bc8bf9dfc7000771981aa73a949b006f3cb72c2d4468f007184dc9e50fd5e500633a2db929c1a120000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 390087370022057257820490793517895817176358492851504626518761785

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
