import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,26⟩
def factors := Factors.ofNum 5390 10206 6088

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨613,65538,0xd5c01a73ac461fe000000000000000000000000000000000000d723263429d6376000000000000000000000000000000000000d74f85fd457776800d904baa7b467ac800d3fae1abfcfe54600d95c0173280186900d552685e493314a00d9cfcb08d6ff79400d5c09c29897c43000db33d719cf8e17300d724c90bbf740b700db8f475f29ce1cf00d75ba5fe719106b00db9c15e73e396bf00cfb6369a7157c6e000000000000000000000000000000000000d9150c798f145c2000000000000000000000000000000000000d967d8f9f42794f000000000000000000000000000000000000d99e09d859d892d00d76263b4d5035f000d73991ec085d49600d7d8fa4f26faa9800d7a2968167b4f0500d93b08417e59c7200d9155d4650b8ad600d9a19e2762f561800d969e2ca6a1de6600db0cf33ebaec05e00d9ad24f7cfb9abd00db022dfbc618a0f00d1ca5c30e9f39e5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨886,65538,0xd97d90a8477ba0200d93bbead0b557c300d99d599405bb90f00d9530cc7bb6a5a000d9acbb8d1de2e9900d954d67d028677b00d998b76486f079000d92c3cf74bae47a00d92e5dae660456600d721265deefaa5c00d3240e938e3e55800cdbee2c8247bb58⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69789,0xd7975f8c1b245fe00d79d6757ee1a49800d7a15d43c08bde400d5c796bc723d37b00d5f20b5ab755e4900d7051e12875e1b000cf2d12d0b6d42ad00d1e05e711fc798d00d349b15e690dc7300dd53e64a0d7d3f900d92875d5add0c3a00dd359a93d1f563000d9096128c3668e200dd03d4d1d1a458700d7a4100ad87e33b00db7bccea5bd990400d70ccaef098476f00d98e9ffe034d0fb00d38079049a21afe00d1d2c0d50203c9900c90d4f60c5c5d8300d7986d69778415600d79e75354a79ff000d7a26b211ceb93c00d5c92313cb0249a00d5f397b2101af6900d705e43e33c0a400acf339cf7877f2e400d1e3a003dc7789a00d34b5227c765bfa00dbd87fad76ed31700d929203cb77472900dbafd592c58b0cc00d909ff4b4ea3d4200db6b9fabca9ac7c00d7a51de834dde9300db0b16cb91c5a2100d70d911ab5e6ffe00d9199282d46955700d38219cdf879a8400d133f45f397a17400c91557583ec8269⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨623,77655,0xd56970594dc41e100d56f4ca3e630ca10000000000000000000d35b84e81e280c000d37bf12b996257d0000000000000000000cba6ce789b256e200cf1bde4e01d8fb900db982bff3bfdd8900d756a54b5421e3c00db4c0c48614924700d71049a2f3d37be00d9e90d78165400b00d57357b4ba1cc9700d93521dbb72284900d3914b6131dd79e00d710d0fb57192cc00cfae22b204ab09300cd7376653e2bb4700c5227fc4d7f91f00000000000000000000d56b746353563da00d57153ccb7c69460000000000000000000d35defd22473bc200d37e6bf8ce6b6760000000000000000000cbb30f1bc9a8fa600cf1f6dbc2b6367a00db1dc8815cff83400d7584c564e2171600d9d2faf296d3dc300d711a92dcfe903600d9591393daeae9e00d57560fdc2bcc3100d7b690ab8feb85300d393d0434a48f9900d58501d696762aa00cfb200b1974dab200cd08e5309af355400c51b23553e8fbb8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨656,83168,0xd30f18710998fa4000000000000000000000000000000000000cfdc88a593fae10000000000000000000000000000000000000c94f7b9a18b020d00d9731363abf1d5300d52f84dd6288ebb00d918c257d55467d00d3beae7dda5c42400d77afbb474295af00d3131b51509553900d5aed973f75519a00d102bedfb47fb8d00d34494687c292d800cb84b041543cbe100c9975ceaf3edc8900bff5caa6c6237cc000000000000000000000000000000000000d3117da237a118b000000000000000000000000000000000000cfe1817d6002169000000000000000000000000000000000000c957bb2c8f43f9000d9050dbfa470dc300d531ddb6a29eb8100d78cfeb5db7cd9400d3c24c100e2c92f00d70cf4ce386fe2400d3158531cf111ae00d533b2c51a21c3400d10550bdda4017d00d1d3224591769d800cb89f3758cd7e3200c9269062f3011d700bff8510d5e4fb7f⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨731,87457,0xd58eb16dae4ed7300d1c9d1cdc2c79c700d51f11e8529997900d13d482f0bb1efd00d369e65401d3daf00cf659b11365be1e00d176968288b9a7c00cd21eb20d52757900cddb3f9cef53b8d00c70745952c3bc1a00c510b4a1ddcf19000bb585a45572eb81⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨613,91428,0xcb794a92b5cd9ab00cb85f2101abfa2800cb8e41aacb6108c00c7ad9e7d7006ff400c7ff9c94f9012c100c9172a3997cf7043cbf41dfc845bd56f00c1c2a02752633c800c332cf79cc9fc5600d37b6200d27f48c00cf2ad95dfccfa4300d302346e09bc97c00cd871de9005cba200d12db97ef11b17e00cb93eb308ffbed800cf16ff3ae72ab2700c925fce06d1c2d300cb1d34f455b356100c364b00cb1fd35800c1368957f61bc0600b7b59a6b66e31a700cb7c7eb0ee1a69200cb89262e530c70f00cb9175c903add7400c7b33c5b2077e3500c9029d3954b908300c919f9287007e263cbf5c71ceef1f3b400c1cb628e68ef2b600c33730ad57e5bcd00d378838d6ad942700cf2ce11f0cfa83f00d301f65e4636f7200cd89de6301e270800d12f367810e654e00cb971f4ec848bbf00cf1bd139b42743b00c928cbcf45549f500cb2c170a543267600c36911403d432cf00c141a7a346bd41e00b7c1347d9a8a366⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨648,94665,0xc798d11ab4e175300c7a65e7da318b3d0000000000000000000c3d73b04d7f45d500c5182f2b171403f0000000000000000000bbdb0c50727264400bf17aaebe6f899400cfbef07873ab13800cb5b0b14db5929800cf2582f54739e5700c9b547a66f076c700cd49f4ae7613e7100c7afd069d715c8500cb2acde80561aeb00c535f7f50d33ff600c74eb91c787412100bf9e17d1bb9d84d00bd71d815557b47c00b3ffdb45fdc9c1c0000000000000000000c7a0115bf3c3f9700c7adb1b5f74f4e60000000000000000000c3e317a018396ab00c51e571bd6e5f360000000000000000000bd06730d0e9b8f700bf22b0e83e055ac00cfbca7e69bf20ec00cb600ff6865c7ae00cf26090263184cb00c9bbee668dc5fa400cd4c4c3ca3aad3100c7b7308de7a631100cb2fe6167432cf400c53c4478df91fd300c75b2a9e46ec2f100bfa9f1295694aec00bd7def483fed33100b50b29cf5247c93⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨683,96335,0xc3c067e1c1bce5a000000000000000000000000000000000000c11a9c5ff92e9f3000000000000000000000000000000000000b97636478ecd29f00cbeda4db5a0b44f00c77c814e25e6a4600cb3f029bf9cca2900c5d7f6a8c117c2000c961e6ca7bf3fce00c3cc3aee6dd0f1f00c7401846c650b4e00c1469879302028100c371731aa18541100bb870a30100f99d00b99a5fe13bb24d000afe554306f35a7a000000000000000000000000000000000000c3d5a61409d73b9000000000000000000000000000000000000c12cc7b67996a5c000000000000000000000000000000000000b9bf691cb95d08300cfaeea005a4206400c78b6898826a77400cf1678cf17b659800c5eb5d4cc1a34cb00cd34edee90e3a3900c3e19de816e745b00cb176b3107ed43600c1593a6ed5396a900c7428072272eca500bbac5d4e43be1de00bd6639e224944ca00b12293c09b72ab5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1622,97085,0xcbcf4e97eb273e900c3b38c429c90adf00cb2909353c4ffa200c30d158872c5e6c00c94614047125d5d00c1057d676cffbe400c72112c2fe8b20a00bd684015addb2b500c33b362e4a2d0a500b76db38869eeb9b00b94f0398f2327bd00ad1276271f88052⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨953,118914,0xbdfe1cb7b052e2300bf09993cefa09f700bf1085c8e49441d00b9c8d2bb4ff752f00bb10849370e06a700bb29a62745edae63cb14ec5fd87a955f00b3a0554a9a0bae700b51aa6af50fe21400c932fb67686032700c36922dc76e65db00c7412b176c84dc900c168c044207e9e500c51bd0d8cfba6c200bf153d68b01e74d00c19190334d7d9b200bb3998abc50901100bd50a32e355658a00b5483c7bc498d3000b3563d2e002fa5c00a94928009995de5⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,115990,0xbb00632f50521f600bb0a4eb449cd5550000000000000000000b5ed7555116e28e00b7267696f1069fb0000000000000000000adb6d398cde79e400aff5960e24b07e600c51f81dafac4bbe00bf4e54a9507d57500c3343e5ad93477800bd56d4237b0d79300c11946ea22d7aff00bb113e0f9a3cb5900bda343d509e81f600b7465eb8bfc08c000b98de1d96cde41f00b17612d0cf0eb3f00af62ead85e3865700a56561aac2e8411⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨319,114192,0xb71017f373aea31000000000000000000000000000000000000b323ccc96b37ff4000000000000000000000000000000000000ab46718d8b80bc400c1190900d7e0a0000bb46be3670a2a3600bf329545188c82a00b955bb67483bd9000bd1e9be797ac3da00b71812d4f9f1cd000b9b83ba9cc221f200b3529f5b26a094e00b5b2babdda3c5de00ad571645ed081f800ab7dd98967db3e500a14893c09f745e3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨342,113298,0xbd1ec657fda0ec000b74c050f5c2a79500bb3b1e2d5c61c4b00b55dc83f8a29be900b928172c90d71ab00b31f1ffeeed233a00b5c209265a0eab000af48f81b7f12f9200b1a2fd418cdcc9e00a7e575ce3ddf32100a76611f9fe490ec009bdeedc6e968ffb⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨292,113911,0xaf08043733f5b6b00af122d3b774746700af18d981710331a00a9dd2625320923600ab1d17c0eb73aa500ab37992853c06753ca1242fae6de629100a39b58e4783d39f00a518cffbcde568e00b929e7c9ddc742900b35558be643bb6400b744651e5ade5ab00b1633f130656ee700b52ad6727dc8a6b00af1d65573fcf7d600b1b3401addab9da00ab486aee7a29d0a00ad685acd99d64ce00a546cc4ae65528500a33ab1fa89380c3009943baca8d4532a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,114736,0xab0e99bf155f0f600ab1894fa4611e030000000000000000000a70043a5d33ae6700a7326c0cfecf2b200000000000000000009db1d6de4d31ed2009ff965200254b9400b5304d3ee0ad6c400af592f0473b62b300b3496f0480559a000ad65838aa208e9000b12f655845a146f00ab1f8d6653e199500adc3bd1caf2d88600a753f48bdbb915400a9a31a209999f9400a1783f0752b61e1009f7a59bb25fc911009577cbc4bfbbcf4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨265,114799,0xa7207000971626b000000000000000000000000000000000000a32f00eec47d8790000000000000000000000000000000000009b4e68e8126d1d700b13791b73b865fb00ab5f523d57da5ba00af51ca47385ad9500a96d0e7f1ebf57c00ad3960b429a542500a728aa731e7c5a400a9dac8986b676ee00a3600d27b4d482000a5cae765c6e2616009d5e63fb33d3adf009ba2723e59bdc3e00915f65dcc3e940d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114775,0xad43768871d121e00a76a75c8edabd3a00ab5eaf1948c48f000a578a2e42c429c300a944ce7912bfbd500a330a031149f2b300a5e595e7b9ed34e009f56e3edf83418800a1bd032ffe833f20097f7f50a2b00f8c00977c98964920b2b008bf4b90339dacd2⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115438,0x9f147a5b224c165009f1ecc3e94d27fc009f25af4ed961b500099ee080296f427f009b25c827f4b6934009b403842ad2a422008fb80321b2adf330093905ce76efa06b009510eb4c1453bcf00a94980d4c5b005a00a36fc06fc67dca400a7616af5559812f00a178c5acc0190e600a540a44dd389bfc009f2a3edd28d8e9900a1cafa6e96b0115009b50d5af5bc8652009d7427d9527271500953f0d7b8f04a42009167ca96dfe196300830bd534f580afe⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116103,0x9b0d16482fca528009b1744184aaa901000000000000000000095e722a0926a207009726462f55ca26500000000000000000008b5317668b6a163008f910ce2eec3b5400a53fb53b158132b009f637a5ef11007c00a35522e0dffad64009d6a9450753158900a1350dc5e7f5dab009b1e4836e0621c6009dc1d0c12865baf009747a32f92856a800998d9796527ddf50091414fa27f847580087b7b87a6582bae0079802e5a50ae4fe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116180,0x970c3d8ce5035300000000000000000000000000000000000009303ce146119b75000000000000000000000000000000000000874e6e755b1ad8700a1341dc38e9c840009b567ab2271a6bd009f48ce0d87e3b4f00995d9b37b392eec009d2a80c0081eb0d009714515c7d305c20099b43f9a254f10300933476538d00c700095832956cd94191008bd2881ae96c4f5007d890085c89eb5100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116467,0x9d2805bbc523931009748afb4571ce18009b3a7ffa364427a00954d72d13da7f8f00991a0d1289a6839009301dafed91bc9600958d0cd14e60be7008f0199573de1f3d0091353f0f592c092008384ab95d29a8690000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118193,0x8d87871cc6566d9008d9f5f38eccdeff008dacdf63a444c980087e8fd9ac5a6caf00894c434791c5aee00897778eea4e7f050079e041d77ad9472007f25a425daedca7007f91fcaa9a2342b009915732c0eebbb20093321aa67332f3e0097207cc1826e6f400912ded3cd98c8e90093eddb133d34695008db61259e90100c00913a36a8430cacc008992c526c4e501f008b544eb2673807f007fd20a517ce9ca30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120815,0x89423beafad6c9b00895580dbecab99a0000000000000000000836386b0dc1fd1800850125be060078900000000000000000007569c0053590ee4007b2ecb2ba0b79e10093e96fcb904e91f008f0b6848e62a7410091f07237f23ae3d008d0056d5e3804ec008f9acd0ed3b81d5008962413d46be1df008bfab094e65d7b9008531ffe119ba93e0087250c2c41640d1007be090f2bbbb0ef0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123081,0x850800b84abaec60000000000000000000000000000000000007f34e876cf30f620000000000000000000000000000000000007175067f55c4171008f99cece1c7ced00089bc2120a26b475008d976d1187ec77f0087a048491ee595a008b488f54588adb500851563d97799e3800878ba41f6ea987d007fbab26ae743a620081e59de977c85c3007769fb9b4fd8d350000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125055,0x8b490585b08b0bf0085620bd7102f66d0089413d764dfe0b9008344e96fae228cd0085f83274046c5e8007f9f40e6167767b008322b607bd4c289007b149be0b4bd35a007d5d4758c37e3a6006dbdf17ab59c2fd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4754763303005497691878370224967299904842193242471809283663744281

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
