import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR37K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,37⟩
def factors := Factors.ofNum 5538 10715 6257

private def p37 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d550857623f24d9000000000000000000000000000000000000d750857623f24d9000000000000000000000000000000000000d950857623f24d900d1a4a6d3aceee0f00d150857623f24d900d3a4a6d3aceee0f00d350857623f24d900d5a4a6d3aceee0f00d550857623f24d900d7a4a6d3aceee0f00d750857623f24d900d9a4a6d3aceee0f00d950857623f24d900dba4a6d3aceee0f00d9014856b0e6bd3⟩
private def g37 := p37.grid factors row 37 Table.last
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) (Suffix.last factors row) ck37

private def p36 : Recipe := ⟨721,65538,0xd772994f8b2a8b500d7482c400ec91c100d7ee9de21a29c9d00d7b61586038d65b00d9497759332316900d9225883028713f00d9b4c2245974ca000d97ae757a91e9d100db19286911d1f4600d9c107361287c9300db0d01622eef5ef00d1aeb01376600e6⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨485,65538,0xd961d0dd084383700d963ea95de75d7e00d9655557584dfea00d9240bf936b80bc00d92f97a6cd98ca500d93677bec75d0be00d30bcd111c81f0600d57ed3e5d5ee5d900d7067308ef0c15400dd69d95ca5f077600d94c5d24db596e400dd872ebbf53803200d964b19b4111e7400dd948a6c7bbe27400d9665461aef978300dd7f5567dd623c700d93af0c11fcca7900dd19384d53ec7eb00d7313992c43db1900d5b66d1d9c1425400cd0d43da0cc914b00d963505475097fe00d9656a0d4b3bd4500d966d4cec513fb200d9257f41bdb7f6f00d9310aef5498b5900d937eb074e5cf7200d31498e7097e0be00d58339d0cc6c6b500d708a5fe6a4b1c200dd05590d4afa5d100d94d9f10469ee5f00dd1af6080da2f9e00d966198123a8cce00dd252a430ddb1b400d967d3d91bbf74c00dd16a473e6141e600d93c6409a6cc92c00db98cf2721129a600d7336c883f7cb8700d52d742ede6680300cd15cee777da2ec⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨370,69817,0xd7b34e9e005ec9d00d7b72669eb53e250000000000000000000d701d145e0ba97400d710450902cad890000000000000000000cf85603229d7fcc00d1d7817cbf6b0f400dd64e884805160800d9377a656cac2a800dd45194c8a59daf00d916d2480fccc9b00dd10f54e0d543f700d7b9dd45eb26db700db8eed25b97778800d719e39be90a0ed00d99d22a05ca61e600d36078e65c6805600d166b5880eda02600c9048fa64994a320000000000000000000d7b755b34582c3600d7bb31389f56a410000000000000000000d7049679420c6d600d71317a49ed9f640000000000000000000cf92602ed08c40c00d1df63f1eb9b93900dd047364971ba0700d93a07b3fb8f2af00dbdc14153cc898000d91935ac4199bc200db9119398ae2adb00d7bdeab2f2238df00db2696e9f1a1d1300d71cbef051784a200d932178c730d05d00d364d4da51f6ba400d1030c8d3df041300c7fa90ea547e90e⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨354,77886,0xd57b7fe809b8096000000000000000000000000000000000000d3785cf6a2c5349000000000000000000000000000000000000cd3b62aa81b65f800dbac9e3a3ed30a100d767ad8bda94dd700db5b29bf3f7146200d71c3ab8a34a39c00d9fabc777dc1fb800d57f3dfff2f1f9800d93951e2059e48900d38eef34d52b19a00d702c28c3ea5a3e00cf4cdd23e89605700cd7b3b00b4b931d00c3d2f66c7778157000000000000000000000000000000000000d580d165dd99c62000000000000000000000000000000000000d37e0488c4d021c000000000000000000000000000000000000cd4325a081451ea00db3b21703a4867b00d76c52ca9b16f5f00db006775195f76100d72004d94d82b8500d977c4f86e27eb200d58497473d7939d00d7d3a4e9bc9aa9400d394c1cc9a490c200d5849af22d22b4e00cf5225060f1399a00cd175d4cf67d03c00c3cb22a1107f3b0⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨575,84008,0xd918705d1cf40aa00d53a325d8f907c400d7a4ff62143449500d3c71ff60a0dd1600d716f3e92e1240400d3100e394724cc500d5312d071b656d600cfdab636535f27200d19cc16da4b7b4a00c9ea5badf127c1d00c7fe12c051051b500bf49497af9c4117⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨636,89036,0xcf2f438fc765a1d00cf38e411231c16000cf3f36aefc3780500cb6c72559bc9d8000cbaf92e5628c9c400cbd5d26cc00171936c310aa5ebaec4bf00c5979631c9cfa2a00c717b0b5172bd7700d71826a744b950e00d1be28c0c337e0200d5882966f99e9f900d12ce8910f59a1100d3da419f36bfae200cf43856fa98d94300d1c8cbd4894eead00cbee17c7216998b00cdf083a629b0c5400c74623ca5dfbf6a00c50cee2be8ef28400bb7a3218ac02bab00cf31cfe1dd2a6ec00cf3b706338e0e2f00cf41c30111fc4d500cb7126aa8ef7dc700cbb4473a55baa0900cbda86c1b32f75e36c329eb0bef1332e00c59fc23e198ef5400c71bc6bb3f0b80d00d71f63b54627ecc00d1c126fe1745dd800d594dcd2cffcc8100d12f0276692171b00d3ec664fb6c539d00cf4611c1bf5261200d1dfca30ef0cff100cbf2cc1c14979cf00cf0cd54dcb3615900c74a39d085db9fe00c51d41a1fd2b73700bb8557fd6cc8297⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨689,92958,0xcb534b366583c9100cb5dfab5d50a2980000000000000000000c79893d56ece5b400c7e292fffee319d0000000000000000000bf8a585d30618e100c1ee14c2007651f00d35d33e09d2c4e000cf11386854d57a800d1d39e0a0707a5800cd5f99c7303021f00d10d4eeba0a697700cb656ba91bac8be00cdf6666a67503a200c909feb8ce769e600cb25798defae04000c3731712fc8c43f00c132e841ab3a63500b7ac9e36e857e390000000000000000000cb594da265706f100cb640c378ec979b0000000000000000000c7a2d8a00b6757e00c7ed3857e2398610000000000000000000bfb9f13eca7699800c3013680f67b31000d36751f6939d7bf00cf15259be295b9a00d1e46422fe60b6d00cd64efb0cc4f16f00d118661daee7b3800cb6b8771cd38df000cf07ff1eac6216a00c90f70071960dbb00cb39ef01559da8e00c37e0862491652400c14693e9754007700b7c058c733f70f4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨730,95073,0xc77bfc00ed30a84000000000000000000000000000000000000c3ec9f5e2d81b79000000000000000000000000000000000000bd33e6633084d6500cf90a7eaccbcab600cb368e723786cd500cf06960a9dcbcbb00c9872d11871c0f200cd287e9d17671f500c785931e04e887900cb11b2ac551cc4c00c51b445c57873dd00c742ecf19aa25e900bf540826bbd7a8400bd4ec10db17482100b3888be62a437d4000000000000000000000000000000000000c786bc7ccdfdad6000000000000000000000000000000000000c3ff392e97c9f5c000000000000000000000000000000000000bd5a113105fac7c00cf9ceca76e6af9200cb3dc747ae526d100cf106c619ddcccc00c990d969b5abb5d00cd35035e36fcc7f00c79071d4c5fb66600cb1f8ce6f49b11c00c524f6cb895a9f000c7580b705ab4d8d00bf6768fcb709e2600bd64f45e5280ab700b3a6dfca284c36c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨967,96187,0xcf8fad7acd3519000c765a98ffbe094c00cf02b9ef3f7050300c5bdccd8464d52d00cd1f3ffc88f0dbf00c3b5289841b8be200cb016147c3edc8e00c12d2f8df9cab7b00c71900064c5412d00bb13703c8945c5e00bd144cd662192eb00af5c837f18443c4⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1424,97215,0xbf9ed30db35d07d00bfae4b32f69cd0e00bfb8741c0229ab500bbc177e4f6b16cb00bd0b52de74e5f9a00bd2397347e623f200b38d9d8190f166500b5e04dbbfd0571700b7456a6de4ae61300c7f490605151a5200c3806790321216600c73fd15d6ad2c6800c1d646724c4b4a900c55b64ec18626f000bfbf60179a4a5ef00c32bd6f43c0c77600bd32fd54ad2305f00bf2afab1f1f3c3d00b77999143582b6800b56849a42c8592900abce60e3d99361a00bf9ed30db35d07d00bfae4b32f69cd0e00bfb8741c0229ab500bbc177e4f6b16cb00bd0b52de74e5f9a00bd2397347e623f200b38d9d8190f166500b5e04dbbfd0571700b7456a6de4ae61300c7f490605151a5200c3806790321216600c73fd15d6ad2c6800c1d646724c4b4a900c55b64ec18626f000bfbf60179a4a5ef00c32bd6f43c0c77600bd32fd54ad2305f00bf2afab1f1f3c3d00b77999143582b6800b56849a42c8592900abce60e3d99361a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,98052,0xbbb1f7d640feec100bbc17657432514f0000000000000000000b7ec66ba1c5ef0a00b924a0cba53677d0000000000000000000b1040beec31e9eb00b3249361576be4500c504c3b7d9847c400bf8f0476b56066700c34ab859913ff7800bde4cf55b0ed5c000c1663990768334e00bbcc4703f3caab000bf3b3d2d38da64900b943a670e7f3f2400bb5e5b01fdc11e900b3b20c3a10715bd00b17fb64fc8518e100a7fa1feaad39d050000000000000000000bbb1f7d640feec100bbc17657432514f0000000000000000000b7ec66ba1c5ef0a00b924a0cba53677d0000000000000000000b1040beec31e9eb00b3249361576be4500c504c3b7d9847c400bf8f0476b56066700c34ab859913ff7800bde4cf55b0ed5c000c1663990768334e00bbcc4703f3caab000bf3b3d2d38da64900b943a670e7f3f2400bb5e5b01fdc11e900b3b20c3a10715bd00b17fb64fc8518e100a7fa1feaad39d05⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,98052,0xb7d585a0493aff0000000000000000000000000000000000000b525ddb7b35d782000000000000000000000000000000000000ad86539912b535000c10de9e71597b7400bb9d038b0e9020d00bf56f5d1d0d53f700b9f7862674a97dd00bd761320659603600b7e28397fcd75e500bb4e6ecf56acb8700b553b9418377fb800b78018bd14e8c1000af9313f22288a3000ad9bd398fb9cd4200a3dc76923015062000000000000000000000000000000000000b7d585a0493aff0000000000000000000000000000000000000b525ddb7b35d782000000000000000000000000000000000000ad86539912b535000c10de9e71597b7400bb9d038b0e9020d00bf56f5d1d0d53f700b9f7862674a97dd00bd761320659603600b7e28397fcd75e500bb4e6ecf56acb8700b553b9418377fb800b78018bd14e8c1000af9313f22288a3000ad9bd398fb9cd4200a3dc76923015062⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨784,97881,0xbd1900daac45f4f00b7ae4d60a22aa9c00bb658125e26fd6500b7068d4a0c5777e00b9856185255771e00b3f471af0aae2c900b75707e907743b600b14d641d68cb67300b3733f1514df76e00ab2325a2d13ef1800a97531bb1ae64c5009f65f0591723a88⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨404,123023,0xb1fdddbd898981900b309e01644baf6700b3110fd89729cca00ada3b23ea00490f00adf9e06cde1f6d600af157d93d08455c36a3c01c9024d9fbc00a746b70fa969ca800a7c092233cbdbb700bd60baabb2f05b100b78affc556bc9af00bb63fed79c5b84800b57bd801aa097c600b92d7319724b87a00b315f542f7870c500b593d3545c812fa00af25120b644f2ac00b13281489087a7100a90592e45c5216700a5ce415a60a6a5b009bba0087bcc7815⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨290,119608,0xade8943a75014d200adfcb7e46194bcb0000000000000000000a9ad38caacf401300ab042dcf6b801280000000000000000000a13b639f0c4b34c00a3864de32dd24d900b93653abeae802b00b35c8cacd04f28200b741e5cb0138de900b158d6da76814cf00b519b7dc9bafce100af05671e601397a00b18d7e4f021556300ab22ac89a64b8ca00ad58cd88d80d80300a526b0a37761ef700a30326e988eeb270097f13f2bbb0ca0d⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨320,117707,0xa9ef1429dae2f13000000000000000000000000000000000000a5e919af6ef9aca0000000000000000000000000000000000009dd906a3a243dc100b520f47684acdf600af4495cf53f524c00b3310821c2cf3da00ad4790bab85ab6800b1118dc2828053100a9fec6c6beec2a100ad8ea9814f764c400a7202f0243cf3db00a96d5edf87ae19f00a108580c5096a70009f1545e1f6496e80093bec262a5d1bb5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨356,116729,0xb118c87b074a69600ab3a25624894a5f00af2ac8fa707c80600a93fae10625414400ad0dd1e8e989c5600a5f48b03231a60f00a986b1da9ebf77300a30c248dac9619900a5552395f7186aa009b5d3a67a750b670099f4f24a60bddae008f2721339fb3dc1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,117232,0xa1b794f5e42ade100a1c94b4b8663db400a1d4ed50f47bc00009d73c916bc81752009dbf9e9f279367a009dead43018edf2c369383cb8d2fce1a2009720ada1103ca5b00978cc8c6d3367a900ad1663d72a3831900a73444fd65bac7500ab25ecb66ed172e00a5365301f75c05100a904a9c3fe9238e00a1dcda38ddeff2100a56a22d1eda10f5009f031fbb064ea8a00a116dca1d4fa4140097cef2327fdae4a009595b0d05a605d6008b84124ea2704ae⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨261,117951,0x9db1913da7f73f9009dc27d5ae5b00f60000000000000000000997ef534d08714b0099cf59e271da7e100000000000000000009116e70ec387356009359b95a478fd4200a9109749ab3fa5e00a32ac93ab64d55300a71e7ffa76999e400a12bcc39aee28c400a3fd05a17d57ba0009dce50bbceff9ac00a16a825e9045ca2009b02928fcb0b32c009d3a96a5bd1df6f0095050ed902346a90091d8c83015d48b60087b855b3cebcee1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨291,117937,0x99bdd118b2e17bb00000000000000000000000000000000000095b69ad91c7b1af0000000000000000000000000000000000008da4cd2ddbdac3800a50c562b0c17cda009f244fa54d00c4100a31aa3ee240e881009d26815e871835a009ffa60100aa3cca0099cb5eaf1d7c031009d6f8a438923978009701e7188b250d000994e7bae5b6b4a3008fd56bd979fba25008dfcca6c11ca90a00838d1229ed2b039⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨327,117879,0xa10c61583efdff2009b2265b84a277fd009f1ac8dbc56cdde009924b5b44c72fff009bfa1aa9678a9620095c6aa1564a480600996ab36cd922b490091e297a82609fdd00953943747abf63f008b37b37e3500d400089cd091be2a2f4f007f068d127462c44⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨287,118830,0x9191f586c1c94650091a20c4111941a60091ac9d51182a1f8008d4ffc1a8be114f008d9439f1ccbb2ec008dbb1c05810597936835d988c960dcae0087028b01ad17799008763084435e0d38009d0e1983cb8882c009720fd55e90f169009b195b5b50253fb00951f19bd49833dd0097ecaddeb62495b0091b3d041ffae7bb009551df4f0521a2e008dd3c8859531b0e0091011ba99af295c00879e15a4a12e6cb0085760ec23593ca5007b5b9505a0655a1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨233,119758,0x8d8e2e926c1f1e1008d9d9d6921cbf600000000000000000000895b82a716095ca0089a3f7fb22efa9500000000000000000007ffa5c1e953af75008336ae97b787fe400990a8cedf4b86ae00931a4cc6c7dcd8c009713f5d9b917472009117132b9e8e5c00093e33b6ca4365be008da8661186a6006009153507094f4b190089d472f6e715cd5008d22cf7de6b647c0083d4494ab7451260081b60e0f574bc9300778bcfad50efbfd⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨263,119813,0x899ae5ec5588c12000000000000000000000000000000000000858f5781f9f29030000000000000000000000000000000000007d7ef8d73a2093a009507923d456334d008f158a8088c44ab00931151d1b6eee7e008d135797feae9ef008fe25a9c35585310089a74d555ba6191008d5913caacb9d730085d50acb52833200089360f0c06880ae007fa70e5d8597cf3007dd941ae34a9510007367464808c62c0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨297,119759,0x9108675506ffa23008b14bb5d8b8c1cc008f1246d21b933f2008912a9969372696008be38c21a8084cf0085a486671d7ce76008955a31e2406a9a0081b8df2f7cd5c17008523880967e13cf007b1c7646c884e7c0079af9c52e118b63006ddf9a1c824e603⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨251,120691,0x81758095f413210008184620cf9bd48900818e27ff9012057007d350c4e2e2ffcd007d7363dc77fcb80007d96e965fbf5f05367343c1d3b0b99750075da58d17b2738e0077453b0f7cb8444008d0abfde11a33380087144d5649f3ded008b11a7dab8f676700850e653b1edaf3d0087d8460115a0d4b008194d08ef5e60fe00853f9afc675965d007dad73d4bb635c2007fe21f4f1227b5d00777b1f59ca0812d0075621a8da177479006b429f7a828384c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨201,121568,0x7d73ae28a4a8ca8007d81fe8dae90ab700000000000000000007941ad53aab31240079840a57928b06900000000000000000366fd9392a33779cf00731e7aa8f28e4fd008907cb79ff3364300830ec392ff1d46c00870d1ec3460dae4008107d42501d2cb10083d0c084e34b4a4007d8bfee126d3b8b008142458471012440079b06fdb659e65f007d11d061b10ab220073ae8a9848ec5a30071a2478033de00100677100df4f4dd90⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨233,121551,0x798153465e7a6ab000000000000000000000000000000000000757373a02aeb3450000000000000000000000000000000000006d670936f03367c0085057905a63964d007f0b1c341e28a7a00830b59d8b563666007d055ba0a9958b5007fd19f59a35431f00798cde0274c2a43007d492afd83fd08a0075b3763efa67b780079252b80c2d4426006f8790d3e264ecd006dc55858744b3fc006350be271780534⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121425,0x81070250f73ae26007b0b4eac39ef094007f0d2b4c198fbf0007905d2467daea17007bd4967b770bd9400758c3155588b03a0079475bb3431214d00719bd8cbdee406a0075151602d7eda84006b0b2d2d3dd83de0069917847ebef210005dc616b11b8b998⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,122056,0x71667245f79d395007173de4861e021b00717cd34d7dc5c9c006d2e7b1596e25b9006d66a6e10451394006d866812f4592bf006362a72995b12830065e532fb6e1322800673fb96fdcdb576007d0839da32ad68100770bf66e11b63f1007b0c22da0381c9e00750375a9644cf6d0077caf6e223f6ea4007182c1cff5208f5007534d1489d6b062006d9a5ce0be5d8d5006fd578da533d5df006770a3f1a385fc300654c02891a1b95c005b39bd3ce4a7657⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122389,0x6d687d2e558d9d8006d75b3c2274a731000000000000000000069406fd013931cc00697dc83713fa22300000000000000000005ff17f95edf0c9100632cb725f334ac90079030b722e116fc007306664194437d0007706b6c2b9feb6d006ffca98e2dcc9af0073c4ba2e30e0ec1006d7ecf752ba024100713a5c05f6f73bf0069a621e06f80c3b006d0f0e33b9110af0063b24815a27773d006193ccd2b14d1c700577436df94d1070⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121773,0x69731322e1beae6000000000000000000000000000000000000656aa2ab8fc1a900000000000000000000000000000000000005d360589d670e8f0073f9551ebe387f9006f0016c5ffc5e66007301c1b5da342d6006bf45472c425d0b006fc16f17bd48abc00697db9c2d937980006d3eede2ae8cdd40065a6bc83ded899900691ecf9ac1b1d7a005f7e796e77ae339005d180115c9cddaf004d2aa04bcf6a2a4⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121291,0x6febec7d9474de30069f2cb7a332d4b4006df739250525d2f0067e876fba1a3c45006bb6738a77ae305006572561a16304db00693218ba51fb2da00617e77436c6bfe70063fcd12fedff160005971bdddcbce9fe005309bff00bd171d0043ba7af23d4a4bd⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,122163,0x612f3bee1b583a50061405b57c192ecc00614a0d3ecae934d005bb242fe98f4441005d1a49594f1979c005d3a5d270d3020b004fcd1c821e4655e005517defa149a27500557ef0b3bf97ce3006bdb8e2480f1dda0065e0b1e98e84f0f0069e0801f89319d60063cecc01d736129006795f7e97ff2b1e006150a85d007df1f006508bbed749cee0005d4ea0f9793964a005f6447a21170fca0055bbdfc6124c2da0047f27c691e6ce8900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123726,0x5d14539d23f6c5c005d22bd7f439c513000000000000000000057871d48c56065800590177ef0f976e700000000000000000004b5b5420d1f3891005120981fccfa8f90067baa668bd921060061bcf92444f7c700065b9347a152326b005fa60413ddf2a8800636f11e70de9f57005d2c4a2d66830a0005fde35205066add0059279ddc55deeba005b637398a81ae5c0051c9cbd846bc5960000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124701,0x59009d1541f2c680000000000000000000000000000000000005392b5fde118a0600000000000000000000000000000000000047662788977bf38006391a7c08f4b806005d9261e26c2ca6000618d658941cece2005b7acff01876a96005f489266a2982ab00590b41493831ea6005bad1cc16ae02a3005500886b245ea3800574efa0794c2067004d5901fe0e60c4d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125390,0x5f67145b9f4daea005966dcbafb81ae8005d60efd7b32399300574f3545014dda2005b206c114b9fc630053cf99a2043a5cd00576e2d479245160004f8d43f36b3e52e005307b6f7bce1cc60043ac2a5769ebedd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 5164443727654687228234633027449063910343004252526991541
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 6146369288010911136499454819029007998824669381778348597
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 7222741946225961569523007067838615862100906755557444201
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 8395684806950349956055432225287442270030593865744154039
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 9667330468173850568844278791055782541342195088954396261
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 11039820773065737889989708687443236296828368526013006900
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 12515306584642839793303255248172219982538941197328315015
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 14095947582955318481142163713402188093190505990421722684
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 15783912084481076355021670265293296687771005440311534953
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 17581376883420940789028611986184536194815403426439590657
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 19490527114588297417101706167569443970784343669293182522
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 21513556137588603787368285720798000687322965384895094927
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 23652665441986212257177603803769352163955299994547559325
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 25910064573158151397463018919655172809273793040767517273
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 28287971078536947946610962539535463917920192848825729555
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 30788610473947205898067430138742698406446405711964335080
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 33414216229743485400831734477711770388736601179329084394
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 36167029776460031947307221688244932878318939598390242794
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR37K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
