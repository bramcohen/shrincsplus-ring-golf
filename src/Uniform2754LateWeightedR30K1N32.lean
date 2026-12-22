import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N32

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,32,30⟩
def factors := Factors.ofNum 5351 10066 6042

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53c237305be85d00d53c237305be85d0000000000000000000d73c237305be85d00d73c237305be85d0000000000000000000d93c237305be85d00d93c237305be85d00d18b2c4fc72e27500d13c237305be85d00d38b2c4fc72e27500d33c237305be85d00d58b2c4fc72e27500d53c237305be85d00d78b2c4fc72e27500d73c237305be85d00d98b2c4fc72e27500d93c237305be85d00db8b2c4fc72e27500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨580,65538,0xd5c0b41edc0ed52000000000000000000000000000000000000d7238f415df46d2000000000000000000000000000000000000d7501d726f7e5b600d9051396f137b4600d3fb8d4ce1b44e900d95c77fc4f080d400d552dad7f7c9a9300d9d06a0af88a5d800d5c135d4b944f8400db3443996887d2600d7253218f39241300db8fe300f85332300d75c3d739b97eb900db9d13a5a4891c500cfc5d346277fa89000000000000000000000000000000000000d9118b2ccc749f6000000000000000000000000000000000000d96351514296909000000000000000000000000000000000000d998f48c5451e3500d75dfe7188e307600d735990e0414fa500d7d31c446f77e3100d79d4903d3373ca00d937208ad4baa0e00d911daddd0450a300d99c750f84a31a600d96553f9495e4f700db09ab17dba030a00d9a7da9fc5120c800d9fe9ad2d9da42100d1d47826b12c400⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨847,65538,0xd97940d5fbfb3a500d938237b78afe3000d998bafffbdf0b000d94f3a993aba6d400d9a80c3ecf6efad00d9511b4dc46995900d994795d33b6f4f00d92930a1f63f23c00d92bc2febaa836200d71f7c17bc2469600d32b683c8bcfa0500cdd0401c2c6d969⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69766,0xd79430f8b91dea800d79a27de1e9dc6c00d79e12b077be7ee00d5c54304342674d00d5ef494a69fba8d00d7039d9ab2bd8df00cf335c22869ba4200d1e19cda3005fa700d349cc9e2792d3300dd50acee3cf1b7f00d925ad9e940d40800dd32ce3589f03cb00d907068900efeb600dd01ad22a061f3800d7a0bde7af2531900db792ac84e48c5500d70b36847011cb900d98d24a3d20263f00d3804382392350600d1e321c903a1db700c91563c29c0b47800d79530d766d922700d79b27bccc58fea00d79f128f2579b6c00d5c6baefa26f2ae00d5f0c135d8445ed00d704599069e1e8f00cf398d958d2dce300d1e4b593b34f0f900d34b58fae9375da00dbcd9605f8abc9000d9264f651ef5f0500dba60bba8263b0e00d9079c8917d272c00db63a45caa16da800d7a1bdc65ce069800db059344477483200d70bf27a273626900d9149f4e73eead300d381cfdefac7daf00d13a2a0374de3dc00c91d4ab51ddb847⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨610,77608,0xd567fb194a93b0700d56dcabf822bfe10000000000000000000d35b3f6a1ac9adc00d37b6efea0a6abe0000000000000000000cbb10387e9f49b300cf1e03036cbbe6a00db9578c8a676e2100d754730ec57154300db4a182df348b0e00d70ec4a0d44a02a00d9e6b7a82cdf37700d571cd0f2f7351500d93431d26ce843e00d390a0acab827f400d710e305a48db8700cfafd0885549d4500cd7e68c4dfdbb9500c52e8ac4090e92d0000000000000000000d569e41b86c897200d56fb6b71daffa50000000000000000000d35d87ae0e39b1e00d37dc65432e37ef0000000000000000000cbbc63fbdfbb94100cf215536842d28e00db17fc9578fe26900d75604f8b593d6800d9c9d67dc1b83ff00d710124b34f0e4f00d952b1208c5f6e800d573bb0ac9174ec00d7af30b3a23793500d39301922612b4600d57fb28ac3e3bab00cfb36d7331eb50300cd0d1d9cd914b6400c5236cd58787272⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨639,83107,0xd30f06db44aa8c7000000000000000000000000000000000000cfde07debbe3899000000000000000000000000000000000000c958ca1f19fddaf00d971df04efa3d1200d52e9dc9ce7cb3100d9181841849b6ae00d3bdcb8ebbf59c900d77a92bbb3fe98200d313044806a772100d5af37b77f3a1f000d10366ef1d63bf500d346166b58c6b1c00cb895cb15e7ffcd00c9a6c2af6b857f900c106e0abca42a3f000000000000000000000000000000000000d31148cab665bab000000000000000000000000000000000000cfe2a8ac305ec34000000000000000000000000000000000000c95fc422912b59000d9009f8fd59274200d530d7fd11451f900d7869853c8703ce00d3c137ed1c7558500d708f4f9faa5a5e00d3154aa80beb4a600d52fb355b166f7700d105cb9b3d231c500d1cec3c7f05784500cb8decb3e107fb600c92d92f27f2421400c105330e196101b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨713,87384,0xd58955e489b5e0b00d1c9d83e15bcdb100d51b7e129e2e90100d13da2ad3d5438a00d365edd163fefb400cf66aa3385d0dc800d1736146b31fab600cd23d4d79c8cf3900cdd9c96ae4efa9200c70e08631205da700c518fab705ab27200bb6b8499c9ed166⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨597,91342,0xcb7c4fc739a264d00cb8900dcc6d6bb000cb9156c499bb4f000c7b4128cc1c4a2600c9034d91c9a0ccd00c91ad0f5dcd4f2e3ebf4f2b65a457cc400c1d05210717e2b900c33bc036bcbaaab00d37cb164424eee500cf2bfe0710c49b400d30364d1361aafc00cd89231e15f2fa800d12fabcdf76ab4b00cb97049562c2a3d00cf19b45b9a1b53a00c929bca6687b5a000cb228c07ab4ea5a00c36ee8b0ecefa9700c145f8a258187f400b7cd8061a9021ed00cb7f8c6c094664c00cb8c3d81967abaf00cb949369695f4ef00c7b9c36feb2381400c90626035e503c500c91da96771846253ebf6a7456f40d4f500c1d953b3756476100c34041083eadcfd00d376171a6ba073f00cf2e0acf4c7ae2300d30096bd358e86c00cd8bea5d908b02500d12e241d20a572500cb9a413a3266a3c00cf1bb22a233f4e000c92c9517fd2ac9600cb2e6fb1018983a00c37369826ee2ceb00c14e198cabae61900b7d9c258f977171⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,94551,0xc79e6df00ae887600c7ac10dd5453c1f0000000000000000000c3e1d5b05cec33100c51deceba97cda80000000000000000000bbf0cef6955eeac00bf21716540c789400cfc268c1d1353c500cb5de8d18fed8f100cf283b122a006b000c9b9a99ff45f32b00cd4dcf6c24a147500c7b5919f8f85b9300cb2f7f91ab624f000c53bff9551929bd00c756d5c7b41c84c00bfab8540923e52600bd8599906cfb50500b50ebc1f176fcd80000000000000000000c7a5c949838926200c7b37f605b2e7760000000000000000000c3edea655d072a100c52431ac7ae19ca0000000000000000000bd11c3c21ad286d00bf2cc6be4b53c3800cfbbaec11d7ec4d00cb62fda87080f7c00cf25d13cdcad02800c9c06674991a3a700cd4cd4b209d6f9400c7bd0d30b5a629100cb318fc5247ccf100c542696512770e700c75fd5e82cc3d1b00bfb7b3eaa996f3b00bd8e5fdc6f85fe500b51a82d0f8f686f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,96189,0xc3c9430827713e7000000000000000000000000000000000000c1228c44128d2c7000000000000000000000000000000000000b9889ae641d949100cbf401fba46e86700c781a6975a1bcbf00cb43b657875c20d00c5df5ce1d14bf7b00c96820b1198b8c400c3d5354677cdec200c7471d82404520800c14f1e2055dc6d200c37c598ea4e09b600bb962733a687afe00b9b142a6028b29200b102299f571e498000000000000000000000000000000000000c3df0c8c76812cc000000000000000000000000000000000000c13541bae90f4e0000000000000000000000000000000000000b9d450225d65abf00cfb03256cbb9a9300c790e445822863100cf17cf74d8789a500c5f3381cdc6e8c400cd37498214dca7600c3eb24137c150ec00cb1ac079be1dc0800c1624c2fc54e98a00c748c449547445400bbbce0b9eca715600bd7680640ee2d9b00b13548175a27ba4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1597,96919,0xcbd3537ab9991ac00c3bc3d510cbc0f400cb2c373571b3daa00c313153f96343ef00c94a8dd4d489de700c10c5ff9e87bab200c7265136985bc3000bd744f565e73c0700c34344ec3f2727800b780184314a0ff600b960bee54c713f500ad27295f3d845bd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨939,118086,0xbf02881653caa8e00bf0d1e55dfc8a0500bf14125955afe1d00b9d5610ad0620ba00bb179d743b29d7d00bb31368758731253eb1632cfe063c43700b3b43231e8dfb0200b527c348590d29c00c92f467c731ba2000c36767df6d9c7be00c73f9c178ead0e800c169ce5cde03c6300c51ce2b26cf052600bf18cf0f6caa41d00c19733e5f5743ac00bb4174dff90473600bd5a5d011f0939e00b5574b586ac617400b36c8b2ca21005300a9629c3cb27b8df⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨299,115280,0xbb05d91bf795eb300bb0fdd8a6c5d8270000000000000000000b5fec7aa822aac400b7302c80f76d99f0000000000000000000add23c31061241800b107a7f1d91d0b500c51ebcc9a83bbb800bf4fdc9353a8d0300c33569957e6385b00bd5ac788d9206e000c11c894de2c645700bb16de0f6a5cec300bdac07a5a20eae200b750c6dbf90fc4f00b99b714d7b7ca2f00b1886596f3181c300af7adbcb425b79c00a58064e1874dde6⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,113551,0xb717b10da4b3278000000000000000000000000000000000000b32f80f8571f1ab000000000000000000000000000000000000ab5aba3dc7e693600c11ab3e532ef7f700bb4af1147ae7a7200bf363c425dfa11c00b95c4fcd757e6af00bd24134da9c839700b71fcbdac06254c00b9c45a0aa306e3b00b35f8547d9be47400b5c38bae520d6a700ad694d7256716e700ab96e02b48530a700a16049fa80aa10f⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,112715,0xbd22a61716483d500b752a77988e580500bb411996c9b35d500b566d01d5de8a3a00b92fa010c7a676e00b328aea92d8a2db00b5d0e25c6e0e7a300af5726b05ea2f9f00b1b4d184aa9522d00a90132d4679882400a77b0d378a963bd009d0133919b9e4f5⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,113388,0xaf11d8053e1ed7900af1c579d6e1bbc200af233cc0098c5a700a9f2776872eed5e00ab29c1c590a87bd00ab4567b24b6e5933ea1311f7a22e338600a3b0b00e639c65800a527f6246c895fa00b92fcd0e3fe477700b35e0b6355e8daf00b74c60e04a8798a00b16e1ec77adf6c200b533e00f27651ff00af27ef532e4674c00b1c3441b9c8964a00ab56f317fc20b9600ad78b1a1235c7e500a558b02a7134e4c00a34898bdbb15b3800994d4dafd93bf07⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,114302,0xab19579a26a297a00ab23ae0a25ac6fa0000000000000000000a70bd1bf3e20b5600a7402b5f910019900000000000000000009dc003388d2599500a107e19500a54a300b5382c314c5019800af63a94608c7dd700b353403c09b452400ad71d9a0aa963f900b139cc946693ded00ab2ae60cc60ace200add576539b3cc2b00a7632ad0dfcf99e00a9b5df1af42279100a18a7ea1b36e661009f847195e6efe9500957f6d6c793f46f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨300,114467,0xa72c47dbd0ea3e9000000000000000000000000000000000000a33c47b8c9696c20000000000000000000000000000000000009b578aa40dd909400b141492980104a200ab6b69e69ba95b100af5d52c8ca2276f00a97abf47097493c00ad4517a47b753ee00a734d1dc5903e8400a9ee08f5bfbefcd00a36f7d5ca6de96300a5de7805957db2f009d6c3eaca56a287009bac24cf564d996009164437a67e3746⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨329,114557,0xad4efa4b1cfbf9200a77813205b3941c00ab6bd207145651900a5877d8b120deed00a9518efbce5ef2100a33d2a5cbf3709700a5f92cdd7b6bd46009f64f52f579221e00a1ce1feb5eadf910099026da500b46fa0097922515f89173a008d04e1ac3bb7c29⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨287,115600,0x9f239953ec20a9c009f2ed279ea002c7009f36317a58fd15f009b0321552b6dbfd009b359b333b96ed7009b525de7661cf0f3e913e76206ab672b0093b8b3e0a84784100952c5981914883300a95e825f4f82b6a00a384f197854c11000a777fcfbb81c14900a18ead73e31616d00a55505bdd963c59009f3b37145c7980e00a1e88567245e662009b649e02fee7818009d8dbbe650620d900955d4f2bf9a3b7d00935f8eb46c9cf0900895a8f967f4a26d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨236,116584,0x9b2b05f355751e9009b360c48deac1e800000000000000000009716cca331b8b1300974d3eca38ba56c00000000000000000008dd99f505ffb95b00910fb0c778063ff00a566cf9b6ff2cce009f8a00a1dbf570c00a37e4081e779874009d918ab4d55ee9900a15a609669b8f44009b3dbf3d59a332e009dfb62c48bba0fe009771a5027ff22790099cf6d5de46b5320091937d2d1fd7cd0008fa3f1cc3f290f8008592b652635781a⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,116673,0x973f17c053938a1000000000000000000000000000000000000934a505173e11c10000000000000000000000000000000000008b6cd4fc93507c600a16fad1ded709a3009b9154c577b594e009f8838a64efcceb00999a5518d0724aa009d66123cfb6544a0097482ef06c107a2009b0b004ccd902c700937f9627ddc9f880095fcab597cc4824008d79af319295220008bd14de0e710bd600817a754d3c197d6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116632,0x9d7e0df1aff92e800979e7b867f776cd009b97a52a84754e20095a7e695625d199009973b0d701132730093519f104c61d37009711afacf68bdcc008f76cdc453623af0091ef32487584fd30089131ae9cddc58f0087a81167c727559007d1147ad322619e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117273,0x8f3bac696997c71008f471c74f514a67008f4ebe7ca96cb49008b1dc86cee23379008b50e6d8aa49d6b008b6dccded7d8ae0008180fbec672936c0083fd804487df46800854e29fef1387e300998bc5c4a21d1b40093ac631ae2eba750097a2a668af114e40091b115620b5d3a0009577668e582a6eb008f53cc81c39294900930aaf080fee5cc008b7ff62b4100337008db613f9633ceac008580881e0f1e691008370f58ab25724300797d64ecd43d8f1⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117595,0x8b3ed5090450585008b4a520b19a843f0000000000000000000872ac321a5e563f008763642e8723d0300000000000000000007d90df29dbe27aa00811b34a3793d9b3009589caa5ee3293a008fa90fb0e0808d400939f92e8f44013c008dad4138eb3c55f009175f230d76c335008b523bc5bd99f4b008f10765d58811970087889db0383b7130089f0e5c374869690081a5a1d50078fe6007f10b789fea771e006f5ee24d3d70446⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117291,0x874667fb6c78cba0000000000000000000000000000000000008349d19f73b8acc000000000000000000000000000000000000799f539a6838d460091821fdf3c510d8008ba0b846185957c008f98f02babc3c7e0089a6f319b7e0fd7008d72acee7fe317900874fbf25b9a5628008b117e334d5a3c300838170ee8f354030085f9c4332855846007d4ea53a6f760a500752b7cd483d48b50067229928feb100d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117216,0x8d7c2af5271293c00879a63936c81ab0008b923628b39c08800859f8f3dff05437008969ea664444893008344e6a403c25880087033031ad0b7f4007f53e27c9edec670081ac7719520dd0d0075e4084efb0a2a7006b330ea07ea394700000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118602,0x7f03ea8af0f1631007f12f02b1a74f3c007f1b7192f6fba7300796514de8712de00079d8e28776f41a1007b08f2d25a04b44006d2b0b9c65738c700716db0031adad820071f49dd32ba932400896ffebce2e779d00838b3dbf026473900877e6715d93ef91008186d3b52e194c600854a802c49dceed007f213d36d3235a30081b201cc10dfbe5007b1af5111392ace007d0f2273b0f83f0007322315c8df3af90000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120811,0x79c6cbf1ac3be9f0079dfc4978a06cfb000000000000000000075280ca58a0f6f8007593aceca2ac7e5000000000000000000067c281dd11082e6006d7915e8337331e008551f7752eb6b8e007f6816568427a9600835813da02bd7ba007d5be6dad685545008121b43380af8af0079f04e693275dbe007d761ebc3fd65940075d5f4510431d54007900445e083823d006f2b3cde657bbf80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122481,0x759190732af4027000000000000000000000000000000000000711f9b37536167500000000000000000000000000000000000063d08c8d5fff866008129de2b005f9dd007b3b7533fd272d0007f2b0705635378300792c3b02ec50f09007befd47422041da0075a3931ca10f16b00793dc96412842d200717d34f9315a4c70073ce91ce77d10260069c2cc11d7062250000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123721,0x7bfe8d5787dc4cd00770d268ed4e6a290079fac68b9ded8920073f9b6bdd528ca600779d1579c5a108a0071581f56a84d1ac007500bd9fa5c6c9d006d1337f913efc87006f61fd6201e2a79006115adc937733170000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5590950453550495858241758204709311409288262114684271229856480

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N32
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
