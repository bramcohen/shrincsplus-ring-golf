import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,58,26⟩
def factors := Factors.ofNum 4285 5267 4462

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34ad634f999b4700d34ad634f999b470000000000000000000d54ad634f999b4700d54ad634f999b470000000000000000000d74ad634f999b4700d74ad634f999b4700cf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨58,65538,0xd5cf67bd15e00d4000000000000000000000000000000000000d72dc0dd4fbadfc000000000000000000000000000000000000d75f60ef533495c00d90d897d7de361900d505ef69108ac6c00d967c2d51ee662400d55dc14d3e3c3b200d9dfa22641496a600d5cfe972f31630600db3ecb9f81f5d5100d72f63b4e558b3e00db9f92e04b5aef900d76b80f07f4e25e00dbb8d16197ba14a00d1bd1ef80171469000000000000000000000000000000000000d725b6f5c219560000000000000000000000000000000000000d77e47aaffc4047000000000000000000000000000000000000d7bc0ac5069c7b400d57a22f3e41208600d54c3c1b901abba00d5f8ab3779b76e200d5bb848fe2c1dfe00d750445bcf7bc9200d7260a5b47cb5ca00d7be682d536833600d78062409777e7b00d92105d9d3d7d0c00d7cba22c88819a500d91ea132288385b00d1e7ce49b1a9b64⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨162,65538,0xd7a131f8de49c4300d758746b04b2a5500d7c5a00edce884300d773880f38ff90100d7d9ef9911e96ed00d778f6a0e3a575300d7cb05bbcfa909800d753950c4b9b4b900d764c58706b945500d56eb64a5260e9200d34d1a4ef46f41b00cf509ec7907cb21⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69123,0xd5e7d9635d4c22a00d5ee84cfdb6724d00d5f2e632f55e08d00d5248b1f867f93d00d53c8d8f4c9cd4400d54a3bb72a8504900cf48408f326b0d400d1754795cf6defa00d1e6cc4654af0d000db84d4ea93e5b5900d7541b22ee10a8000db66a2752133cd600d734d94f75329b000db333ad0306db9200d5f5e2314d6990a00d9d2030eb9980e100d552ea0ed4f55f500d90a4366c497aa400d31622d44c7f8d600d3451772ff56c9500c94f49d0a92273900d5e50dd3d80482300d5ebb940561f84700d5f01aa3701668600d5227044e2e05c000d53a72b4a8fd9c600d54820dc86e5ccc00cf3e9e7010d5e4000d17076863ea35af00d1e1fb36c3e478600d916c3155a4ba9d00d75257850cf620500d901e43f15c909900d7333828567cfb600d7bb1c5c967274500d5f316a1c821f0300d75167d7a468f3200d550cf34315627800d58225af490344c00d313ba4c841a43100cfb3c279227827100c93ba0b8dae5ebd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨600,76421,0xd3db78d70413ac800d3e2628ce4edfff0000000000000000000d1eeec2b8a1d1be00d30b322e6541cb50000000000000000000cbd73b0ab58165a00cde2b984a61bf3d00d9f5d5ced089ee700d5a79cc95e2504700d9a05d8b956bd1a00d5582fef7590ccc00d93bb88009e518900d3e7268a2858d8e00d7a171b1dd93b9c00d31828b07ccc5cc00d58f3e65399f67a00cf5495ed604a94800cdc24504ce9149d00c589842239691020000000000000000000d3d53a7c2020b3b00d3dc1bebf37e33b0000000000000000000d1e636238bf0f7100d306c190c666d240000000000000000000cbb45b30590180500cdcfcdc9b99522800d76a3df07a911ba00d5a2f05dfcd15d700d72db79a0772b9600d55433188e5a4a300d5caef161241d0500d3e0da46330ad7a00d530c2d57162ca200d313aa5df73e5be00d324623a396a04c00cf4aabd73547f9d00cb3e3af806633d500c541ae9ebf6c240⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,81676,0xd185669a96f57d1000000000000000000000000000000000000cf7106f2436adcd000000000000000000000000000000000000c98669ec8d78b6900d7ef85821ddb2c200d3981bebd2cde0100d77f524636e09d100d333d200c63908e00d70af64eeaa40e700d18a84f447f657600d53d974e3acf79300cf8bc8eb6e2235200d303be2097ab99900cb64d18c4d31a9200cb0c6c86b36337d00c180527cb4f59a5000000000000000000000000000000000000d17c003968f830a000000000000000000000000000000000000cf64b21e5dd7380000000000000000000000000000000000000c95b9910f14e0fa00d56751d84e12e6400d3906d3ac9def9d00d5173a1390dfcf000d32d84c436f585200d38643f198b307900d181105721e879100d1d2e25c052df4700cf7f2bdc112492b00cf7ffb46dc9107c00cb4cee1cbb0592000c77f2d3eeaa2feb00c137e5263f6d62e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨449,85921,0xd32a2e81657fa8900d1412e74a76da7100d1b7501c968192800cfc72fceb6925f100d11e5ef4fd8d10d00cf09fc9427b290600cf381a5b8a18d2100cbcc45a5796108900cbb8ff066b2cc8100c711f173d8d326900c3a725afa9d999e00bbf41c0d2767ba3⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨310,89787,0xcb3334129693a3400cb3c9d99bd37a9200cb42cc1c0ce6e5100c786a105117e6d200c7c7b6dd3209cad00c7eccc8e3aab99f72bf9fcfc60f010e400c1faa935dd35b7900c35221ac801380700d31cde19318086a00cdc3ee6b0660fc700d18c2d7953e87a200cd2f1adcffd640200cfde70b2061be9500cb4702432af344e00cdd316f4244327400c9022a74b60007300cb113655e4fd16100c38607cdf3fde4200c1bc28a371c74d500b965241e1bb069a00cb33f5433c5ad9a00cb3d5eca62fedf900cb438d4cb2ae1b800c788048afcd032300c7c91a631d5b8ff00c7ee301425fd5f172bfa7f6085f3eb1a00c1fd51dacda6d3f00c35375fef84c0e900d171adef61fc78300cdc4dd99887979a00d102a886afb5e6b00cd2fbdd14cc69b000cf3a0594427eef600cb47c373d0ba7b500cd35d13f42dfd1600c902dc37aba8e9c00c973842e7ba0bdf00c3875c206c3672400c12a7540392ff0700b968cdcde0d43cd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨424,92689,0xc76e9c07e6d13a900c7794de08cfa14d0000000000000000000c3e1a593900cd3000c51630b4468e1080000000000000000000bd59bdf8fb6fce100bf57d26afbec77b00cf6b767c3ec189200cb1c99229d5774200cde9b876372db1b00c9715f3e06de14d00cd1e6e2017f478e00c780bf81b93083400cb144c2306c199c00c52f18353b66fe300c75ea02029508c300bfe7418d08f500900bf2f86ba9bb4f5e00b5d19cdf8ecec800000000000000000000c77035a48cec50800c77aebf4e1801380000000000000000000c3e3e1eafd392a800c5175d204db8f3f0000000000000000000bd594bedbf599ec00bf59028f0d080a400cdd8bc73f258ab100cb1dca0508918da00cd407d762196aa300c972eadb933394500cb78a1019868d2600c78260a13c69c3c00c96e4a6650ff83900c5304dac598a6ac00c5d746d2389514a00bfe8b1d877e948600bd9ab3261c7cbde00b5c1ebf3f1dacbd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨456,93965,0xc3bc17d7e2bb0a4000000000000000000000000000000000000c13ca53838feecb000000000000000000000000000000000000bb244cc65df5f5100cbb709deb4d4d3b00c755d5842efb0d400cb24484a86f88f200c5b6cb358ec2f9900c953259194f1ab900c3c61e0f8ba655500c747d60f711eb8800c163b96f1e931fc00c3a80b90ed0b18200bd02e23f60e565b00bb71a9fc50d15d000b308d6dae26b2d7000000000000000000000000000000000000c3c70267fa04efa000000000000000000000000000000000000c146077ed9e85ef000000000000000000000000000000000000bb356ec1904b48000cdf5cbefe27e1fc00c75d8a53265b5fd00cd4e0fffee33a6b00c5c0b7f0ec45a3a00cb83a0385c5417200c3d110da056c35200c976b2d0b63234900c16d348003a1bb400c5e4a8f82c6d66000bd0c399c027870600bda68160b9feca700b3059155f847767⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨986,94450,0xcb296577b9634e900c3a5902ce62b8f700c989da7f868e07a00c30d7c06385773c00c7c583346404f2800c1154e814f1361a00c5af1790f990ba700bda5365c33e413000c3097e1bbeaf06600b90ad45603cc82000b9cec8539e009de00af2b7d3fa412434⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨585,100387,0xbd598db2f68d03b00bd64c9ce6ec97a400bd6c2ac05b2ea6800b99bcd3041317aa00b9dcfcb08c23a3b00bb01108004229d972b30b22806583da300b5117489582df7500b567dd90cbd2a9c00c5d639a4f53056f00c140d3aa2b5ec1c00c5248fcaaa7a1d500bf804bdf6d0e6da00c33b5d0eccfe28c00bd7131ad4e6ab5d00c116b47b4c8803a00bb0cd9510670b5800bd3a177b6e3c7aa00b59cbfd1cca4b3d00b52f99287245cfe00abb78a03ac00294⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨309,101514,0xb9a143d7b0ed47e00b9ad8ab72c427110000000000000000000b7080733016a9b000b72e46f108642b40000000000000000000af99f339458bb5b00b176b7b52f4dbe800c31e01913b3d62d00bd7f04b39c5f72700c1609fe18410baf00bbc759243dc830b00bf7b5d02a22283400b9b61819de2bdb500bd55f127ea83cf200b747be3778d460100b9a42ec083038a300b305e16a6b5546100b1894f5cdcc824900a906b0840e94cf0⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101661,0xb7046e77a72e847000000000000000000000000000000000000b36530676385a51000000000000000000000000000000000000ad521517d993d9700bf5aa5a2bc474be00b9cc8185924d94900bdaba1aea7097be00b9125b65ee45c8600bbcea5feaac150200b70a282d1f420c300b9a5a5a6432fd2800b38e14f5551073f00b70620533c6afea00af1c1e8a774215600adcf5abc934e51600a51f373b22c535d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨441,101849,0xbbaacc2aaccdcc100b718cec674bd44a00bb06960605162f800b54d9b50e177ee500b91a83a1cb7ef7a00b340bd3807d85fe00b5f9a3bc7707bdb00afca2e2c0af526b00b3294f39f6ce68700ab1187e5d2f299400ab0112812cf925800a1162637964e07b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨299,102940,0xaf60460259664d800af6b9f87df32a0500af7313cb51967bb00ab9a93a99b2f05600abdb5dc9912930000ad00242ae235a6372a3edde42d2f03e200a7073bd58aa80b800a75be83a40568ca00b9081fb2960a53f00b356642772ec2a600b740a620ecbbb8800b19057a4ad49b9c00b551a793809027400af7827e19eee06800b323be8ca6693fb00ad0bdaa826ff8a500af41123d89f8be600a78fba5c574ff8400a72a5dee869fc21009d94202a602f2c0⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨268,103817,0xabaa3e197f2bd6a00abb6b7f9d009fb00000000000000000000a907e2b72442fbb00a92df413be56ad90000000000000000000a1970492f0cfe3e00a36d8e381d4bae100b53eaf73f894f1f00af98b632fc414d700b3804e5bc8d073600addb490729c792800b194767dbfe753900abbf689a265985d00af648dbb5529e1f00a9474c102cb7ed800ababf56684fd44700a3feb6661dfa65d00a3912079d97e61e009b038b4a4cecf63⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨334,103871,0xa90a8b3969e8675000000000000000000000000000000000000a5664ab1170b8f80000000000000000000000000000000000009f53f50a0e7fcf700b182031bfb3bc4a00abebc22dcb633f700afd221652cfb7b000ab1ec8cf98ac3d100adedab1f5fc424000a910612af85a99300abb877b0db13cda00a58f0c1760508b600a90c53506babeee00a11893b16aa3f21009fe2d76cdf33ecd0097211280939dcd0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103986,0xaddb384662dd8f300a92c238d04aa98c00ad1e6e0ea26369400a75d58504eeeeae00ab2e0319dd4533b00a5494ba124ee39500a9091ee8adf039300a1ce461277e5d0a00a533025cdf1b8a5009d14e96b03e5e65009d0e6f388246618009308951d69b1d8b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104664,0xa16f2d16f425c9100a17a54ed7be55d900a181c6c5380fb54009db087ea843c4d6009def94625e9cbca009f099c7654b5a2c0095fe49e4d8d4b7100991f1e1a6391b5100996f0d797b255fd00ab21f0c599e62d900a56d47acf09540800a95a58814f9f79300a3a451899a84e0c00a767a98c9709e7200a186b4e10e4892500a53352714d00bbb009f14cfa08e7b73a00a152b36ee12b1500099a1c04619c0289009920c5c1e97a872008f853ed88106eaa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104923,0x9dae8b4338aa452009dbb1324e2c520c00000000000000000009b082d381a8105b009b2e26d645c8c7800000000000000000009334fcfddf6c30e00955b728c8810cdd00a74f617c1f22c0600a1a569a0de0a1da00a58fa6429e7671b009fe4533c1ae8a1b00a3a02b5bf76fcc3009dc3abadd4e633000a16b1f82e55cae5009b4706aded0cf60009dae182de72acd60095ec576fcbc6e8f0093fbb0d79e10a270087591e3fba1691b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104721,0x99f1bc49b6172c9000000000000000000000000000000000000973f8c9afeefbbf0000000000000000000000000000000000008f51da1481865b000a3788ebd0e4ec9a009dd8fa58f6574e600a1c1c2e17b07433009d10a7cc007253c009fd5e3678386ffc0099fd2641d90ade9009d9a86e8bae1d9d009767e88a9ee1e460099d98446e7195740091a526916e14b2c008beff23640ef6e0007fbc4cc7a03019f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105035,0x9fa559806960e8e009b0845238b24834009df417c8a99ade600992e0800ef8751c009d00e930539b69800971277865b4bb2f0099ad0ed335e426300935e385051f05020095ae1c39d43b5a6008b8c80d338ad59400839b9d22d865b6200000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106913,0x91e50fa8c1126fc0091fe710158ceb7800930667e96e5e044008d94381fc31b3b6008f05c5a06cc6a13008f232516c1d4bd00081e9ef998b68e2600872b8f1c5f24ec600879a169c3d6bf9f009bc7d4e3657943b00971bc58f7d839da009b07e023792ae6900953a56dbee4f3290099022a22e446a8c00930b4d3f7a5998d009587d69cd8eaa95008f35b385dbb8eed00912feba3fc3f3580087db6eba689ef320000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109552,0x8dc92230c58f6a8008ddf6d59bd85f9f00000000000000000008971c0b5bad40a90089e3af6ae379d4900000000000000000007d710a5f6dd1323008334e55a57117b00097cb0b9c0acf1bd00931ad15e7d8daff009702ab261809bc700912ff4dc0e607630093e942922ede713008dee3707b9c08ab00916a60dc4c3ce26008b14f2b1521ef7f008d3224df65da6600083ea404ced327d30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111433,0x89b0bfefdb91a4e000000000000000000000000000000000000858086596499184000000000000000000000000000000000000797c8b058ee76ac0093b5f01ae14e812008f0bd6e74f99c1b0091e52b86f784434008d1ab62c49efe16008fc2a46e6d1e6460089c1bcdd55f9459008d4ab30ebfae2850085e69649bae024e0089229cd6375d167007f714728f38bad60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112699,0x8f941dec9825cc50089ebe334b5750af008dba2048d43f3dc0087ffe6634b3d8f2008b93218bfe8db6200858c220d4d88be600891dbcfdf07371600817d251be4792cb0083cb8dbae55f9480075c6ee3436f05370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 26300803311770809367108446565923576085067189929876605888905381025

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
