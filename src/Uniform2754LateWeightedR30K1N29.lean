import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,29,30⟩
def factors := Factors.ofNum 5476 10506 6188

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨688,65538,0xd5bee7174d419a5000000000000000000000000000000000000d72254699ed1d42000000000000000000000000000000000000d74e58ae3596abf00d9040881e428fb600d3f98a0644fec2700d95b14182d8054200d551833e596012800d9ce8cdacf7c5d700d5bf68cd2a77bd800db32fe554112aab00d723f741346fa8300db8e11a40a3005500d75a78af61b03c200db9a2134d02c76e00cf97692c60d74ba000000000000000000000000000000000000d91c936fa2ac7a8000000000000000000000000000000000000d971942012ef4f1000000000000000000000000000000000000d9a8f8dc9d17c9e00d76bd53434347d300d74219585c029ca00d7e595619fe135900d7adf96c885f39d00d9436c4af0669c700d91ce69c68cdb9700d9acb5735d7ae6000d973ad472e0048200db14026cdbf546300d9b885a81df652900db08668770414e400d1b625a4e5f68bc⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨971,65538,0xd986db710ac452e00d94383ed871578f00d9a74fd1f91524400d95b4a24085dfad00d9b6d937714990700d95ce58837906b600d9a1e76d720e57400d932d97acea22a700d93412be98ba04400d724eafdcb5149f00d31578e88528e4500cd9d29072ce8572⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨453,69837,0xd79e635c123ecd100d7a48fa84711ed000d7a89d8d390127d00d5ccee9440fe59c00d5f85287814404600d70885d809b829200cf20eea46e751c200d1de98b2e95bfb800d349f91a865930900dd5ae893d4b2e5d00d92e83848ed21fc00dd3bb4fdece931e00d90e856f4d3888d00dd088f745b29c3d00d7ab60a97f3cad600db81aa2a6a3290600d7105df8efb144000d99230c9e7caa6a00d38177809a9268100d1b2e544879091f00c7fb5476d2f82e300d79f8d9b063ebac00d7a5b9e73b11dab00d7a9c7cc2d0115900d5cea46d3a9a19d00d5fa08607adfc4900d70960c4868609338cf2b5f973e55c2200d1e22cf821cc47e00d34bc33d229156b00dbf070bf4a8510700d92f3f3a320d82200dbc552badc168ac00d90f33fda2183a300db7d2a64656b88500d7ac8ae8733c9b200db173c22f77b26700d71138e56c7f24200d9248eb2b83ba4a00d38341a336ca8e400d127d015c4023cc00c905e13961ae983⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨654,77746,0xd56ce52f57ad20700d572dd33ea01dc10000000000000000000d35c91866d6b97400d37d8471fa0c8370000000000000000000cb92fd96a41b2e400cf17ffc67000b4b00db9e32c514889e000d75b904db0fadde00db5075dd801029600d713bda0afb97d400d9ee75952a861ce00d576fb76cadda9900d93777af83ea21300d393387d056c15500d711142741c2b1f00cfab6a4f1e4ad0700cd5e38d51cad21700c50b91a4b895c790000000000000000000d56f1f95c42920d00d5751b0d249723e0000000000000000000d35f41c57d389df00d380463e26e38730000000000000000000cba2f9835c30df200cf1c072340b167100db2a8d598cc8e6b00d75d61b92a4fb1800d9e726cf183de6f00d715411dce9fbde00d9673388a6af47600d5793ba97870a7b00d7c6f70ce84eccf00d396056c5d7100400d590fa66e59951600cfafc808c1cb68500cd0095f72a61a7800c50b2362b6199ea⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨694,83291,0xd30fa040bedf3d9000000000000000000000000000000000000cfda3be0921ce51000000000000000000000000000000000000c93d7776164795a00d976063380955ad00d531c41d5a70da900d91a7ed8cb39d4100d3c11a91490acb700d77c5a5a646a74400d313af9b373010700d5aebdaab7320b900d101cfa8f87203b00d3420d5df3d108100cb7bf86d20d7de600c979d9da32ff44200bfcdf95a3e2a00e000000000000000000000000000000000000d3124b44a101853000000000000000000000000000000000000cfdfe112e208b55000000000000000000000000000000000000c949145babda44c00d90ee41a585ce8d00d53459f525aa7f500d79b3fe1011318200d3c519ff2f5d36400d715e91a752882300d3165fccb9784de00d53cbd137a6182c00d104ba10bffa07300d1dd5471aebd96b00cb82912c1e3654900c91918efa6e71e500bfd59395b0b5b37⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨768,87604,0xd59ac2b36f9e24500d1ca66c65bf046d00d5272d5862d204300d13d03ab63e9ae500d373008213cb0ef00cf63fbcd7c8d9e300d17e258a66f4beb00cd1e7f56828c59b00cddf81b5d5e0d6400c5f561e3141b00200c50238172c082c100bb3592afe1c7002⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨651,91599,0xcb73d1ddd78120900cb806aa96cbf29d00cb88b09d76f42a900c7a19cbae71fa6800c7f2a3233c04b4500c91066f071b45a400bf28995ff985f3300c1a8f3d00a7894900c3221455696cb1a00d37946c4221590600cf28f82ee85a6a600d3002f036b6811400cd839f741d8621700d12a44d971c0b1100cb8e538ffecb6af00cf120b315dfa29700c91f0cd0554c48e00cb13438a518877000c35192c0a3719cd00c1199e3f3c07edc00b788f7968d17d9400cb76f457afeb19c00cb838d23452923000cb8bd3174f5e23c00c7a71456f4a8cc600c7f81abf498dda100c91322be7878ed038bf41cd2b5946b4300c1b13c861f2d5d700c32638b073c716200d37e5454e3196bb00cf2af52445e76ac00d3055caa67f8bf200cd86519e9f2ef4e00d1321beaade7b5100cb917609d73564100cf1cc3f508feb1a00c921c89e5c10dbb00cb283ec7292d2cd00c355b71badcc01400c12a31e83dbc86800b7935c97be1f7d1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨678,94892,0xc78e596e3033e5a00c79bc0d1dfb50cb0000000000000000000c3c3477be6d3f4200c50d67938f291f60000000000000000000bbb176f41b558a200bf053343fc035d600cfb8a35fadad38a00cb55d0d679df79e00cf20855d0ac62d700c9ad33fc0e30b0900cd42cf6465c60de00c7a5189bf83bcda00cb2209680a761d600c52aa937c57bd0800c73f7f2cbf7111300bf84cfd4b46d2f000bd4c57e7730ef2800b3c7c74625070ee0000000000000000000c795619a5467f6d00c7a2db8ca8631ed0000000000000000000c3ceb279bdab94700c513552d05b860b0000000000000000000bbe154e43814b7100bf0f9c61a0d45fc00cfbfa91233e71cc00cb5ab3a21f242db00cf272c10600764f00c9b3ac37f787c2b00cd4c08f4e3019d700c7ac3ffb55a051d00cb2d58190ccd17000c530ba6b308c12700c752d5b397c18d700bf9000d54da6df500bd5e710f1052a4d00b3dc1d0a40e9775⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨705,96625,0xc3afb3785467f6b000000000000000000000000000000000000c10b94ebac0db7f000000000000000000000000000000000000b952e261d45f49300cbe1bbacb76f71300c772dc6afda9b9e00cb362f3fbd816dc00c5ca0ea2579d2b400c9562e7f8d8dfc000c3bb4d352367d0d00c732d997ceaf4a100c1367b5441f1ec800c35cd74a04eeb4200bb6a4f2d3e417bc00b96e6b32cabac7c00afaa17e14bcbfcc000000000000000000000000000000000000c3c3d5355d80c91000000000000000000000000000000000000c11caa24da49358000000000000000000000000000000000000b996fc1a4ef3ca500cfad566b265bea300c7810fa6fb9133300cf14728c26bce2100c5dc8471195c46b00cd30f6e0de0092a00c3cf92addebecd800cb1179bd33cc69600c148032ee4bdb8500c736e63f8ff55db00bb8cdc0fad345de00bd4690b9fc7e07100affdcdd7d7df675⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1691,97420,0xcbc84c03e2d95ac00c3a2e8429719bdf00cb235a559a3bacc00c301995ac98227c00c93de4e29b9fdb100bff0974c812ca3c00c7174b65a32389c00bd5114ed46cad3700c32be3166fe655400b749dd8e62c55b600b92c0303e46262b00abd444940ad2e1f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨997,120742,0xbdf1d74d9b0b10200bf036afc0d6e6a900bf0a4ff2b2629e500b9b08a8f6d4847c00bb02de27a82a10a00bb1b239a91ba96238b125dc5e6a49e6f00b378c9d67c75a6d00b500a6ddef3119b00c93d1f62b53428500c36ed9dc38359d200c7468994be4c22000c168547b526179e00c51b2d1e64e9f1300bf0f0267e3819a000c187cd4ffca981700bb2a8a6f86069af00bd3df06094f492b00b52a6d118c10f9000b329919663e166e00a915af4433ef69c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨293,117593,0xb9ebf094e7a74a200b9ff762a7fbea260000000000000000000b5cae33a654ab1b00b71332a567589a40000000000000000000ad7cbc12484664300afc0de2c3bdaed900c52331f038bff8e00bf4ce25919884e400c333b24ad87018200bd501b6dd729c1400c113f050e7637f100bb068e7fc6b80d200bd92da2a56d33be00b731caf6e3d604f00b9731f51af181af00b150f61e24fd11e00af300d56e742fc500a52a3bf397d5c50⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨325,115686,0xb700d34486a964c000000000000000000000000000000000000b30b8864a657ab1000000000000000000000000000000000000ab1839805232e5d00c11745be7349b7600bb3f4c9a47398fe00bf2c7b2163b9f3500b949134592dc1df00bd144dd2e85f3c600b70893f415ba51600b9a026bd285260800b3380dec683056300b5901c04e920d8700ad2fe2a5c3f49cb00ab41f32048648e600a10bd0178cef21d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,114734,0xbd17dbe5368165000b73ea1ed3e0e37500bb2f6bf473b026300b54aee3d572081400b9189257af081fe00b30a9b8953fba6a00b5a24bf1e21154900af2973cb8b68d5500b17af976a5d252b00a79bebf3bcdcf5200a7253f8bb3cfadc009b6c48df7403631⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨322,115353,0xade036b3f391c2000adf3150231fd80200adff796a4803ea800a9a3eaaf330affa00a9f80a3a2dc7e9000ab13fc7161b605e389fccd730853061f00a35509219d9c2df00a3d48c87a13392200b91d9c9e748e9c000b341a9d7a35a4b100b732d1a7f711cc600b149f1c514a776400b515ffd20159fb800af03f560942835400b18c62a4128c27900ab2331b3edc43de00ad3c41cfb3bf39500a5114b47da9a3da00a1e596f729dc9100097dd162c97ac177⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨267,116249,0xa9e2494f45ff47500a9f496df824cf4f0000000000000000000a5b791dc18c7c5300a708acf403cd2a800000000000000000009d4d87e2d96155e009f99e18f9828e7300b51ec0107a7dee100af3f696112462bc00b3320f310d6908d00ad45d3fa9de909800b114fae18389ffc00ab00b00166c9a6400ad933a6e951fe9700a726b400abb4c4100a9689c0229e575900a1350512a346d8b009f1cd35118683f300950f8de9932ed9e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨293,116409,0xa5f77485ada87aa000000000000000000000000000000000000a1fd01e842c3cdd00000000000000000000000000000000000099fa4334b01897900b1204edd920172e00ab3eeb337de0aaf00af33e2bb742dddd00a9460f364c4b61500ad185bb888cd37e00a703298163e398900a99ed0445bb9e9500a329ea04752ac8800a582e0dc250ec45009d176f5598d8fbc009b352e620bf16f6008fee1c96a5f438e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨324,116488,0xad2599e253028ee00a7426bf2e4d790100ab393fc12b1ca0b00a5495289c7de86d00a91c762d9dca29000a3042684465707200a59eae078a16c99009f1a558a9b9e5bf00a16daa0513ea5a2009779456c434dc2300971bbdd25f884c9008b50dbe0ff6739c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,117533,0x9dd2737d687e3c8009de4dcceccb7be1009df0f461560b7f100998e2946271ef270099de0242d6785fb009b05c0a0d96883c388fb6af61a3bd6b500933c76946b1a6ba0093b1400b0a38baa00a92c1f92ca0461000a345d01f2ff485500a73c46e920bd30f00a147aeb61f6b36d00a518b619a20cc4c009df9315f7ad8f4600a18735b833c1f67009b143002dcf500b009d3055c54184f940093f8b98a1e9293a0091d99ca5811998a0087c3f6c872b6aed⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨224,118522,0x99d34fbd87a55eb0099e51f334251328000000000000000000095a103d100609dc0095f63335b098ba100000000000000000008d417753a3f1fe3008f804abd0f6764300a52c17cfaf8d7cd009f42783dcf0976600a33a19eef35cc56009d427b4e6c1836100a11688e7cda4bbc0099f190772223981009d8d0b86741079b00971797442f4216d00995b9595b3dc77100911fdba9629ef2b008f1867ed568612d008503b12af2680c1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨253,118611,0x95e769a95789c9e00000000000000000000000000000000000091e421ed933e52d00000000000000000000000000000000000089e9e419f9c9f9400a12c386c02e25bb009b40c7600e1a085009f3aa7719df533b009941d35a0441ff8009d191edfaf51d700095f5d9a8b4696200099982fc890d933f00931b40c468e77e30095764dd9f924208008d07bd9ecf36383008b31accdceb4a42007fdd9e32dd460f0⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118560,0x9d3079e144b907f0097436d08ca4a13a009b3f390f0b16100009544a123e2a011100991ced3a3282d460091f83d427e92b85009598b9412676d69008f0dd2babb3146d009164562d8b4a79800876dcb2630f5c0d008710c60aed9d0c5007b4790ff9c73559⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119201,0x8dcb863876bda67008ddc9b458e911bf008de801a04e346f200898fdff99d230bf0089d979f023e3317008b018ad8346248a007febf139cca831800834dbdb85d288d20083b7555284a2fd2009933ffcde7a22d00093466e5e763cd7f00974025adf17f78d009143dcdab56b6e1009518f6a54a1de01008def8e407f0791b0091846410819d6dc008b0e9de5fbf7c70008d30ffa8364206b0083fa4dfde4d12da0081c8ceb88e92a910077c5d07e2208f92⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119525,0x89c6461c0d68c2a0089d72a3161ec892000000000000000000085983c403990c0c0085e8e2cff70cca000000000000000000007bf4eb5adba4a7c007f6f1d80534f01200952bce1de65620b008f3cde9e226fe88009336ee906052770008d3a14d5da5f95e009111e74215474c00089e2ce61908f9ca008d849e5dfe584e300870ef697f0ca48900895425a8a11ca7100811322a9d6d824b007d4860cd64d53db006d76c61ee68ac5f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119204,0x85c8b1b1b059a7500000000000000000000000000000000000081bc391bc6da8f90000000000000000000000000000000000007901e6d36940c8d0091202a3ba466fd0008b30877d23e1539008f2bf889552d00600892f6ee9342f58d008d0a4de63bacf610085d63666fd1aeb400897f1d00cd870c20083054e6af35ed6e00855627460fdbf7d007bb0be742c13dab007347ed96a43824b00651f605f4c16cae⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119082,0x8d16526c6d3e97a0087263f95f4d588c008b2197c07eb7695008524b9a67b936850087ff0101c592c2e0081bf6d31efc1a8b00856588a88b85743007dc59758f3ace5d00811ef43bf0af1f900752c66a07aa67d80069352337cc1264800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120397,0x7d6062e56a0bb92007d7512c595db799007d80c95055433fe0077d69fd4eee683000793895a389824b400795ea08d4a23254006b733018b4ea5ff006fc5e832199ae6c007136b17c2d0b06b008908ce7235116b0008316a1cccabbd5700870edfdf521dcd500810ef68d52e0fe80083cbaec3b10ba5c007d88c475a061b330081275bc0508c56a007976a920c6ba186007b65a835a0062980071683321835f0c50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122522,0x7930ed28d5f3f78007941f9cbef834a9000000000000000000073808a002368ea7007507d68a061167f00000000000000000006717982d97d785b006bd40e02f6ffd080083df6b09117fa09007df49cd4aa7863b0081e0fe0fc0a7d01007bdc44e3eec5a35007f8e32189114e0900794d43c43d42378007bf8144da5b4d5d007533e8663bbaa4100774eb9c3c2d3df5006d736d3cc7211450000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124134,0x750a820e805e4dc0000000000000000000000000000000000006f7171835d0000900000000000000000000000000000000000063204f1e65449af007fa16e74fe2ebcc0079b162ef98f9c7b007d9d3bb781495760077966c218626e90007b510fc80448b54007516b493a672ff50077a7a7de163ed28006fed71179a0696e00732b9455c300719006917c63b658e1f50000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125360,0x7b61c9eee1cdf9900756db765f38ef2300795a5db4856e9920073529ac9690d786007715cf240b0d5af006fc435be459dd28007352b0260e6d459006b5f618a54b837c006dc7ec5b8790c87005f58aab74d28d290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2890308641016875941059200967832006118815848113388808066019981

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
