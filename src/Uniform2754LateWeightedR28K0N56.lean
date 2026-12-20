import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N56

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,56,28⟩
def factors := Factors.ofNum 4291 5303 4473

private def p28 : Recipe := ⟨0,65537,0xcfa05f5dabd1aa800cf4d1917bca7bb900d1a05f5dabd1aa800d14d1917bca7bb900d3a05f5dabd1aa800d34d1917bca7bb900d5a05f5dabd1aa800d54d1917bca7bb900d7a05f5dabd1aa800d74d1917bca7bb900d9a05f5dabd1aa800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨50,65538,0xd716efd6f17897900d717ac6e99cd0f500d718284b4c878f000d754c47299d3d5500d75aa7b73f9ccd200d75e0289619b7c000d7297b329bf8ac000d758fa08d68541d00d772c141c71453b00d9544ca86f14f7500d549c77f2eff19100d9bfcfd5d9b7bd500d5b181fe8056a0700db240489a5e6c6000d7187cae38fe57900db76d359618266600d760238377f578b00dbcba91e68e7aed00d78288093683c1300dbb1a25499c023a00d169a9bb5f7981e00d71439795b738f400d714f61103c806f00d71571edb68286b00d75137441beab6600d7571a88c1b3ae400d75a755ae3b25d000d724edfc1b7b92400d7546cd2560828200d76e340b46973a000d5e0f8b28fc05af00d546b99d2f93f7d00d73c89b8345c4fd00d5ad6b76e7d008200d79cd8b1f79222d00d715c650a2f94f300d908c64a377ca2d00d75c9654fa0c59d00d94295a843df6e200d77dfad2b606a7700d91b8f1342012c900d13ca6ad2242266⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨79,65538,0xd74c9b18bca598900d74e49e889f13de0000000000000000000d717c092a4f098800d71f9062940115e0000000000000000000d374878a25c4db000d3fccb1df233af100db5e3701fcc25a100d74035dc8fa1ea300db7560a395850ff00d752cc92d792d7400db7ce447a4e8a7d00d74f703504d716a00db65d58e14c67f900d72493343a915b300db0baad1c39ff3800d52d746d2b6bdb700d5c0f5d98e631a900cf0a5c07dcb80080000000000000000000d744a88799a20fa00d7465353be8ad3a0000000000000000000d70eeb3a412cb7300d716a8d14240ff60000000000000000000d34e70b8d13d5b400d3d54d64d6e6eca00d7f530246ba5a9c00d739d5241046c7600d90b969a2685a2700d74ba3c2e91b8de00d9117467742918c00d74776e41688f2600d901964cd0f5d0f00d71ba012b65e58800d780e710ffc47e600d51947bd05b989100d334a7ae93af80000cd1cd94a8df4469⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨58,70149,0xd5b37938d064551000000000000000000000000000000000000d519c54fc1091f8000000000000000000000000000000000000d1475810bf8802a00db5d3e7564202bb00d7308ed68a41aa500db3e90cd4a2174200d7115c25bd50c1700db0db3a94d66ae300d5b66d87dd36e4600d994954b610033d00d523b0e0f32540c00d7c90724536659b00d1b7540bf14f28a00d33322d8ba0152000c9c9df450413906000000000000000000000000000000000000d59b41f04cfddf3000000000000000000000000000000000000d5023baaa38f63c000000000000000000000000000000000000cff7ee5fceb979e00d7f893188f9ba3000d724cf9b96f87e300d7cdb1dfd25897000d705494ce9a4f1700d78804afae2e90600d59e256c489eca300d7273a5ef7299da00d50be72bda7c17400d54dae7aa8c8ece00d16791a3468c86a00cfaa5a44db2d08100c90e6308853377c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨190,77674,0xd73e0951f99a98e00d55698853b7d76100d706ebf28e79db500d51046456e8004700d58c49979542e6800d3735b83e0dc5f800d5044421da5446700d18e4961249a76c00d1ec7c37277682f00cd8144d21b3a77e00cba6336bcad713400c505f55e2d06d78⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨351,83348,0xd107abdeb260daa00d10e3de6f70941f00d1128e9ce7aa3a800cd9fbdc27f6df2600cdd80fbb81be12900cdf826e586b99d900c70469ad722377e00c95bb3c74614cea00c9d2f7073cee98f00d77a797ffb1d07c00d3352e20cea677600d71d6bcaad9c35b00d1c521b97b90e7900d57ef25c75514a500d1157f3eb29fe0f00d3ae7d88a05e65200cf0641f8fb390af00d141abca49e21f700cb0dfa3421fea1300c95bddd5d49f9bb00c11244d483f48ce00d1062920172cced00d10cbb285bd536300d1110bde4c762ec00cd9c74e14b4865c00cdd4c6da4d9886000cdf4de04529410f00c5edcb26f23519f00c9572f8cb202a5500c9ce72cca8dc6fa00d514badb6a1e16c00d333a7e7a43b71300d3a384e3156daa900d1c2dc08f2a33f300d31a9e222fba70b00d113fc80176bd5200d1401b3ed31053c00cf049d88612644800cde47de18f8824a00cb0bb816d7f58c900c5ef2775815321500c10956b997d8500⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨408,87280,0xcd6dd1dc1e568ab00cd766c774024ee20000000000000000000cb1e8e2a137b46100cb42015cc9e74660000000000000000000c3b378941addad100c5cae247502b70500d524ebd6e07913f00cfd60c57b8c1cd900d3a5ca1137de62200cf483afb9c3920000d30d4ca0816c97900cd7c6541922804000d12315c98b8b7b000cb59885b5b06adf00cdb2f28dc25de3800c7497ebf2be5aad00c59accdfb92a2ff00bd4de417b6740540000000000000000000cd6910771026dba00cd71a220acb90270000000000000000000cb193dfc2bb7a2700cb3c8f79ed128120000000000000000000c38a3ef139d5f2900c5b9a631fb46a7d00d1adbbae31a4df300cfd11c6a01db97600d1370b8d0e2901700cf44965344d43db00cf8ea7f2ef67cf900cd7794d328fce2b00cdb1948c45139ed00cb540114ddb6df900cb46876a1cb9d5e00c74073b9b098e6900c335a35acd6dcc000bd1f6373a40f80b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89511,0xc9ec9666daed1f7000000000000000000000000000000000000c78a313950005e6000000000000000000000000000000000000c1704ff2dd689ec00d19cea4d359b40800cd480c8a78619c300d1220d330c2d30600cbbe9f1aa11c44f00cf686bbcc63b96800c9f5c4d02e7582100cd79fee6050226400c7b238b89d5381000cb0ceadcee11df800c354b84196a7a1f00c1e821e10ff356a00b958262f3f80265000000000000000000000000000000000000c9e13cf524549b0000000000000000000000000000000000000c77d5db7a567e82000000000000000000000000000000000000c1467d5a965943200cf2f6979dffcc8800cd42392f255aeee00cdac91fa5c77ec600cbb5fc1de42b7a500cd0b3a38702df1200c9ea54a2ebdcc5000cb19fa5a0a4ea6c00c7a507d169ffe7300c7947695cd37bcf00c33fc56cd17da3a00bf6a89de9ed5a2200b91b4d919a38033⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨465,91191,0xcb9502a4857e77f00c9a6324444495cc00cb1883816af0b5000c9182ec4f82dae700c9541b3a1da8d0100c72d40324ae109b00c756cb285d0a52e00c3d9814ede367ef00c3beeac5563b72100bf03787c6293cfd00bb8d3a52b80bad100b3c24e64b839b72⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,93232,0xc3434bd91add83400c34df4d3eae5f1b00c354f524c583ce400bf852b2184f07c600bfc82002f80d79a00bfee46a6cbfad876eb78de063f3d0e4900b9df4c02add86c800bb3ff82cd9ba78300cb4ffb45bc0d03600c7066f464527ac700c9c15acf8cc438c00c551a980145670000c9032a0ecae4a2800c359ba3c859dc4600c5e1ed05b5cec2700c1033e1b039d77f00c30b8936478951e00bb712064f3e242c00b9a11aab5bde0db00b14740bb5ca74c500c3493795a0ed4fb00c353e09070f5be200c35ae0e14b939ab00bf8f83ec6540e4c00bfd278cdd85de2100bff89f71ac4b40c6eb7c7c633bc4293a00b9f1ddb0e0d5f0000bb494103f3393a000cd5f718e099c7cb00c70a6f30f69eed800cbd608c569f6a0600c556e49409bb71500cb0f1756492af8200c35fa5f90bad90d00c7f81ab62114ae600c1086a8073c5ac200c517d91ecf041ba00bb7a693c0d6104800bbb44cad8eb05dc00b1600b2f01e7e85⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94894,0xbf7328e9c8a5a9100bf7eb3e57359aa40000000000000000000bbd47543bae877400bd10295666548890000000000000000000b542fa669e5874f00b743dcfdf9cb01200c78b4f23cf056e000c33286e374cda8800c703e8597b5617c00c183a4c1e1b18a500c527722d8f0795c00bf86becf47af4fe00c31463239f5715400bd29757f4e0a19b00bf5245f7f44879b00b7cba9d5a9397c600b71353127b1f12b00ad9baf60a8082af0000000000000000000bf81f5a631153cc00bf8da3aefd4d7310000000000000000000bbef605d486d1dc00bd1e09109c882790000000000000000000b58df8ea2f6581800b76410e80019f3500c99d80602ce465f00c33c667c79504a600c90fde62d98b26100c190c4c9275b9d200c7350ae6b7c4a7300bf95c67a272430500c5211b539b044f600bd379899e1782a800c161d740457e6f900b7ed9dcdf1674a900b91ffebd2cd998c00af005b3e03b1ee2⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95396,0xbbb5e7a9fc8ab91000000000000000000000000000000000000b92f6b24eb83e69000000000000000000000000000000000000b30ea7a1a9c022000c3c59e159c1386b00bf5ef556fc9c1ad00c3293e333f74ae300bdbaee4395a16c800c152694a22d586500bbc0567d7d9e25d00bf405e35b39286000b956916d82b237d00bb942b53112d9e700b3e44cc9a68948300b34b7fdc40515d600a9b61c5b65d7672000000000000000000000000000000000000bbd30d36c81433f000000000000000000000000000000000000b94b4c94f89fa80000000000000000000000000000000000000b3565eba6fd72e200c5da7e440aaa4ca00bf7186a2d055f1d00c536ec180b3844e00bdd415968744ed800c361fc32943fe9f00bbddc5a7b31d24e00c14f1c8b9c3e1c300b9736e61c8b8e7200bda6c4f17bcfffd00b5168e1d4986f0400b55ac1569b271bf00ab26161a2776fb4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨819,95422,0xc30f9fac232b7e400bbb1a1548b7846700c163d7ca50162a100bb1356cd8252b8b00bf94544a1074dee00b91957566cc0e1500bd7a8826f66ed9e00b5aa87691f404a000b9c928a0668729e00b11966e7d254c1300b16ebfc5ffd62f300a72a335a1f3ce05⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨463,100887,0xb56030163320a0600b56ba250122a83700b57326cd2b47c0000b1a64df8938da4d00b1e87f75c28735e00b3071b625c79e896eab0f8f49394410300ad189cff81b891a00ad73decde0d47fa00bde5980dbda796400b94936ebb7fb0d100bd2cbd32217715f00b788a9d0a19bd4700bb430deea249cae00b57845f15372ba100b91d8647070404000b31312d729d579100b5452616973f70200adabb86c8b3f9c000ad3539d23e7d0d900a3ac1159c87a3d4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,101667,0xb1aa3bbf1ea65b100b1b6be8a52bf4470000000000000000000af0eed7e1978c1b00af35ef1062a27ad0000000000000000000a79d5fa13fff52600a97c4a4a0ea97a100bb24a6222fe282d00b58724af2f1de5800b9686cc2cf3a09f00b3d0ab8422471c900b783c41e322573a00b1bf75a7e4814ea00b55e37ab23870f900af4fe61049790ba00b1aff5b0246070d00ab0c1364e1a631c00a986db3878acf4200a1037bab0c2c094⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨355,101675,0xaf0a29ddd240ee7000000000000000000000000000000000000ab6d04913e0460f000000000000000000000000000000000000a552847cf73f71700b762666936b96b000b1d63ba1128317f00b5b534baf98137600b118358d13db8c000b3d931cb29e856200af100190105965f00b1af6eada50d46500ab96ce236a4197d00af0ba4bb4aa74c100a71ead1f86b5bac00a5cdd7ec6391ee1009d188d7d1c336f3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨431,101876,0xb3b44baefe46f9700af1ec2f3691c1c900b30c53da8d7aa3000ad54876dec32fda00b1207600909cebb00ab46ffce56a17ad00af019403440f65200a7d126fd662ac8a00ab2cbf200801fbc00a310d7d039f023d00a1f973683ea51f000990eca2e570d47e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,103043,0xa7658aa8f926f4f00a7711ce40fc9f0900a778b6663b0073800a39dbe78ed7cd2e00a3df84fb46ce3f000a5027faacc173566e9be7d0585767390009f06476cfb3b7e3009f5abd4f99fc27b00b10d9912e6188dc00ab5d1ef5e0b5bab00af46e30c9ca430c00a9979b90c89743900ad577f844fad2ef00a77de3dc798d0dc00ab27a480ffe9ab900a50e63c88681af400a74278ad05743db009f8e6e15ac1bb9f009f2588aa8f942ac00958a8335a7421c3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨254,103980,0xa3ae6d73e7782eb00a3bb1c267f18de80000000000000000000a108997cdff572800a12f1f87dad192500000000000000000009993e6dbae1d9eb009b6bea077916eb800ad4416d5c212fef00a79f326e0bdc40f00ab861b148d1753300a5e1cea29ca0d7100a999703067e21d600a3c3f1b699d784700a76771e6e92629900a148c62ee56f3be00a3ac6a5b64d4b9c009bfca6a2aae1ea5009b8be6a98bc5e8c0091fd3343de1ca78⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨317,104049,0xa10be8ce5f641460000000000000000000000000000000000009d662dc4c9ada840000000000000000000000000000000000009751643e49c29ba00a986814a56cabe200a3f1163f76010ef00a7d6a60b31f561800a32143800818b4700a5f11ee1e1bb3a300a111d1ae432a92500a3b9f9571d5bc39009d8f4c3cd09167d00a10be697c4a050500991719aaaa2b4700097de687e7e0564c008f1c1cf01736319⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104138,0xa5de08ba6e494f700a12dd5187af027500a51fab0f4a83f11009f5eb19301b0f9d00a32eab4f5b07412009d49b0d9fbc101300a108fc4a076525d0099cd247100389ff009d31c2094122538009512b7ebad7f8b400950aecac826cf93008b054e6fad561ab⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104783,0x995f387b067ce1600996a63bf692d171009971d7e0fb7910e0095908e12027a03e0095cf73094ac83c50095f3013ebd3c354008d4477ef173f4e8008fdecc33a5e78b800913eb363169862800a31a6e5b95a96af009d632eb73c5735b00a15032e2cf648b9009b97075aa89be53009f5afe4f2f4a846009976c780c74317b009d256e39df8e98c009704acc53735f2000993a3613e787767009170ff62702d63d008f5f8fe5f1c1106008309a5da43a875d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105402,0x95854661f96014100959174408fd5a10000000000000000000091c3c7f1971992e00930697fcb7b2aad00000000000000000008915244f84664f3008bef78425478a9e009f38d2f52323514009987f585aa6deb1009d726049feffa300097bf0b6e59e60f2009b7d42c23f45a7b009599d14513781ff009945f66b7d0d5d500931eaa92758e52a00956e507838bee36008d7f406928618d8008774b04e9370867007b3240b201b38d6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105619,0x91b20e8079eaf430000000000000000000000000000000000008f047e3cc521e17000000000000000000000000000000000000851537e2834a3ec009b5725f42f5b2aa0095ad8dce375730600999546f95622a0a0093e8a722cfc03f700979f8b8dd59a88d0091bcb7d3f0074fa00955f6a277f34c08008f2a16ef0cb0a1e009179b8645e91ace0089213e0e56308ba007f1ba1a8280065a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106388,0x97732c725a73d250091cf37ad4fddbec0095b1ae5a98f4f28009103d9567d8c3220093b29165f7293c6008dc8701adbe94e500915bcb1ba21626d008b0e59320a7cfd6008d3c72ec2eb24e40081422d99bf17a8b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108706,0x89780eaad6a99cf00898d29344a90ee80089991c2360c305400850f9e7ad40ea0800856bbaff349199c0085991420a960f3300778e18c44b59b8f007be6d0012fb3322007d4d3778514210100938030f6492989c008ddb1822dd255570091b3dbca4e3adf8008d00db2e23e7c71008f9c74ee14705890089a1406f086496c008d2678d56281d6e0085b5ba3792a8e53008776dee6fce28d4007d824fe0d4757300000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111912,0x8546824e14abf4d0085585596c073fae00000000000000000007faab4b87e04d39008129ec2a9e0be1f0000000000000000000732bdd043f498c60077f5fc615392999008f6e2882b177eb00089bf2868350e8c3008d9202525eb09cb0087d1c0dad4fa3e9008b6c03b95327e0c0085642538852b5bc0087f27758c0ef2a300815dfc6fc01408b008355658a140931f00798e5a570baf6dd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114525,0x81194d9541455b00000000000000000000000000000000000007b8d3825ac5b5180000000000000000000000000000000000006f3535afd76dab4008b45f5cef967a5500858a11d9ef1325600895d43e9421a91800838fa0215202a3a0087331fad37dedcb008126314b7a3c17d00839ad1c2875924f007d0f23e4471cfcd007f2a539b959d10a00752c0e68bd6fb7a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116496,0x87147c3a0585af600814bbe9525cd4ec008522c1d0aeb56cd007f495ca028b2ca10081f22364d3775f7007bd2e485656c841007f405496aebe19900777317f368421460079be8145d415001006b71a73289412210000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6154371096000340223966440080671361584162024416066133539989300044

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N56
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
