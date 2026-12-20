import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N66

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,66,27⟩
def factors := Factors.ofNum 4265 5142 4425

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d342fc2fd453a9c00d342fc2fd453a9c00d342fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d542fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00d742fc2fd453a9c00cf93bb3bc96894300cf42fc2fd453a9c00d193bb3bc96894300d142fc2fd453a9c00d393bb3bc96894300d342fc2fd453a9c00d593bb3bc96894300d542fc2fd453a9c00d793bb3bc96894300d742fc2fd453a9c00d993bb3bc96894300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨48,65538,0xd5d37f0c2abc14c00d5d43d6f9f282e50000000000000000000d72e93704f5ba9600d731277c54526280000000000000000000d750d334528858000d764a309cf4e9b100d910473d8a6065e00d508973394fea5e00d96b6eed25de00600d56150e23fb615800d9e49db58e62e4e00d5d4bf257c5e51800db424b5a4c2138200d732ca53e9f036a00dba4f607643e44100d770c30afb682b300dbc2f07d6b73e0100d30660f53bab51b0000000000000000000d720b61eab1360f00d7212d9fb836fb50000000000000000000d77570773e2255500d778ad11d4dd8ff0000000000000000000d79e2a79fb2226d00d7b709829ca58b300d574eac894495db00d547020737503ca00d5f1b88a1913e6100d5b48fb50a2995800d74bb2c889ad90c00d7217f0a8f80e6700d7b89ab35f2ff3000d77abadf385092100d91dda3ee508a9d00d7c64230156222900d91ec203d2f2c2000d31a6838ca30e00⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨60,65538,0xd736dff7cd3db2e000000000000000000000000000000000000d7177d51063357c000000000000000000000000000000000000d51820ea517712c00db33e1edb1c7ed300d71b0e36b45c11600db4eec7dd774bc300d731f68f31fa25f00db5e80ea015751b00d737d51cd2d482100db54d8fd4e70f4e00d71bccf0e2e667d00db0e99a40356d6e00d5430d6e88b9e0600d73d211ac94402000cf7f5a1337c2ed3000000000000000000000000000000000000d77fed6fa3f021e000000000000000000000000000000000000d758b8dcc18cd6e000000000000000000000000000000000000d555e6f7eec819600d7aabd96c31ce5100d75dd8268225d6d00d7d0d63905e6b5e00d77a12c4d0d907800d7e732761be4a3400d781212efdd454300d7dadef1bdbbc5700d75e2252113c21400d778489fc74039600d58bc9a269a796300d3a3dc15e0a7bd000cfc94bba7a5ea6c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨169,68838,0xd7c6a8c23a9efec00d762697d9ed7fea00d7a7a55e5bbd62700d74482e18b598c100d7709b3ed1f6f1a00d70bc2ca0eaddb300d71fa4ca1495d5400d574d588ac9aad600d55a947e529ca5c00d33615353d02d3300d116e5cbe8ddda300cb90ef1bc5a0e34⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨346,75796,0xd50582176c5cbff00d50a3ee44e9aeb900d50d5b6ca4d863300d30e6a02b7c18f100d328c64e726a72700d337cb64b0e829400cbf9ef21d85eae100cf2f56b47d21af600cf8f53b85662e8800db0fd5d7f5939dd00d5cc44c687138a300d9c73165fda4c3400d579b4ee804cf1200d95d58bef2c956a00d50f7a18c0db3e700d7d5b91b964cbf200d3415358fb72cb400d5d2bdcf0448da900cfca129c1a8e32e00cfb4ed2f76fd6b500c7245ea14a2e0b300d503b519c2a3f1d00d50871e6a4e21d800d50b8e6efb1f95200d30c06e164b83ef00d326632d1f6122400d33568435dded9100cbe73d5dd441e3b00cf2aaa437c1a7cc00cf8aa747555bb5e00d77ee9f2e6c27f500d5c9710d5fbc7cc00d741cca6dba507c00d5775a8d3f61b0a00d5ef61966605fe300d50dad1b172270500d54e86761d8fed000d33ef037a8697b300d34d817bbab7c5a00cfc5662b198700400cd23ac3fdfcd6fd00c7143c85ee6ba3d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨503,80754,0xd1c577c6a77863400d1cd5291b3e508e0000000000000000000cfb2531bc35582000cfd9969c82a11990000000000000000000c99a6e7961711ed00cb9a60ab788fe5200d9172a1a2bdcac400d3cdb6adc81d1e100d7b5cc8c548cfb800d361bdcfaeb3c4400d737ad12ced5e4f00d1d2c0d1fd5d36600d581a2b6d8d571400cff3784009b938500d358539303b95c900cd1fee37f9b695000cb9c3d3bcdcfc9b00c36d918d32886240000000000000000000d1be57878863f7900d1c627a98629e060000000000000000000cfa903c0f82667800cfd016431967f4f0000000000000000000c97784c54544dde00cb877b4b326b33800d58af5846798ab700d3c7b1fc2b6d78400d536fff69c5117200d35ce425ba6d56200d3bc19ab959fd3a00d1cb8ea685cc8a600d31403c872e3d2700cfe9d8cf8820a3300cfeedcd78b81e3200cd160ac2ba12f4d00c91e6fe1ddfcbbe00c32c677eb0788c4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨483,84297,0xcf61ab14ac9401b000000000000000000000000000000000000cd42d3a5b5a9351000000000000000000000000000000000000c76551c25f87f9b00d5e93b475f8fd0800d18e15fc10add7600d56eb28102bc34600d1229d92eb152db00d3ed9f5492a180900cf66ccf0fbd23da00d31c1ffc8e65df600cd5bf81b258551700cfc50871c98a6d800c939bdea27aba6300c9017df1544069100bf7fd0abaa902ca000000000000000000000000000000000000cf578cf25c68d87000000000000000000000000000000000000cd36006495010b7000000000000000000000000000000000000c73a1cf9002b03100d35b190d2adde0f00d185408b81539c600d30561c46ea068300d11b97ff015550900d161030d792872f00cf5c9e51ce0ec6500cf989f15d822de100cd4ed6a3a6f21a400cd47ac15a8e207600c921ae69d2a3e7100c5682a5b5bb43a900bf3105113f17296⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨423,87371,0xd10fab1ab3af76600cf27dfc0ffd1e6a00cf89faf5581f38000cd9c61affc6fd1400cdf98c0d5b01ddc00cbd990e1276e18f00cd10358902c7bf500c99515715a7d41300c981dfdf7a01acc00c3fcce10e47ec8200c1a58b7268080be00bb0652841ab7557⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨288,90444,0xc9136b6784403ab00c91bcc6196dff1200c9214d2401a125800c564d2076a81a0000c59e1a0eb3962cd00c5bebd6bb89b95082bda9583cd36448f00bfe78ba21eb7f7000c1428659d313c7f00d102577c58aaf5b00cb98a71fdb9706500cf650034a30ff7400cb1069af17a304c00cdad2ebd9062b9800c9250ceb450a2ba00cba3d86cea3532c00c5d3736f4c9aa0c00c7f849f7a4257ec00c172b8c3ff86e1400bfd2852aeca1d7300b78a385d5eb032000c9141a19f73d04f00c91c7b1409dcbb400c921fbd6749defb00c5661421a41305e00c59f5c28ed2792c00c5bfff85f22cfaf82bdb0ed29156003500bfea0eb82349dd200c143c7e4d55cbb100cf4af29a2729fde00cb9982aeede78b300cdcc235c05a586100cb10fdf55c9bc1800cd15ff6321c2c1100c925bb9db806f5e00cb12b2d4f2d03b700c5d4b589862c06b00c7516e8fb41119a00c173fa4f01cfd4500bf3515d191b528100b78e0c898e6c3ca⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨377,92756,0xc5500084306479b00c55991478ea6e080000000000000000000c1c6dd6b891571e00c304d7578db54b50000000000000000000bb75e9193069ae200bd56fcc02e0530a00cd49cdc8c77d8f000c9022d2f91df7c000cbbcada7467d8c300c74f9da473100ba00cb0531b7290984300c5603987360dbf700c7fdbb41972080300c31b173e54f1c5f00c54d14c99c7cbcc00bdddcb77880648300bd5342f674feea700b513520f7f7dd1b0000000000000000000c558aca078fe99500c562416e0b4e7c60000000000000000000c1d641ccace6fa000c30c96717b30fbd0000000000000000000bb8b76dc37602d800bd67a079fd099c100cf73ea3f5a7667500c9080a16fd6f7c000cdf57513924db4100c7574bce198ceb000cd268b803c16eb300c568ec6e4b3be2500cb1f688d438e3b400c322de89b890e8500c7779c611aa7ea100bdeeabce75082a300bf7e94934d0f37000b50ea8a7ab37e7e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨804,93615,0xc1a274f7af76c9d000000000000000000000000000000000000bf342053c4bd339000000000000000000000000000000000000b941897f753f07f00c994915958347db00c53b7e5d9005e4100c90ec2b86bac33d00c3979e1e5ccf36300c73d2d280191c0500c1ab8ce6ade08e400c537a8066a2033e00bf57aea8845145e00c1a052de45ea84000bb0a69e01cf6d2300b9a87827dc7df5600b1220308a91b3f3000000000000000000000000000000000000c1b8fa697e6a24b000000000000000000000000000000000000bf4a30349a9bef3000000000000000000000000000000000000b9736d02925554f00cbc839a870a7b1600c549c3e9b38086100cb31553557ebc0900c3aadf228556c7500c965acdc0d450c700c1c236ed907c93b00c75f734abbcd30900bf6e2c095400bda00c3d57b730777e5d00bb27ae5a411753800bbdeaaff73754ab00b17aab2bd34e56c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨892,93842,0xc9151b0ca0c7cb200c19adcc50d1750d00c771f848d8e7bca00c10a03af76fc08400c5af84290dcd98b00bf1849c61a0e08a00c3a296a4ba8c1e900bbbde90aca4e28700c10c005bc29e35100b743e8abb070df300b903c15ccd8f34200ad9ed801526b515⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨533,99018,0xbb6d91687dd0bae00bb78c3ec4a0fcc100bb801e9165cf99d00b7d1c4bdf11b1a200b90b11193cfd2e900b91e8b24cf9e74f82b15560806ee703d00b3546fdd00b4d7900b3bcd7a0b8d5dc000c3d4843ee260cb300bf4127fa2ea9f7500c3285a65a7a834800bd8816c130f584200c1478cdab43668200bb8521338c3a08f00bf2cef8f94b56a700b92ae71bfa6191700bb6df3d56a20ce900b3fcbd3dfdf2c4200b39254e717bd3bb00ab34fc93622d5b3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨324,99940,0xb7d2dff4690060f00b7df99a7576ca690000000000000000000b53b3483a83f2bf00b564ad8a6610c110000000000000000000af0d8dc73f99b9f00afe1a725aa777f000c12bceb90705ece00bb9432e0d8b417f00bf787f12cec5d3d00b9eab297ee1145800bd9fff9de11d2e700b7e8751bd556cbd00bb856c69b149ac700b5803f6d332887400b7fc8884753ec1000b14bd02f100ec8e00b10c7aa1a64eb0700a780129761eb0b4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨377,100054,0xb53281d824a314e000000000000000000000000000000000000b1bb52355756dc3000000000000000000000000000000000000abccdb7b8f209bb00bd8014e98047aea00b900c48cd83d95c00bbe28c9d22c95bd00b73849e8a909b0800bb0bb78af221e0700b538b6678325d3600b7f88d5332dc09e00b1e921c811b5f4800b5496e74e2b2d5f00ad777d12838db7b00ad50c062eb0552a00a3b4a00961f5ed0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,100365,0xb9f2e363fcab09200b54a14ae993f41200b93814c50b858ff00b38f77ad2b9382200b75773290cb488700b18b22b559cdc4400b53cb36bdfc8e4b00af26b83ebcdbe3500b185fdfad1074f200a97ecea1d7344e700a98540fbfafd6fd009fbf7122f7f1c3a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,101592,0xadc7239e6885faf00add51f15cc6c79d00adde4df9ed794a900ab15bc42d83808500ab3f691ca135a3300ab572813d2128a882a372959f364fc6c00a57dc02efde853500a5f4405aa627e6700b74451facf7992400b1a6644b2359e8400b58fb4c5379d6a200aff6500991aa78500b3addb3e3833f6c00ade48f9f66b999100b17e5c1a82e359200ab6639922d667d600adba77271338c2d00a71e632be5835fe00a5ce9bac60e985f009d4d1db0ffc6c77⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨292,102583,0xab1f0e87654b7db00ab26fc7fe51c2eb0000000000000000000a773e9e5945566c00a7a5faf6cafc9630000000000000000000a1364a0d2899f5c00a311df9e865ab2c00b399d2fe891de2100af07c6b8efa00a100b1f50d70fb5ccc700ad3786cc19c197400b10cd13534db5cf00ab2c817a74ed49800ade6a4090ae384600a7c74736aa2f32600ab30d04427bc8da00a378b4bc395bb3c00a33f69c56c825d20099b4e1c5286b40d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,102740,0xa7754082adaef38000000000000000000000000000000000000a504fd9463c60200000000000000000000000000000000000009f0c8ee10b39ff100b103774cbab024200ab4b70e40d5f2e600af3d4c73e9bd56100a9881d78629f7e700ad56122285abbd600a77cecac58357c000ab389e15d318dea00a5206c65db8470f00a78b8a195f299c9009fafc367b3116fa009f94d81d0d8f0720095fa7a7abe13f73⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102955,0xad4d476ca5a940200a7a5c1b19fac85600ab966e149acaa7e00a5f15d656204c8100a9b3b1c88ed2a2000a3def43f0fc48d300a78773a66c9fb9300a15c264c33b0bf000a3d75518e3139fe009bc140b2b3b18dd009bd9c6a2bc6839c0091e871723567079⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103676,0xa11670c225dc31800a11e8da3dc2356c00a123f7a5815277b009d5527235eb936b009d84a2eb00465c2009d9f7ad4dd1f9400095be00cf21aaa9b0097e1d7c9a31c2d9009931c3731e4c13600a9a74c0d9f88ad900a50b16143d49a0d00a7ff58fad7abef500a3374c9de3458a000a70debbde2a8b5900a1278d80dce4f8500a3d87cd06e7e2aa009db0597ebb0bf8100a10ff953949009b00995ae3a445fee8d009908ac86078f910008f6e40888a48c2a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103955,0x9d616f09a9fab4d009d6acd497b02753000000000000000000099cea64fd4e1c3a009b04831b80d564b0000000000000000000937f56752e2d67a00955e7a74db4235d00a705d6dfdc3e61700a14a0d633fcf39700a53c2450de8e3a7009f811ab7bdfa8ef00a34ff1ed1ba762c009d7138e1712db2a00a12e0f4eac38807009b179d619daf88c009d7b2db004b51650095d5773df621b8700957401335f15b56008becfcbd8bc8fa0⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103408,0x99bc930ce9698eb0000000000000000000000000000000000009734d90eb8027a80000000000000000000000000000000000009110b5a94a54c5200a33cf13538985c5009d8fbe52457988300a18099784320652009bd564238f134bc009f9bf9451f3b9580099c5932befed948009d76333a50acdce00975539177abefe10099d4b918134c9db0091ebfc2c819d04e00914737fafc510900085016eb1082af3c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103327,0x9f74f74eec64f400099d6040b72637f5009dc3dacda92ca57009913217da0d51c3009bdfaa4b79d2a580097054125ab06ef50099a714026bb20a300936dccd1ed166990095dee8bc4c4ffd2008d557c1a2e683b500896ca51306307e8007d6720c0b368751⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104640,0x91fb31fb20483a0009309ad470407fd30093108423ea419e9008df1d4e99203e5c008f373b7d750b6dc008f55e977bebf8dd0083bf029faa9a9800089051fe8e7156d800896451266188d5c009bad2a85b7397e200970cfb7240a883c0099fe2b1d5228a190095336d7076db59000990489b26c3d4b00093152d248b04b000095aac2ed2a48a8e008f694b3b847b408009196a6a017c8d1100899c9816a367b2600814eabf0bac6f9100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106629,0x8f0864e29279b5b008f13990dd7767de00000000000000000008b0526c9068a137008b43d063c83c34e00000000000000000007f50b50295af2ed00850d4379e553ae70097d2291f7bfb598009321ddee41c60f600970f766fe07d5a3009143eb7acc6326800950ea86f857ede0008f1b0a50b0802240091b5a96d9b63dc7008b6a7a919e6abd5008dbc9a1b388eb7f0085a9f80235125ed0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107933,0x8b1461d7ffd06f70000000000000000000000000000000000008725e76d0629f560000000000000000000000000000000000007b5b33a9f6845020093e61944891a29a008f2cb63ebfbb66d009317aea8eda2749008d4bdea5bbadcc3009113608658228ff008b1d8937de64aec008db91d76c93352000876117395c2f5a10089beeaa4a8c90a0008141e5ff4beee2f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108990,0x8fed78f3c8edae1008b3001f899b0039008f1892604cfb42d00894ad2c74e987a1008d0e9cfb0db3c2e008713e2c9f224a4700899e506842d238400832e77681b5b9f100856e1e97fad50ce00779f1261321963f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10041382833752981493842887899982528683150473434117161600971801987

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N66
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
