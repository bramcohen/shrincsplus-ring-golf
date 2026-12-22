import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,65,27⟩
def factors := Factors.ofNum 4268 5156 4429

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨49,65538,0xd5d2e48021743e600d5d3a2e395e057f0000000000000000000d72e2664ecb3cb300d730ba70f1aa8450000000000000000000d7502956485e9e300d763f92bc524e1400d90fefbbefef18100d5084270890b53200d96af9a8fc2529700d560df2e2cb956800d9e3fe6cff96f0400d5d4249973167b100db41db28353038900d7325d48874858600dba447f8f148da600d770192cf13e71600dbc1a4f2e638a3b00d3014921b38a12f0000000000000000000d721315a06861b800d721a92e5f2ca520000000000000000000d776052f06c0f2c00d779440b28008550000000000000000000d79e979507aa34f00d7b787f383fac6d00d57576851de7f0700d54790ef708f46e00d5f2726b219603a00d5b54dc4b8eeae000d74c2c9ce371cc900d721fad1f60758100d7b933bbf92c8f500d77b5347081671900d91e29fa2060d7a00d7c6cb3cfdbdf4800d91ea63f17d352500d3157a85eadd319⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨62,65538,0xd735c958d7d5543000000000000000000000000000000000000d7163968d928dca000000000000000000000000000000000000d5154a3f342a81f00db33022bbe30f3300d71a3e36c3bb5a900db4de9be700604b00d73105c1f7a48c700db5d53be22e593d00d736be2ff2ffa5900db537599211f12100d71a87a5ac618a700db0cedd9262af0200d54026c0aa5bf4c00d735dce6cdf030a00cf73890d7ea1861000000000000000000000000000000000000d77fb77558dbbd5000000000000000000000000000000000000d7582e443b11f7e000000000000000000000000000000000000d553741cfad70ad00d7aab0d7a07ff1d00d75ddf7aa38b72600d7d0b396c867b6d00d77a06c9b46770300d7e6e4c1fd7ae9100d780eba91ecdc2500d7da3ddded066e000d75d99c04bf410c00d77700a1c98c2d300d589682ef1dec9800d39b508e76d931f00cfbc7d4e8ea121f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,68868,0xd7c59c32b93744400d761931da5788ae00d7a66b06844455300d743854ac06a59a00d76f2cccb49436400d70a9b33eb13c6a00d71e02df1e2419700d57242fb0f9344000d55730f1414c08800d3318577ce585fb00d10e778c597a5c700cb8097f43c4a27e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,75860,0xd50307f95bf523d00d507bf8b68b4d5a00d50ad8a47022ecc00d30aad4624cd50600d324db021039e5800d333c5909009a8800cbea1a1b54bd90300cf28c76e2ddcc7700cf875af6973107900db0e42ddc4c21c300d5c976104336afc00d9c4144905c9a1a00d576f45d668750500d95a6757014c68300d50cf4f97b1c56e00d7d095503559a0400d33d3caf0e5be5000d5cb64b3856872800cfc13c9f737dad100cfa439901558ebc00c7199729f5ac64200d50147bf76ca80300d505ff51838a31f00d509186a8af849100d3085c9e1a16eeb00d3228a5a058383c00d33174e8855346c00cbd8127818b539d00cf2445855edab1e00cf82d90dc82ef1f00d77dc16e8786fb000d5c6b4ae049c88400d7407eb96fb01bc00d574a9c9c4bac2a00d5ec99dfdb46e4700d50b34bf95f1b3400d54bd281074213b00d33aec0703a583500d3494148767d85300cfbcbab6a47b97700cd19724df7111c600c70a4d82b412c32⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨499,80841,0xd1bef13a9481de400d1c6bb5cea4da4c0000000000000000000cfaa4b99859a14500cfd1235723cdd3c0000000000000000000c98cd06dc35c6e100cb8fe7a4fbb6f4e00d9144f9fd828a2e00d3c8ce5688af0d600d7b0c5a0df4b9f600d35d7c48aa2fa8c00d7338c4a00cda0c00d1cc1e2d4276cba00d57b93659b3f96700cfeabee4053dda800d3518e89d5c01a200cd19478038df07a00cb8d339fec4441800c35ee3a3db4b5b50000000000000000000d1b80ccbbc1e0e400d1bfcc909462b570000000000000000000cfa1522b385908700cfc7fa655e9d8dc0000000000000000000c96b61bdb20505900cb7dcce07acabae00d588042758e3ecf00d3c2f710884216800d5344be89a187ef00d358c8ce026314300d3b776e018983a900d1c528511e6a55800d31075c9ae41f8200cfe177cbbfcfb8a00cfe6929ac8d811300cd0fcd5b1eb720c00c914cf6a0bbda6900c3211dad8e98fd9⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,84387,0xcf5b13625829a26000000000000000000000000000000000000cd3ba74ca87432d000000000000000000000000000000000000c758a8c17dc71a900d5e2083d4e1b84900d1880f6aca7ac3000d568d98159b360100d11dd28c969450800d3e4edb479ccb1b00cf6024c6ba1fa8600d3167ab15861dbe00cd5470c9ff68bfa00cfba58752b55dd800c930b3f6452119800c7ee68fe016e35a00bf6ea4597da0e37000000000000000000000000000000000000cf5156fee39f505000000000000000000000000000000000000cd2f5a48a047a3b000000000000000000000000000000000000c72f74911707b0300d356f29f725a36100d17f8735d7ad30d00d301f0686b2bb8000d1170cf0804f83300d15bc712023a58400cf56586e096bc4e00cf91a6213a0a1c500cd47d847388339f00cd40e27e16d3df800c919be0310e07ef00c55acd03b651c5100bf24387d113af8a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨427,87457,0xd10b47240d6193d00cf225e8bd268bb600cf83285f2c00eaf00cd943506a2b3c8100cdeff821b82f87b00cbcf44eefd1500500cd0a6992d452d2300c98af594f78ad9700c977f5c06b6dc6a00c3ea91d7a4fd4bf00c19375c06d2fba800b9f229affd3ab28⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨290,90532,0xc90c3975ae4108700c9146bcc758cf0c00c919cded7d3db6400c559bf18f7ac9b500c591989ee99960200c5b16b27887d1f580bd964b92b005e8f00bfd45671a2d5ffd00c136193720a943700cff94e07349f12900cb8f7e4c11b861700cf5cbc8b5969fe700cb09f55b155fa1f00cda2881210acede00c91d78d677d6a9c00cb985402e66eb4f00c5c59ca70f2121b00c7e78d2f443e92b00c164916dd7e492d00bfbbeb23ec9ea9300b7749178640e26500c90ce38a8804a9900c91515e14f5091e00c91a7802570157600c55af7c6c379e5c00c592d14cb566aaa00c5b2a3d5544a69b80bd9d9ba8fd9843400bfd6c1548af866a00c1374ea894ba76e00cf442c3068b549700cb90549d6456fef00cdc235a5e31c43d00cb0a85f18787dec00cd0f8ac571e31a100c91e22eb519a4ae00cb0b9eb73e1405f00c5c6d554daee6c300c746e640af6b47400c165c6df4bf5c6400bf26a475837013c00b7783529593e40a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,92856,0xc545bb81bd33fa400c54f0fe21f657420000000000000000000c1b6869963f9c5f00c1f7801949f18c80000000000000000000bb64b4da795dd3300bd4826e06c8781300cd413eb139ead0100c7f6ba29045bad000cbb0942f9a8523d00c746469e388ca7300c9fb30d3c958ca900c5558e35b8de76300c7ed75122a7b8f000c311638d740e6c100c540be5a20c477600bdc9f6e656e664300bd4230efbf4646200b5039ad8dae82da0000000000000000000c54e1099f012ff700c55768e933477b80000000000000000000c1c546ff7b4618400c3032cc8584818b0000000000000000000bb7848ab8a0c26b00bd58049557ec6ba00cf6acfede88952600c90102dcbf65a7900cde88d5c43639e300c74daab316eaab600cd1e68c2986333d00c55de9eac79a56400cb16a76c121d65f00c318d83d404a35500c76a3efb8a41e3500bdda0ef07588fae00bf6be184c4e63df00b3ff47f7e476455⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨806,93727,0xc193d64f9a98cdd000000000000000000000000000000000000bf27de3dc4fbb5e000000000000000000000000000000000000b9317fdc4ba957a00c9885d29961de7500c531d2caa09a5f200c906388ee1bb0d300c38a7c7c884cc5400c7328a1393b646500c19cacd62daf06b00c52c52b9676733a00bf4a58d2f94185800c18f44e685c530600b9fc228b61922ff00b9907e471bc9ae400b1104dee916c0ab000000000000000000000000000000000000c1a95d04bec9f3d000000000000000000000000000000000000bf3ce26e26d502d000000000000000000000000000000000000b960436e992f9bd00cbbb223797aa85b00c53f831a55ff7ae00cb2826a05eb061500c39cedece6a875100c95a34315c333c300c1b256b695ecdef00c7532eeda4e86e100bf5fc61218f4f7c00c3c2eeb0d9d454700bb19ccefc36f0f900bbc4509e0f4227100b163605257e2572⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨895,93960,0xc90beee9272235300c18c2b487ae8a4800c7653300960309500c1001112bee677800c59fbf49b742c8d00bf0d0e94d252a1700c39218c0d633a9c00bbaa141b79e12f600c1002d037a1910b00b732458bc56a4bc00b7e8a6259cfb9ac00ad8275e4a96d38d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨532,99193,0xbb5d931e91dcb4e00bb68589536f4a0700bb6f6b9b22b0da300b7baaaf3da97c5100b7fc159173f31f500b910adc7d83a5f180b140faf871cad4e00b340ac907501eb600b3a376bf8fe2c8500c3c327101395ae200bf34f5f3e128bd700c31ccc1738b35f100bd785bb1ae3655f00c139e8af96509a000bb743d71a524ac700bf1f4b17555904200b91c8148b2b5bec00bb5b076f9a50ccd00b3dfec8d2738d5d00b378fc3c40388a300ab1ee75f7f9ebd3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,100110,0xb7bc15edf12dc7900b7c84758ae28f300000000000000000000b52a0e35d325aa300b5519e69de9e31a0000000000000000000adf81504bc6d79f00afc402aa505745600c11f150acebd29700bb82b25a1902ff400bf67d1bce006c6e00b9d47066202f0ab00bd8c848296214ff00b7d0c4208a85c6100bb71dd02597e97c00b56bec472cc13c300b7e04fcb43e8bc500b137f6164775dfc00aff4a2cea78847d00a7639c9d8204d18⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨374,100215,0xb5222e43d2cf850000000000000000000000000000000000000b1a1a1934b3988e000000000000000000000000000000000000abadbf505cd86a600bd6dcdab336eaf800b7e8b43bd05e88e00bbcac06f3c1652300b72897641291a1700b9fbc99c9d44f8700b52819cc9d239ef00b7dcfb9fc7ce2fb00b1cd32d97703d3d00b535f683b783a1800ad5f70a672c2ae700ad38425931bbbdf00a3931d69042b951⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,100511,0xb9d8d19059783a000b538a09c78b202e00b9274b2d773c7df00b379aa95c90e4eb00b74444849cc718500b1748fdf1772e8300b52a2621e191e6600af14bdccf0d096d00b16d7cdad3e821f00a9647acb3ab65c200a9684c3d806aa9c009f9c384e1c8e1e3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨309,101722,0xadab91328431fb200adb8c02c667d21400adc168c2defcec200ab03e303baebab600ab2b050d10c6e7c00ab41513108e4ee280a359b01d26ca0e300a56372cece804f200a5d1cc9d1b2000000b73218b59832f1b00b18e7aeaddded4100b578b5bf8459b0400afd91f71e719b6900b39455b9627333c00adc74ee859e0b2900b166b25e6f14da500ab4f775f713b07200ad9d3af1df2211300a70aaadd705a92a00a5ae942e2e9a368009d34fe1c5aa55f6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨286,102691,0xab0ce191b74b54800ab1456ebfab98f40000000000000000000a75b4207da6abaa00a78a32a3204b8300000000000000000000a1215d7df80910c00a1fe3724a4788fc00b3814279a60bf9700adefdd75d31be9a00b1d6792931fa0b700ad246eddbf143e000aff8043f4ab1f0500ab1988030c38cfc00adc741926b3d22d00a7a96b17753926900ab1c4b16e0415f400a35edd09d790f1400a3291bcb083075500999584ffdd2a736⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨346,102821,0xa75cd8cc8975a35000000000000000000000000000000000000a3e6db7cf3d57680000000000000000000000000000000000009df4b066fe04d8800afe625a508bd1f200ab3689d63bd049100af28ff3c593052b00a96f083d57ed85900ad3fcfc1b7a4e8e00a7640bbd8020c9c00ab23dc1047d40a900a50d1caa2cfdaa700a770a0b6f4e5284009f9235649b7642c009f7870dacb917b30095d650c35c5b054⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103003,0xad37505d1d0044e00a78a2054a62a57000ab7b746af857fed00a5d084f1826e83500a9967fc322c3ff600a3bef08eaee250700a76ceebf55461ff00a1448ae600262c300a3b7091342168c6009ba2ae0e3b3e7b0009bb87f60e6bb6890091c71b174405dc9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103695,0xa10390c8935b6ad00a10b22d770a075000a11030343eb2072009d3df2a1ab63fdd009d6a3629a59c5e4009d833c1c85c389200959fb7893ca798a0097c115c136c7ed500991cf8ca4232c6e00a98aa70410b7dcb00a3f24a76ce3579500a7dca68c43cd51600a32252165a2c51e00a5f7109a8ffa2d000a11388b59171f0200a3b82bc64ddab1f009d92f5f05153b30009ffaab02dd316450099434c82d7b85af0097ed044f9e2bd61008f557f685c45c6d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103951,0x9d3aba8b9ed44b0009d4376fb9b468ff0000000000000000000999181d673d07c80099c7eb059b5250b00000000000000000009304f72b891670c0095167d5075f895900a5d88acc82ac43f00a12986e0838b02500a51ca113c51f113009f5a3817edf835700a32d1d69067478c009d4973b776844c700a10caacdca7350f0099eb877d364c132009d4a2dbee1450da00958561ec262ed190093c3252ad14be2800875ecb1544257b3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103787,0x997571cff63a89f00000000000000000000000000000000000095ef66a739142b40000000000000000000000000000000000008f22376b46f5fc800a31148a374e299e009d57f5c919a084100a149d0faa1836f5009b914098574a679009f5da693f00d5d100997d9e249601b5c009d3796d8f608dfd0097152a36ab9e25200997269e4f9b895c009154bfa1a965c03008bf5b7dadf40be8007fefdd99a814b44⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104196,0x9f3a490d2006f0400998ae3139c342fb009d786b414aafe3a0097c7f481a94b1c8009b87a39a99617120095a504ae685ced700994c9d537f9562500931398259e6461800955688cda36eab7008b559839227ebf80083cc613cb6d40cf00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106189,0x917c5694d27cb0500918fcde182c552600919ad370f7c9139008d466f012669a91008da455155ee553f008dd28f7affc071a0081a616acf41d881008702135178e5f810087614c65bb5c381009b5c1c3adf8b0940095b1ed9d748de910099962a5d1ab11f70093e4f1dd677b698009791d459dcb2ed20091a255fecaebf65009535f1fdd27ee6b008defc3e1e21a496008ff254c33610d4200879997f862aa8870000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108909,0x8d6d0d0c592165f008d7e5dcf908f4c300000000000000000008931d9914f6c25700898c340886e209e00000000000000000007d3def5cda6c7ba00830a1e8df7bd3cf009765ae2a41fbab10091b918f1b37cb6d009595dcd2049e111008fddd940cde9255009383cfad3ca8d82008d89db2882a606f009123cbb307a60d80089c3e4f0a2e82f8008bfd774506b5e150083a65c33617ed980000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110814,0x895f9caa5d5ef3e0000000000000000000000000000000000008542dfc393e8cdc0000000000000000000000000000000000007947d83affba75000935b8e77782061c008da96e641d5a0f600918394d138be956008bc48c50867ba58008f6bae13c81615d00896cfbfd19c1856008d0eff893a0a77c0085947b050d6561e0087e8f1b2b12f20c007f3e23bb621a1160000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112089,0x8f46747a2a9a24e00898da0181961b92008d67700c21d12430087a0e9c5a87945c008b4aeb3f74f627d008546ef1c6b467d00087db962f99c8dc20081425f95acce0a400838533581624cae007587ee45d2643140000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 28321182659340392535245961024125071688708152668410982881364842666

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
