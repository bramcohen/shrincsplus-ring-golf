import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N68

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,68,26⟩
def factors := Factors.ofNum 4261 5115 4417

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d3414a05c20924700d3414a05c2092470000000000000000000d5414a05c20924700d5414a05c2092470000000000000000000d7414a05c20924700d7414a05c20924700cf919c87328b6d800cf414a05c20924700d1919c87328b6d800d1414a05c20924700d3919c87328b6d800d3414a05c20924700d5919c87328b6d800d5414a05c20924700d7919c87328b6d800d7414a05c20924700d9919c87328b6d800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨45,65538,0xd5d573b2d7c4e04000000000000000000000000000000000000d73202a5ce9c637000000000000000000000000000000000000d765f9597eb873300d910f6c8c2b21df00d509414203f0d3300d96c5a36c4bdfc300d562350c588f69100d9e5dd722810f7e00d5d5f568b4fb03700db432cd3c28b20400d733a57d643a37900dba654c47f4a9da00d772195aaad203500dbc58fc20ab631700d310b0860ac431e000000000000000000000000000000000000d720446545a0773000000000000000000000000000000000000d7779170ceadce4000000000000000000000000000000000000d7b622d90aa9faf00d573e4b086de9a600d545f3cead127fb00d5f05c074eab7ce00d5b32872e6babcc00d74aceb222ac72f00d7209562ab77bcc00d7b77d983e2f00100d7799c7b665456200d91d48e6ff60a7b00d7c54710816c27200d91f09c8af390d100d3246255d62bc3f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨135,65538,0xd79ef5f8381d7d000d756507940b1e6000d7c3fabc498f07b00d771fa2e473188f00d7d9c4ff089688c00d778eeffe6875c900d7ce1089a12d26600d756d8dec33282a00d76ea3bb2c989f100d5833a213d122dc00d39ad33121d847c00cfc1a6a20fc69b1⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨419,68833,0xd5f940f63246edb00d5ffec40227c3aa00d70226c6455bd2300d537c5e90ac8fed00d55003713161acc00d55dd34500a243e00cf9f97e118cb5f000d1aca69f3519fdf00d31242871c3d3d000db8abc4ed7c628600d759c40e43f69d200db6e194fb8668ee00d73bf9301c2d2b700db3c6e6d2b0c07a00d703a4bdb650b9b00d9e78bf1462426a00d56696fa9327ed200d9205e6996e4cc000d336f0b444319c300d3b010a38beed6000c9c82a6de97b0fd00d5f5b6ed13c804c00d5fc623703fd51b00d70061c1b61c5dc00d5351166216032600d54d4eee47f8e0400d55b1ec2173977700cf92be90a73033b00d1a639f6fc4c68400d30f0c32ffd672300d912bfbce2c94a300d7578e1794c6a9b00d7ff1a80011c68800d739ecb27f77ac800d7baee231be4bb800d701dfb9271145400d75674f8d94373700d563e277a9bf20a00d5954bfbebf6f2c00d333ba6027cad1500d11894dfee7459b00c9ab112eeaf1b9e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨636,75890,0xd500952e0728dcf00d50423c7e63f71b0000000000000000000d313d86075a36b700d3286d83bae66cb0000000000000000000cd323cad3715d7700cf20e594278201100db070f2a39c7e9b00d5bd41a59aef5e700d9b84613b35fedf00d56d443b01e6d5b00d9520f49dcfffec00d5069750be926ae00d7c77ddad6a92d500d335eed519cd20100d5c24ce3f99015300cf8cebf3c4b28c700cf316e55f2dfed600c71438bde7313490000000000000000000d3f8ec5c29e639900d3ffff160cb7ce70000000000000000000d30df2dbd848e7400d3226c3caff98130000000000000000000cd1958eca76539500cf137669556368800d770a14e2265aa100d5b739ac344deef00d735a0dae2514cf00d56813ef06d182f00d5dcd1846c9b82500d5026f824de64b500d54290bf866e85d00d32fdbf092df00e00d33fab07d948f0100cf7ee1c4c5fa32400cba23e52a8b3f0a00c5b86e2fd6d402f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨495,81030,0xd1b4f27bedf64fb000000000000000000000000000000000000cfab36a1d08bb46000000000000000000000000000000000000cb042c404029f2200d90d71fbaf7e89a00d3bd38767962f4400d7a4e446e18deeb00d35368808cce46400d7291881212b7f300d1ba671342110b200d56855d6c500c0c00cfc8061723cac7100d3311bd1a6725cd00cbba3b876ace92a00cb788c80ff3375500c31c25ed70740a0000000000000000000000000000000000000d1a7f97ffe5f5d8000000000000000000000000000000000000cf99baccc1874c2000000000000000000000000000000000000c9c86bc175e5f7300d57b458d65e0f8800d3b2eacca1de02600d529862a8cc83bb00d34adca7da76edb00d3a56820c5e2ff700d1ad5b63936baff00d300ea24f34065700cfb62988b8c919c00cfb5315c467639200cb96cece9f8eb7000c9046e049eb710f00c1bf0664d8cfb07⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨412,85233,0xd34697fd164424400d16913d19c6943f00d1e5ff9a700419400d10292b1f1a32bc00d141711948d2c6a00cf33767dde8a28b00cf662506f1645f500cd12690279373b600cd0884e044dbcc300c76f24560dff1a300c530d0cfc3a890d00bd89be8aa594275⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨281,88999,0xcb7340f019b384800cb7e223120de8b300cb854777929403900c7f10b2835dfe4000c91f53399dabe8c00c9356f480541e6e86c1358581a0c11d600c360c6b2bdf810500c3d26d7405a153700d34ae18e3224e0200cf0768f41d9296900d1d1138413188b800cd65a585f27cc8000d11d655171d1c1600cb8a25bd70e5abd00cf1e13da346f0ac00c94376f3384642400cb63cdeb80cc9de00c50bfdd7bbab8b300c3583c1109c542200bb2896cfb6b910800cb742bf12fc106700cb7f0d3236ec0d200cb863278a8a185800c7f2c831827b1c900c92031be43f985000c9364dccab8f83286c13b020fff9967c00c36298ddfde743200c3d43f9f459086400d1a6275c1077bed00cf07f7023b9537f00d12a740c89fe87300cd6668d41236ef000cf70218a620c9d100cb8b10be86f32dc00cd74a05400f4f2a00c9445577de93de900c9d95b37018670d00c50ce6ed5ba324b00c1c5c2228de358b00bb2b775dfb6d3fc⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨389,91727,0xc7d0479bb93caaa00c7dd03f756f1aa00000000000000000000c542fa08b55cf4d00c570c918618af160000000000000000000bf0dd890f7f774c00bff374bcbd8f67d00cfb714eb641abb900cb594dd9c89c52c00cf2b9285e19e28700c9c6bdd8e55e35200cd65417ebd5cb7a00c7e5dfdf2f92cb400cb6300ccab09b0d00c58f46b8c8d076f00c7dbe26f571843500c15b1805f7d6b7700bff043ccfe9307200b79a48c8403a4050000000000000000000c7d23366848cb7f00c7def5315abf8200000000000000000000c5443b126b17a1000c5721bf8f963a680000000000000000000bf0a54ddba21a8700bff411319ec338300cf18b2a39cfea0400cb5ac0f2e5af61100cd8155e3f65b31600c9c89eb630f4e4600cbcd821be93245300c7e7d4cd07af3e800c9ce0b2121564a400c590a4eb5ba236800c7394dbae8c874300c15b9230aacde0000bf4994c35faef3300b778a7e3846af99⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨470,92846,0xc526b488f4e31d4000000000000000000000000000000000000c1baf4c6fd4dae1000000000000000000000000000000000000bbd62479c0c4b3900cd1510b9493465400c7b1a01fc78515500cb763b1f30f754a00c71ae773af5bc0900c9bb78d4b75ff4700c52ce463ca06a0c00c7b9d720a2fd72300c1ec4683028b9de00c52c7c3d4a5282200bd860989d67bd0600bd3c5e7dc8a553e00b3dbe5791e40391000000000000000000000000000000000000c52e759387764b2000000000000000000000000000000000000c1c85fb4411987a000000000000000000000000000000000000bbeb49c08fa930800cf378785d56781b00c7bc62f79cbe27a00cda4c809da3698a00c721e1f66af534300cbf2a2a46d0f4bf00c534aa62728100300c9f0ccfb1a43a8d00c1f9ce941eedd0a00c751dcd18a0935700bd929b31c7271c900bf63b8debe12a4700b3cd26dc5997f3e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨950,93240,0xcb82ea9caed97cc00c5196e606a3ebab00cb041b2d12ccbeb00c36df664d6ecd1300c9321c1ccc20d2100c1834acd5b127fe00c72c352bcab24eb00bf344efd1cb340e00c3864346935692400b9b61033b5ce24900bb9789c77d0f05500b123ce7367c2c2f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨597,98677,0xbdf7b183d19d9cb00bf038f9d4e7449200bf08a0a4e2a500f00bb4013fe217278f00bb6f420da102e7e00bb8a23f7a49f3ee00b3d28266656f2a600b5d59892a0fdf8900b7315504c5b1ada00c73f7c992958a0d00c1b8568f38c14e100c59579ca7de4ec100c10d9a2bfc00dd200c3c146af218a39800bf0c144d3a01e8900c19cf3f2fe0358c00bb9b32fbb84261400bdf3e9cbe7bf60300b75c7fe3998e94100b717010bba3f69900adba8d0362b15a7⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨327,99779,0xbb41a661b2c4ec400bb4a6ab1f9de00f0000000000000000000b7b2516222a9d9c00b7eb7386a23a5f50000000000000000000b17993bab10a09e00b34fc3c337957ed00c39b184e41fc26900bf15f55a5003faa00c3027ef3e4a2b7200bd51dce3f95c21e00c11de2074e3824100bb5084cdffc540f00bf0bacb53806e8b00b908b7b298b895b00bb5dc0063b2795300b3cb9bb3fb6a71c00b37def8e85dab3300ab131a661587ba3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨380,99937,0xb7a7594b5458838000000000000000000000000000000000000b533436b587f6ed000000000000000000000000000000000000af4631c26fe358e00c107c7f4402327700bb61aac8f179a0b00bf4bcfb4a42e00900b9aea7f01d4768a00bd70ab707832fbc00b7afe620458d95f00bb5c15cb87c9f1e00b552d2030ded43700b7c8cd778c6705400b107ce65be55b6300afe2d2ad966e75100a73e3ce9ceff48c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨452,100201,0xbd579b9bdad547100b7c80187fe3801f00bbaeb7b1d20f98600b7148278cf8fc8300b9db47b706d5ba600b512717c3d3dedd00b7b82a96ba165a300b19c3adc8cebe0700b511963824e409b00ad11698698e8d3000ad1bb4560033ba600a34c74813ae21b8⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨318,101336,0xb13f3ffd2eb622a00b148f61fdb18e6f00b14f56f2744132100ad8a452dfbefddb00adc48fe6361689f00ade5c6a94c96aee86a70f6f1c735aca200a9149bd2f72d7b600a9693ed0cc7a99200b9c13ea5ae3ee2900b5258611b9f041900b915aa9819cd13b00b35e3a6a88b7b6100b72be32d7ac3ad600b153af60d323e3c00b50c8254f20d79700adfada35905dd0c00b13adcbc0e28f8c00a99d0b31dc2c1d600a9555c102de666d009ff71fb49645004⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨293,102237,0xad9730a22f554da00ada2470523020890000000000000000000ab0b62c11add05700ab2ea1f906544070000000000000000000a3ca6e27990402600a5924824304598e00b71e3269f64995c00b171c618f293fb600b55f49a01f4f82900afb69fef45e720500b37afdb8136987300ada9fe6e1586c4800b159b2a368492e400ab46113b5aed46100adb6bc3868b559e00a712f5953e2135800a5dd6cfc4e06dbb009d4dd2d61581da3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102330,0xab0bdb101d47332000000000000000000000000000000000000a77b9e613582e17000000000000000000000000000000000000a192a3200a47e6900b36e2c1ef1caccc00add595841f93f2600b1c1d78758c011f00ad172cad18085ae00afe7f174f8cb38a00ab1143fa03d256700adc1a3395be599800a7a286e6eeba52700ab203e1f879cc0100a3408e837876f7c00a3355d269d06cac009989c2aabfbf196⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102503,0xafdbd351b6bbb9c00ab2e519e424dea300af23959b25bf82d00a966796278d018f00ad3aab0e03dc00400a75c0ffbc3cd92400ab1d4f59921173000a5006184067517600a75ccbd542bf17d009f546a29233e64d009f702395fa9bb7e0095857d280d84a31⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103183,0xa39ac722955f6e100a3a691bb371d6f900a3ae7030cfd191d009fff6d3182ec92600a122ae3cb17ff3300a13672c8ccf5e8400995c48b14178288009b724674e69c169009bd48a99383a84f00ad3206f565a72e700a783d7f4535038600ab73b1f0f54c3e500a5c6c3006c65bae00a98b49c6898e1c000a3b3a63a8f9adfd00a75d822b42c177600a142df17a1acfbd00a3998dcff388658009d096ee2084d812009ba3bae93e0809d009326c1cfbc8bf83⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103431,0x9ff89ce54de349d00a1032eb48ed512b00000000000000000009d471c35b3d9f55009d72709cb7c42a1000000000000000000095bb88aed2d97e60097cfe9bdd5768ca00a97357c2ead5e6100a3d5626913ff84800a7c1deb5b13cbf100a312cd1482caab200a5df818c11bdf4600a107e4a948222d400a3b01f5ebef60be009d8eca2266cb56500a10da9d696240b200994295d41bfe0eb0097864326d6a180d008b40727d01dbbb1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103279,0x9d2e69486dc904e0000000000000000000000000000000000009996c4fcdd2959600000000000000000000000000000000000091f0c535306c10900a5b2749c193971e00a1126d94712a11800a50798d6f8a4a4b009f420e2c2f0039300a3196e11cd9e4cb009d34e983f5804bc009ffa268edd17fc00099c60ce526e3623009d30d2196b16fc200951cfb535c08d5c008fc8411f61ae4af0083d574e061b511a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103723,0xa1f8f20a500902d009d3e5c4cc3c416600a12fe3c35b08665009b7195f6f41214d009f3e2cc6d188edb009957df5e8c709f2009d106593312f4ef0095c755ce88f712500991bedeb067acb4008f24bec08b602e70087b2eef25da1d3500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105754,0x95395c2ee7c56eb009549425cc63984c00955242e93abae3000911086075be8cbd00915e17cf1effd46009184482aa8f9001008569ba64b91b3e50089ba56d10f828b8008b2ec675e7e0251009f1a3553fa1cf58009960fb37452c486009d4ac01b31c91b600978c6c12077ca98009b49206e3ed2536009558652f0a737e60097ffbe1bb09ee0800919c6865fc1ebad0093a1e6217a7943f008b5f051ddf7c5550000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108496,0x912ef8e252fa66400913d2f892ae3c8b00000000000000000008d01c218c5452e6008d4ca346954bb9700000000000000000008110780c767c9290085c820547b9f4dd009b2441ca64e88bb0095699b0de10779a00994d02f046faaa40093898b25e7eea4f00973ff8686c5757f0091469e46c9b13d30093e53af997afeb8008d7acb821ed9683008fadb2a49537ea6008769f5f9e61d69b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110405,0x8d25d50f54db9200000000000000000000000000000000000008911abb59baf50d0000000000000000000000000000000000007d18f6222aefca400971e0ecaa5ef6a900915f4c3a8711f9b0095404ee0078fb6a008f7764f30d2a97600932e36b1ff91519008d30de37c5d4ba3008fc5c6ad7e753de00895587258e793d9008b9e1d0a771ad28008310a4edcd310cd0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111683,0x930e95fc3db1603008d4aa59016dfbfa00912b1d41b4ab9b4008b5c38eb04188ba008f14d55b684d59d008912e26b5aef8af008b908f9b7abe831008511ff1052e11d100874a78a368bfafc00794fe20a93e7ec90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 105605688842740709560381508650978257620375260666759234711004788829

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N68
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
