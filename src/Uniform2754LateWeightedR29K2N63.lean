import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,63,29⟩
def factors := Factors.ofNum 4272 5185 4438

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d345afa23d4f15e000000000000000000000000000000000000d545afa23d4f15e000000000000000000000000000000000000d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨51,65538,0xd5769da9ad23d9400d548bccc7ba385000d5f3fb1cf7b960100d5b6dcaa63c9e5900d74d2e4755e887000d722fedd6a530e600d7ba78a449e29c900d77c94977c8f02600d91ed61e4e1f15c00d7c7f1b5f44e8ae00d91e7cf81566b1e00d30baf906d007ea⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨43,65538,0xd77a7671989601a00d77d0976b0cb4e600d77eba49ff990d700d73fa7e6e7f537c00d74d1c277095ab400d754c6a4543d85b00d30fab5a28fbeab00d509dbae008807400d5506db21bfb67a00db7db6387e3452700d75ed0d2392aa2b00db9e6fca63d79ae00d77a602a228796600dbb00ac255b0e6a00d77fe12b8cc996200dba07768d740ff600d759a3f7613e34c00db421ab17aa70ad00d57b9e3f7753c5700d71cc0698c5821200cdbf8b2c689d0fc00d776178672bb76100d778aa8b8af0c2d00d77a5b5ed9be81f00d73b71547674ef300d748e594ff1562a00d7509011e2bd3d300d3027e1d4e8177b00d503450f934acdc00d549d713aebe2e100d90ac40cd942b0e00d75b034589050d500d92208c61be4bc300d77635ed4bc130f00d92ed71115bfad600d77b824066ef0a900d924aab24a6275f00d7556d64efbdec400d7c4479d138f28f00d57507a10a168be00d37a8017a65d15500cda41feb156b847⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨49,69138,0xd7045369e50df9100d706c26387d3ce60000000000000000000d54b2225bafaa3d00d55c6f2fb040c340000000000000000000d10739d9b39f1f700d1ab41d83aabfac00db96ba81fbf5c2c00d7641df55c374a000db77c8a7326c66000d743fda622f8af400db430fc3adaa77c00d7086d93a8bceef00d9ed61bf62dd3af00d567a8cf1c32b6400d91bcdba28d08a700d3167f959934e2700d33e404a951eff600cb344ba2264fa300000000000000000000d5f9a2fc62579f800d5fe73ffaae17890000000000000000000d53d7223fad103400d54e93f1d2fee480000000000000000000cfb7b94732c8be300d17ddd2043c990500d91f0c424e5b7ae00d75bde6914c7bfe00d90a02005f62feb00d73bfb1f5f3039700d7cab2d36c4590e00d700e0c7be9cf0300d75fb61ae3b6dcd00d559b221d15ced400d5954f1ee1d747900d1fe5c81e1d64c300cfbb0dbfe77142700c9909ab3718f91a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,76628,0xd50799f4a8a776f000000000000000000000000000000000000d32502ca46ebccf000000000000000000000000000000000000cf03e4cfd583e3100db10571a8124dbf00d5cc53a3fdc2b2d00d9c4c4570b56b5e00d576adcda01334a00d9584c65f2d4a2800d50a22abbfbe17f00d7c95ab2ebcba2100d333a4f8544c12d00d5bc22e40e4284c00cf793d861e0d62d00cfc127a2106313a00c77a5f621715b1c000000000000000000000000000000000000d3edef092ed5f2d000000000000000000000000000000000000d3096ffad04468a000000000000000000000000000000000000cd82f30096b4d7100d783078d9d84e9c00d5b82e04f1c9c5800d742fc411f9a90500d563f0b4368945100d5ecc7f8a690ecd00d3f2df9df4bd3e900d548dbcd15db66100d317a9825ced6c900d3404c96af05db500cf3196cce0458b400cd3bf58938673cc00c5c98f3ff533e95⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,82175,0xd584b8a349c7c9200d39f713bd277b8300d52f42520c3cabd00d3365b63409f69f00d3ab1c736bc65a800d18727313f3db6900d303a5aba567c6700cf7c6837f77386200cfbf2907d3ca86200cb3e4398cf9598700c980185469b986900c1d670f7698eedf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨362,86475,0xcdff78bae43476d00cf06a80f544731900cf0b33a88c1366f00cb78036e06aefae00cbadce29daabf4400cbcc748a28df25300c3de8a8710ee71000c72d2815acb4f0300c78fad6ec0fa34100d59b4b34db1387400d14b314321852dc00d52a611f8dd710100cfd1b7adf57df1a00d37e1d11d0c8ae200cf0e4c6906a2aaa00d196b47332a4e3e00cbdfe79193b28c100cf1ad24202b525d00c7cbf91b84bd83b00c744db5a21eb52000bf0487127b4f25500cf005be6d0a287100cf074798b2cf7d400cf0bd331ea9bb2a00cb7948dce24f75900cbaf1398b64c6ee00cbcdb9f9047f9ff00c3e6d8a728f0df200c72ebd935dfb4a200c79142ec72408de00d507d5d1bc918e000d14be25ba25e2bd00d380e7caa7cdaf100cfd2b448627cb8000d1ef1c2995a41c500cf0eebf2652af6600d109a995b47bce100cbe12d006f5306c00cd7713c492dd49500c7cd8e993603dd800c596f9cac67c9b900bf07c2a3ee98923⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,89450,0xcb54405635fe79a00cb5cce2b6b6e1cf0000000000000000000c7ff4e61dc0d6b900c920aad4a18cfbd0000000000000000000c19af108a4d064200c39ce887dccd9e700d325bf3082b45a600cdd2bd3b1c60c7000d19c2e993499bf000cd3d095fabab28a00cffe6ad0cbf38dd00cb62bfc2602f1c900cf0ab2da068a16200c9369a46df5457300cb80c1ce0af639a00c5226b3effd4c1100c38b025af149afb00bb4b2ee72e316aa0000000000000000000cb55b8f268c4a3500cb5e4a78125659f0000000000000000000c900ca932ad221b00c921db42677cbaf0000000000000000000c19d45699beae1900c39e3ffdfc47df600d179c2fcc3964da00cdd4b513c9349d500d10a8331d21521d00cd3e5e7bc02cf0400cf4b49b89982cd700cb643e927a46ce200cd5c729e05d3d7500c937d2fbcb9107200c9fb1c4033355a900c5233d32367067f00c3035c610726ba400bb2ce0c25ba0b77⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,90868,0xc7c27a1cf888367000000000000000000000000000000000000c562c3f3824535b000000000000000000000000000000000000bf65bc3cd7c2aad00cf8a6ab74933af000cb375b6bed1cf4600cf10a545372b88a00c9a0cc6fb48835c00cd4cd25c0fe23e600c7cb3c53a717d5800cb5760cb77d594c00c587794ee03c92400c7e4e7adc2246dd00c13b41f68e35a7700bfeb2719b9ec45800b7672e840907e05000000000000000000000000000000000000c7c4dfa1af85e23000000000000000000000000000000000000c56425017fd1d92000000000000000000000000000000000000bf61e3ae9fb45b000cdfbc9ca75fca1a00cb393985659c8eb00cd60f35dcb934ad00c9a332f54d8ccbc00cbb061291baf84f00c7cda93e819395500c9c0cd44e6f669300c588f28d5635eff00c73f70c307cb1cd00c1398b54a97c9c500bf3931c383ff64900b742a210cf71e17⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨522,91810,0xcf22b5ee51b9c3a00c79d7347edcf18a00cd8d5059f926a2300c7110591de4558c00cbdc8836effe31000c525d74adcef5fd00c9dbfb3f700fe6600c1d7218414da7f000c7378b2d7100a5400bd2ecdb815a2a4800bf2fe17a48733bc00b3524df3496c6c8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨773,93085,0xc14858ebd59917700c152bec6ea14e3500c1599301fbf8ea500bda74afa91e055200bde9e9e9f321af600bf07efcaa631cce00b724de6f0cd927b00b92fb35ae52b32c00b98d6f838fdf54e00c94ba51880f655c00c5033fd300ac78a00c7bd9b29f33c8d400c34fbb03d1d06d800c70425b2eb1db0300c15e3a10ce38a1100c3f23e7e796520100bf13fb08aa335ed00c12e13015ddfa4b00b9c6cd5ce3514d800b933cd22dbf266f00b113b6f672ee14200c14858ebd59917700c152bec6ea14e3500c1599301fbf8ea500bda74afa91e055200bde9e9e9f321af600bf07efcaa631cce00b724de6f0cd927b00b92fb35ae52b32c00b98d6f838fdf54e00c94ba51880f655c00c5033fd300ac78a00c7bd9b29f33c8d400c34fbb03d1d06d800c70425b2eb1db0300c15e3a10ce38a1100c3f23e7e796520100bf13fb08aa335ed00c12e13015ddfa4b00b9c6cd5ce3514d800b933cd22dbf266f00b113b6f672ee142⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,93970,0xbd8e6ef1cb8a18400bd99fe39076c0c60000000000000000000bb106f6e609e92600bb379fa61af12200000000000000000000b3cb3938dc52d3400b5a6827d0641d2400c5919b73548b1b400c138b032a5a5a0a00c50b84fec7e3e5800bf91c787a07df8900c33722f5441bcf000bda20af0343240e00c12ef371a6f04ca00bb51b641080b19300bd91e5cb3477e9400b724c26f166c1f700b59e4f082e4859500ad4aae5a32190ff0000000000000000000bd8e6ef1cb8a18400bd99fe39076c0c60000000000000000000bb106f6e609e92600bb379fa61af12200000000000000000000b3cb3938dc52d3400b5a6827d0641d2400c5919b73548b1b400c138b032a5a5a0a00c50b84fec7e3e5800bf91c787a07df8900c33722f5441bcf000bda20af0343240e00c12ef371a6f04ca00bb51b641080b19300bd91e5cb3477e9400b724c26f166c1f700b59e4f082e4859500ad4aae5a32190ff⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨479,93966,0xb9f1e60243f1a45000000000000000000000000000000000000b7726468ee5ee75000000000000000000000000000000000000b18174e7e5fd11200c1e2b5c3f91abe300bd77d606ab2d60700c14227b18fa0a4c00bbe48c7c1b9634000bf792a1bf4b7e0700b9fcc48acc362eb00bd74244362f964400b79c631abdc033200b9f669f3b79a6e900b34330ffb7c415400b1f3959ddfbea1a00a96f35145c082b3000000000000000000000000000000000000b9f1e60243f1a45000000000000000000000000000000000000b7726468ee5ee75000000000000000000000000000000000000b18174e7e5fd11200c1e2b5c3f91abe300bd77d606ab2d60700c14227b18fa0a4c00bbe48c7c1b9634000bf792a1bf4b7e0700b9fcc48acc362eb00bd74244362f964400b79c631abdc033200b9f669f3b79a6e900b34330ffb7c415400b1f3959ddfbea1a00a96f35145c082b3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨578,93806,0xbf23e20148c24de00b9c6d6bd61bee4500bd860af1013b37100b9256d9f1d5768d00bbc7ec48082376e00b7329c3bb3d3a9700b9bc04fa7d0cb8400b3dde0ecfd8c65100b71d8716c17f5e600af3a51d1feebb5c00af15300d840f4a100a5658c33d96061f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨334,99545,0xb3851a40a36ad9300b391696de006f5300b3997f082c801fd00afd90b7d7e99e5800b11146a40d407e800b12637b384d23b47ca92cff5dc3619e100ab3e0a561e1fa4f00aba385663aa1a7e00bd0102d84cd3cfd00b75faf57796dc7e00bb42bd01edf623800b5a98fa06615bbf00b960230dc5cd7cc00b39f0109d51286b00b73be11e07da8f500b13381a3508ca7100b36af8789905dcb00abe1a0cd53ea80900ab64f0bcbf024a500a304f979203de85⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,100674,0xafdd9701a48566900afeb489ff06c4330000000000000000000ad33d766a28a2f700ad5f5224c01f1b80000000000000000000a5ece4511f61bd000a7bd486e2c5ff8b00b93ce957258a3b700b3ac2a986a35b3b00b78a43aff16ee3700b300fa12b227f7d00b5acd4dbad5566e00aff4d1c0c28764b00b3876dc1b9401ef00ad7c4222e93b36f00afe8b2e13c8e23900a935de0b27cff6200a7e1c68ef39cf7f009f4ff7c69a5e00c⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100890,0xad2e824121fbb9b000000000000000000000000000000000000a9a6238a176dc6d000000000000000000000000000000000000a3a1a4eae7f670300b5871674f2933c400b105f9d7832e9f000b3e66ac149b1f3500af3ae0b13726d3d00b309b96d35f1ceb00ad34fdaa3425b1300afea003076fa61c00a9d504084e8e05200ad35a0d5abcee2900a55838e96c11c3e00a5281169b70da09009b7a21b7b157a70⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨454,101128,0xb1e9b4df8f1d7f100ad44c42d4cfba4400b12fa13d769bee700ab8509365fe910400af49d569661241300a97a5efb4f307c600ad2ad7e9b9aabca00a7130e36da0c23800a966a5926ca44c600a1579c4394af3c700a150fa51ec193a600977be401754f4fc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,102204,0xa5a7bba69cdce2100a5b51f3ffa05cd500a5bdea66214bd5500a1fa09f5a69080c00a323e9fcbdb96cb00a33a135ab2f0aa17c9b44934f35e9d7a009d5195c0c7c584b009dbbf3b6bf093b500af342cc84f3c0f000a9928f68d79cec700ad79222ac8a57c800a7dad276723fb0900ab915918ceb142600a5c3e8177a21add00a95ff02922b687500a3482378359920300a58e1794dda441c009dfd0cad2e5d62e009d8da605e1e5d3b00951892332418b1e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨289,103029,0xa3058ac860ece7600a30cfed2e20e2d900000000000000000009f4c6247c75aba2009f7a9d3bc76352c0000000000000000000990ca5cb74750cc0099dda4a60c9fdba00ab7abce3a919f3c00a5e96132aa850fc00a9cca5a76c212b000a51f3b2eb2df29900a7ea5bf2b7a50e100a3122f7601c5a8a00a5b7031596e106f009f99602e399dc9a00a30e2652180e169009b4aa56d353e85b009b0e898b7a6c70b00916bdf9d95df9dc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,103052,0x9f4dc1b26e192910000000000000000000000000000000000009bcb888a031cd1c00000000000000000000000000000000000095c9cc3982bc90d00a7d44b0c0e4fa0500a32c6a47b72bbf900a71d415431587de00a161cd9e4eb4a7900a531a3c1479170e009f54d684698877d00a314e40b8a363f7009bfda23ff6ccf2f009f594b2baef76e00097741f5c8b2b7c900974f138600d6234008d9e3bfe5b910cf⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103169,0xa5268d798972905009f768c6afd61b2800a366347e13b2aef009db82aaee37c5b100a17e14faceaba31009ba4d907c90aceb009f549cfb65bbdbd00992dfd928534a26009b94392455b6e3100937a6ebb2560cf1009380ff2f4ca7358008985f7903641dbf⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103837,0x97e02fdbadcdc5f0097ee71b0bc395990097f7f567a958391009521f3ad9f51b7e00954b23cba7c3fec0095626c9a5a7344a008d6b7f590c49bd0008f8fc94cb894b67008ffd06e7961b76e00a16f1d023023870009bd19ab3bba339a009fba73c747447f7009b0e850650bf7cf009dd0f35fddb72a90097fe4269511dcc4009b93c3a123619630095710eae3b399ed0097c95be389cbd4000912127fb035999c008fa56e386bd16ab008721db90c7094be⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104088,0x952ba611c383c92009533c738b5566f200000000000000000009182a5d6b0993010091b4d3deda1c0b800000000000000000008b33d5aade5e9da008d1ed2466704c6a009dbe1f79ed8c70b00991a9e4e5479456009d0cc6df7bf8968009748dde898ef6df009b1c68198dd8a070095395a1a461da890097fbd40876a538a0091d5ae6dcd55f7b00953a77051f3bb9a008d827fda01d9367008d24c40d292bfca008381a9d42641912⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103520,0x9173a1d9b3084fa0000000000000000000000000000000000008dfe2bbc1a69d0300000000000000000000000000000000000087b17d69a548342009b09c562d7c235b009550f612bcee9d9009941f2102cb37db00938abce294da0f200975794e75344d4b00917b5694079d51c0095362a441160d8a008f1aa696ea6c5880091801e164bd6bfb00898f13b8750a3050087f9bd77c385f1c007b79954f961bf3f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103404,0x9734ae1ebbb816b0091871913618d39000957579721bde958008fc9008b1ff451900938b3a82a6e3fa3008dafe18df42043c00915aafab5ef55e7008b2b6c4fb88c55a008d84136925aca2000850e10dd2b0f3a700810a1fb56b380fa0073f9bec334c057e⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104682,0x899e3832c7eef970089b23012b98ce220089bd7e6ee7faabf008591a0a087065be0085f7a51d846dbdd008714ef6045e3367007b5f48fdd25b854007f9c773e710c6f40081198439572e83e00935efe74cc52d3c008dba67d0deea5e00091a0dab43b1c51b008bf8e0621d75bd3008fa898f2426ab150089c532976ab13cc008d59d415429d366008724cccb388ef81008944ca1430c850600814606100e503490077d3ef061230d5c00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106642,0x85ab8c3ed342baf0085bdf031e129017000000000000000000081a0ea12791015e00830380f5b28aee0000000000000000000077089a543882f78007ba95264559194d008f7929bb1bc6f6c0089d7b166046b64e008db6ff02ce2bce30089073cb8e2d7a0c008bb4a46248a22ea0085ca27027026a8e00895f4bd5fc251ac008322ff5bd0ab13e008560f1d9b8a5f32007d508be843051f10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107923,0x81bb21d249140b30000000000000000000000000000000000007dd299586c6a94e0000000000000000000000000000000000007310d9a60c82f94008b856276bb1a78b0085e483d2525fe4d0089bfe8e27d5e93000850b1e8b2e5f9de0087b827d3cf129e00081ca0b05c9e661d00855f309974a2b53007f1949cd7cf3c850081615ea15a447650077fc76665f330bc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108940,0x8787ba74628f3760081e57b2b4775bea0085bd7eb782d639600810810e5f2daf4c0083ad3333a91c3fc007db75c48120639e008147cb19174fc0a0079def7c44588739007d20c708c7849a2006f462fa6bfd8e800000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 451313816289241910921611747592027048645363803032446372617494362

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
