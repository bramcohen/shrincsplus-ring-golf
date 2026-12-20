import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N67

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,67,31⟩
def factors := Factors.ofNum 4263 5128 4421

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3421b108878dfe00d3421b108878dfe00d3421b108878dfe00d5421b108878dfe00d5421b108878dfe00d5421b108878dfe00d7421b108878dfe00d7421b108878dfe00d7421b108878dfe00cf92a1d4aa9717e00cf421b108878dfe00d192a1d4aa9717e00d1421b108878dfe00d392a1d4aa9717e00d3421b108878dfe00d592a1d4aa9717e00d5421b108878dfe00d792a1d4aa9717e00d7421b108878dfe00d992a1d4aa9717e00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨46,65538,0xd5d41a287ed326e00d5d4d88bf33f4070000000000000000000d72f00f57610e1000d73195017b079a20000000000000000000d7517e1721eb81a00d7654dec9eb1c4c00d9109f04b92015900d508ec3c5cb796c00d96be4928ef375200d561c2f7dd7c9d300d9e53d8e6d82ba400d5d55a41d07563900db42bc06f75ec3100d73337d910a56e400dba5a51ec56a9db00d7716dedcacb54e00dbc43ef9d400d0400d30b844990ebf6e0000000000000000000d7203ad131ee03700d720b1fef38eae80000000000000000000d774dbbccb8b76c00d7781615d7c25980000000000000000000d79dbdabc2f4f6400d7b68b5e89ab2d400d5745ec40a4a44b00d546730019929c500d5f0fe4e03ab83100d5b3d180ad86c6700d74b38beb18194200d72103310b47d2000d7b8017bfe4c72600d77a2274be9271900d91d8a926f4c15a00d7c5b97001612e400d91ede8ee6ce89f00d31f5c66b830195⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨59,65538,0xd737f893197fbb9000000000000000000000000000000000000d718c3f490b3322000000000000000000000000000000000000d51aff66408635300db34c2f16c7c57a00d71bdf698000e0500db4ff0d28b95d3f00d732e8e0bc9d5b300db5fb0287a0a5d500d738ee065241ef400db563f3fd5d718f00d71d14f9035579d00db1049b640ee95300d545fc05cd0548000d7447ec77a33ced00cf8b69d5d99124d000000000000000000000000000000000000d780240685bd291000000000000000000000000000000000000d75944a8362123f000000000000000000000000000000000000d5585e7acecf29500d7aaca60ce2f6ab00d75dd0f45340d0a00d7d0f914e39589600d77a1f0cd9afcef00d7e780bd64a785500d7815751464c4ac00d7db8146c5dd40e00d75eac1647a54eb00d7799340cd5071100d58e2fc08e3440500d3ac7c3519a30f700cfd65080047f1cd⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨167,68808,0xd7c7b841fdc960500d763422aa334d4500d7a8e32a562c52300d7458333f9fc20a00d7720dce18f4bde00d70ceda6389d99c00d7214badc58fb9c00d5776ff5fb989ba00d55e04056c3132b00d33ab6c78ef4bcf00d11f837924fe09900cba1d9941a43de5⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨347,75731,0xd508062001a910800d50cc8368d28d5200d50fe837ef2860100d3123806f61aca200d32cc3710412c4000d33be360355f02c00cd052339592627800cf3610b8f535eaa00cf977cbd5649a1800db116e55208b5fa00d5cf1d756c6eeef00d9ca59dc128a28900d57c7fb635d5c8f00d9605589c93cde500d5120941bea272600d7daf2b8b5d855500d3457c5dd38879800d5da3bee2b65c2800cfd31c3cd57f72100cfc6383169ae1d600c72fdbd3f65539b00d5062c0099a2bac00d50aee1725227f600d50e0e1887220a400d30fc1d61b2e97100d32a4d40292690f00d3396d2f5a72cfc00cbf6e43c07c88aa00cf31382b4a94f9900cf92a42faba8b0700d780170e616fb8200d5cc36eed64769800d7431f6e014981e00d57a151b317ca6a00d5f233632f0d49100d5102f22569c1cb00d551449219ce56a00d343062cf89c46800d351d428bf7d34b00cfce43af2ade81100cd2e39b9a61ee7800c71ed291c6e8291⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨507,80667,0xd1cc20d958cdc2400d1d40c8d77e1e700000000000000000000cfba8c1390d528c00cfe23d1928a707a0000000000000000000c9a89c8ea25191e00cba5354df5452f600d91a11759ece6fb00d3d2b58e8fef87500d7baeb571b113d400d36613f9b1ec74d00d73be2dd041af6300d1d98669cb3c54f00d587d41c26f30a600cffc65f5ee3b81900d35f4604b6c38bf00cd26c9e241936eb00cbac1b5f1a17c0700c37cf84872d00300000000000000000000d1c4c2ac873595900d1cca369da2df730000000000000000000cfb0e367732d67100cfd861e73b360270000000000000000000c984258f8554bd400cb917bb1d9bb65a00d58df347be9105900d3cc8208d7bc62900d539bfca118710900d36112e05a1f30700d3c0d1ca2b7d42b00d1d215cdecf824000d317a3bcb48ae0800cff26ab4ab84a8100cff7596ac19963400cd1c7826b4eb6f600c9289029b36ebc700c338389738ebb49⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨484,84206,0xcf686eae73c1547000000000000000000000000000000000000cd4a36ee03ce2f9000000000000000000000000000000000000c7728701d0780c900d5f0973557d83b400d1943f5d6b590a000d574ae73386010600d12785dfec505f100d3f688a424864b800cf6da15518eddcd00d321ed1c536ac5f00cd63b83f0db417000cfd010a998046ab00c9431fd4541269000c90c46af16ee40600bf91fed5fc6a84b000000000000000000000000000000000000cf5deab0b6a5c0f000000000000000000000000000000000000cd3cd741a7566dc000000000000000000000000000000000000c74536c915abc2b00d35f5517d4e8f3e00d18b19cf84b39df00d308e5f37e6d1cd00d1203dd14a0b0c200d1665db656e041400cf630c4e2a73c2200cf9fc535282786900cd56078a4789fbb00cd4ea98e42dedbc00c929e838e304c0200c57622ce4ecd26900bf3e76f67b351a5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨420,87285,0xd1142b2f3315cc600cf2d860e4bb9ade00cf90fb7836a18ae00cda4c8469d5106700cf01b27b826c75000cbe42b8c6f9f14600cd162f5d79bcb8b00c99f8c3a8a26a1200c98c258eb4ec15500c507eb262b61e8000c1b83c4db5a820d00bb1458339a12079⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨285,90355,0xc91ade68d3d467c00c9236f6ac39e24500c9290fb8c0bc75700c57057a480d0a1800c5ab1a77d03235b00c5cc95aa2b66c8584bdbddeca05314b800bffbad87245ae1e00c14f896a4906d2700d1083491e880f1c00cba218dab67716700cf6d8777cbda6cd00cb1713db0c0d7ac00cdb831cc911b73400c92ce4fdd960c7d00cbafc961d5a2b6700c5e1d4a388a6be100c904de713f0d55200c181895b1534dcb00bfeae5a3b797c9300b7a1a373432697000c91b91d9eb9daad00c92422dbdb6767600c929c329d885b8800c571a378a975de700c5ac664bf8d772900c5cde17e540c05584bdc5bd43c5bcbb100bffe49cef2357f000c150d78e2ff421100cf51ec1e5c469aa00cba2f9c6c74bb9a00cdd65f35566bd9b00cb17abe8fea34cd00cd1ca9e91c3deda00c92d986ef12a0ad00cb1a072c906cf1600c5e32077b14bfb100c75c64e420f124100c182d77efc222b400bf44a5e42356d8400b7a5abd0e96c3ba⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨379,92655,0xc55ab0397070d9c00c5647f68f9dc6ff0000000000000000000c1d7f3f1145d47400c30e572e8c364580000000000000000000bb87d2bc679bd4100bd66a25c20304f800cd52aab5758ca8f00c9093c2500d83cc00cbc939a5a95774c00c7594ebd34a506a00cb0d170266408a300c56b52fdbc2ee3700c9075863deeb75a00c3253939bd8e42300c55a00cb3200fcd00bdf2a9b4d3c487f00bd6524a07ea4ecd00b523f73ed71b1a00000000000000000000c563b778613d8c300c56d8ace35619f80000000000000000000c1e804849e18e8d00c3166cc57be8c460000000000000000000bb9ff3d5a4a8e6000bd7817068d8d9e700cf7d54b6d19ba1500c90f529784cbdfb00cf01699463f65c900c7614a57fc454ae00cd2efd2873a22b900c5746136b32ecf200cb28854673c09f100c32d5741794d83300c7859764cb0d9cd00bf022eae257bbc200bf92227db69933a00b51e86099a9babd⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨802,93501,0xc1b1bf47d5ac76b000000000000000000000000000000000000bf4101b6eff8e55000000000000000000000000000000000000b9526b4ab328a2c00c9a144bf7bf187300c545901b742fc6800c917a93f71d251500c3a550422e3fd7a00c7484930a5a512800c1bb1b1ca02172500c54386faa9baeed00bf65aee9f95612d00c1b24547090cf9400bb177921ada855100b9c1f85dda8065b00b134fffcc613ede000000000000000000000000000000000000c1c951485776e16000000000000000000000000000000000000bf582cc3e1ef86f000000000000000000000000000000000000b987dc178fd078d00cbd5d5a89b4eb4800c55472612b3b4ab00cb3ae451afe910200c3b96b9a5b8b4b600c971a46906831e000c1d2d32cf03f49e00c76c48bbbd9cbb500bf7d4c1fdca63f300c3e8fa813bf0dbe00bb365f37c6cd54600bbfaa7e7ad4712800b19396939ae38ad⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨888,93723,0xc91eaec190adbd400c1aa3d48f2b427600c77f52d366f9d1800c1147159e35021400c5c009fbc03ad5100bf2417ebdde43ac00c3b3eae6efd2d3f00bbd2d7c2858a58800c1187b000531dac00b756ba754949d2900b9143d3f40e2d8e00adbde6ff0ec889f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨534,98854,0xbb7ea56f79c5caa00bb8a4c7b88920b700bb91f3a99df032800b7ea7a085bae46b00b918fdf1052be2c00b92d5d2743492f200b16b5371f21891b00b369b07dab775c200b3d81be86cb509e00c3e7229c7e6733700bf4e386ce03b15f00c334b7b3a5e3d3e00bd98e861b2b14e000c1561f8378da70600bb972a70546753b00bf3b8191a32c2ee00b93a4a8a31e36cf00bb8237a0b014a5c00b50dd7e6b45210300b3adba180f8bc7f00ab4cf579502ce4e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨326,99776,0xb7eb47644743ece00b7f892a63398a020000000000000000000b54da03219599ea00b57923119e448500000000000000000000af2089652545d1500b100d666f29bc8900c1396ce05f0021500bba6ed4a310880100bf8a56cdaa67c8b00bb0141c9a5365ce00bdb4d8ddf3ef73900b900e99caa7bea000bb9a6209bc832e100b5960ed709ae53f00b90d6eee21f710000b16138649762e0200b12070558d562ca00a79f21d4e13908c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨380,99895,0xb54410cc675ad1a000000000000000000000000000000000000b1d70b9ce172e9f000000000000000000000000000000000000abeecd58792613700bd93af95bf8fbfc00b90e16861e553d700bbfc16b9d4b4fcf00b7492471edc90c900bb1a9192c948dd600b54a937bbbd172e00b90b1d3465a3dd100b303a0dfaad09fa00b55e7663f5e60f100ad919b2935e90f700ad6ba1e6080bf0e00a3d996ca47a4f00⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨458,100220,0xbb077e453aca52d00b55ce6940cb9bf100b94a3193c9e355100b3a700e5760243000b76c2e14fb1dc6c00b1a38f5940e09b100b550cd33d5a80d300af3a40c72cf812b00b1a0adc25df368d00a99bc384746d75f00a9a57f212d2b2e0009fe70d8ed813867⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨324,101460,0xade5451f267e9ff00adf41dd82698f1700adfdde0cde8d62100ab296751a0271cc00ab55d746a88cedc00ab6f292425a19a184a38f595a6db8d2b00a59b303ab3a6fb800a70d538e3390e2e00b758198394a7ca500b1c05f2985bbba600b5a8b4b7f32cc9700b10b0af3b672e4900b3c9abfd3a4c78f00af0241596d7f0f000b19840e8317f69500ab7f3a4ce8492d700addabb12c84bb0200a73454bdb51894f00a5f3c6df006a13e009d699d9de3069ec⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨295,102466,0xab333ac6ad3449500ab3bac2324329bb0000000000000000000a78fa1420862e8c00a7c51dae6a235780000000000000000000a14f5d25fa85b9b00a3279092ec7563300b3b4c5825a35a9300af1933a08cb992000b30b5833c350c9a00ad4c96d0d63e3cb00b11f618bbe494a300ab418c7bf5c7f3300af04c11ced14ece00a7e8af509acef1e00ab47dfa924842f900a3963a87d04bc4f00a35a696c88ad8ad0099dc14bc1ae50c6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨352,102639,0xa7911498fbf388a000000000000000000000000000000000000a5196940fb9cf410000000000000000000000000000000000009f23c15c309a13600b115cfae5a3b36300ab62efa8fb1c56100af541e7ae77cfd500a9a4726179b463d00ad6f418ba8266b000a7994650fd8f3c300ab5055ed204b7de00a536c6c8dd265d700a7aae7d63819e26009fd3a6ece14e924009fba7ff233d55c6009717099c4ccbb42⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨417,102864,0xad66b8d1f1e00cd00a7c60af73b0c2df00abb5ee383b4287c00a70c0bd296ec79700a9d6354aaa2a27300a502abbbabe5f4f00a7a76a99f2610d800a17968f38f633c400a3fff47f5ca8d3e009bebf671246c811009d07271f325f07600932a5369d0487b1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨282,103902,0xa12ce014dc9c16400a1360756388cc1300a13c0a51e2a7d9b009d6bfd3c7736a27009da15b793a45f55009dbfc407ade9ccc8495f78f05e4f1b3c0097f844d4cb5c52c009948479a5caa0cf00a9d20051cea390300a522caac7c3af6300a918f0bdbf50e4800a35266420aed67c00a727f20178bcf4500a14022d1979510500a502b0eb11217b5009dd30fd493cc5c000a1297c28896690c009976e1988b587ff0099464913fdf162a008fcd7acb7c6b639⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,104637,0x9d8166eae185ffb009d8bda04f42500e000000000000000000099f1bce2e465e78009b1942813f0e9f0000000000000000000093af29ef27f2ee50095735b4443f580700a727f6a44badfe600a16dcc5f898440c00a56311619045999009fa828be197f1ae00a376a54f7a60fc9009d931fcaab1da7d00a14eb9e56f3cdaa009b2ecab360b4be1009da1b598c8cf4410095f8cc8d961fb4d0095cd671b53c583f008d36cc92a34d7e2⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨319,104556,0x99fe5b0f9b14ef100000000000000000000000000000000000097645b6cf9a8f60000000000000000000000000000000000000917d5e7d9e17abe00a37afcc8f000c2d009dd1960ed6fb02300a1c7e0c77a0769c009d0f180cff71ba8009fe4a23da11c40b009b044a12fe3916c009db66dce16550ac00978845dc20b15bc009b15115aa181c9d00932ae1ee264e5a600932e29f723a492c00897481ef8aa05e5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104587,0x9fee48b964216a4009b2d3fa417e8b16009f2903e3827d50a00995e632f1fe16ef009d3aafb9ce9038500974e62cfce6d6b9009b18b94465f262c0093e6470e80a7dca0097539377d4a0246008f44c4e7386787b008f6ce2f812767d000857ba8b158b2eff⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105172,0x937c08fc9ab424f0093875cf913543ba00938eec47285ff15008fc6f05bc34784a009104a177146b74f00911760a248d77c40087b94cfbc62a9aa008b2971b02a6eacd008b8731a5e209be9009d35a610df1e79d009777f6440038f19009b704ce9ce530b90095afb068c5ab22a00997f43fc4a3d388009393ede5c5e70aa00974b375d95eb2ef00912328ad9c08a14009377a318f11bbeb008bc2a7831f99ca9008b0f24d145c9227007decfc8de3afb77⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105776,0x8fbadaaf4cababe008fc7bd46a4a5b0800000000000000000008d0d32e8df9603d008d3524d3800c9140000000000000000000838ebe1b84ba9e100873ac43e5aa94aa0099692a559a2e22c0093b4ef8e626a7ab0097ab47f8b21f11a0091f349e9b0b60400095bb2fe36f36ae6008fd0930f2cd618500938216b230945cc008d4f4f01cbc01a0008fc4d858de087480087dd96069e9ab8a0083640aea180d8fe0077521acaebb5262⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106084,0x8d015975429bfe7000000000000000000000000000000000000893f2e35f27dfa10000000000000000000000000000000000007f9331f3965efc40095a06f49d3b2ae5008ff725ba3a57c4c0093eab34e4f555b2008f1e2c112a8ba230091f957b350b30fc008d07380329ad5dc008fb0871312876d40089693795898ceb6008bdd4fe6874e319008370d079662b026007b46b7f5def037e00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107109,0x91d6aba444b3d69008d1b3301de4ed4400911186653345d78008b3c9fcbde69e2c008f120c3bcf9197c00891780097ca01f3008bb9284be3a5f84008551754b3f03fe8008798831e68a3f65007bd4960c71f96780000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109735,0x83daaba6fb9f5300083f4842603e4b6500850193370e2e818007f5db37e6ff6112007fd0ad8142809a2008104a435d0512d300732180962be9ab2007762048f74dc9310077e4a41544b7c32008df8cf2f69db9ca00892ca78f6c43e47008d1c0345f2bce23008742f3fcd91c7ab008b0bd0c48dac7fb0085068f890382d1700877f8215b00f53f008116858a96e159a0081f75d1466408b3007918eea8406a5ae0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,113207,0x7fa5dad9ecbc112007fbc0dcef785f3a00000000000000000007b1d51f0a8ff587007b87c619208eb4100000000000000000006db4217c0c771b500736d0d57121eac30089eed9bf9af316b008522d1201f5949900890cdb3880709c400832c401534c32a20085e41fa2f59d11c007fcac51b54fb2e000834c196b955c288007bc953059c974a7007dd69fca9851f2a007521b045c3acdb30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,115937,0x7b744799d15fe550000000000000000000000000000000000007711cfcbb9b606800000000000000000000000000000000000069c1b975de6fa380085c358df8791b3a00810683e021188670083de65ae2588bde007f07ccfaa46e0280081a2660a28a321a007b849a4bb06e3bb007f18e4f55977ec900776dff0e50399bb0079a4da2186c9224006fb469529a038e90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117893,0x818827d58884071007bc4d482ce75b3f007f982b48320179d0079bddb457c1d7bb007d5c2b64aafbdd000773ce447a800a0e0079c22ac3d6239f200730443478720bb20075400eac235756d00670cd1503ce7ee20000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1931490660018043964126579260353741088758022836406646867881261319

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N67
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
