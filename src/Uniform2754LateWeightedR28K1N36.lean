import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,36,28⟩
def factors := Factors.ofNum 5217 9570 5878

private def p28 : Recipe := ⟨0,65537,0xd177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨414,65538,0xd7b50da3e45b03b00d7b661fb3d429e300d7b74181fd2b70700d7ea8c0813686ba00d7f52c1b34425e500d7fb39f7bd4d5d000d72a6d411a76e3000d78023906499e8a00d7aea8c704d02fc00db1f195cf85461300d71502b1bfba92900db71214d81cbf3800d762d762362245b00dbcfaad5d89384200d7b7d9cb770c46b00dd172d3cbedb52700d7ff11744946fd500dd2e1e65625e00600d7cb2150abe14c800dba6754b2a3144200d1057067c61a8b700d7b65911d0622e000d7b7ad692949c8900d7b88cefe9329ac00d7ec24df9281a8000d7f6c4f2b35b9aa00d7fcd2cf3c6699600d72c3ec449b285500d781f51393d58b000d7b07a4a340bd2200d96e8336205a79100d715c5add8539fb00d9d79e4242a9aa000d763d8d1b21803100db287e0da9c1c7800d7b92539631371000db6554ca735791300d9005525e4301cd00db809299af4066e00d7ccf2d3db1ceed00d9f209b902de6b200d1133dbb6f60278⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨565,65538,0xd7ad05a093d960a00d7afacec528c1f80000000000000000000d74a8ac3e33064700d756255772094270000000000000000000d343389c238aef000d3efb0efc5c487e00dbf5f4eb299273600d7c666c0a6c3f0200dd01ea05e9ec1c900d7ce3938f66af1700dbf5efcb4dddbea00d7b17d25d7a3b2200dbbad8aa75ca7d700d75d9b48d941d8900db2c866d77eff5b00d5364bdb574509300d52ab4d8e8ae2e100cd0f7b77f445ce80000000000000000000d7afce5e0a47dbc00d7b277944c8ac190000000000000000000d74ce1c904a28f400d758848e4e88ce80000000000000000000d347251b514e72e00d3f42cd1b39a55200db44c41ac339c2a00d7c916b347d570b00db4e6eec15fbb3500d7d10f4d1d4cea300db4626ba1aa0dec00d7b4491c00b2f3100db20aa941ab025e00d75fffb2daca14200d9878e8556430df00d538b5acb947d1e00d372b4f4c6ef46f00cbbc18fec61c7e3⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨338,71889,0xd5e999d674344d3000000000000000000000000000000000000d522ad929ae196e000000000000000000000000000000000000cfdf31f0d997b0e00dbafc4fe35e988f00d774f5079d8dea400db7d8c1da19f0a200d7437b409ad835a00db35c5449569a2b00d5ed81ef8d5201a00d9b5c3dbb616bfc00d52f4059f8f1b2d00d7b9fcf837cae3500d16f5c0a6d279e000d13e79886adc15b00c7906b2a8fe0f29000000000000000000000000000000000000d5edaee3c511d94000000000000000000000000000000000000d52456083a2c74a000000000000000000000000000000000000cfd308f69b9934700db19f7db8c5011000d7784c6978bbe4200d9f41fa047c4f7100d7465960951295c00d99761caab85cee00d5f19cfb9f307c400d92142098ba705e00d530fafd50a221f00d724c6a79669bc600d169f71ea4373ff00cf93270536ebd8d00c76a213048c9a8e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨443,79197,0xd93d951f883b15d00d59622051a4a2e000d7fca2d937e94b000d53b3e19ece383f00d76e3a5e69450fa00d39f10332a6955d00d5c092759f0ad4200d1a45ab5db4e4a100d37217defab6df700cd5606b112ebe5900cb5df14855454df00c3347d593400f29⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨480,84886,0xd10faf2e7513d1600d117072ced2facc00d11bd9e6dbfe76300cd89d931b7af5f400cdc54a047446bb500cde7285b0c190be46c591dce0d08ab3800c9205d11b6d185d00c98a3d7b7318aa900d7a37a228b1f0a100d3545f6859a278700d735be9abec5c7000d1e738491101da700d59332511ad003600d11f231cd047f1f00d3b0ae9af17251700cdfca63dccb7f0300d125c459f7444c000c9cb099bcbc48ca00c7bc0fe59bcc5c600bf53f771972131200d110424e810143d00d1179a4cf91d1f200d11c6d06e7ebe8b00cd8b0b95c6dc58900cdc67c688373b4b00cde85abf1b4605346c59aedfc5c7a7c000c921d2aa451586100c98bb314015caae00d7151bf1693e62000d354f8c86989ce300d59b7e80eff485100d1e81a5b45f529000d50d12a28c543d500d11fb63cdc3564600d323465948b2cfb00cdfdd8a1dbe4e9800cf9268da72b23d500c9cc7f345a088ce00c72ab0cc9d3695f00bf58072b1d88ee7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨573,88948,0xcd5d023e98cc92800cd6617ce9ee343d0000000000000000000c9f6dd5a70b357100cb1f0ba93a1648b0000000000000000000c32de365ea2763400c566783867bc39700d52dff1238e52da00cfe116f979dcbca00d3a946c627a5bbb00cf4799ed711820d00d306f06c0d21a8100cd6c67aea9b0b4500d10f4cdca315c3500cb36bbcf55d97ce00cd76d58b7e1412d00c70a24b717173ae00c502dad8d08820f00bb7c5d7173b18f80000000000000000000cd5e747d94bdd6c00cd678d749545f0a0000000000000000000c9f9616b0346e4400cb2059f9a4344db0000000000000000000c332a039a7f1fde00c568c7230dca39200d39050f809945f900cfe2dc89de4b8de00d31b7e3e80ec4b400cf48d790dd3cd3a00d160011cef3145100cd6ddfa604585e000cf6dc7df4ef1ddb00cb3811eae6a1db200cbfeb906262622d00c70b6f62f732a9300c361204a99e050c00bb7c22e32c994f6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨615,91198,0xc9b6523a337f213000000000000000000000000000000000000c7464a777a3724f000000000000000000000000000000000000bfe681e227867e500d18bd4cbea5185b00cd381b563aaaf1200d10fe677813f4e900cb9e6388cca7b3a00cf476f7bd65d1db00c9bf6dadfea674400cd48f396cb9c07b00c76ca689a2d443100c9b4df932d9937a00c1f9daa99f012e600c12170eb9bffe4a00b76f9770c8b5bf3000000000000000000000000000000000000c9b8f19e472b29b000000000000000000000000000000000000c7486ddfec16286000000000000000000000000000000000000bfec595c748d25700d106d084218538500cd39dcb964a07c000cf6b295e3d371eb00cba0c252c7c7e4a00cdb70b9df860c1b00c9c214415ac464a00cbbc1056903048b00c76ee32569cb65400c929d8fb86a5e0c00c1fd273b21c45f600bf8d882153d577000b7674abe5411ec3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨663,92740,0xcd46fbd67ac55a100c98413f43259a3300cbbb841a3eb792600c7f87ee972e70f200cb04f25b631f9af00c706ada2bed40ea00c7f84a0ba8a691d00c3888b20f04df4000c5313e6363346b600bd7d4105991398f00bb87b7f8f2d7af800b312dac607a4001⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨482,94638,0xc309c842d9bb4fd00c31313d1b023a3400c3192ea50b1655f00bf2d57037b8fd0c00bf64d9156d1a80900bf8479c9ab458b246b703948aa73c0c500b94e184f50c455a00b9c41d65b38ffe500cb25301f517e56f00c5c7571fc46398600c98186eb66a16e000c51f63ec9ea31ab00c7b2205a0e6650e00c31d576327598a900c5860694d7ec24e00bf988baa747cd2f00c194e26be7bae8100bb062c07745f92e00b900acef86432bf00af6e4fb136097da00c30ebb9942f177f00c31807281959cb600c31e21fb744c7e100bf35bfd6e5db72e00bf6d41e8d76622a00bf8ce29d15912d246b72e68f1b649c8000b95be658104af2a00b9d1eb6e73169b600cd64f707218882c00c5ce2b24c58f6ec00cbd563f4bb84ab600c523d3634d015e300cb0847e1d2b419400c3224ab9908fb2b00c7dade2358a453300bfa0f47ddec874f00c3ecf56cc0b360600bb0d130bd422e1700bb38828de0c7e8900af8d26464ec475a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨830,96246,0xbf20f027b04c68600bf2aa15b12a5ad00000000000000000000bb54af01c0ed98600bb91dec8adebe8d0000000000000000000b382640f8ee307e00b5a92c0da7e4d9900c746977dd83ded900c1f7a7a4748f3ad00c5a677136061dfb00c13895220c585cf00c3d4d7ff478be6300bf3163a1ec3b42400c1a79bcae37429d00bbbabb3be99fa4000bde67d05adbd47800b736a7d062d624f00b53068dfa9920bf00abb13d58aabf5e70000000000000000000bf2c98db4607d4800bf36675d45a1ce90000000000000000000bb68efa81473b4000bba6cc06d58596e0000000000000000000b3f69119170846900b5d5665e11db64b00c98da2920837e6500c303e2c98b2486500c9012e8d33b495000c1432c77419994700c71d6a5dcfb612400bf3d3d9b9a508e500c501e0bf4ae73f600bbd015ff8a5a1b600c128282becfc32000b74e1211d332d4e00b772a0afd0c500d00ad0e0d0c49d4270⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨935,96789,0xbb42a029dca5636000000000000000000000000000000000000b7a28906d30f4fe000000000000000000000000000000000000b134007299a1b9000c362e25ada1653900bf10fe125a3ecbe00c1c947a5a09ec5c00bd51ee885f87a1e00bffbc5946ceb06c00bb4b0729994ffb200bdcfc2204b0f8a500b7dfcbba3fc3e9800bb130c64559302500b32f13cbfbdaf2800b158cff6d61d47200a7a81c4db32925d000000000000000000000000000000000000bb583a774c8335c000000000000000000000000000000000000b7c9e552a1ab24a000000000000000000000000000000000000b197117c3df457400c5b014f7fd670ef00bf1f621dc7ec39e00c5166035bbffa7c00bd651fc31efb55800c3351d0f932e33800bb60dc216dfa1f000c11a51d558b1bde00b90455d933c966200bd4ee12668f06ce00b35e444021b09a800b3a3d1b3d7d0c5900a91e0b55228fd62⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1114,96890,0xc1d39170c58072000bb3e9d3dff81a3200c12cd921da9dbb900b98c7ec23be9d9000bf4ce85b8eecd2500b78755554f4f73900bd2bc3acd97ef6700b51724bcb7bc4fe00b9517c5f3b0db4300af3ffb430395b7300af997317361021b00a5066f3442d3ffd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨640,115967,0xb56e2d218a4501300b57c7b94a5be9e400b585e0f90ad477c00b15fe00733f97ff00b19fe900b2722e200b1c4657ef99e89f46a91ff4cdb7d1ff600ab63122de74073300abe13b7f3a2586e00bf9316816fb326b00b9e03b1925de39200bdb133b191e865700b7ee1562d4a977500bb8c7a529cc2e9300b58c47c019e5b7f00b925b98b802f39500b1db8ca35a0ab1800b50ab44d679cc8d00ad1738dcb25e57400ab3593936bcdd9800a13f79cbea13b03⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨294,113378,0xb181c848663f01a00b18fb53919ff0360000000000000000000ad8edc5b63d9b1b00add5c97648fb20a0000000000000000000a58ef17acbbc73f00a7b5f03a9ee9c4b00bb8aceb1e4d0d0100b5d3d59328cc7ac00b9b2097d5027f7300b3ed35d737d792200b7996d86cea36fe00b1996f544fe989800b53ea775caeb59300af02920b66d69e800b14395e0539318000a9439bd48c183bc00a754a46f850021b009d66d45bcbea372⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨317,111745,0xadab4c086f9b076000000000000000000000000000000000000a9e791aaebab253000000000000000000000000000000000000a33076ad8e67ecc00b7959662e44f17000b1e03ab491608e500b5c51f1556613af00b101cbc1a020af600b3b4f2b9f2ac1f100adb6e82313321fc00b15cf5b19e1317100ab17640fd1b242200ad6c1c8bfd1771800a5318fa5f6bb20f00a379bb8f416f934009952f22b07be675⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,111025,0xb3b19c8792fdec500adfef2b8eb55dde00b1e71c47592f5d900ad13b745f420ac200afd6d0138ea005e00a9d48c7aa77658600ad729da9721178100a71a3e81f8e202100a96a5f4cb047434009fcc7260a73949f009f6c32534a28a3b00950ec593ddca989⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨305,111797,0xa5c06f0ea270ae200a5d1038f9d3b81b00a5dbe73acdd820500a1aa49c5d556b5a00a1fa1c3ee05f22400a313cbc3c4d005246992d967e2429c1a009b8f3fc9cea2ebd009d0ee4517af4c9f00afd5e0e43f2fc9000ab11c82dcadbaac00af051cf5878569e00a92361cc951dcc800abedf39d0fd709e00a5e35273213798c00a9743b817e10e5600a32239f84d26a2c00a54624406d5465f009d3a820ec4bfc6b009b51ad02f4cc0eb0091618cb3eab8439⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨260,112762,0xa1db9788e7d8e1e00a1ec497c341aa5900000000000000000009ddadc8e3158b36009f19246f7387421000000000000000000095c6821bb723d940097f46a01efa8c2700abf302bba2c33ac00a71f96b0ae4b3c100ab134721753f2e900a53019ec2eeb43600a903cdfcfe6232200a1f7f062190e88c00a58f48b8452656c009f3657c15dbe25800a185a6badbfe5fc0099703f4dd0bd3f300979688a9be71e78008d9f6e382634e8e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨282,112935,0x9f05bad493f00a30000000000000000000000000000000000009b20732227fb75300000000000000000000000000000000000093628b09718f48b00a9091091ed06eac00a32f6d345ab517600a72490db75a67ba00a14187f8748245100a515c8792c7886c009f0ccad1ba4868300a1b18080e05b1c3009b4be94920693e5009db5b122bfa5c71009560ca91d87f8cc0093cb13624d5684100898f8af3e973c18⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113005,0xa51d1737a28e2d3009f44116323f571300a33a60f1fb13134009d570e6698919da00a129a263daac71b009b1d0be6650efc5009dc9a709528b9d900974e4c959e616030099b55368ab447c500910e72941e6b0f4008fac26b598d199000853054e38cbd8ff⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113721,0x9712f376c8a1aab00971c9b8cc64ae000097230d4bb6648a300930753951098de1009334ebc4ba86e9000934eb24be95673100898c014a6eeb76e008bfda50034fda4d008d4ce42d028453a00a130c3e7212cd98009b5986cd64a2c2b009f4ce8619a7453200996944658ae4ce1009d35b2d07800d0d00972751cf22d2d130099cb7221c25b84800935ee5268d845d40095914669a346bc8008d7e67ffa41f677008b84168d6575aea0081ac4b87a3421d0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114103,0x931cc12bd58fcb2009326a47cb5048ad00000000000000000008f1aa4073080312008f4dcaf0b1476a0000000000000000000085a6d54971f309b00891ed9941b4178e009d37b624044ab40009760560b9905c75009b5370c8c1a36c800956facf9826868900993c89b3cc6b42300932d72be3d6be7e0095e0d079c115f54008f6f66029ebe7930091cfce559b5847d0089a7ba17304f68e0087279ecdafa6fe90077bb4a4800d2cd4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113868,0x8f2994e3d95e0100000000000000000000000000000000000008b3cfc1d530257700000000000000000000000000000000000081b95cba3dac5b900993907e9a4ed6c4009361b35a143a723009755e3f8076b28f009172b1bc1bd1f52009540d4cb54edcdd008f31c625336409c0091ec7eeced83b3d008b6fd6f3aba4d68008dde4d1d3fc7a8000855400ce0075c88007d6826f23ee0874006f8ead17bb2e028⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113878,0x953b1c90d0b0027008f6406290c0aafe00935779f698bb51d008d73d6f0cbe71e600913f7366e92cb39008b2d7b17282b741008ddab8dfa6a1fc400874a034a01b233f008999d0339f1b6b4007f016064ec36f75007393d4531a1904900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115342,0x85eabb0e35831d60087034df21fb297500870b32654a8906c00815fc5d3974b5dd0081d0366f8a048f3008303c8d1ba0f23a00753e067367ee679007984e5a4b71393c007b0a31e13e957ee009136fce947e965d008b5d71632cf88df008f4c8d6e86f4b76008963eeeb52e782b008d289ca75f7c0480087109316d75f88c008993643d23899ea00831545292de8d41008507ee851868a50007b349c5dea7acc00000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117622,0x81b2a94fa0966520081ca0d13b868a1800000000000000000007d287ab6b6164f4007d91671d4c30e8500000000000000000006fdf19a1c5e5a5000759104bb4a0059f008d2239a5e396ee60087435bf71496dce008b2fadda19572ef0085415e1764a3b13008907723855b50980081d98bcfe10713e00855fbbbefd78739007dd206283902a2d007ff86e3a42b7a0200773e3ad5bd2d52f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119331,0x7d8438a30da498100000000000000000000000000000000000079238e8d2196b900000000000000000000000000000000000006bee0877fe7542100890344de2da8cfd00831f0d20502f62900870b53befa59f58008118d5497acba470083c870cacdd9056007d953ec01c1c13900812e5cf1d3ec7f400797f38f2469c7b3007bcb6ed47027f350071df688c3c58f740000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120569,0x83c1f31e3f3af9a007defe78fcaf321f0081ca9db4eed1776007bded13b8dca0ff007f80deb8b8854ec007950712fa922282007bee4c7248d8b8a007518d6a92ea52e0007761be3e85dcf800069274d77687b7460000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 115694580884952071263084765591199680801989106733532226800221173

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
