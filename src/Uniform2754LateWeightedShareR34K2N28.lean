import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR34K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,34⟩
def factors := Factors.ofNum 5394 10244 6095

private def p34 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d541ba9567f689600d541ba9567f68960000000000000000000d741ba9567f689600d741ba9567f68960000000000000000000d941ba9567f689600d941ba9567f689600d192293ac1f42bb00d141ba9567f689600d392293ac1f42bb00d341ba9567f689600d592293ac1f42bb00d541ba9567f689600d792293ac1f42bb00d741ba9567f689600d992293ac1f42bb00d941ba9567f689600db92293ac1f42bb00d9014856b0e6bd3⟩
private def g34 := p34.grid factors row 34 Table.last
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) (Suffix.last factors row) ck34

private def p33 : Recipe := ⟨668,65538,0xd5be66b17b648a9000000000000000000000000000000000000d7222c018e08d90000000000000000000000000000000000000d74ddebd577c1f600d903a4eedb312cd00d3f8c80acb88cba00d95a8ed66137e1000d5510155b9f7a5400d9cde1c8fb0d09500d5bed72141f6a5500db32914a5b0ad2000d723aed02cdcdeb00db8d76a254a53a800d75a1055010980500db990f53deb916200cf8676b942a132f000000000000000000000000000000000000d9153bd308971f6000000000000000000000000000000000000d9684151e49b797000000000000000000000000000000000000d99de60f9a3a63400d7623a93b6b591200d739ab81d15069200d7d8c38c9dd9eed00d7a2b838a31407100d93ae811b5667b600d915821febaed9400d9a173c2093412c00d96a250484f85b100db0cb96a331e2a800d9ad259361204df00db0113bec1dcfd200d198953b68a4add⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨947,65538,0xd97c0ea1d2ba2b300d93aa2cc8c471e100d99b95c33e2372700d951b95cd9b8d7900d9aab567b72283400d9536faf6282a3700d9963e19d3f3de800d92a972971efa4e00d92ae373f9306d300d71bcd2756769e300d3019ff08cadfc100cd7907301a34cf6⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨440,69842,0xd791e6b83466d0a00d797e82adc2328200d79bd9eb514a6d500d5bdb7b3694f01000d5e7f0ac60659b600d5ffff7a79f81b736cf0d999555298e100d1ca0d3297fb90400d33ce0e5a1ba53000dd50d9c7c4ee31000d925b941f0f7d2e00dd327d0a1d150ac00d90696f674ace7400dd00b3f9fd72a0600d79e89db390d16e00db75be6c69da9eb00d707a1d150e3bd200d9845bc4f15d2b100d372a5258bd4e9f00d18d0e058e57b9400c7ce6baa81bd1dc00d792da23164558800d798db95be01b0100d79ccd563328f5400d5bf1d185d0f2e700d5e956115425c8b00d700b26fb6dc24836cf17573b09cc0c000d1ccf71e059cdd900d33e55db588af9a00dbd6076f480d24a00d9265211a7d5b5200dbad1e6673a261b00d9072547d5adfda00db68a29a2c6406000d79f7d461aeb9ec00db07e03e79ee76300d7085483cac3d3c00d913816dee21afb00d3741a1b42a590900d1076a974a317c700c7db38811f4855f⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨663,77790,0xd5602455dcea70a00d565ef3807972b10000000000000000000d34ef0735593e6700d36ee385f1aa1810000000000000000000cb735c1e829268800cf097db22dfe40400db90e9c5f1d59d400d750550fcc863e500db456b0b4cd612100d70a97a855b3ade00d9dda13f16cf50500d569ee5f1d2146c00d92c39551fa978b00d383efbc782be5a00d7060e410faefdd00cf97c95e3d0753300cd3eb3184af828f00c3e04b47f2858a70000000000000000000d561f30006d665900d567c0b2b4f96160000000000000000000d3511b447cf313d00d3711caa9d5e17a0000000000000000000cb80bf73af9aadf00cf0cab2f1609b4500db19c7f1dc5839c00d751cf5ef6933d400d9cb711ac3dba5100d70bd28d1202fbd00d95259df18e090600d56bc1c4ac0f2d600d7aba8bf51c680500d38631f86a3451b00d5774867150078f00cf9b3d298cc659700cbc697bc0bbb7c000c3e245cda1d0c3c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨707,83367,0xd304a9bc9f42b3b000000000000000000000000000000000000cfc4c57cd23129a000000000000000000000000000000000000c9223b996e15f8800d9686a3aa08f18f00d52686016f8bb1d00d90fe73f527428a00d3b0061d114ba6300d76d733fe5b4eac00d30896682b26ce900d59cb6a54103e1e00cfecbfbe90a184700d332c7715071e2c00cb656a6be846c7300c953bb837d1b97d00bf9c4852073504f000000000000000000000000000000000000d306ce54e9730da000000000000000000000000000000000000cfc944db11ec333000000000000000000000000000000000000c92bc478cc50b3f00d7fd152bd9a561000d5289cda6465e7c00d781fe5d425b26400d3b33f8cdc9197d00d704648f4c5f43300d30abf349677d8600d527f6b1d055b8700cff1659f9952de200d1bb7eb348117b400cb6a9f791acb13d00c7ec5242790fce300bfa1a69b891189d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨779,87710,0xd57ff082922cc5000d1b64d8e596d9d900d5137eed8bf4a1000d12e8dd0d56b1df00d3597676ece252100cf52971a66f176e00d1627646a4e095a00cd0e8cb101890fc00cdb8af461c4fc5900c5c5ed2a9d72d6a00c3c015545a713a800bb06482441c0b69⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨656,91760,0xcb5e2cb761f2a3d00cb6a27f2b6b380c00cb72066b0e97f5a00c7838df493a4a0a00c7d011bd604497100c7fbaa9790d77b700bf038efb881b0ea00c17d35f3abda7e700c304dd0ac00387200d3668dbac9357fb00cf1a03b301b087100d1e5db36ca7685b00cd6f239bf1050f900d119cd9467a26df00cb7762dcf8e29ba00cf0132a88cac0b500c90baa6f32121cf00c9facf849bf449800c32fdcaa03b7a0e00bfe4b4d3a437f7600b74f6a76a66a92c00cb60dd9cfc80d1000cb6cd8d85141ade00cb74b750a92622d00c7883748f07f1e500c7d4bb11bd1f14e00c90029f5f6d8fca36bf187aa593989a700c18408f6894d0e300c308468c2ebccf000d364e1b2622521f00cf1bba114fde0c200d1e6dfa8cba24ff00cd717593adcb9b800d11c18ffcdf30de00cb7a13c29370c8c00cf069a0cc2c2b3300c90dff19607f5bc00cb0c62bf93cfd3100c333462b7270e8c00bff8b22309a70b400b75772f9257cde3⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨686,95125,0xc772d4168173d4900c77f7f3adbbfb310000000000000000000c39c4734acfc54900c3ee63c2a7d6bfd0000000000000000000bb78dab0bc89a6100bdd0b04403168a900cf9f51086d1c9b500cb41d3715b8729500cf0f1b5bd5d255200c992a3a05a7f50900cd2dd0c446fa99800c7885420fef7c1900cb0ce31aac6017900c512a641ed0642c00c722cc0ec08f9d100bf5b8bae8ef10f800bd1d14ef8d72e1500b382cae200515500000000000000000000c778cbe9bdbcba200c78586fc59b5c040000000000000000000c3a5da4a242801f00c3f85683971eab10000000000000000000bb9eb57883339b200bde1a75ac11c3ee00cf9e701bc9b9d3200cb4601494f8047e00cf10734c78c20fb00c99828ddfa8a38700cd30fb5d76ae04800c78e66bcfa148da00cb12882b940ed9700c517bdfd18e769f00c72f626fd96086700bf64abe3d1fee5500bd275b7dc98e90800b39270ec4a15885⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨687,96933,0xc38ceda151a57c1000000000000000000000000000000000000bfe34b766c8c862000000000000000000000000000000000000b924d0583cb861b00cbc16c961f1b96d00c75981147ef2c8b00cb2042b86ac78d000c5a8ce9b4f3872e00c93c16f7ff66dcb00c397cd96d8394ab00c718d91d5e5c89200c1199c3c245540700c33a249b6cd20dc00bb400444cb6223000b93aaaa31efba4800af6549f7868da05000000000000000000000000000000000000c39df59b724df87000000000000000000000000000000000000bfffe1cebfd12c9000000000000000000000000000000000000b95c105d5459a7800cf895b1a249a15e00c765a22b2ed876600cdf898cb11ea8fd00c5b8853973a6cd600cd14a7da6ef9f7700c3a8f3f71fde54a00c9eb9f0e88cdbb600c12848190a0696900c712f3aa48ee99200bb5c519c68bfe6e00bd1368f9654e1fa00afa6f03eb67597c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1684,97778,0xcb9d2b698c990a700c37faf3907294ae00cb06ab5eb512da000c1d55f40410504000c91cbf55abfbe3800bfc038944647b7600c5efa2a83c1cf2500bd2b2270e79915600c305f322b4730fd00b717b6f8868598e00b7eede48a94687000ab7770cec6e3037⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨995,120238,0xbdab441ca5b571100bdbd6094ad8778400bdc945ae504264300b96f93e77d2559d00b9b8ef19c7e5b0500b9e2bb3b0b8f29e36afdc9cebc07131900b33826a914d08bf00b3aa2d87ceedd4a00c90edf8bb43fe7800c33a318858c705b00c717d4ac0edef6d00c135717a1597ae800c3e60706242bea200bdd1604988bbd3d00c14f5a8bad67ced00b9fd4126400b90d00bd0c7891574f55000b3eff695fdab1ce00b1de2f2c9b0765100a7bae67cfd0d348⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨297,117528,0xb9a2e881a56d07800b9b3b2aca4097720000000000000000000b5818d5634a313500b5cff481aaa29470000000000000000000ad33eedcc6febd300af71dc5a07a049b00c3f1d7a8cb42b3200bf1ce0ba210007b00c306fe7cc598aae00bd1f704b9594f5000bfd6c6f74ac360300b9bf70a2d4210f600bd55d5d990bf41800b70232974c0581b00b936c6710b268b200b116adcd719495300ade6efa69a987c500a3db4f71c175c22⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨330,115830,0xb5b18e87113b54e000000000000000000000000000000000000b1bdda387164ee0000000000000000000000000000000000000a9c3d6120995ebe00bfdb323ec255d3f00bb0fb81be249cd300bdfe5627dfd6c2100b9175c8ee04139800bbd391e6ac5d4ed00b5bed381a59b0f500b95de893fc1ab6a00b304e0c660a513c00b54c90b47fac1e100abf287d49fdc94b00ab008fae5b4ab89009fa756252affaa1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨366,114975,0xbbd89eeb3ed356100b70cfcf500c215200b9ff11c2593076a00b5167d6001f9db100b7d692446f602ae00b1be13c6b6875c000b55c83218ddf22d00adec450d5b6068700b1384e6d821003000a74af70c7cf6c5200a5cf1d79831c2b2009b18481a5b973bf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨327,115635,0xad8da00bf6e3a9500ad9d68fc2e88be200ada7c6f5332f21800a9576a69a03255900a99d0692916bcde00a9c4b041acd8096369f6a0930db87f0400a31053f298d602f00a376c7ce391892d00b7de38a9e4f321c00b30d268a2830d8200b7001b17e32da8600b1131d852c8ddeb00b3cdf38e80cb13e00adaed71776cba6300b146ff1317dbf2100a9dddb6b9a4959600ad011d7a185e74600a3b57b790f10a9700a1787f85e768a2300976f5e5395429c4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨271,116551,0xa98b9b4caca2fb400a99ad2ce48104c60000000000000000000a5638de7c4aa00c00a5ad856e8d9ffef00000000000000000009d03f948ffc4ab4009f4541c40793cd000b3dbd9d0918f95c00af08d5ceb84e58400b1fa5304e5474aa00ad0d2df8d90981c00afc80de470f6b2d00a9a5747693ce20100ad49a060d8302ff00a5df02524f80b9600a922dc74bc4b7d7009fec30207cc6905009db7450f5d7adc500939f98dfbebf401⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨301,116725,0xa599271cf6be452000000000000000000000000000000000000a1983cad71e7dfa00000000000000000000000000000000000099884253c35a8ce00afda08f7b2a32a400ab05f4307622d6600adf899155d7345a00a90ad1fbe17ead600abc94432e93c02400a5a56e27fbf9cae00a94fee017af478000a1df6dfed3e2b1600a535a3556db0e45009bb8f3ab8f07f4a0099d85b01164dc01008f754c8b818726c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨337,116818,0xabde389741b5a8500a70649198dd5dfb00a9fc86350bedb9200a50adf0e38bc02500a7cb86153f0540800a1a2de933e1bf2900a54c96b1528d105009dc153934370d2d00a121d6180e1d801009722807c009a74d0095ab16e9aff870e0089eaee565d7eae2⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨297,117888,0x9d731eb5e1dcbbd009d81f12d85897e3009d8bad4683170640099382fc2c25933e009977b95fefcaa0c00999bed4cb84fd47368f451f68c2dc29e0091e18dd4a8d957b00934ab434d06a54900a7e42c1014f5d7f00a30665a84efb3c000a5fc664ceef753900a106cec901ce0bb00a3c0ce5e204a75e009d924f1ff67c2de00a13633a97b4f95d0099b2e6647c0fd79009bda7cf535f26d4009381bd6d8f32bec00915967936b58208008743ce77e934721⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨241,118922,0x996fa7f1e183a2900997de483c9b8fd90000000000000000000954259570152f19009585c2eeac678ae00000000000000000008bd60530ba8920b008f2111c343805dd00a3df90cb0d0c58b009f0118e526c3b1600a1f3f3c0ea92430009bffdce840b32ad009fb8bdd60d40ccc009987d7154e15ba5009d37680fd22cd220095b2de17e36772500990c11e1178f55f008fb3eba2e0c5cf8008d93c5e310249790083706c864ebb005⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨272,119067,0x957b1d023267cf50000000000000000000000000000000000009171fd639cf6b1e000000000000000000000000000000000000896336f899bc7da009fdb040f285304c0099fa20ce91a1ed4009def9ef3b1d76aa0097f92fa735b7cb2009bb7f00ef7965310095868fa31dd661800993c6e4e2efc8a90091b2c995bdc3efb00951d8af37c04ecf008b895484062feea0089b39b87a777673007f4dfc2c270c5f2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨305,119075,0x9bdcc2a7e6b14790095f8b0bdafb9d7e0099f15aafaca76510093f7b5520b5cd920097b8c9cfec9fcc00091839b11f5b57a3009538f9db59f2f0f008d98126629e890f00910c312c4684127008707afc4071fbbd00858cfc6d0120e160079bd5f377006baa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨260,120041,0x8d57d2ae51a6f09008d6589ef8f78829008d6e8c070cb87bc00891d987049829a00089574ca2fbbd4040089782da230e6bf5367f2b66d4e1c676c0081b7572ca0be70b00832d4bdb18fd5c10097e0e5bfe9b2cd40091f7a4a22bac0f70095eff9819616312008fef768ce8c04b90093ae264d080b23d008d74af27040c45a00912474e19e20edf00898d0ac20a9ef29008bbabe0e5e40bfc00835f408bd395e4a00814542b86bef1f200772ae578e6a0973⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨209,120940,0x8955c1b366ea205008962f0a1742255400000000000000000008528d699388cbc20085663a3959b996300000000000000000367bb4c85c1758f85007f091af59add3670093db5ae4ddce27a008ded2c321b3c9250091e76ecae0c9b53008be2f71a188ae06008fa6f0db5c5fba300896c26c087ef39f008d269c8a98c18c300858f4c2d300ecbe0087f67401596f97e007f8e9ca4e058095007d7fa26c5ab82980073559c28fd25ba4⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨241,120941,0x8561eaf5bcd7315000000000000000000000000000000000000815668f01f4b184000000000000000000000000000000000000794b3492f290f28008fd6e342fa0536e0089e619a9fd8472d008de3dd75b0d5f560087ddf64c230d6a5008ba75b79caaf8d300856c8a04641ea7600892c9f2d5f40f4100819195d72e55a0700850cc31b8147c8b007b6a18a48bdb0da00799f6d1ba98428e006f375b782efa9e2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,120831,0x8bd95a6347140dd0085e607c0169d9410089e6c92f94a46d60083de54a9d40d4020087a9aeefa38463700816b846599ad92700852aae9a149d5c5007d7b4eb5d69c0d9007ffb86624f2d9420075ecb07a64261a900756f78b880673900069a29043626cd7e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121467,0x7d48757da9d5d04007d54c61e926882f007d5cfe0674f5c6f0079162758dfcdc1a007949e304149519900796721ef8213c74006f464ffd4fc75e20071bf0625c6a6af90073269f94d52dfda0087db0e317bb3ac60081e6b58f3dc38930085e463fcd169d9e007fd97c43c9c29fe0083a074691383eb1007d626f4c2b7b27c008119660a01940400079798319be7024d007bad28890bfb731007353b9b4e73dcfc00712f3b0d8c51b2600672115f1a97f022⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,121802,0x7949ec625f5d814007956098dfe3a2be000000000000000000075263c9f181d96700755eb3e03aa902100000000000000000006bc932aaff5f1cd006f14d7847d2b1350083d1369d6018965007ddc0ef98899ab10081da0acdf968be3007bcf94045fd0bb3007f9a4d250d4b45f00795e6356b01246e007d1e19221f368d0007583d825fada5020077ef061af386088006f8ff673216f92d006d707ce04642a8f006356c33c330577e⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121192,0x75533a76700de4b000000000000000000000000000000000000714ca848e28be51000000000000000000000000000000000000691cb3593813ba8007fc53d68a279d630079d013cc590d5a1007dd08e9f31beb6d0077c77416be4b6ba007b96d68f597108f00755cfc11da7b2a1007921ec41137bc35007183f1957ca19c4007505ab0b36e0580006b5ff3f669efbf00067fe44bcc74fc8f0059114af724382ca⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,120712,0x7bb8baf5b8b50080075c3757e64edc470079c4fd0d652bc350073bc2c7bc5951b400778c79c6b30aea200715238b4f3db62e007515fb3668535f9006d5e9eb1bd5c377006fcfdb0870035930065537b2516d3770005de1ac8bd6a0b63004f932ddc97ecbbf⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121577,0x6d14a747a666f07006d244a92628d95f006d2d253faa82c1e00678db9d9d4b21c100690297ee69a513d00691ffffaecda1ef005ba752bf3624721006100f59d1d3915200615f97dc9f065540077a99f4ad2b59f50071b2a0e7fea88a40075b018e92e82ea3006fa469f950af82800736ebf63604409c006d332db761f07de006fe065a95ea198b00693293d6bb1225f006b44722b47295320061978a43a9bb5360053c1888ae681afb00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123128,0x67f7d1a271c17ce00690910d1798c1cc00000000000000000006365dfd2b5b810e0063d75af552385300000000000000000000573edd70e716dc8005d08f7f1ea5a4e600738bcdc36d1aed6006d91f66c3c9b59600718c6906b67bf22006b7f09e2a6baa7a006f4b5660227e3be006911c8343b47e99006bb1931ff1caf3300650ea3b2c51e2ab006743801c4e420f6005da452551a42fd70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124094,0x63d38cd5d74f1e60000000000000000000000000000000000005f70427f77f401e0000000000000000000000000000000000005348cdbab935560006f66d9e1a148ee400696b3176177e735006d64c43f0c78d830067578ed6c2fb744006b285cf86a24f050063e6f71d2d0e3f7006784c9af700ccb9005fd55e14789babf006330ba8c843797f00593cc3887130b230000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124777,0x6b409188cafafb0006543ab018886e6900693c9e6e9864e2c00632fca92a1582b0006703f784a3c2d95005fa612c5087510400634b8ec6ed05bbf005b6b2b2e1451430005ddfaa88d9c118e004f8913c2d56cfeb0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 250116305909435715292822037536847887996379336073420688448
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 302114341630764513630621212357100916777933347338551485163
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 359499153310022972956552832975966382499534354399999575696
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 422392674610861919982718939400039933398589625847100114708
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 490917367814117220140435685658991424877917404210172019413
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 565196207876132353750885811947585118403532103985134718305
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 645352667824025730879708693963761893022551544716344511933
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 731510705469429374653898152964314047081422687274309965383
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 823794751422275385952377319740950614442012645624342387987
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 922329698386272515580446813527470149445555362032181340421
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 1027240891717796458640579157159319060770496174847228996345
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 1138654121230013421415635206413132816479563282830608302858
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 1256695614224166390782579208670441831180609494346350315005
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 1381492029730076681830518007135215091641576042098426284845
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 1513170453938049096858745419816115729509615068588416703811
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 1651858396804516767505695610589332142121222228777383946038
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 1797683789813920863287046920209820467219448588160101092490
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 1950774984879490248165719372594606948281770515260690495073
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 2111260754365766287142120023089622197072033375091420535134
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound10
end Fast.ShareR34K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
