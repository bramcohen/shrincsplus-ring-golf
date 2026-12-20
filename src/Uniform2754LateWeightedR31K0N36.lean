import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,36,31⟩
def factors := Factors.ofNum 5217 9570 5878

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d52c8f91c6088d600d52c8f91c6088d600d52c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d72c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨474,65538,0xd5c25cacb7f836500d5c31b102c644fe0000000000000000000d722a0a9129948000d72534b517900120000000000000000000d73eb10a4c2c33d00d75280dfc8f276e00d90676afb50688700d3fe3afc7f13f3f00d95e5189449b54b00d554a473acfc65000d9d2e5f738dfa6d00d5c39cc6099a73000db35f69eafce39000d726d78cad2dd5300db9256f5ad3a5e400d75ea0e0f50c07100dba121a26ac3da900d102d90dce2e12d0000000000000000000d904c10db0fa60000d9053042b8932450000000000000000000d950591cab6891f00d9535c2ff5f50ba0000000000000000000d96ff3f8db3989700d98718f4314ce6300d74e841ca73755000d72797b85c2451800d7be737b95713ad00d78a96fa5f92f1c00d929611787acb3600d9057c067af12b900d98a4c941f4ccab00d955457bef2dbc300d9fc47ff7e354f700d99543178fe183200d9ea9cb450f52e700d1fd670bbf46ba8⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨609,65538,0xd719892231838fe000000000000000000000000000000000000d5ec27ba14ee8c9000000000000000000000000000000000000d39fb1edc9b320400db1bb9978a139f100d704ab20765ecb000db33377c695d16200d718452cd06b68500db3ea53f92accfa00d71a75a3cd3251300db2ff4d044be72700d5f4792bb3f6a1500d9c70c81ff7d08300d3f21fdf4ab39e300d5181a9199aa86100cbf55b716c293c5000000000000000000000000000000000000d945fb0432c85f8000000000000000000000000000000000000d91ca86e84a702e000000000000000000000000000000000000d5dcfe4cb018f2400d96e063968a891b00d92e0806cc19cdd00d98ce8df8ad7f8100d944a98ff8c961d00d99c6253438188000d9470f4e5bb736400d98a76609c2ced500d9218440ea9333300d926f466942ea9700d71ea4ee506e4ac00d357ea7ad08b3da00cf18d9f55cdf8bc⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨487,69640,0xd97079ac49075b000d91ecfecbc2a72300d951f49da50ae7600d901c6b0924b92200d91e4dfd4f7e24c00d79af619e5b148300d7a9412aaff249100d709ee697b5117c00d5c76461309509f00d35be8951e40a9200cf4f30eb8dc284900c96eee29cbf8cbf⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨344,77563,0xd55d389d9ef027f00d5647e07c1bbb6100d569448dddb066000d33e0790f185ac800d363a246d7023aa00d3790f71ee76d0146cb729db11cdcd9a00cf1ecc8e1a39c5d00cf8a7f2095350bf00db91f2020d73f0d00d7518ac4a47caa500db470e94e52bb3b00d70c23cef93d14800d9e07de17ab7bc200d56c8573948114400d92ccc1ab12581700d386a822dc68fdb00d7039aafe661f9d00cfcc688c02a36e300cdcdb5bc7972fa800c55615e6809150b00d55df0fcdf26db400d565366701f269600d569fced1de719500d33eec06a8301e500d36486bc8dacac600d379f3e7a52142046cb7c8feb117c2ae00cf204a5676aced600cf8bfce8f1a833900db07dd1955950f100d752230de7b8f9900d9af4e42a867f6700d70ca06e233f2ae00d93e05bcd8a5cf900d56d3dd2d4b7c7900d790a7ba8007e1b00d3878c9893136f800d55cacf5ec1881900cfcde6545f1695c00cd28865af72ec1c00c55b48080a9e69d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨571,83164,0xd309118b0999f1000d30e7e49f165bb30000000000000000000cfc2cfc961fe65100cff564a6a92eca10000000000000000000c9187a970e6991a00cb5eebeb4f15b1e00d96ed5d4099cabd00d52c0a10eefcef000d915cb62dda58d200d3ba2d71db93f8600d7787cbefb1b85e00d3124004d6520a200d5b2575c89b06e100d10b6f2baf6ff9b00d35a720bcf6fa7300cd073fcae90631e00c9f3337c7f5dd9c00c17d6de438232ec0000000000000000000d30a2d1fda122d000d30f9c007f33f020000000000000000000cfc511f61fc926600cff7b9243add5060000000000000000000c91d3abbd56627300cb616f8343c4c3200d7e3f8ee5819b8300d52d2773eec9ce300d77049bc8ab534700d3bbdf9eb4c931e00d5f4e4b2ba8e2bd00d3135f2f332927d00d52298cc440a06000d10c9f3a269aa9a00d1d2b83e84c40cc00cd08a592fa719de00c9524d50e1fcfb500c17cb5fcc4cc334⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨610,86769,0xcf710fe2ab96f47000000000000000000000000000000000000cd303747acce8b5000000000000000000000000000000000000c5c82ea5d477a5600d71cdd40c78210400d1ca4f3217589c100d59cb09f382545d00d1422be66c4639200d5092383587b3a500cf7764a44ad75ee00d31e919a0ac059e00cd4dd72d3ff731b00cf9c2700109231600c7ec3c37b712a5600c718cbff4476f8c00bd68ed58a176695000000000000000000000000000000000000cf73571d0e76dc3000000000000000000000000000000000000cd3247ec7026953000000000000000000000000000000000000c5ce1d1bd62193d00d578f2a3298f5e100d1ccf04fcf9789d00d5127ad88b2f0de00d1440ff811ba3bc00d361fe1d027cdd400cf79b12f38fd69000d181077c337002300cd4ffd1a216177e00cf173123e8afbf000c7efce2749ae2cf00c58015023343c4300bd60fbc4cd905a7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨662,89629,0xd307a536e77259400cf3e2132e60046300d17276a53d8f01600cdada16abbe244700cfc6a61ea69279400cbd5d6d382b2b1400cdcb2ce6fd3536600c972ba78c6b190500cb20859f3b9419f00c3674e7d945c35100c177e788262704c00b906e0ba7c5ff1b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨543,92616,0xc7ec709b3c6315f00c7fd10ccc62465200c903fe12b201b7300c51c0e95d277f8c00c5507af33cbb94200c56e59b0e3ce5c746bbdb6c8f328d38f00bf3b2fd3062bbb800bfaa69a7d581dff00cffe15ecd0421c500cb8fa94728e0cc600cf56e22ecf1713e00cb02410ae92872800cd8bf9c8497c8ef00c907b64c5fcdb1400cb6c37b04d6947600c5814e09db9d2dc00c77dc310b77855700bfee7be09879ec700bdd839b2b9b865100b554dba4645b73f00c7f0b0af5d96d5300c900a87073ac12400c9061e1cc29b96e00c51fc0bc473c89c00c5542d19b18025200c5720bd75892ed646bbffdc6d7fa84a900bf413ed452b51a500bfb078a9220b3ee00cfe427f11468e3a00cb9273c659bd4c700cf479f64dd97df400cb041c40647308c00cd7c7fe13420f1300c909d656706790e00cb62193d19950cf00c58500305061bec00c77e9b745d8683200bff48ae1e5034b600bdd2d522b24cb0200b55dc5d115c9700⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨541,95084,0xc50eae0bf9e54b400c5178b825ba32fb0000000000000000000c14109ec3e292f400c17ac832d917ef00000000000000000000b96e6f2f95d5dbb00bb90bcd054c06c800cd283fda8b047ba00c7cb333d38746ee00cb83db63756ddf000c720921499948a000c9b3eed5d8dec2500c51db9519b57f1300c78dd2e4f1d4d1000c1a158568d7064b00c3ca9c14ccd9e3600bd24d2c694e0df900bb283487233922f00b197843df81b3dc0000000000000000000c5194cc499639ba00c52236cfaef579e0000000000000000000c15325662f5818a00c18d2f873d3d4530000000000000000046b9d0928f540bfec00bbb4afa6a9c319400cfee350583892a900c7d9fa56dca879600cf4383964d8accf00c72a332ca83e70f00cd6b9d4ecf0c8e100c5286d312ce031200cb4bd3d086d68b100c1b3efcd31f5e0f00c77e8780397e1df00bd375e622d882f500bdee2220b03280e00b1d714488d919f2⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1205,96204,0xc12f5effbffa558000000000000000000000000000000000000bd8a5d288d21198000000000000000000000000000000000000b7233afa901d34d00c948d854951729a00c3fb384d2cc519e00c7aa33d52c044a500c33bcae7f9a88ac00c5dbfe19672962b00c137283f13b479c00c3b477b01105d1400bdc4272401d9b5d00c1033892f65dcf300b91d9887e66dada00b74498af6ed883100ad8fdbfa5429498000000000000000000000000000000000000c146586a452a812000000000000000000000000000000000000bdb422505c78922000000000000000000000000000000000000b78bd669067718600cd124ab14cfb7a000c50d197d01f297600cb637f8be6def4300c350486d26f37f000c98d074a20543d400c14e517e43e9d1400c76c0f7513b2e2400bdef0e93b3f015700c3b06f90aa1dde700b94f1f62d1b90de00bb0ebf7b146d08100af1aee0ac241d1e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1352,96625,0xc92bc0a93aadee300c12f83446ebb4e500c782ba37acd6d9f00bf7aea4ae836bd700c5acf5f02ec33dc00bd77c38835d9cf700c382d1fa95bf9a800bb0e07ec0b09b8200bfb3bded7bd98c600b53fb5fde70aa7e00b7084a65858dc5700ab0e36c5198e682⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨783,115645,0xbb6218aea0db09c00bb6fd56b051eaa200bb78db1c0ee392000b7591cd9c6ed81b00b7970eae6d4531500b7ba5a41c5a305046af2bc988075881100b165d96a343650800b1e3e76bc4484da00c580cb08c0f9c2b00bfcba8a96fc159a00c39ee5c0fc2c1a000bddaabaa0875db700c17d84eaab3ca1700bb7f00afde8f8f300bf1ccb1ef5dd6f400b7d0bfe8bfbbac100bb07208b8466a7100b3188677756556800b1400bdadfe197b00a74914e94bb7f69⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,113110,0xb778c99a417e7bd00b786377126a387d0000000000000000000b38b1ac360e44a800b3d0181903f1d150000000000000000000ab953ac38c2ba2e00adb853aadd9cb5500c17de274bdf4d9d00bbc417756bb02de00bfa509aa86f040600b9de446fa9ea00000bd8f0d3274fe3d200b78f9883d96dd2000bb38eceb51e21b100b3fe2483a72b5dc00b7423423231431000af45012ddb576f700ad58a4b8104162700a368ecce6719e47⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,111484,0xb3a4e94098bcf8a000000000000000000000000000000000000afe56aaa4dce1e9000000000000000000000000000000000000a932a61620d37aa00bd8c0ca33cb469400b7d481f774fa2dc00bbbbb68641e0fb700b5f8b3b6a9604de00b9adc6d77b8857d00b3b02e968733c6500b75965893bf2f0700b1158621cb6b20200b36bb437fed84c500ab32863338c7e4300a979c5092418992009f5293a11ca175c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,110806,0xb9ab3616527ef5b00b3f6d4afec1cbc300b7e103686ad1f7300b3100ff8d2fc32f00b5d27deef0bda7a00afd06442ca4398300b370ccc15d4fea800ad197943a7c45fe00af6a5d9088bf20100a5cd87cbc4b5e7200a56a3f78b76ee24009b0c88ee3e4febb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,111659,0xabbe20788ffafd900abce8f50f82298300abd95a4081b6b2a00a7a8ea5a2451c2100a7f8850ac3baffd00a912f04551893d1469f28e6870042e9100a18d6bdb0df472f00a30e254a56c689d00b5d228bb8b19ca200b10f2d48703634300b50365c3e72d40d00af21138088eb4a500b1ebb067665766700abe0b49f1eb4b9f00af736383c8cae2000a921546431a349d00ab4601bf6daae5900a339dd4ef76e2ab00a14c39b8805600f0097584d0e738eea4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,112731,0xa7d9be77cd1ac1300a7ea546511bc1060000000000000000000a3d8cee2120545900a517fce81dfded000000000000000000009bbd24a457b8928009def5e0dbd7ee0700b1f19882b35bc1b00ad1e1ddedd11b0200b11292e257e212a00ab2eaa18400156e00af034613cbd98e200a7f5e791e4177aa00ab8e9c5589602fa00a5351a7583535ac00a784ccc31e4e564009f6dbdab2f29e9d009d8d486c09858e8009393144063c6690⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨290,113003,0xa504bede6cc073c000000000000000000000000000000000000a11ec119a8cc132000000000000000000000000000000000000995adc8d15924f800af092fd1d6e1d5c00a92eaf4330ee99e00ad2481ada1d69e300a74089fd186a00300ab15896d5ccebd800a50bc590a8ab50100a7b0a247916c20200a14a1268dbbf78e00a3b3b434171de33009b5c4dc05f53cfc0099c0d76a648e3f8008f83d7941493642⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨312,113156,0xab1dcdb3bde9a4900a543c973fc8d47300a93ab87c07c671700a3564255a94c49900a72979bce5966fd00a11bdf7fc620d8a00a3c85ac41aa135f009d4bd11af3ba680009fb22ad6e4b60d80097092b9e0c7ce4a0095b64d37e55393f008b3a005691b3e8f⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,114200,0x9d0e9b8d16832e8009d18a71be76cd79009d1f4008df76f740097f7ac68c3a7a4d00992ac1f86ba8c200099457e1c540e0a9468f6748eed188f540091d21aa2929380e00933b232c06af70700a734d446f9184f400a159f42e1c0193200a54fe5f36e48956009f68285e218f3ae00a33691e0ebeaece009d23beb03b00860009fc93f0c9b8437a00995675281a32d4c009b88a40123ad6fd00936d5fd36717cd700919ce9b8bad04f90087a6b9895f3b005⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨221,115124,0x991f3929c6a0161009929502cfb9490f0000000000000000000951a291199d1c8300954da66d2bb73e500000000000000000008d131a02e316a69008f27ad57207e3f100a34664665599e4f009d6a103eba3f78900a160bf783f8f629009b76fca7baed4d5009f46180fbd8a0e70099305b081b4b703009beb4e3868255170095700b0ebac039a0097d7ae6de354f0f008fb03979a3bd4a0008df9599b3dbce860083f77fe07e1da81⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨243,115132,0x953d35451f70ab200000000000000000000000000000000000091590bccb706a2200000000000000000000000000000000000089b0b655a90ac3b009f59bcf156b506000997d7ba2874aa64009d766f5647dab1000978cb006f9e141b009b5d03dc7080ee6009545bdcbfcaf0dc00990bbe3380401f900918c5e12115da8a00950ae316fab8f01008ba4b226cacf5d6008b20412f093c380007fecacaeaf5e856⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115025,0x9b73c2581e10ddf009597f9a32b484ac009992ed4b7bb15d50093a89756dfd3ad50097774cdbb1a88aa00915b705fdfce5fc00951c7b216ed85d5008d934e37a5aace500910db875d9858ad00874c3a8a1281d7c008711ba84a4e3aff007b833ccfe646a4e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115606,0x8d4837a3c7cb419008d53fcd4313ace3008d5bd7ae07adfdc0089311710b09a5f600896818a2daad61e008987313d3ca5e2e007f39e9f51ecbaec00830de52fe8378c900836dcc64e8c573b009787ee99c2fbcb50091ac82c60ba49f40095a4961c68aba2f008fb8290d04bb29c0093804da822e318a008d610b540982c96009117f8876609ff800899abc17581ae00008bdd93963318f3b0083aa9fe2685b52500812042125b3b3210071f3a16a3545524⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116208,0x894a687523b26e90089564e3f3fa497d000000000000000000085385d179d1c5fa0085751d37c8c78d5000000000000000000079efca38af301d9007f102d9fdc7d3f9009388c28b761ade2008dabe7dfcabbf620091a3892d87e0a8d008bb5dbe64160b00008f7efe6f935058e00895e7fa2ffb6b9a008d1b998ecd6a3c100859d0da2fd12e000089056860d439438007fb082e59d90c1e00779d5baddaf805000699f1886a0c2333⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116266,0x8553894e9a9cbf20000000000000000000000000000000000008154c9d1ed9fb2e00000000000000000000000000000000000075ea3ff780be1af008f873886ef4c0cf0089aa1e58e21c11d008da1ea58b76498a0087b44c8763a36ae008b7e08c5817b28400855d367c355c4df00891b38c6a96adc2008190118bb08ac58008502bda8b07fa1b007b3cccd4bc45b7d006db3917826495d900000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116643,0x8b83f39940eaa630085a5f89e660008000899c1d511f646210083acbfa899807f7008773506fa3b1cf500814ebef8a42237600850801252783a57007d563d2dcef6368007fa2aba30d6507600731ce13a426926b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118556,0x7d0424489938bee007d139e7027847de007d1c61d2a5cda1a00774945a72177d010077bde0a87fbdbca0077f748de2973490006960026600b2aaf006dae745f5c05676006f26a3f2b71c17f008775c95548e7cb0008193b86c0baa63f008583dfa5b2af7d9007f8df994c1488fd00834ca204f58dac6007d225a6b7109de8007fa9e073c4a0d7a00790dc69ccef4ff80079d4f0e6d255461006f5596c5dffe0b60000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121426,0x77b26cec7a8047f0077cbc10b7b0398e000000000000000000071e82fe2d6f0be400735deed1630de670000000000000000000650925fc4110ebe0069bbdf0e812a987008351011e81b12ad007d6836c9be3902b0081545bfd53b9598007b5831931b90d33007f1946d9c4413610077dc857eb48917f007b5bba74352a42100739f12349921a7b007599aace0db003a006b603c615d227870000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123885,0x73688d0b030d0090000000000000000000000000000000000006dafffe6abe9214000000000000000000000000000000000000611169a86dc5ac5007f1f08ed3e9faac0079301954bb4c3fc007d1bb880bf016e800771bae58ff2e1990079c85b01a41fe1900737a574e43cfbeb0077134a89563a695006f318fbfae7f12d0071584cf3de3311400670951a8e72c9970000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125939,0x79d3c0077bfa0bd0073ebef10ccfe2970077c5def4da123fc0071c13035423727b0075633a0dd13d145006f1f7fab3b987d900719adb9982c16ee00698762d19dfba35006bf4bd6d00c402e005d46dbcfa905c420000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 19836225724464699927179860787856723240947256140710331790910573

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
