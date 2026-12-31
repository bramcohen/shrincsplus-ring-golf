import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR32K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,32⟩
def factors := Factors.ofNum 5394 10245 6096

private def p32 : Recipe := ⟨0,65537,0xd1923347955714b00d141c29faaac10900d3923347955714b00d341c29faaac10900d5923347955714b00d541c29faaac10900d7923347955714b00d741c29faaac10900d9923347955714b00d941c29faaac10900db923347955714b00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last factors row) ck32

private def p31 : Recipe := ⟨594,65538,0xd7ca0696cf593e400d7cb72ef80c7f4100d7cc623a570dd6000d7fd7279e26d17000d9046933ebb9a6700d907a6caab0c60300d725459f46cd43100d781079643e91fd00d7b2d4cab9a7a4f00db2eec8bc00930100d7242e31f7c0d3a00db84b04ced97a2c00d7756c537bceea500dbe68f399da864500d7cd0541934f2ee00dd23216e06108a900d909b5381141f1400dd36a596a14e67e00d7d14f69526c85700db9e9732cba6fe900cf966bc4ef1002900d7cb9304a89ce8900d7ccff5d5a0b9e600d7cdeea8305180500d7ff5cbd2c432e600d9055e5590a4b2100d9089bec4ff76bd00d72770f856a310400d78332ef53beecf00d7b50023c97d72100d99e06e5cfeae9000d72513fff8872e900db09dad129eea4300d7769e55abe3ca300db4d26fb5934be100d7ce91af6c92d9400db8f10f5ac0ce9100d90aaa59b62cfcf00dba782d6b93ff0700d7d37ac2624252a00db0527d6baa60e200cfb6685bae03c6b⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨752,65538,0xd7b333ccdedb66000d7b5fc6cbac4e360000000000000000000d749f85cc07b15500d75613e8c1dbbdb0000000000000000000d320802a5978e5d00d3d1107590ed46000dd0238859c4998400d7d2fea52da689700dd082d513f0988500d7d8b7f6e40d5f300dbfed0d8a11124c00d7b7e374d9eb72100dbbe1a445f3ef0600d75ddd733613f3000db28407a0a06f6500d528eafb5262e5a00d3bf9f3bb37590f00cb69e79f8345a100000000000000000000d7b69437d7ea9e800d7b95f226a678920000000000000000000d74cfc929ec3d1200d75921f21ed45b40000000000000000000d3278cd6e4de24300d3d8c830991764000db65ca76b8e13b200d7d626b6760aed700db6ed55b085b09200d7dc15c99fdc02a00db637a939c0575f00d7bb47ba42d6bf000db377870f9da2d300d760f1b8d13791900d99d867dea446ce00d52cfb30e8bcd3100d328f1843785e2e00cb390ea7ff975f3⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨383,72247,0xd5dea27d0cda7d9000000000000000000000000000000000000d514fec9ee01e61000000000000000000000000000000000000cf891667b910d1500dbaf14b6ebd438900d773b84e13ae38c00db7a91f950c217500d7402ac739dd35800db307538bcb0bdf00d5e29dab74f87cb00d9a77f9fb4dd1b400d521bc2401d272e00d79c8301d1a0bb100d14357b2121b7bb00cfaa1d813a7720f00c5f3afa4c93a747000000000000000000000000000000000000d5e487833a6c582000000000000000000000000000000000000d51891c845486c5000000000000000000000000000000000000cf8aa3771f57b6a00db2d7a881b9b93700d777d8f48a6183f00db09bc89590bdf800d743e2106cf7ca600d9ace71270b80c900d5e889f55f70c1f00d92bd85a69face900d525664dd03139700d72500838fbfe9900d14528d2e88297100cf21c412f33ce4400c5dca5ac101ec12⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨520,79706,0xd948f89638f86de00d589c23e21304db00d9051ceaa93dca200d52ef1bfc6ff87700d772d5c946ddb8a00d388b10a901e3a000d5bbb834fe5983900d181b880e46c6ea00d35b64695252c0d00cd151dfce2570ea00c9d85b87107c45300c1738f1c24af940⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨593,85617,0xcfea19180c99d8b00cff7fe6ba06e87300d1008f62a6345ad00cd4fb130ce9356c00cd863c46ef4e17d00cda55040d4b35de36c511071aeedfcc200c7bd4622a68eace00c9346ba9905f0b100d789d066aad491800d33e7d45626389400d71fbd851ee503000d1c262a698fbf8400d57065eb3d16ba200d103ab4157eb6d300d380540da4fd18200cdb908d496cbf8400cfe827e8c27c3c800c968ebbaa496c4a00c71540c9135e71200bd9dc91f17e24e000cfeb537f9679f0d00cff938d32a4e9f300d1012c966b2466f00cd50f0bd29c810700cd877bd34a82d1800cda68fcd2fe817a36c519cca2da0a49b00c7c01073fbaadaf00c935d0d23aed22100d716ad226cd85c000d33f22b77724e1d00d599940ec4819dc00d1c3563aa0ffe7700d50781b92f385c200d10448751cdb79200d3158bc8215155800cdba4860f200b1e00cf6805063edd2c500c96a50e34f24dba00c59180cf96bb08b00bda195f88b6b44e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨676,89938,0xcd2b4a13a9c6ea300cd339b4d6bb382a0000000000000000000c995a8dc2f8806400c9d4f4e9f45cc940000000000000000000c18a8c63583e7bd00c508be266f54b3200d51024c382199cf00cfaf9d294feee7f00d37a21e11902f1400cf21690a225c16200d1ca21d8969cea800cd3963b7adf2f6100cfca11678396ea300c9ff1f27145c4da00cd2ad9bc871676a00c5937fdb9cad52300c33e0c71a73627900b9cadc99a1473370000000000000000000cd2cd3c339ba76d00cd35289f9e014f40000000000000000000c998655bb9f179a00c9d7cb07ca2818f0000000000000000000c195c211a34405600c50b7890111f56800d3827ee7db85ee200cfb17b7691b400a00d30e249e9c195b700cf22b8d312df70a00d148c2b61f7742200cd3af383e92c11400cf4b4b0f8c9314500cb0102c3495d64c00cbb5d3491257e9c00c5967d991f0e29e00c1d0a1a0db240a400b9cdfcf2495de58⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨718,92364,0xc966326a901de30000000000000000000000000000000000000c5f8e421667223c000000000000000000000000000000000000bf35a11c90bdd4a00d154acd8440027100cd0b3a8d4421cde00cfcd14db71fbfb800cb5cd2d6b65438d00cf0fac4defce98100c96e375830df32000cd08a627030719300c71d7c787f90ee300c94e13e5bceeb8300c168d261e89f7c000bf59fa824a0f5fb00b598deeefc83994000000000000000000000000000000000000c969053bffb8e86000000000000000000000000000000000000c5fdc35b1667203000000000000000000000000000000000000bf3e12b0627125d00cfe4bcc6426cc0900cd0d0f6e932380e00cf4a0a30152bc2100cb5f5262b56895a00cd868c5effc672400c97111cf256257f00cb7f394c58ce57d00c720071917f659a00c7e96d32bed74ee00c16d7cf72a978c100bdfc3981f504fb500b59dc1c84ee6f50⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨781,93962,0xcd1f96d1fe0b87300c93d7c974e1815700cb804f6b7c995a400c795d75e03fd9dd00c9ba928df45293d00c59b15fc3d13e8900c79e9f36562a2de00c324ae5b366936f00c3db13f82a848c300bbe17acdfc7fabd00b9d34a693e821fe00b10fff6de63b070⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨587,95884,0xc18a2a3ded1247b00c198b63307ee5a800c1a243fcf25a80a00bda1a75bb42876d00bdf46d768958c1400bf11cba5d85cb6836b51cb41444a905f00b794ec59ed9d32800b914fbfe5844afe00c9cc62cac6c49dd00c5638eb8819d14000c92a122d8491f7d00c3b8f7645206a6200c748004e7b1be7d00c1a8c6499d4c17400c51c441f55c7ed500bf20c2755d284f400c10fc918a10fae800b94297c6e0705f500b707994eb620b8100ad62e8e5e4a742800c1903c4fa31efa700c19ec844bdfb0d500c1a8560ea86733600bdab9e9f86052ca00bdfe64ba5b3576f00bf16c747c14b11736b549eb3e203843600b7a345b03d9d45a00b91c28a98044b9600cd1e6474a425cf300c567d62d3021df100cb72d79da16f9ab00c3be7d31a6f378d00c9981461a42a37b00c1aed85b5358ca100c761aac0fc393cb00bf25be174616aa200c35223b1246202900b949c472087068e00b947f43c6d97b4e00ad748f526a76363⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨823,97606,0xbd9608b507f344700bda4b2cdf9cb1190000000000000000000b9ba343841ff46400bb0973b1b5c1be90000000000000000000b1974297e7c1f1400b3ee3ba98e4839700c5e8db602621ebd00c176b8109dc66cc00c536f326dcc13a200bfc83a1fc51709c00c3506fd4f57e0e100bdaeeed000a141500c12455cbeea79a300bb271c90b63beb400bd370aa50c3745600b5715d57354d85900b32ceb93f8f58ec00a99ad2a14b987e50000000000000000000bda388833a2f70d00bdb2568c3b6dc0b0000000000000000000b9d06dd2b9df58c00bb14f6c391a9e3b0000000000000000036b3123c3f862d99500b50c96cb295236100c9301a778fb899d00c1806c01a0b039d00c782dd83d9a666b00bfd4d1f76dabe1800c5a29322736d54a00bdbcab0a32be65d00c36bb4be386b85600bb32e087db4b33a00bf82fabe57b2c3e00b58830881602dc800b5766317993d82200a9ef6ce3443dcce⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨958,98299,0xb9ad4c8138be1b1000000000000000000000000000000000000b7026d874cdef11000000000000000000000000000000000000af3ae6c69d0b16500c1f89b7ae00501c00bd81a033575fd7200c13f33613c3adee00bbd35f30c38078d00bf58de203b55bc700b9b9856e2123d2600bd2e9f68fb9f1d200b72d845a8b3f45b00b94f78ca160563c00b15495856884c9a00af4855e67760f2000a57bdd4b427dd4c000000000000000000000000000000000000b9c4d082250261c000000000000000000000000000000000000b716adeda65773d000000000000000000000000000000000000afa54dc901134af00c539e6b82fdb1d500bd921b5db72976500c38d216c796f3e000bbe8f681d5ee7ba00c1ad105b19d22ae00b9d14e27d2994f900bf7881541d0d75b00b7429ee6b34e54500bba15fc76c65b4b00b180d5fe1286d9600b1987edf3b861d200a5eccf5c3a51542⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1200,98499,0xc141a3fc5e8b59f00b9a40ab6885743e00bf9604adf3c063600b7febe256c0be9200bdb4c9d3625c1f800b5e492c5d4b36f800bb79b78889d747800b34296b8cdb186f00b78d82eeab0aec000ad3ef55d011ee1400ad76f64fafc9cd400a19bca6dd09dd6d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨709,121179,0xb3d1764a745c3f500b3e50acb383efd400b3f1e6dcc7991b700af9353165fe826200afe26eb3fdc900300b107c0e611f7eab36a5f4251cc9a7ab600a95cbf9dd6a93be00a9dec5f05ea8ab600bf304cf039a3ed700b95a2c3cdf060a800bd37fd0ce0a7c1e00b7527d586db016e00bb0d451e63992c500b3faa9ba095635500b772ba4bcbba60100b1160e0be493f9d00b32d1d1d56d0e2b00ab172cb8fec023200a900e98366b6461009de834eab7e9577⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,118163,0xafcc137852044b800afde4f35de076de0000000000000000000abac33f091e0adf00ad00a77d40366a70000000000000000000a34e5803af3d17e00a59cc6baae9ee5e00bb15be82278a15400b53a2e8c746bffa00b9240fa9eb18cc600b33bb25b9dea49c00b704b374f8117ed00afeb0f41c57de2c00b37b1f97836316600ad1d1b38f76571200af5c865691eab1700a7389c7584dd14d00a510554b733ea53009b0a84b09ccf371⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨322,116252,0xabe06aa4db18366000000000000000000000000000000000000a7f2159892957170000000000000000000000000000000000009ff0131da12c4e800b70a692aff2ee5600b12d6978b29771200b51d42871d26a2d00af352aa5828fc4000b305173ff44ede500abeee87915489ef00af877461107ef5300a9227c25eee39b500ab76226a384b03000a316548905dd0ba00a121a1430cfde840095d9819b1b46b39⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨357,115314,0xb30aebc2546f50f00ad2cba34ea5b7dd00b11feab5a8032da00ab36bacd496213600af08ceb47f4c23b00a7f1d5aa1f3d75100ab884a324761ed000a5136fad22082b700a75f6119d4b0c4c009d6d166a11f2674009d0520076ec4c860091364352f7b6a67⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨317,116004,0xa3bdf184198122b00a3cf8f50d04bc5700a3db21391d863f5009f7f80409bfb53a009fcd65d4b0c5229009ff9c845293902c3695932b7162694d600992d50bb3ea736400999e54af009489e00af0ffc2f0b9aa1c00a92f1002540669800ad2274f4754ec2700a734f4c79900dbe00ab055cc601c025900a3e303269adc33c00a7711cc4e2a38ec00a10af93bbda7a4400a3204acef8e5d8a0099e37f4774b413c0097a65801aa6e132008d96c6a78e445ea⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨260,117014,0x9fbc253b8e353d7009fcd2da5b6be8cb00000000000000000009b8c9ec4432b5e2009bdf5422a5f8f000000000000000000000932255a788ed76c009568b6c5e96679f00ab0ff0589b9543900a52b9c34a51bf9900a92035c75a74e5500a32f5734416042d00a70293bb14c279d009fd913e55996dc400a3740857dbd18cd009d0b5569c7b5041009f46008da4eabaf009710837e13d888f0093ed08a5300c0310089cddc710ce4bc3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨288,117277,0x9bcb58b75806dd200000000000000000000000000000000000097c777f1e2266eb0000000000000000000000000000000000008fb6f5924b2ada900a70f80769f0432900a128fe10b3283f700a51fa188e2490ad009f2d0ef783104e900a3035e433bfd0bf009bd91c35bf7571f009f7b0327598c49f00990b835f000af58009b5b3d59a13321b0091ea0a8e9b3d40100910a101aa5f90630085a1d3038a5ae4e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨319,117411,0xa3120cea54386d5009d29964c3cf6ee000a121f1c7961a662009b2d404e8bba73d009f04aa41426de780097d667b94d0abd6009b7760d0581cf460093f61bd9a8a1ed9009745c4863fe9c0e008d46076f16d11d4008be4f7d0d82b87b00811668674c50dee⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨269,118470,0x93a19276467d29f0093b237c86a9da940093bd267f1cff38b008f5ebfa28be7246008fa5bff7f495f0f008fce349872cebac368573d28535046d1008910023731791b6008974eee99f94a1f009f157e1c5d4eb0c009929e7b168dc377009d21fac0371e874009728f32f569603c0099fd9fabf0e53c30093c4993dcceb5ed00975ed9da0033f23008fe7e08a21b8c8500930c37ea6cfeb9f0089b2b32fa97106700878edbd66bf7783007d77596bc8a1ca1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨217,119441,0x8f9ee62d473b32f008faee7d792beeb800000000000000000008b6c19366d6cae1008bb794d4e07a78e0000000000000000036830f209948436fb008548aafc970b69c009b12daeba7533ab009524281f38e1e4800991d5aacecbc789009321aa5460c80230095f546ac3825934008fba16eb7af20880093613f97168f7c5008bea150b45c0f29008f3048b7758e0d60085edd09a565bf1f0083d6f9ec485e6890079add0d4292e520⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨247,119502,0x8bad64bf815ba6400000000000000000000000000000000000087a3d6c8daf233b0000000000000000000000000000000000007f9bad926c30ca00097107f0a4669266009120164648de54000951b5b57286c60b008f1ea296f9c69870091f5ac8d9107969008bba49e8a5c5176008f68478bf4d08cb0087ec8e02283875b008b459663462cdf50081c144dc915a999007ffeb68216de74e00758870934b80aaa⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119426,0x9311f50fbb8aaae008d2001f58ffe01600911d0949a2ad701008b1ec1aabf0b3ce008df84ce03f827610087b8dd3b0e17c59008b65e824e0bed3f0083d1395f6a1b270008733a846c5bebdd007d3266a6b93c90c007bc49917dca4b360071087ae31d0785c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,120058,0x838e5655e99d4d500839d45c2f5c7a400083a73d52e6fdc67007f557d6b4304cae007f94f0e6bafd06f007fb8cfad7120c52007596b04d0d081d20079163544ea66f4800796ea7d92c368e7008f12debb8bdb89600892054697f54d82008d1b8f86332435200871bc88a93bb6830089ed4bee0b1736f0083add70c5cce09c0087514409414be35007fcf5a9b1c242db00830472fedc60ab90079a6c0ccd1f56230077761ca4b22a637006d6d8d14e6a7db8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120377,0x7f86fbc1cfb2374007f95acb91d2caa000000000000000000007b59dcf1e39d9f6007b9f24ed3f986fd0000000000000000000719b0afe75acf77007530fcf6e3d4ca6008b09943b588731c008515d22aba104a5008911629ac8a67f100831135ccf368c0e0085dd736385cc7b0007f9fcd5642375f800834f22340d92f95007bccb6fb7c52a4f007f20d24f29a1af60075ca2971e18c11100730a69da6983d870063230909b5dfa91⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,120048,0x7b86aef55024b440000000000000000000000000000000000007776846c6497fec0000000000000000000000000000000000006da66f40a53df2d0085fb20ee5bd4ea2008109397109482ea00850601258b335d5007f06368a49314ad0081cd351cf62d37b007b926152c2922a0007f48643132fbec20077b99fff58aa235007b215f6c55f3a8f0071673e32f2003e400690199be7fd7a530059b2b18e4ccd82e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119909,0x81e6a89da1b8c39007bfd46b5046a728007ff6b94ebef906c0079f6d0e483271a9007db7e6200f0295c00777cb635888f7fd007b30e0169806f2c00737d3c1c366e91a0075e3bfce1a255400069ebf7a5fa4f525005dd7f11520dd72300000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121203,0x732a42ea9327d3100733bdd22b60f3cb007345d492522b4e0006d89f0e1c18cb6b006f05ea9aa264f54006f25e3f9d2af2d200612ff29d75aa286006573aeb1954a10c0065fcd2c355603d1007dcc57a65015be50077df8079024f9c9007bd3a51116eee5e0075cef103a75f4eb007989b5e6744ce6500734c9f117ad63040075f571259b20d4c006f3a1719765488b00712bf5cabbff97e006726f336d85d56e0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123302,0x6f0124982ced8df006f0f9bdd23c490a0000000000000000000694053a2d30caff0069b87efc7181c7d00000000000000000005bc9e4821a2751000617f446c36ba70c00799eae6c5e358020073acb69006d259100779d54bf6e76d9f007195197bd117f88007553b11367b48df006f192fb790f04f40071aa7642d0be438006b013ecc0288ff9006d17cd3e6cdd4e600633024ae2e1b1610000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124895,0x69bff8618ce46d7000000000000000000000000000000000000653298f8182055500000000000000000000000000000000000057d82a203f3257a00756796d31f0edc2006f71a9488f9d58d007361bbe3e452ae3006d58648ad589eec00711e7e7bfd913ba0069d49cbf278e943006d652852f33581d00659a910e01bbe8e0067f36d6b4e23189005dca2fee4befe1c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126117,0x712fa1e4f1b3dcf006b36cb0d30e2d79006f276a62988981c00691de3892d12192006bd69171c66891d00657ac8eba8a567f00691c84d8340c1520061230000155432c00637b4bef6a3fb4000551a3b1f0e6bca80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling27 : ℕ := 63535029397791755728981795600777185050747160641621532618489
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 69448482927209140285348998683036944001332437230467703949949
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound27
end Fast.ShareR32K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
