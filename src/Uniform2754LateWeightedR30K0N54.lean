import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N54

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,54,30⟩
def factors := Factors.ofNum 4297 5341 4484

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34f7c238a8bdf900d34f7c238a8bdf90000000000000000000d54f7c238a8bdf900d54f7c238a8bdf90000000000000000000d74f7c238a8bdf900d74f7c238a8bdf900cfa35b2c6d2ed7800cf4f7c238a8bdf900d1a35b2c6d2ed7800d14f7c238a8bdf900d3a35b2c6d2ed7800d34f7c238a8bdf900d5a35b2c6d2ed7800d54f7c238a8bdf900d7a35b2c6d2ed7800d74f7c238a8bdf900d9a35b2c6d2ed7800d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨65,65538,0xd5ccfe6d9dbb831000000000000000000000000000000000000d72c10da1beaf48000000000000000000000000000000000000d75ccd573bfc45700d90c2a9a78ccf1f00d5049b835824f3400d965ed0fc6719cb00d55bf9cdc32219c00d9dd25ebcab93db00d5cd80237af1a6400db3d0f22dbe08ca00d72db3b1b188c8900db9cef25a1b58d600d768ed586815d5900dbb3f99f307315d00d196fea62d42fe2000000000000000000000000000000000000d72894bec5312ee000000000000000000000000000000000000d781ddc2de5f67a000000000000000000000000000000000000d7bf79bc1f5c53c00d57d7fc8a601eff00d54f85ae7fa1f4800d5fd261ed7e138a00d5bfe5985106bd500d753394e35dbffc00d728e9503f72c2b00d7c23580d1b927400d783ffe99b2744c00d92334c7362a34a00d7cf4937a6ad69000d91f36599dae88e00d1c2dbdb4d97939⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨176,65538,0xd7a306d7439758e00d75a175ac47389b00d7c750a48c69ec300d775014d173467500d7db1a5a8e829b500d779dbfe916436100d7caeb8cd42afe200d7531d85b88d00700d761cf7df51d04700d567a268b3f2a1700d3304d2827914b700cf28bc2157f16c7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69235,0xd5e24ba627620c500d5e8fb218a3f4c900d5ed5f2ef500fb400d51de8f7ea9d4e200d535e2f446abad600d5438c4b757cb3a00cf2944c319dc55b00d161c048924393400d1d11417a25c5be00db836ce500ad1d300d752b00822ba1c300db64922b5a9ad2e00d732cece2c1346100db306670dc7812c00d5f05cfe2873ca600d9cae0793f7b0f700d54c3794e85db9300d902925c49522f600d30a9b1b33f74ab00d31f7d5f03657b400c9265816f25ec3200d5dfc7991b8241800d5e677147e5f81c00d5eadb21e92130600d51c06a6497b99200d53400a2a589f8600d541a9f9d45afeb00cf20c59c4f2d25c00d15d80b52cebfb600d1ccd4843d04c3f00d919afffa53fcb600d7511832d63de3300d9040dbe784ddd500d731566fa03559700d7bd4efe3ddc08600d5edd8f11c93ff800d7510b73094f4ce00d54a5543473c04300d57c94b92af7e9300d3087b51814b7ea00cf87348431c224b00c916186b88074d9⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨581,76631,0xd3ce6c476dc3fad00d3d5465322cd3320000000000000000000d1db0795606f8eb00d300f8ff92e1f300000000000000000000cba625850b8ce8800cdc19e08b8fe3bc00d9edbb2b7ca94d700d5a05969e0ce09300d99842a0503de8d00d5510143223aed500d93409f8383eabd00d3d9ffacfef39c200d79437ee995266000d30dc25e1e0da8000d57d6944c07e9c900cf40f49076bcac200cd8c1aa36dd119300c5554e14c898aa80000000000000000000d3c8e579bd62ddf00d3cfb8130fecd590000000000000000000d1d3665626b910400d1fa2a14fb651ff0000000000000000000cb8853e248db84600cdb166396fb6cf900d769780f14661ed00d59c2d068929e7800d72c145cf28546000d54d7478c87c8d800d5c6366bee4662000d3d46c5a1d70def00d52b646069d217000d309d2244747b8500d31b76dd678944200cf3872268b6ab8300cb1c3041e2d462400c51a4ce5bb219a0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨477,81935,0xd174d56d1302c99000000000000000000000000000000000000cf5ccafd54581ce000000000000000000000000000000000000c95a3b4aa5d113000d7e07a2f894414900d38b38fd70988cd00d772420feba697000d328d41eb541d2500d7007825ff1162a00d179d6599c4874000d52eb80a5ec57ff00cf76d88787ea60500d1e81efbc37d4e100cb47950de895e4300c9d1f4b3a5ff0a500c14611b4896e0f5000000000000000000000000000000000000d16caa60451c6c2000000000000000000000000000000000000cf52338299c014b000000000000000000000000000000000000c9364689b4c752100d561632541189ad00d38477aa70bf4df00d5119525fcf3d5a00d3234ffdbf3c4d500d37c54c6444c2c800d1719ead087b72c00d1c37d92045855f00cf6c017c372aacb00cf6e290b83cfa0f00cb3375f18dbf92300c752e8889beae0300c10c5e1579f5da7⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨467,86201,0xd320f0095f23cc600d1334c0306350b700d1a7f9571cd9a4400cfb1a4a663123ff00d112bc140e6400800cdf732469ec6ddd00cf28b40135f0f0600cbadbaa9ad4e8a800cb9b709ce0ffd8100c5e50896866391900c36bc1ffb38501e00bb9c303aedd0631⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨325,90113,0xcb1d466aa5167c800cb262d9a20f667e00cb2c068182bd47b00c762b396384f7f300c79f77c7366869f00c7c2177bd9bc0bc6abf5fac5552d3bea00c1b98c217678d9c00c327d8b2bc9713500d30cf5739f4adfb00cdaa0f4fd97740a00d1746ae9d3cbb9500cd1c518bc4594da00cfbeb939482c57a00cb300256222d1f600cdaf43a0a55416b00c7d81012d35af2200c9eb012029a761200c355caa953ad05f00c170df6beb88b8100b920119d9c9503700cb1df8e7de3386000cb26e0175a1371600cb2cb8febbda51200c763f81db4ce2e700c7a0bc4eb2e719200c7c35c03563abb06abf66dbeba66acfa00c1bbe0350fbf8a600c32902bc893a6bb00d15fe27a6be9fbb00cdaaee6059a881d00cfea4fa2522928300cd1ce90029812ae00cf27aa2b74dcc8c00cb30b4d35b4a28e00cd208e0c6f7432800c7d9549a4fd9a1700c95154a7c2a288800c356f4b320505e400bff455d28fd313400b92302e0dcdb136⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨441,93095,0xc74dc678676dab200c757c4c6eca2f2f0000000000000000000c3ab6ad2e7e26bd00c3f063bd5adf78c0000000000000000000bd1ea62515869c300bf267afc0f0da2900cf51a8014d57b9b00cb07e8980e940be00cdc4880a2f5fe0400c95469ee9e2c72000cd0682dff49fa5800c75eb9e7960b48b00c9f3f68978133d800c50f31261865ce600c7358b82d35752d00bfa4cd14e04e78700bded4ab7a68032700b56eb8bc6dcb2bd0000000000000000000c74f417caea976800c75943ebdae2d4c0000000000000000000c3ad859f8d45e7c00c3f2988e85f503c0000000000000000000bd1fb3bc4f04c8300bf27be66a21f94f00cdbac81f62f8fab00cb0901f3fadd91300cd2a9fc54ad93d600c955d6fd650ce3f00cb5c1ba7843f79800c7603bdc682fcc800c94e5334041910400c51053cff19930300c5a42c3397236c500bfa648ae4517a2200bd50accac481a1700b5699ddf8575160⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨450,94449,0xc38c4c368e685d1000000000000000000000000000000000000c113f6fcf10b50b000000000000000000000000000000000000b9dea78a7e2696400cb90740290f064000c7371dd147f1cf000cb08f597f0af55400c58c8dbf6df4b8a00c930a5a33cd6c3700c39586ae61454c900c7229a90fb85d2a00c137989d635909600c36f9fb539875a800bbb4e40faf4097700bb2ba3ffe632a5f00b19cfe4cc1105a8000000000000000000000000000000000000c395ba00904e3f1000000000000000000000000000000000000c11c0753cf5c678000000000000000000000000000000000000b9fd4bd8770c15600cdcd502414c76ce00c73dd3acf3d8af100cd313a2b101b7ab00c5952b4b2129e9b00cb5ef24f93cdc7300c39efc14cd71cc100c94ec4de943fa1200c13fbfffc1f17fb00c5a77e92dc4d94800bbc52470b7b420100bd592de48246c8800b19c20b63899f45⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1014,94979,0xcb0c0a04f78c31b00c37766b7d5d0f4200c960a77ede8827500c1dc681fc8dc4ec00c7923956360483f00bfe434aa7ed873300c5792513d2544cb00bd6815a619ff22c00c1c5bd9893e004700b7b122009c9e93f00b96c7224180cf2600adc30a22124401a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨579,101173,0xbd28860d4005cd600bd326a31f3fa44400bd38e93c063525200b9575c70d63412300b98f66353eb02d100b9af543afdadbc16ab1a52aabeef6e1e00b3b3d7292f7d0d500b5203febb647eb000c5a09d765569ea800c11adb679edfff200c500e8785853ac800bf4f767f60384fa00c311877e3869db400bd3d5640855335100bfdb0edcdd71f5b00b9c3972c0638ffe00bd033a22aad4db400b54b4aba13aabd500b3d68e68da186a100ab456afa8a6103b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨302,102307,0xb95d83b9c91352100b968251fd8689fe0000000000000000000b5ad772a16d075f00b5ee5fe3c5f77dd0000000000000000000af3d0b44553d3c100b125212970a588100c1eeac2c79091aa00bd49a84fe8ac02f00c12e3e04cc4b3e700bb8405152efe7a500bf41287c673791600b96f8d9a106aefb00bd1c93b9835f8b500b70ccf02882a55700b95412bd272cf4900b19d8f7f795ad2300b1281a14d0847c200a77df4960d302e4⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨358,102452,0xb5aa48c8ab6c261000000000000000000000000000000000000b31cc414c25b965000000000000000000000000000000000000abff59eb7002a7e00bf24727213985d200b982b9e7cb2bab500bd659904cfc019700b7c84a634f41b1100bb7e3cc5ccab1bd00b5b40384fedbd5900b956cf486112aac00b33efda4cb1321c00b59fd71a437fb5300adb56ed7e32f5d600ad5647a9392b52500a395fea1d41436b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨446,102615,0xbb5f30737590b3b00b5cc1e9884c7f2300b9ac7769085a06b00b50ebca20a3f31300b7c7a459d7ae5ed00b3007d23775456700b5915905e41e0bb00af65e1ab459fa6e00b1cbfcf594e365100a9965c260ab28b600a96b2e2bc1b6c8b009f79be9b94efc25⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨316,103706,0xaf1223c287d8a9500af1b373fad1e64a00af212d3fefec39c00ab36a12ec67369500ab693c7d8f85e8200ab86123f82703676aa355979312653de00a57c52429ff650400a5fa1ce908c5bfa00b7a80297fcd080700b31199d9ce75cdb00b5fe5c92278e7ea00b13cd9e9a5db9b100b50981ea0ed366000af253ce76e6effb00b1c3191f392abfb00ab985e725f562ae00ade1666a3fecddc00a7238c999d9c3cc00a594859248442d9009d05aabcbb6770c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨279,104614,0xab437ba39be95c300ab4d48ed0339d520000000000000000000a7849d3f252be1100a7bf46a97206c850000000000000000000a113be2ee496af900a301240fb42768100b3f375a49f116f100af3eafbdba6c01800b32a8153a169a1e00ad6ef3fca2a435800b1365218dc73d6e00ab541d65fcf32ab00af0cf0e2d344c4d00a7e65af7ff0e72400ab39afdcdda798400a36bf3a3dbf500000a30828c26d36f3e009947a48b08b410e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨320,104702,0xa78add3d2e7f3c9000000000000000000000000000000000000a501f07f7728d8b0000000000000000000000000000000000009dc4bf1b36a3e8b00b127451ff48c05200ab7626c4c20998000af614ff871d655a00a9aff9ff565d6fd00ad7183983874b0000a793dab9084e7cf00ab441b083287b1d00a520e1ef5acced000a7801639cd2b7e2009f82eea1af75777009f3d9e3e573969d009569a17b6d2a2d3⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨407,104827,0xad62853134b6e4700a7bd94d7687f51800aba7731d3925cf300a700ab6d3d210d400a9b8d99ce7f62e000a3dc27d62658f6d00a77c31bdbd372bb00a14576671ccb22e00a3ab1737a79be79009b6ce98a44726ea009b5630d1065c56400915bdce9632318c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,105860,0xa1001f6b51dd79f00a1088c203343e1200a10e1496c6865bc009d1e34ff518f781009d4c3abcbdc9a10009d6673cfdbe34586a95420c6a73feeb900975dbf14683f8620097ceb52408b869200a9acb6060b6c79d00a509bb5e39bee4100a7f9b10075a64f100a32d9b6f4480db300a701f283f4c701900a111d99da830fd400a3ae3ce6baa2ea4009d7717b03c44097009fc50143440c854009909eb9e0d948cd00978a048f854ebbd008df369812de7241⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨243,106650,0x9d30e52f902911c009d3a082fd9ac26c0000000000000000000996ae8dd4b748c80099a08e2e58488150000000000000000000930984aea591c230093e2fadf74ff13400a5fa8f52c980fc700a136eeb66da873900a5291fc7bfff51b009f5f77a158d52d900a32f78c74b9c0e4009d4065da13dcebb00a102e9e1c27f1e80099c448a2a52e709009d2b01bd5eadce10095522e4e4693d3c009506cc5b036e895008b3fbcf8a5774da⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨285,106583,0x9978282a63b4e3200000000000000000000000000000000000095e82bcb1056e7f0000000000000000000000000000000000008fba2393925f87a00a32d0a84d3793db009d6f8007e76011200a16216dd7b8cbe4009ba1408390a964e009f6c935bb05e2b900998097092690309009d3b9de64f26a8c00971092fe1074585009973ab6c8c3ab25009170c634eacca59009140ebcc35fea7d008767cbf62dec279⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106553,0x9f6c04e3a56ba930099b964b4d35f97d009dac1139b1799ff0097f4ec5c68a611a009bb79d1aacb839e0095cb30c06d1d80b00997742ee13b04080093386f3498182c10095a5145ee00fc1d008d672b76b82f065008d6068b8f3f3a58008348ba72458e3e8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107143,0x91e57ee910746f30091f50d45a93c1a50091ff6ee66d9e60f008f0d4443a9de361008f37e108a506cea008f4ff7fc900c1f80085a3a64a6da76b5008937da002e6462c00899f881db0de3b6009baa67312fb860800970183931c60cb70099f04142412febb0095206d07e7b5fa30097f4410ed5449a4009303276eab7450d00959c9cf03884a2c008f5f1b9dd7fdcaf0091ad536a85c6cb50089e14a54a27c8110087cb5ff680d1623007b47872f968fbad⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107737,0x8f0b87551246501008f13f810db335f000000000000000000008b2e24bef0cd189008b5fb769e12062c00000000000000000008164f767ba7ac3100854238f452393800097d518246704c8500931a4a82d4a02f700970f9a573e9e04e00913acd96ec7797b00951132b4394cf4b008f19c41548172f80091c7f41d1ea9483008b803c00e0dc80a008df2e05334430910085f3311cb072f3a007fde7f30fda523f00737418ec29c4cee⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107928,0x8b28f627d159147000000000000000000000000000000000000875b70580b9e9a70000000000000000000000000000000000007d64ce02e43511f0093ff85bafd1f95e008f3392e1be3cce90093278acd40c358d008d563f08956f42700912844c39e0b0d6008b30511c5f42a4a008de988ba376e41100878e13a220b6be2008b00ab5f39e8aeb00817820df3d545970077666b05649cf3a00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108676,0x911347f895469da008b4a15deee79d51008f3ad2a647f5a3700896a6a52c04a365008d349d7246a194100873736ebd1820d80089e2fd2e38a587c008367f943003474d0085ad4a0c5b6946500799eac0b55f9fc90000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111004,0x81ff491e89c68f500830e0830595ddef0083162ddf263638c007d68d1337ca6e22007de37713198bd81007f0fec6b0fc7cc6007100316b92bd293007539491de6db9890075ace130d9398b7008d1bd67405263b50087514ae18e1185a008b3b4ebfca2284d0085650ff5546ec4000892409908b0319300831bbb037d8e726008597ed09b6b21a8007f22ff271f8e078007ffb075c5c9dff10075f137d5d0119880000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114244,0x7dbb05600861d3b007dd349f1245b6dc0000000000000000000791a91fbe652a9900798b1aebd8b2a5400000000000000000006b81f37025733c40071430ce2d5ae97200890dbc19956c69900833c94bb76f837f00872212990a387fc008142f1080119e300085012b88d6ecff6007de35e32571c5dd0081589b46e08bd950079d06246409636a007bccc88665e55540073005b9e99110390000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116893,0x797cf0a6f007c81000000000000000000000000000000000000750663f197bbbf1000000000000000000000000000000000000678dfb04c36120d0083df2691f946fea007f166098f9e799d0081f6f3f9e777b66007d1483688b06358007fb112186f693fd00798e7625eca95c5007d1b6bd3d056c74007566d5b44feef3f007791e376eb0b464006d823302bd1d1ae0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,118901,0x7f95945e5a28c590079d3bae06d40540007da1d57f82f4ef30077c6d8508a2b0e3007b5e77d3a46cba400753b7c9e666177c0077b90271bf4d391006fe98e1401bc87a00732c58bb4929cf30063dbc6cf4cfec9e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 497221115498359667669047001235799906632308422202564076947835326

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N54
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
