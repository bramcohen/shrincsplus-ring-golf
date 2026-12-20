import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,57,30⟩
def factors := Factors.ofNum 4288 5284 4467

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨60,65538,0xd5cecd60faa4a1a000000000000000000000000000000000000d72d54b2d452ab0000000000000000000000000000000000000d75ebb40fe52dcd00d90d31cdd79d1ea00d5059a78974efda00d9674d6b6f6f0a600d55d4f74c53a19300d9df030f2ae74de00d5cf4f16d7dac4c00db3e5c5560c72e100d72ef78a69f07f200db9ee923150e08900d76adb422a6c6cf00dbb798089992bd000d1b37c73ac5c6dd000000000000000000000000000000000000d72659d5209b939000000000000000000000000000000000000d77f125451a76f3000000000000000000000000000000000000d7bcc70b3b875ee00d57adff93cebc1a00d54cf744586077000d5f9a6f94f4ea3900d5bc7dc98916d7f00d750ea436497b0500d726ad7f8eeb1f000d7bf3c69ca565fc00d7812ea6ee6a4a200d9217d39bd743ea00d7cc6b54beab59200d91eb18abb6097d00d1de69ed70c03f1⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨165,65538,0xd7a18add6bef32300d758c5a7a791b9300d7c5ed464c4ea0600d773cce9d35479b00d7da19b7f282fb200d77915ee72bae8b00d7cadf181581d1300d7535f406ba863100d763edb72a39bc400d56cd522569ea1600d345be8de4de83100cf4655a0e595e8a⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69151,0xd5e6518ed24294100d5ecfd89191a54300d5f15f4951b9e3a00d522ca3f261b94500d53ac8e13559cb100d54874de441db5f00cf40443cea5816c00d17036ff7ae60e700d1e126be00b0f4800db845fd59af7a3900d753a8903d9ddc200db6604efb40f80a00d73440996adc7a700db326f34501325300d5f45b871ae3c9f00d9d01606d22c4b900d55121d5deaf78c00d9083ea1632423000d313227c325df7200d33b639603ebd9200c944aa538547cda00d5e398048ab347f00d5ea43fed18b08200d5eea5bf0a2a97b00d520bdb4596894400d538bc5668a6cb100d5466853776ab5e00cf36ec756067f9700d16b8b1bb5edffd00d1dc7ada3bb8e5d00d91757358e4583a00d751efeed0bf32200d9024a7c081ad3200d732a9b2622ff5100d7bb6af7808ee6c00d5f1a1fcd3547dd00d7512153567f96900d54f154b11fc78b00d58089854ec080b00d310cc8a4fe1efd00cfa83b36b84b95400c931dc977b343d2⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨596,76474,0xd3d80a7d1724a2200d3deefc6330e9110000000000000000000d1e9bd8cb9bb99d00d308879bed9566a0000000000000000000cbca8abb052af1e00cdda249f59fdbdd00d9f3a7f546ebbc900d5a5aa6ef0fafe400d99e34d0ed725e600d55647a19db24a800d939b14aa63a5ac00d3e3b0c0e6e3c0100d79dfab7d746acc00d31571d31a6d8f300d58a9a168b3d11900cf4f7d3e96ed6fd00cdb432e12865a2d00c57bbcd02f2f0130000000000000000000d3d1fadfe8067ec00d3d8d8184d99ff90000000000000000000d1e14e5a446365300d3043afbf0cf1f90000000000000000000cba8f84784394cf00cdc7eb0ae2249ea00d769d9c09ed63a600d5a11e6c5f4950c00d72d242d673f4d800d55267394a9a1fd00d5c97f10e209b4900d3dd939454ba81600d52f3e1ab828d0800d31117db6915d7e00d321f8c98c91ca700cf45efbc8e4e7b600cb355ca0fba8e8000c53767f52c2d2c7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨482,81741,0xd1811548d1f89a8000000000000000000000000000000000000cf6bc47559897df000000000000000000000000000000000000c97aece4f69c66f00d7eb9359dd4f2e200d394bb7564f98a900d77be75fe62a3c200d330f289481d99c00d708395dd14014000d1862bd637766e400d539b7f95d0a03300cf8656db9aadc4700d1ff540938df0f600cb5d36d83be20f400cb031a35d42498900c170d820fde023d000000000000000000000000000000000000d1780001ce6a015000000000000000000000000000000000000cf5fe2e68116259000000000000000000000000000000000000c951ea4a4eada0c00d565a12a5e1223e00d38d496cde2b4cd00d515a6c307074cc00d32ad8d2eb43ee700d3838b5933322c200d17d08bc165aee400d1cebc46fc8cec100cf7a2f47fda89ee00cf7b3f50cf6594900cb4650b4febcff900c7732865283304900c12c758b879b0da⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨453,85991,0xd327ae04dc9b33500d13d8f5e085cdad00d1b32ff1ba3529c00cfc192c28871c7200d11b43159d2a73000cf063dd7764877b00cf3403fb65229ac00cbc4541c1d2563300cbb133aaa0188d500c709c268c2d209b00c3978612ac4407f00bbdcb94f70767a9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨314,89868,0xcb2d7dea9e3275e00cb36c584bb5bb6900cb3cddbef58fef600c77d42362d552fd00c7bd38804c9222e00c7e1aa5913b747970bf8ebd341f8c34300c1e9967a6f1e42400c3470fc5b32514000d318b92947e61aa00cdbd313508dc79f00d185fd3e92df6dd00cd2a365240459c100cfd62e0ed56762800cb4104b7ec2507600cdc9c1870c770d200c7f8cabbf2f37d900cb09faf1e55b2a900c37968fe6b22c5e00c1a80969a6b090600b95282abea52f5700cb2e3b2b3b91cf000cb3782c558bb0fb00cb3d9aff92ef48a00c77e9d731aafa2600c7be93bd39ec95500c7e305960111ba270bf96a1852b0202100c1ec289d6d7ca6f00c34858d7325446600d16cfc87164a58100cdbe1c11562dfb600cffe34c27be171100cd2ad6315a21ac600cf35328b26e94bf00cb41c1f8898460800cd303d668311c3300c7fa25f8e04df0100c96a8fe2806ca9a00c37ab20fea51f8300c11d8ccb3253c5f00b955ff90ad6cdac⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨428,92790,0xc76607922da84c400c7708aa9a57b7130000000000000000000c3d36ecddba74df00c50e55403eda4010000000000000000000bd4a060d28bc9dd00bf4ac5c749bdacd00cf64bb073a852cc00cb17333e4fdf85400cde003f8203c31400c969d04031160fe00cd182f1047844a900c777dbded84408500cb0d6a699d1fb4500c526bd9b47cf39b00c753d8c56eb850400bfd5bd39118e4ff00bf204cacc112b3200b5b6d605d1f5f910000000000000000000c76798fb4e0b25b00c772207324c029b0000000000000000000c3d5a247da9774200c50f7ce889a931f0000000000000000000bd49e5fcc7bd72600bf4bfbf7dd8cbe100cdd0dbd25497d2700cb185dce5363d0f00cd3abe4ca8cfef200c96b53a894d201900cb712328c18acc500c77974a3a497b3500c965e52e6f6dbd400c527ee18b62597f00c5c9d5f00af5dc300bfd73171ec6036a00bd86e6b95cbeead00b5aa0fd7dd0c7ed⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨455,94084,0xc3af892d14fad66000000000000000000000000000000000000c131e90d8f23e4b000000000000000000000000000000000000bb1613a7aa374a700cbacef270fbb02f00c74dc99d99b4ece00cb1d1f12522a84800c5abb7e68bd5f2000c94a17a2a30a15200c3b95a373405b9000c73e0aadc7c3e4100c15816d09f24f1000c39920e23c257dc00bbf034fc3aad0ce00bb5ec7cc14f2ef900b1f1bf235cbe44f000000000000000000000000000000000000c3ba0d3855d3181000000000000000000000000000000000000c13af0580f5f2f1000000000000000000000000000000000000bb26ae65124b15c00cdeb235599e301b00c75539e0bc756a100cd467833da54eee00c5b54a7233c57ca00cb79f65018eeeb700c3c3e65280e6ae300c96c29fa3b5c2ca00c161366e9f285ed00c5d475c70b1e6db00bd011e62bb8a7da00bd91a6858d7caa900b1ecd5ebd285419⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨994,94580,0xcb21a2dbfafd35400c399617adef54e000c97ef428ff9f26200c305377ccf1f12900c7b7ec19bc4e2a900c10bf98a9bb2e9000c5a0c199b23c33400bd94ea35d362c3300c1fe5295f5218b200b7fa597f7faa04900b9b3bae81ba1fad00af16cc22b442688⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨585,100584,0xbd4c71a60d91b1b00bd5752cfa94138500bd5e7806b94d61100b9894a98fe0269200b9c80ae64ce674d00b9ebcc1ea5fe6c670b1f6c593fb8d3bd00b5022882f4b39dc00b5543438b99a96500c5c810f18cb746700c136c4768f6f9b900c51b1dbb0c50d6d00bf7350eff4032bf00c3303b88fb7980900bd6356421ceb3e300c10bad88e4f6de400bb013e3665cfe7400bd2b36c52705ce700b5866aaabbe334d00b51c74be812012e00ab96fe71db7a1a2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨308,101717,0xb98ee7bded1866400b99abe4fe22b3a30000000000000000000b5f4fe72d33974900b71f31289edcc790000000000000000000af7fb88f2b8220300b15fdd093ce203900c313b1220429d0000bd70b9b7ce3410600c1532165e3602a200bbb53c3a8a5972e00bf6bb01c107a4f600b9a2fda9cf6636400bd466095291cc2f00b737a0945bb5e5500b98e2f11b81a28800b1ed194f13208b800b16d9f6406d655800a7e3a99b0a1a09d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨366,101867,0xb5eecd217e03e6c000000000000000000000000000000000000b350f6052164add000000000000000000000000000000000000ad3a2a2f00712df00bf4bf843c1726a800b9b86fa3986955a00bd9893a85d86c2600b905b94b914f7ad00bbb8a25bebf486600b5f9c9e336c40f500b98fe2e02ac09e200b3780cbebccb35b00b5edece89b73dbf00af096e0ddbf3ee900adab2da260f9a3900a50569982eb5a38⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨448,102056,0xbb95ee03c7283ad00b70ab69408dc65800b9f25343f2cff7b00b53c09e1a3a078f00b90b3629a3a2c1900b32e9c380c213bc00b5dc23e7c19ff2900afad68cee76f34000b315e24da7bf4ba00a9f8cc787d14df100a9d27a8523add96009ff1ac17a59ff9d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,103164,0xaf494f980a93c5800af5404e387dceac00af5b0d4af8fd33d00ab7c39930f1a88200abb8f230ea9c78600abdb8b4d3352b9e70a3ba6d22158a59d00a5df70b017e798800a73dda23555373e00b7f2a50b1b13b8800b342ad68ff2b29400b72de77849fe60f00b1783575d498c3200b53cc2dff47e34200af5fd7e5669415e00b31040b51d5eb7f00abf17fb4ce8275000af289b4c7420b6e00a76dab67084158200a7095939f54f660009d609ef6d5e6315⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,104077,0xab8ad571d53edfa00ab9688bb7a18c560000000000000000000a7e38af14266d4f00a91543fc26c74db0000000000000000000a169da0afbcff4500a348b13fdedee7800b52a894d252386200af7e15caa9238ad00b366f29dc58f84700adbadb7fcc3145b00b178354fc46f0d000ab9eaf4fac9341800af49b1bd2cd9f8a00a92ce6ce096ff6d00ab87a448d7fd6c200a3ce094a3d76a0000a360bc88a6bc9070099c049f3f96432e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨337,104170,0xa7e92dd6b86e140000000000000000000000000000000000000a54525bc12aea390000000000000000000000000000000000009f2b213960ed16800b16697ee9fa593b00abc7c293395c3b400afaf927b7f8c2bd00ab08ccb0a35091b00adc6f27e48cb83400a7f40c28930b88d00ab934ac421d83b200a56aee1bed4c97300a7e5fcb40deed7d009ff3f51ad6c9ea2009fa5e9a60e46f240095eedc60449c65d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨416,104321,0xadb58dc0ebd9ec200a913a6a51eb914b00ad06c050b28bd5500a73f84e43517fbc00ab139fe504973f000a52b3967420bbab00a7e0600ba83a97000a19f6c2b3e07c8900a51292fc5d9e803009be46fdcf606ba8009bd06caa38c2bc30091e41c8e61ddc10⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,105365,0xa146f588286de2400a1518c274fc4f2700a15880699061967009d74148d384da5a009daed2d7f79860e009dd04b750cf1a0e7095b53fc241cae5a0097d2e70ea3f1ae00099346e85dc9278100ab0c877f439b2db00a54d9aeadec31dd00a93e725dc446f0000a37cf1483389f2d00a7475d6b73c124c00a15d3d4a6ef353a00a51413d703facb0009de588cacb7597800a128dd2caa9c9ea0099625204e7d0b5b00990e62d8d11ec34008f5cc1a88f83a67⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨250,106159,0x9d8ac65d1b64666009d966006fa16958000000000000000000099de200af41dfa4009b11921405ec2590000000000000000000936a63c57c92bd10095444acc37f37c300a74200142a5847900a18c13b5cda148800a57bbc3a15c9929009fc262ca737432c00a386c0b069afb0e009d9e74a289bcb6b00a150db58668c318009b288b6b800250f009d8b900a1e93ca30095c4e605d54350f00956b72e8d9db628008bc0f6b36cb2950⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨309,106116,0x99ed307c55792130000000000000000000000000000000000009744877112d0b8f000000000000000000000000000000000000912e55903883f1d00a3845d4863a1971009ddae97b4f1950c00a1cb109e21c8850009d0f19d05e9b038009fdbe241c62760e0099f8046388b5d71009d9fa9ebb14a03c009769774976941140099efdf174b9d2670091f1f1c746509860091b8987f133a3550087f7837adb498f8⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106155,0x9fdc8cac8c7bff8009b212b8b4afe3e3009f195fbc7bb7e96009949b59d9987837009d229f5333c264b0097306d0390b2f9d0099f3e1d467993d10093a2b714601dc4400971ba41e72fbd6e008dec92ca61c3884008dea9d26ba714700083cec45d746b531⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106803,0x93536b410c144ac00935dbb68a6c7fa10093649d50b883632008f882256f201bc1008fc13df1855d897008fe186b524ae0390087c6771871d748e0089ff089885e462e008b469c8546143ce009d226225f041dd000975f8b5e659ec95009b53f171ab231de00958c6ec2ba5f2a1009959f9a5fa47e980093692c1ae114322009721cc40f0aba2d008ff5d0b5c4934c600933952a4a439bab008b73b3ed9eb1d20008b068f6bef550370081546eae7b5cf05⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107038,0x8f8e25d04510750008f99bb4577853a400000000000000000008bdf522ab9efbcb008d12122bce442a600000000000000000008513619c37864400087355914702d85000994fc2debfeea0300939571b44d74821009788370d15ef5890091c8cc803046fb50095906a254ca0cdc008fa1ad833fd03c3009356985093ea062008d289c3228a45b1008f8e152608186a20087b63ec4cacb6370085ce034aa37171d00792ec36780043e1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,106816,0x8bcc7e0f22636f20000000000000000000000000000000000008922031f3ba68fb000000000000000000000000000000000000812d32b1d5fb3ff00957908678a0617a008fc7220483a4b5d0093b9839ea4de9b9008f013d9faa112940091c44953a79c968008bd70bbe769a785008f8382649f071c500894698b035e23db008bb67154d53d18700837707e8ef4b49e007dc46e773e74b7400718680d9f9af4a3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107130,0x91a6072b70eb82b008bfcc9b09135f1d008feb1e3c61d6fd5008b1d1314d87cfcb008deec963fa497020087fc133dd5ae4cd008b952bc25a3e1f300853df14c24a22c700878e6476a16336e007d61817794dde2500757872155e6048800000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109044,0x83c1269908f87af0083d8a4542e329f10083e5f152a661245007f6f24dd1561064007fdb78aba3c080000810866c78b5b9700073b4ce72dec2da400790b13074cc488000796d9e1d860fce2008dc8bf59a4f48d200891146d757c7b36008d033e73086f0aa008728cfa2317a9a40089f1660c0d0cf590083ef016aacfce960087722b0622ab22e0081193f65e8269d3008319a96ee525d7a0079a7e035102366a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111736,0x7fa7706751f1236007fbc140f86cdfad00000000000000000007b4ffe86aeda076007bb770f72aaf36d00000000000000000006f490568be3b35f007513661190c4ed90089cc23c75f0fa630085107598a100a780087fc711d444688900831f1c59461ca6c0085d77ce558e05cc007fc9c4d8613e70b008356742e017cdce007bf730d054b315a007f1bcdea0f765d60075b51665e9c743a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113655,0x7b90fc560aa7ace000000000000000000000000000000000000775d854543614880000000000000000000000000000000000006b5346bc3c456ec0085b722bc7c69d0d0081021e9f6ccae840083dcfe4173cce0f007f0b22c0014fe4a0081b26c36a2d3c21007ba0b7959611bc5007f389f4d4779f620077ba34436d06252007b0d76e6d9d9c7a0071493b9abf4804d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,114947,0x81955c3323f3516007bda32bac3fd440007fb2d23f01e36c10079e3dc097ff2fb4007d84bfd0181889800776f2afd2466202007b0e33386058ebb00735a7f9f23514120075aa2b1fe9ee96200679598d7929b5790000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 186637698024861138892166642090654287145439780640522535084299621

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
