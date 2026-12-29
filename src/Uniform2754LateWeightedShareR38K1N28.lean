import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR38K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,38⟩
def factors := Factors.ofNum 5537 10713 6256

private def p38 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d55075619e873f200d55075619e873f20000000000000000000d75075619e873f200d75075619e873f20000000000000000000d95075619e873f200d95075619e873f200d1a492ba06290ef00d15075619e873f200d3a492ba06290ef00d35075619e873f200d5a492ba06290ef00d55075619e873f200d7a492ba06290ef00d75075619e873f200d9a492ba06290ef00d95075619e873f200dba492ba06290ef00d9014856b0e6bd3⟩
private def g38 := p38.grid factors row 38 Table.last
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) (Suffix.last factors row) ck38

private def p37 : Recipe := ⟨737,65538,0xd5be851109ae1e9000000000000000000000000000000000000d72241109b5a94f000000000000000000000000000000000000d74dfbe5e014ad900d903b3c3ea1cd6f00d3f8e781cd4cb5b00d95aa383ed8849100d5511734206a0ff00d9cdfe9a0a0bcdc00d5bef580d04039500db32a55638f3b3c00d723c3df3a2e9ab00db8d9279ec68acf00d75a2d7d89a20e600db9935ef772444100cf88fbce8bdce33000000000000000000000000000000000000d92200faf1bc061000000000000000000000000000000000000d978db339ff9b74000000000000000000000000000000000000d9b0ff426c886c100d7728774465bd7d00d7481c6cd40e4cf00d7ee860adab995e00d7b60063ebf47cf00d94967762ec71da00d9224a7fc7eee6900d9b4ad12795e05a00d97ad50b649e6c500db191ad63b78fb300d9c0f17d0a3b56e00db0cf4564116ab600d1ae9598d2385ea⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨1025,65538,0xd98dd32c3d5a22a00d94954f2f396d1100d9aed991142254700d961847dca4a6ca00d9beb758f3b91a500d96357d38c9543a00d9a958e2223415300d938a4f7380a78500d93910b25dd6a6100d7297cd45c096e100d3101015a43b76300cd8fc05019898e8⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨453,69836,0xd7a8295dd89184800d7ad4d8fbc0955e00d7b0c57cc0879d400d5df59d65a43d4d00d702ba8cbde68c200d70e1328822b32b00cf2c2d69a053f4100d1dfeca555b4ffb00d34e1615a77a6ac00dd60ecc767032a800d933c512282edcc00dd4129ddf16edf300d91331dcd5cf97700dd0d2d7aecd937d00d7b335c174749b700db8841eb821f80400d71574b7f9bc4cb00d997fad26c2af4a00d386c3dcdcd5a7200d1a732804e65dee00c7f32c9ddd619b300d7a96c070704b2400d7ae9038ea7c83a00d7b20825eefacb100d5e133c18a3c98900d703a78255e2ee000d70f001e1a2794936cf36ff24f1db88e00d1e3caa86c65a9800d350051732d2bfc00dd01802b54c015400d9348f8fecffed700dbd63f811d6f62e00d913ee7915345fa00db8b8045e48c5c900d7b4786aa2e7c9300db21ab42e181eaf00d71661ad91b8ae900d92eb5f445dc99800d388b2de682dfc000d125d14d35b3b2200c9020ac19bc3691⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨671,77738,0xd5754ec6d74fed400d57a6c2a195ea910000000000000000000d368a2f6677c45200d386d6c16ffc0730000000000000000000cb965a8be11a40000cf18ae84255da3a00dba5361031f872200d76178dc12f703300db562bfa6bdce3800d7186e28c371ff400d9f7184609a7dbb00d57e0c8cd8bb16800d93cd48ebd899bb00d39b348a8bfdcb400d714e8b5da49c8a00cfb0bf50943250d00cd5917958c5470900c505bc4dfbceae50000000000000000000d577bab18863ebd00d57cdb370a2466c0000000000000000000d36b94015ae67f900d389d8e9673853c0000000000000000000cba78f070e5fb1500cf1d1b8420222fd00db35964819adc6e00d7636f99952dbff00d9f92eb6cd94a7900d71a11611e6c82f00d974ba4256c4b5d00d5807dcdd1af2a700d7d80d9aa04aa1600d39e41d4885cd9900d59ebfff70b7c4700cfb58a280f6956600cd0195cbcf2994700c5080abdae60a78⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨715,83264,0xd315af56a8074ff000000000000000000000000000000000000cfe8287768ca282000000000000000000000000000000000000c93dea033eb3d0e00d97c6dcd5dbcb0800d5370cde374ab2d00d91f6a6a64635ee00d3c8fd60323668a00d78354c0cd7219b00d319424cd14009200d5b69ac3961a96f00d1077a94dbbfca200d34659360ea245f00cb7cffa771eb43400c972cc6788c462900bfc361ccecf4497000000000000000000000000000000000000d3189a9528bcce5000000000000000000000000000000000000cfee681c27e2b2a000000000000000000000000000000000000c94b0e3677e146700d918f3cbe4a120f00d539da2c3f255df00d7aaa5fc6943f2800d3cd557b51476fe00d720a1207c3cd1000d31c3267bde32cb00d548fd6d9e70bfe00d10ab249005df2900d1ed6e9b0493ad600cb84869909889d200c91928cbf7b04b300bfcc906422dcb12⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨786,87558,0xd5aa5c9787f617f00d1d324f2b92be8200d53287d9d4c1fca00d1433b87b15e96100d381c728c23984e00cf6c22db124ec0b00d18d3479b7232fe00cd2595269bdf4f400cdee18dd35199d500c5f7addb0e97c6600c5020fb4a1f3de200bb2e7cfe8bc14e7⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨671,91530,0xcb7bd09a50154f300cb88b340280ce7100cb9129b5499c8b400c7a8574019e85e700c7fb5ea073ea74300c91556d33b327b700bf258f411cc8ed300c1a918897cad59b00c32281b365c065000d380e20fd95609800cf2f0ec0e6af39b00d3058ba2c38014200cd8be19b93b2fd700d130af5019dd46b00cb96edb37fcfb2e00cf17adf6ee4736b00c924596f8bfd5c300cb16a51a7356d7a00c35237d0be21f1500c11487c58fd315800b7801304d5204b900cb7f085b906be8d00cb8beb01686380c00cb94617689f324e00c7adf3a1362364400c9007d80c812bcf00c9182503c94ffe536bf3f125b5df456800c1b177b702bb77c00c326b14a28c774100d38b8beca23998900cf3116cfba445e700d30e998e5cacfaa00cd8ea4a066a63a200d13d1e55ee30d1e00cb9a2574c0264c800cf26c600941225500c92727a01a1adf200cb306e61310334300c3566767812900400c12924c3877c6ce00b78a4f629649945⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨694,94900,0xc795136319e509700c7a2c647f3fbccc0000000000000000000c3c7201326fcea400c51044038a971580000000000000000000bbab3230df631be00bf042e39c4d37ac00cfc156627664f8200cb5c8f427a6836500cf261d6d6dfd05f00c9b56e0f49a61ef00cd48af79e675a5000c7ac52bf82af2ee00cb266c31c066ee200c52e2770ca9239200c741ab3069ae76f00bf8434ee6017d4f00bd4535b1778c93100b3bbfa5c13797890000000000000000000c79c46334ffdae100c7aa0c24c718b9d0000000000000000000c3d2c7d1a7020a500c5165176a8da29f0000000000000000000bbdc5f8ce80793000bf0eb4dc210434700cfcef924d027d2f00cb618eb47ab62e000cf312c44eb3ecbc00c9bc0dbf2f9afad00cd56e7b9a204add00c7b3a596bd3972900cb36501945202f200c534596d4d21e8f00c75a3f86764573b00bf8f8591ca1a7d500bd5bcf1bbc3523100b3d02672ff0c8aa⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨720,96715,0xc3b48d0555770ee000000000000000000000000000000000000c10c5fd2ee0c84a000000000000000000000000000000000000b94cdccb10ab6dd00cbe9c46f79146a800c778e7cad63351500cb3af5c2f6e169a00c5d0cc508d39b5a00c95aa9de1c1c72500c3c05fe19a0b06100c735a66298643ff00c1380bafd05feb500c35d694168819bf00bb679ee2101d3b700b9652845d3a21aa00af9c935196b4d76000000000000000000000000000000000000c3c8e837c587287000000000000000000000000000000000000c11d95ec339ed3b000000000000000000000000000000000000b9914ef2a2598bf00cfbaaf9151ccb8200c787488e6c60fe400cf1caecaecedd6500c5e37d72028a26c00cd3956b1c620a6500c3d4dfadc20b57500cb17e217f605fd000c149b7050c63a8f00c73bd27722d9c6500bb8a2a7c22258fa00bd42d2dabd3df1500afedd7c9dfc2ca5⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1731,97562,0xcbd442c0ff0e83500c3a782bdc30827600cb2a76216e99aea00c303e69118a671100c944be0d1614faa00bff32a88d79627500c71c173978ec30400bd507b10cac5e7800c32ecc8685a3efa00b74417edc22289000b9268bdf1a62b3e00abc094d3ffbfdcf⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1022,121885,0xbdffa0ba9b8c75800bf0ab8ea314570900bf11e2fb64e38a900b9b54309436ef8100bb061ad128dce0200bb1ee023c552f6136b11dfaa70f8a71d00b374339d1ad528000b3fbd27b8509a7e00c951224f8ba5a2800c38218562aa731b00c757c9d38e084ce00c177605ad08738f00c526cdbaf5db03800bf16c4850b4ea9e00c192af4825d143300bb2e981da02decb00bd412c1c4bae1a100b527695c0d73c4600b3204bc4208abe800a908eb24d42dc79⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨290,118547,0xb9f520e7552808600bb04a4312cc79650000000000000000000b5cbe1ee7011f2600b7147825c7c383c0000000000000000000ad70c441150bdd500afb92f072b2524a00c531ffd18cbdeaf00bf5a537557478aa00c3409e23a4239a900bd5a90c0bb5d2c800c11cb11c16291d600bb0bb0850c16e3c00bd9ae781c8a22f600b733966df2d320c00b974b30477c543600b14c2eaa9b9fe0800af24d7505949f3600a51b7ccc3209c68⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨324,116542,0xb7038e373fe76e7000000000000000000000000000000000000b30a5ae965acb76000000000000000000000000000000000000ab0e60c5a298fb500c1226eb2fd9f05e00bb48e27283e748800bf3613ff91d964b00b95030d4d7ea86500bd1a8dcbe25c3ae00b70b8196849065700b9a51ea78cdc88e00b337752ea2de2b900b58f5966d141e5200ad29705c37f805d00ab34548c8233502009ff955a7054fb95⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨359,115532,0xbd205ec9ed48bba00b74541d30a14ea400bb36616b9a289cd00b54f395256773dd00b91c929934b5b9a00b30b6e722064a8a00b5a40c75a9cf5ab00af266e6c1bc64fe00b177813ac25451600a78c1c791ce213400a716a6bd80f2ed3009b4f0226fb1ca84⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨320,116124,0xaddd93ce32839de00adf08109a03062100adfcef3f5b448c700a99b82a611139d900a9eec778dea526b00ab0f1cc0f020967369fb1c90017bc04c00a34610df891a9a500a3c0af588c5d10500b923d0ca0ed745800b345a015b638cde00b7374835cc6cc5900b14b85a56b8f5c900b517b0f2c5dbaa000af02b3a204b709900b18ab50a05f76fb00ab1e2a790d3d49100ad35bcdbd1ea36a00a505dd49c8b9f7500a1c598dd8683f570097b7cf0f83c1f6d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨265,117012,0xa9dbcc2b18f062400a9ee0fd1b11a78c0000000000000000000a5aab16dbc5ae5800a7019d8588aaa5800000000000000000009d37f11254f6acb009f85a5c44c2779f00b522970b8a2f44500af40bd39b8eceb900b33402d825a0aea00ad44c72423cb8c400b11470ef0ae070400a9fad2741a4a0bf00ad8e5773290ea4100a71f3b87c8471fb00a95eb348d26093300a126bb250fa65bd009f08ebfec34ba690093f1b22a8b6836e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨295,117173,0xa5ecad5772b941a000000000000000000000000000000000000a1ea66e2539721f00000000000000000000000000000000000099d6d95396b543000b121c1052b0a3bf00ab3d9c41b0b027700af33482f2ba9e9400a942536c645bfc900ad157b72484da6300a5fb6db8b37386b00a996656900ed28700a31fd658c43c98e00a5759d13e81b4d1009d083d397ce3db0009b1d0d3be8aeb09008fbf483dccd04b0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨332,117258,0xad2493969d6d58c00a73e5a98186874e00ab35f826020f92000a542bf564a8994900a9171fac2619bd700a1f8e750f4e58a100a592baeb69826cb009f0e11b618d582200a15df935c1085bf00975ccb64ed07a55009701c202bd0ddc3008b262f45833f833⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨291,118326,0x9dbfd2517320a96009dd1b0277e08ce5009ddd6c1e769bd5d009977a95173cb9860099c40a527e61d270099ef8f5b71903f2368f86d289b3a3ac50093213025101631800938d28ed9b27a8200a92876b788b20ad00a33ecc2fb8947e700a7362965e18f16400a13e265e099fe1600a510dac5b6854f8009de56ab3366d61c00a177f5bef444d86009b0596877c88f11009d1ec940ecebef70093cf3d514f4121c0091a12d8eea544ff0087846cbfb611fc9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨237,119360,0x99bbfccd38be4ab0099cd28c397433a500000000000000000009584372ba916d250095d5486f1e5346100000000000000000008d1a99130014f03008f5b47b0f17048700a525d4b1cc23912009f389b8d3109b6300a3313632cdaa140009d3613f8dacbff500a10c213a5030bf90099d9284daf4c0f9009d79a74887267a6009705c3267e616320099443319a75a47d009105ceeeb917622008de799db7710c2a0083b9bedf9d92269⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨268,119503,0x95ca1b95126105f00000000000000000000000000000000000091bdcc537e0774a00000000000000000000000000000000000089ab020a37f0cf800a12334e2248bbe2009b33e883a3f7a67009f2ebe5b25f012c0099323dae5ab4131009d0bcbd16e5bb8d0095d7ec8f68a9d9400997ff47199237ae009305e0067ffea6c009559705fdc0eaaa008bd88b32b5325be008b06f2feb16393a007f8fff593b47d8d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨304,119507,0x9d2462c179818f50097332daab57a257009b2feb5ca66ddb50095317d49bff33b100990c69562da564e0091d48cbd017908600957bdf8645460e8008debb95110443f700914474ae0e7e30500873cbc7f5a5ca940085de1d9116ccbda007b09af1d1e20213⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨263,120478,0x8d9f9fb2ac0b81d008db03435ffe7baa008dbb17e2bb47fe5008957f018da2bf8200899d787f5eb35e60089c516ec4177108367f657410daf92680083074e996c1183d0083695ae131ef4b6009926fb9f2fbf5ec0093329a6368ad8d100972f2036056917100912c88b466fcbde009505f403044e014008dc2831c1b9ab93009162ef3f7dfd6cc0089de3af13a9b71a008d0baaa40d99e240083a55c75cc62679008185752b4d054720077621496ffed73d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨210,121391,0x899d0b034bb4fe40089acfabb710fc49000000000000000000085653e9bfa088930085af33ac1ad52e100000000000000000367d047af0acf404f007f3d3a52b018047009523a85b93c06a5008f2c46304e3e379009329f320ffa8d1d008d24f5ed53d57f30091018f3691315350089b81d4d532cc37008d65736a34838f50085e0ae46492c30500892f8cc517bf52f007fdd7d21c191940007dca80b93c5ebd100739473636e0a053⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨241,121405,0x85ab9c7d499fc68000000000000000000000000000000000000819bd9c3bbe3f68000000000000000000000000000000000000798af56829111ee009120f0dc84f0529008b27f9c541db36d008f27c2abb451294008921e55153bd63d008d01c3a2e0aa80e0085b87308fb2eaf300896c967a1d476160081e31f53afc557e008544799b9bf0f34007bb1012ddb4fabb0079f0e145765e323006f713b8bd739710⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨272,121307,0x8d227548b36b9c4008727ee91851ee96008b2985d4492bc16008522165dca43535008903208b0a4b80d0081b7196f5c2150700856a1781f80750d007dc8114cdc4bf740081322659e2ee8d90077262723921104c0075c80bb74519a780069f2d144d9e97ad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨220,122204,0x7d87b5714c1aad8007d973f2b5a09f66007da173a0635b749007941a48e225c9f000798222328a6689b0079a6e12a93edfaa366f53a16b76b07260071ed148f720e35400735198e66a54fe8008925b04cae0def00083285d4ee32380a008729a3851c518eb00811e9297c28df920083fbc857b37d9f5007da86779e1220d500815417341a03b630079be327dd073621007bfd9d2ffe7cd3f0073895331853f51600717aa4b64859d8b006753c04e3b3f35c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨173,123032,0x7987701f66ab8cd0079966c7d442988100000000000000000007550b6c81e798e8007595853c4fdad9000000000000000000366bf4ade08da2b49006f2b579cd12fa3e0085230abe06a9f05007f234eaa5d8ff9f0083257737ce8fcdc007d189c171ab173c007ff545526e6cbe10079a0e4cbf2e1bf2007d5836540b7aeca0075c38bca954dbc100792293ece07f512006fc08e0c73f88f6006dc2b612064b8ee006386a29995d77b9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨205,122950,0x759790ea08f61710000000000000000000000000000000000007186a0ce2cc208d000000000000000000000000000000000000697d60d111a5b040081212b5432a552a007b2051df6134cbd007f2463f8ed0db640079170ca0b80743e007bf7f9ab2738f030075a3afa6b477237007961059fb9cc0ed0071c9284afe1382a0075386c81b9adb37006b9acca6ae9c90e0069ead0aea15c821005f6721bfa906292⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122758,0x7d23a5665d02fcc0077219021b5ce732007b27538f6bc3d8e007518b2ec14b51810077fd1e0a3e81bce0071a4fbb252458c8007560aa7697c2d7a006db313b2062bcf0007128ec9956a477200671cab570b06a7d0065b63480cc891b40059ec3aff6d5f1a0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123353,0x6d7f31febbfb3f4006d8d75006f72511006d96f97fff2b3860069421ed277c3aea00697d75b435026a300699f016c5f899a5005f7e64c625346a80063039d080b213e1006355c9abd4daa0a00792647f401857ef00732397362ba768e007727992978ab99c0071178dc3ce019ee0073f5537f0b5f690006d9d470684dd38100714ecbdf245d7ce0069b416632f95ba0006bfbec57013855a006389e81035fca4b00616e9549c5ef2a8005754e8646d01e4e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123654,0x697a898d94c9a92006988a11134dee7700000000000000000006548a66a27f656c006589a6f4a19b09e00000000000000000005b852d3e9f5b55b005f1d80d4675e93f00751e0dd2af0204b006f1aadd4d667e7200731ec4117b111ba006d0ed4137145956006fe850ac71a144700699257761dd8ada006d4ecaa5c1c57ca0065b466e4815ba7300691b20f09078506005fac04deb7afacf005d07906ce628e24004d18e728125be28⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123305,0x657c5e0f02988110000000000000000000000000000000000006165808e7fbcb650000000000000000000000000000000000005790ad310e94700007112baca40011d6006b0f756bdd2e5f1006f1477c07859cf10069057910cac04e1006bda8088535cf22006587a38b137be00006949e724acda52a0061a4a9f5b84439a00651cba326389bf0005b508589240df820053066666570f9da0043ae0b628eb9726⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,123170,0x6d092e0cdebcd9000670623488534b7e006b0ac12911c4d270063f839ff4501ba60067c709dffbd26630061747f737a19ae1006533c1f552904d3005d6cf6822d42e29005fdd7832353fab40053d2b305a593e8d0047eeb610869b56000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,124525,0x5d2541ed1165b8e005d367aec5345b0c005d403b4fc56343500577a8ca9f14bb850057f6e5b6756e84100591a0edc1a39829004b205629a7dd790004f6097a1fe68b3c004fe2b081c6c9da40067f85bc695a40420061f037c941a87010065f2cdc932e0230005fd28b2f78bc19b0063992d921792a7c005d46e04cd0b1686005ffc4d9765afe6900592d6544ec31136005b296fe234fab0f005117cd11468ad5f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,126719,0x57fb6191afd93d200590be1b7d19eaaa00000000000000000005335311a1e4110d0053a859dd6e1c24b000000000000000000045b25fe9dc095b7004b6b9509c6eb9980063c861d6e8e55fe005dbd9b9318784190061bab5b4983c177005b99e2681a7766d005f6256e5018ee3b0059154730207a533005bb1a45c099b0c10053ef43342c3c7600057164be88a1733e004d2085a817d54630000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,128384,0x53bb573c31b65e10000000000000000000000000000000000004f28f816732a69100000000000000000000000000000000000041bfe9e0761bf25005f8d3fdea6adacd005981a67faaeabe2005d7c3b557bc09c900575dac620bf96ce005b2bdb06060dfe50053cfa4451ceeedb00576c5bb9dd37a2e004f8cb884d3eb2d80051f20b1a2982f6b0047b2a7765c4a4a00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,129651,0x5b5096a4a3beba200554557ba62f9e7900593e9dc6ba7e0340053233eafd0b56ed0055ee26ebc78fec0004f780892057cb5800532334714b71929004b1a67c2a0328bb004d7aecbb2ca783b003f0bbc362e095f70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 3758627252805642031799733850472707505899399749528905395
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 4571467395379665459304115103238187908355406694538303621
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 5481360806119438932903061126889186827516449930637306793
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 6492723474793564047470215635317968276093396188636544634
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 7610009235106282529218057632660088072922560984711704918
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 8837709898261976352061113626162352371316207054489135652
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 10180355692144836407729071848067718666541782701394227367
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 11642515998928602808612590568214690546458588380368817707
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 13228800384081999395969589041582086715571600683048397755
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 14943859909910106252973767265452446149814597512054649200
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 16792388726968172784077641650412672542606130919009136787
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 18779125936900173135589324046883375700513096399707503297
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 20908857720487805695239239099194750499296966689242070358
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 23186419724944847592350857287304901853975427394800445803
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 25616699704755141460379593940108365559495402384846031282
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 28204640410628494383481028324042731302518233862039224957
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 30955242721436010534582388897708695146455590440309938400
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 33873569014283578215743366302576957191599328989490269952
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR38K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
