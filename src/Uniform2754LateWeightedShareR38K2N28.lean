import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR38K2N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,28,38⟩
def factors := Factors.ofNum 5537 10713 6256

private def p38 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d55075619e873f200d55075619e873f20000000000000000000d75075619e873f200d75075619e873f20000000000000000000d95075619e873f200d95075619e873f200d1a492ba06290ef00d15075619e873f200d3a492ba06290ef00d35075619e873f200d5a492ba06290ef00d55075619e873f200d7a492ba06290ef00d75075619e873f200d9a492ba06290ef00d95075619e873f200dba492ba06290ef00d9014856b0e6bd3⟩
private def g38 := p38.grid factors row 38 Table.last
private def v38 := p38.nextRatio factors row 38
private theorem ck38 : p38.check factors row 38 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h38 : Suffix factors row 38 g38 v38 :=
  Suffix.extend p38 (by decide) (Suffix.last factors row) ck38

private def p37 : Recipe := ⟨737,65538,0xd5be851109a93c6000000000000000000000000000000000000d72241109b57322000000000000000000000000000000000000d74dfbe5e00ffd600d903b3c3ea1a74600d3f8e781cd47a6900d95aa383ed84f6000d551173420668bd00d9cdfe9a0a072bb00d5bef580d03b57200db32a55638f07a900d723c3df3a2b37e00db8d9279ec6432f00d75a2d7d899d5e300db9935ef771e0f000cf88fbce8b752b4000000000000000000000000000000000000d92200faf1b8d48000000000000000000000000000000000000d978db339ff549b000000000000000000000000000000000000d9b0ff426c824a700d7728774465870900d7481c6cd40afe200d7ee860adab4d7900d7b60063ebefe3c00d94967762ec3cf900d9224a7fc7ebb5100d9b4ad1279596ca00d97ad50b6499fec00db191ad63b75c9c00d9c0f17d0a3535400db0cf45641123dd00d1ae9598d1b0bba⟩
private def g37 := p37.grid factors row 37 g38
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 g38 v38 = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) h38 ck37

private def p36 : Recipe := ⟨1025,65538,0xd98dd32c3d4107000d94954f2f38332900d9aed9911405a1f00d961847dca342ac00d9beb758f3992ef00d96357d38c7cd9800d9a958e2221258e00d938a4f737f151f00d93910b25db6be400d7297cd45bdd34d00d3101015a3990e300cd8fc05017df495⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨453,69836,0xd7a8295dd82acc900d7ad4d8fbba243900d7b0c57cc0204df00d5df59d659a49bb00d702ba8cbd9567400d70e132881d924300cf2c2d699e03ae700d1dfeca5545bd4a00d34e1615a6bfd7400dd60ecc766c2bd300d933c51227f2f5100dd4129ddf12fec500d91331dcd595eee00dd0d2d7aec9eed500d7b335c1740d21300db8841eb81bc94a00d71574b7f969a6300d997fad26b9f0f300d386c3dcdc12a6a00d1a732804b0b90500c7f32c9dd49414c00d7a96c07069892900d7ae9038ea1009800d7b20825ee8e13e00d5e133c1899563800d703a782558dcb300d70f001e19d188136cf36ff24f15e93a00d1e3caa86afb92f00d3500517320fb6600dd01802b54912fc00d9348f8fecc0a5b00dbd63f811d1387f00d913ee7914f790a00db8b8045e43708b00d7b4786aa27ae7100db21ab42e13927300d71661ad91620a200d92eb5f4457500800d388b2de676285c00d125d14d333826800c9020ac19b5126f⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨671,77738,0xd5754ec6d66341900d57a6c2a1870ec80000000000000000000d368a2f66640b1f00d386d6c16eb9aaa0000000000000000000cb965a8bd92acce00cf18ae84231c0cf00dba536103132e8f00d76178dc12472b600db562bfa6b2f63100d7186e28c2da7aa00d9f71846088ac1c00d57e0c8cd7cc99800d93cd48ebcb605300d39b348a8ab6f5b00d714e8b5d94c12700cfb0bf5091c02a900cd5917958375eb200c505bc4df22b8ee0000000000000000000d577bab18769d5d00d57cdb3709293260000000000000000000d36b940159a045600d389d8e965eb0670000000000000000000cba78f07084a98700cf1d1b841e05db600db359648191d0d300d7636f999471a2900d9f92eb6cc959ee00d71a11611dcb13f00d974ba4255f26f100d5807dcdd0b32c200d7d80d9a9f10da900d39e41d4870ae3400d59ebfff6f3cfba00cfb58a280d1ad7c00cd0195cbcd13a7100c5080abda4e5b7e⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨715,83264,0xd315af56a66b17c000000000000000000000000000000000000cfe8287764e053b000000000000000000000000000000000000c93dea033323e3b00d97c6dcd5c20cbb00d5370cde35e606000d91f6a6a631128400d3c8fd602ff943000d78354c0cb6f68700d319424ccfa1fc800d5b69ac3936008800d1077a94d9c101900d34659360bbbf3c00cb7cffa76b7412300c972cc6774ea2c500bfc361ccc9b6f05000000000000000000000000000000000000d3189a95270e065000000000000000000000000000000000000cfee681c23e2ec0000000000000000000000000000000000000c94b0e366ce154f00d918f3cbe3720d000d539da2c3da8da100d7aaa5fc675072000d3cd557b4ee8acf00d720a1207abf51800d31c3267bc3276100d548fd6d9c67ee700d10ab248fe53d6200d1ed6e9b00381ba00cb8486990313cef00c91928cbf2e0a5700bfcc9063ff49361⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨786,87558,0xd5aa5c9784c7a9b00d1d324f2b5567a500d53287d9d23efc900d1433b87ae7152e00d381c728be94fef00cf6c22db0e6028700d18d3479b277d2300cd25952697789b700cdee18dd2c11af500c5f7addaf7aba3500c5020fb498928df00bb2e7cfe7fa22ab⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨671,91530,0xcb7bd09a4916e7700cb88b34020eae0b00cb9129b5426320000c7a857400d53ede00c7fb5ea066175e600c91556d333ee28e00bf258f4113785d800c1a9188965080d200c32281b356617bd00d380e20fd498bfe00cf2f0ec0e2c79cf00d3058ba2bfec44400cd8be19b8df332b00d130af5014f8eca00cb96edb3788657900cf17adf6e87fd7d00c924596f847f6eb00cb16a51a699e99d00c35237d0ac972b000c11487c58697d4600b7801304aa0280700cb7f085b892b34a00cb8beb0160ff2df00cb94617682776d300c7adf3a129136da00c9007d80c0eb6f100c9182503c1cde8c36bf3f125b537b33600c1b177b6ea284a200c326b14a18f19a500d38b8bec9d61b4800cf3116cfb634fca00d30e998e590117000cd8ea4a060af53e00d13d1e55e926ef100cb9a2574b89aa4d00cf26c6008e14c4400c92727a0125f2e800cb306e6126d68c300c35667676f2749700c12924c37dd6bb100b78a4f626a16ed3⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨694,94900,0xc79513630e8569200c7a2c647e8652eb0000000000000000000c3c72013134776a00c51044037fd0fc50000000000000000000bbab3230bf2ee7c00bf042e39b322b1800cfc156626e0562b00cb5c8f42739bde600cf261d6d67daf5100c9b56e0f3ff37f400cd48af79de612b200c7ac52bf76f280f00cb266c31b741b3700c52e2770bf30ed500c741ab305b0544400bf8434ee482bb9800bd4535b161f4a9300b3bbfa5bdbacc9e0000000000000000000c79c463343f972500c7aa0c24badbf7d0000000000000000000c3d2c7d19227db600c51651769d7cbf90000000000000000000bbdc5f8cd2ffda500bf0eb4dc0e15d9c00cfcef924c79534300cb618eb4738032500cf312c44e4f00c400c9bc0dbf25584fa00cd56e7b999adebe00c7b3a596b0d595400cb3650193ba19b500c534596d412627b00c75a3f8666eeb9800bf8f8591b0da64a00bd5bcf1ba6890bc00b3d02672c3b2a78⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨720,96715,0xc3b48d054475033000000000000000000000000000000000000c10c5fd2df6468d000000000000000000000000000000000000b94cdccaf18797300cbe9c46f6bd6d4200c778e7cacb910c500cb3af5c2ed678d800c5d0cc507e6bfc000c95aa9de0ffd7f900c3c05fe188c542d00c735a6628b2f1a900c1380bafc08e7c600c35d69415498a5700bb679ee1f4267f700b9652845b70c4ba00af9c93515bba05a000000000000000000000000000000000000c3c8e837b27c063000000000000000000000000000000000000c11d95ec23154ab000000000000000000000000000000000000b9914ef2827947000cfbaaf9145d4f9100c787488e606f35000cf1caecae45d2d200c5e37d71f1f840100cd3956b1bb2bfd100c3d4dfadaeb949a00cb17e217ea15df600c149b704faa5cc900c73bd27710dac8f00bb8a2a7c01ca42800bd42d2daa36799100afedd7c9b630eec⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨1731,97562,0xcbd442c0ed9df8900c3a782bdb1010e700cb2a7621626139d00c303e6910c6193300c944be0d06eb86700bff32a88bbdd3ec00c71c1739692971e00bd507b10b2bc2f900c32ecc86700c89000b74417eda30647000b9268bdef0d83be00abc094d3d7e82fc⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1022,121885,0xbdffa0ba2306c4600bf0ab8e9f46780e00bf11e2fb279fbef00b9b543089f29c4300bb061ad0d39f34400bb1ee0236e5045236b11dfaa6f8b98e100b374339bf4c18e400b3fbd27a51f152200c951224f57cfc2100c3821855ea7552600c757c9d354bc3c500c177605a8c631a400c526cdbabdabee700bf16c484cdc578e00c192af47c96b1fa00bb2e981d480bc3600bd412c1bdf0301200b527695b6febc5000b3204bc40863d5900a908eb20cb1bb72⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨290,118547,0xb9f520e61cf5aea00bb04a4308f0e80a0000000000000000000b5cbe1ec991ea2d00b7147824d3a1c670000000000000000000ad70c44037d563a00afb92f034e2f77e00c531ffd10ffd3f200bf5a5374c00e89f00c3409e231520d2400bd5a90c0141260e00c11cb11b834d64600bb0bb0846d3fd9d00bd9ae780c43528400b733966cf91600d00b974b30317c17f800b14c2ea88a1519900af24d74e33c4a6d00a51b7cc1e8fe372⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨324,116542,0xb7038e35c9b0573000000000000000000000000000000000000b30a5ae708c4ca4000000000000000000000000000000000000ab0e60bf151390c00c1226eb1e81262300bb48e271345ffd300bf3613fe4b35c8e00b95030d35967f2a00bd1a8dca872eb9900b70b81950b3e81600b9a51ea507aee1400b337752c33c47b800b58f59633a35a4100ad297056f74536700ab345486d8a3725009ff9557ff054316⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨359,115532,0xbd205ec788e04c200b74541d02984f6800bb366168bea2f9000b54f394f00fd15a00b91c92961e9d56d00b30b6e6ec96402b00b5a40c6fda82b7b00af266e6691ee49100b1778132a8c71e200a78c1c65d7b12a200a716a6b25f4a9c7009b4f021bfde1002⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨320,116124,0xaddd93c08dc0daf00adf080fbbeeaf9b00adfcef31524153c00a99b8292d7acc2300a9eec76414426cc00ab0f1cb618b2683369fb1c8f13227f6b00a34610c0b29dee200a3c0af33bec5b5900b923d0c4d24d15b00b345a00f7b1834000b737482f8fa8bed00b14b859e3ba995700b517b0ec1d76c5500af02b39af2abc0400b18ab4fdea546d800ab1e2a6ded5164900ad35bccc58ee66d00a505dd358ea16d100a1c598cea0f29480097b7ce876955f9c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨265,117012,0xa9dbcc0f2d7d01500a9ee0fb55dcc81b0000000000000000000a5aab1450458b6f00a7019d6fe1a4c1100000000000000000009d37f0fb832b7d2009f85a57b3c9d8c300b522970090e109e00af40bd2cd43e4a200b33402cb348c7ab00ad44c7156b9a76300b11470e160206c200a9fad2577f3764300ad8e575a68c168000a71f3b7147dabc000a95eb32824a758000a126bafa424aa83009f08ebd4253e47c0093f1b0f326034d1⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨295,117173,0xa5ecad1447e34c6000000000000000000000000000000000000a1ea667a8052b1700000000000000000000000000000000000099d6d83d19212f800b121c0eaee6f8ce00ab3d9c22f504f6300af334810706000400a94253499019d9300ad157b51f1a0fe900a5fb6d74eec0ce700a996652e4e490fb00a31fd622e3cbf5600a5759cc4aec6407009d083cd0029833d009b1d0cdc8529d54008fbf451b16d6207⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨332,117258,0xad249357d7e418900a73e5a4f26039c400ab35f7dc8311d0600a542bf039a164d700a9171f5eb7811a500a1f8e6afb529e1000a592ba5e8d16f88009f0e1135a4dd78200a15df87951dfe0700975cc9a42254b8f009701c113a1036aa008b262e65bbfbd6f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨291,118326,0x9dbfd0f3752a57f009dd1aec3cb585e9009ddd6ab7048e48d009977a769ed3a8a80099c40846a3d204a0099ef8d3ae3fdcb9368f86d131188fac50093212d179b29a3200938d255539005f700a9287625b821acc00a33ecb884003d2200a73628bc2e0b00d00a13e25a189a2ada00a510da14f617493009de5694936c429700a177f4855df9d8a009b059570a477c97009d1ec7b61a7bcb90093cf3963e6e27390091a12c3a3137dad0087845ef7118f2b6⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨237,119360,0x99bbf9db35070ed0099cd25c74e597f50000000000000000000958432eb28ecc740095d543ef4c9028800000000000000000008d1a96cf0e88fae008f5b400e50c3ce600a525d3724bc684e009f389a22aefa40000a33134c1f8d1a43009d361263fd60ae700a10c1fbceb034470099d9254a4eaa926009d79a4a3843c2b8009705c0d1d41197e0099442fa879556f8009105ca85612912e008de790ef8953af90083b99ddbc92931f⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨269,119503,0x95ca154c25ad9f300000000000000000000000000000000000091bdc2c85f3716d00000000000000000000000000000000000089aaeb3321a2dfd00a123323e49d8648009b33e58afa668b9009f2ebb5005fa1a50099323a5ce0bea77009d0bc8aa212fc080095d7e636866819c00997feecb7ff769a009305db0e85adcb400955968dd1f4103c008bd8783a4f41c41008b06c4bc3cf9e90007f8fc0a64817027⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨305,119509,0x9d2461eb4e6a9170097332a664c978c1009b2fe95d4412aae00953178d0404efb800990c6646a7786d30091d48304ecb295a00957bd869e790180008deba8d1955df1800914469ad0e357ff00873ca32fc888b720085ddb5a98d85969007b0960ff27eac19⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨263,120482,0x8d9f907911c0cdf008db024a45a81d47008dbb081742d7c6c008957d9e18bbe8ea00899d5ff2d6553a10089c4fd0b6e7ec46367f65382f2e1119c0083072b789452aea0083692fea8e3e3bb009926fc01ad16e2600933295ea14c75d100972f1e2a99b034700912c81c0c81c18b009505ef9c78226dc008dc273293df42dc009162e42453ba52e0089de203877d5a4a008d0b99e3ae232840083a52cb3983e8090081851ebb358de2c0077619465ce08dc1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨212,121396,0x899ceea4b97c6b30089acdde126b094e0000000000000000000856514878847b2e0085af06414fc165700000000000000000367d03ffbf9b649bc007f3cf2a1eabb956009523a3a33283ce7008f2c3bf81ed51b6009329eacdcf76945008d24e83cffe55e2009101840deb623300089b8001d454ee3e008d655c12462cd140085e07ea777436ff00892f6b9570d3b14007fdd25faa8fea58007dc982b3362b141007393668c723eb50⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨243,121413,0x85ab674c88fb3c4000000000000000000000000000000000000819b862e80d4ef80000000000000000000000000000000000007989e1438e67757009120e7d645cdebd008b27e64f1a19a01008f27b3568b3f90c008921cbd17da4d37008d01af5cb15cbb20085b83d34a942cb600896c6bfcde4e7120081e2c7350c289970085443c000a2107e007bb0601b4f854a20079ef3cb14dd1b9f006f6f52ccf28d1a6⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨277,121320,0x8d225dba58ef59d008727c67ef3401e3008b296332e96aa22008521e3e9a837d12008902f5f6a2fc1e80081b6b1309abbaf1008569c1e42807a4f007dc7696d6bc431f008131ad8dc051bd6007724f380f9ec58b0075c4e76ac86f08a0069ed3f26e6619ef⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨230,122229,0x7d86f0a2f82ebbe007d9676acaf507c3007da0a8b5819ebbb0079408aa1d5d233a007980f0893f569b80079a5a1fab23c85a366f4f46add795fcf0071e9833749de21100734f70ff4b6620f0089257d31dfb51830083280bc9b38dd3a0087295b636a529da00811e2e06de46b990083fb1b90910f48a007da79ae8730b06e0081536d001a619580079bceab8b2bdd9e007bfbc724132550d007386f102390d1280071750cb09e36f1600674cc62c6cc54ae⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨182,123081,0x79862d364d4d024007995239ed3245c70000000000000000000754edb7a6bda70c007593837eb6ebb8300000000000000000366bec501968bb687006f2841f7f103426008522c03a2efc7bd007f22cea127ffd08008325079b08b279e007d17fa38930f078007ff430b317dca4800799f97ce7c8d2c9007d571e79ee627da0075c170ca39a21cb0079210929c842ee0006fbcb6df0d48934006db9f5229d446d800637d3f93657ff66⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨215,123028,0x7595a0bb88712820000000000000000000000000000000000007183b0da3cb313400000000000000000000000000000000000069760c5e8b26de6008120b5fce631a1c007b1f90ba72909d1007f23b5c58efee80007916177f7114477007bf64d3b3de34240075a1b803e4bbc1200795f57e286336720071c604905dd2f3a0075361d20d03ca4c006b959eaf13aa7550069dfd5e20a049e5005f5cf429e59a86d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,122869,0x7d22efa734cc2bf007720753ada506e8007b264da96d1ce640075174fcaabc61010077faa96d81be71c0071a22f498cd089200755e46956bbf876006daeceeb15ba0e0007125d57ca5b3eb0006716b14c9439b7f0065aa5449aacd45d0059d9fce669723d7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,123493,0x6d7b90d6fa279ad006d89bb9391640c3006d932fe0cfd926200693d96f1d18f17300697858c8d1109b5006999903f51b29ab005f73dab6024a5c40061fb11ef74de4a200634dfbefc27a02b0079250f0f2b0baed007321f2d8bee809b007725fd2e32463b500711594713d252500073f1b7428f91e7c006d9972ad834c2ad00714b80cd4ca15900069ae7042a59c40e006bf41292562b28b00638102336f24a300061626810b37a9da005747cb4dc85175b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,123821,0x697ee2dafd54fd600698cdc317d507ca00000000000000000006551a182b3e356b006591e408395465c00000000000000000005d059266c75308b005f3add4042d44d80075202202e646ac5006f1cbf7afa13f19007320e274589f16b006d10e519bcc7df5006fec6a21c857be20069967df4da96eab006d52763562320ad0065bc27c8032fb760069217b3ea76dd6a005fc646326573aed005dafebfa9c2076d005385745d9c52654⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,123192,0x658b37041a0f244000000000000000000000000000000000000617f01ae30ff03b000000000000000000000000000000000000594694a5c1c4292007119d5f8c32efc7006b16b06ec085dc0006f1c3f1d061b71700690d31a5b6129d1006bea3d9f797892300659680dacf30d9800695858501a762a30061be0eaebc1e66c006532f6d1a71947f005b90e84369ea5e500592c98ce09a5d1c00493d36678e3fa29⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,122705,0x6d13186a16e0ad000671021c4193b0bc006b16356553829c2006507805c532808f0067df7f14acef06d00618b5e3fd660de000654b49462994268005d94973bd408a0a006110cb88793094b005585aa3d0b452b1004f2113bf21d7bdf003fdb05a5fc0fd21⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123595,0x5d448a0893e6b1f005d56d1bafed47dc005d612b63d9c0bc50057cc72337c80cf700592b25d91feffca00594d14b02e6dc1e004be6195d797d17e005126f8259616e9400519397a70c1e63100690a9dc358dcccb006306ea6be8eb90800670a4cac6a105a2005ff4853dfdf6dad0063bd0429475d70e005d6838d078339c900611f27d45d5716c005962849d826beda005b7f09acb2200140051d3cf45867684e004512611e63c3dbe00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125188,0x59284c69aa95146005937b51b8fb385d0000000000000000000539fa400fd4e09d0055115b85fe1c0930000000000000000000476e268311c2b65004d3029c4477f5880063f175891341cee005de7d645ebf803a0061ea1790630edab005bc95e3eb5d6567005f932c2a516ac92005941eab6291cd71005d03cf4df7d259b005539bd943305b9b00577eb2518b04349004de27c45cbd36d90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126184,0x5513a0e0f1f19d60000000000000000000000000000000000004fac99b76c37fbd00000000000000000000000000000000000043799019b326f5c005fc44b76ad2c8910059ba03ef8e99a7e005dba47fc8b57aa100579b526d5a8e6e5005b698d0cc18135900551f0541bb8793b0057d31274f01646e005110c0819aca89e0053690bee22e5b2b00496b9ebc8bd7b0b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126888,0x5b951990b2ebcaf00558aee272280b8e0059898128f504d7f00536c9e464eb6b3500573de9998f6dc8c004ff2b78e3dafc2b00538f2dde59f34d6004ba71e8f2b16b7c004f1c6f7988c75db003fc35e262755cd00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 1375631908884233666596478055660333834628743788422955783
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 1637812690496326055469616889035583019140611904506459171
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 1925332732991325292796897660071658943683423996826869845
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 2238777006447112520949950459875486299909831818811642335
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 2578733498549517307013947690700753035869270087986221385
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 2945793149822219924764658532371177600728437793512677371
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 3340549795130922053429946672051277136979350749877977468
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 3763600111382658222815476299493329378944283818137074141
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 4215543571341289454751625375892805748547232831127579625
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 4696982403480467885172733862800024445502150969538651961
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 5208521557795683156355823344372726699895045406544732115
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 5750768677497394624859533234037071533765805811165247859
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 6324334076507714636957187325681306170494069696660124250
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 6929830722683634095348070381884302629092859818770696479
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 7567874226690369206851744386559811213592119436160514486
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 8239082836449054698261163196314807009665645209721058171
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 8944077437083711060413911120632994426735552660247207849
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 9683481556293168775844126185419143747950131373567748161
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR38K2N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
