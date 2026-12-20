import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,32⟩
def factors := Factors.ofNum 4982 8673 5574

private def p32 : Recipe := ⟨0,65537,0xd1547c8589f83be00d110639e07f9c9900d3547c8589f83be00d310639e07f9c9900d5547c8589f83be00d510639e07f9c9900d7547c8589f83be00d710639e07f9c9900d9547c8589f83be00d910639e07f9c9900db547c8589f83be00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨321,65538,0xd792bd258730ccc00d793f19664c34c100d794bc29a1b105100d7c9a0ad229258200d7d341cc1cf408200d7d8be63bf30a2800d72849c7bd22bbc00d775f76da685e2400d7a02062e34b60a00db05e3e6d01aa6a00d5f9aa3f959b7f100db51c5628ff82d900d74500f7192c78e00dbaa7a7d0497b8a00d795462cfbae9e300dd03261cf24c9d300d7dc39b18cd9f7400dd1dec1ce66a1eb00d7b9edc43145c7b00dba5ef4bd49013000d1043c227604cd200d7932adfaf5b9cc00d7945f508cee1c100d79529e3c9dbd5100d7ca29533c9f88500d7d3ca72370138600d7d94709d93dd2b00d728e878fd3e54b00d776961ee6a17b200d7a0bf142366f9800d92ef3f72c777e500d5fa2a64b0306d800d98704abe21b34600d74555c6657b44400d9ee2012717306700d795b3e723d96e300db2c6cdeeb454aa00d7dcc257a6e727900db498e9d152436f00d7ba8c75716160800d9c2a3969d0bfaa00d1092fb99099477⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨451,65538,0xd79576e9774573800d797e86158b4b760000000000000000000d73c55a9457f2ea00d7471cd021d32df0000000000000000000d33ff20e7aadf0f00d3e434f7bf531e700dbd32af596c095b00d7a784a485ec40d00dbe2a45692e8ef100d7b148e7e89a67f00dbd8e1e19b5a23000d79993cc8b9d72c00dba4fbd9001847300d74e0a41f26cd8100db21418e27ab74f00d52d22b2ccef97c00d529a6f95a4d03200cd12f9fb3ad3f5e0000000000000000000d7964590d6db0c200d798b7ab1d96efa0000000000000000000d73cc842028684e00d747922600e4ac30000000000000000000d33df8fddc4146800d3e26cc8656811000db11d808deb622800d7a8667260039ed00db1b7aaf1c1c8df00d7b23067c7822eb00db165817699b64a00d79a6384f41bed300d9f11fa98f2b32200d74e8154bb6fbbb00d955567f78e119600d52c4d903ca356d00d34e8eeee1b708000cba6693714a901c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨273,71645,0xd5d5368a67341e2000000000000000000000000000000000000d518e80de1af3dc000000000000000000000000000000000000cfdb7c7c618f4cd00db990d8102524e800d761c83f7a919a500db6af1c3577048f00d7342ee7948ce6e00db282339b049ab800d5d8e470d911ca100d9a51a33728a10700d524d26bd7a8b6600d7ad22ffaf3b87500d16890c96c3d20500d140367fdc00adb00c790368d335b1c1000000000000000000000000000000000000d5d4fd8bfedcb54000000000000000000000000000000000000d5172c51046eabb000000000000000000000000000000000000cfc13f6c7aff28a00d9e410f7b5c74e700d7628a21b7e367600d9af04d89bf625a00d7349b504cd089200d960d5c0e6af98900d5d8ad33702f5f000d7f824fede2208800d5231a94e534a8700d7017cdd38568c600d15b5e39e6869d700cf6ee18e801792d00c757beb5c6d500c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨383,79042,0xd91385aa04c6e6800d581206076c56f800d7ba996b606aea100d52b88d735b707000d73febdd074fa9400d38b4c9a0d6b96000d589e9e1f3240c400d1914ad0e8536f600d347d8d5f16f72c00cd46ae56f65291000cb3ab6c0d4023ac00c322a2f6b9576d8⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨449,84800,0xd102fcf326a173f00d109fb6c9935ae200d10e935b4979a1c00cd7774d4f58316e00cdb0339b90b59fd00cdd088c42f3640e48c57802de83ddedb00c9120a7773ac82b00c9772ad498fe35d00d78ef7ce62f8bf100d343d2c6362502a00d726e04051f7a2400d1cff96277fdb8000d580355ffb212c300d111b482ede7c7700d39c9b7d34e754200cde50d2788c7b4c00d1181544227053200c9b50eb97f0836300c79fe146eddf86700bf3c21edc6524fc00d1032d25c15e70400d10a2b9f33f2aa700d10ec38de4369e100cd77d934f8b3f9f00cdb097fb93e683000cdd0ed24326724048c57b01dd54695d900c91284c364db6ac00c977a5208a2d1df00d5ddae2e5dced2900d3440502973834f00d562ff5a3c6e1a500d1d0436f91ec59600d3d0b4e1a8fe5cc00d111e4b588a4c3c00d1f76c98982b1c200cde571878bf897e00cf5bb2fead0552900c9b5890570371e500c5fa3c69bf7836200bf3d74d6459a92c⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨553,88913,0xcd4c6e28c4a4ec100cd551668e51854d0000000000000000000c9de60dc783238c00cb112a85beb20b00000000000000000000c31a0f3219ce5a000c5532d98f03698300d51f91133fc240b00cfca1fa4f74435900d39511a4fca221600cf380a4e3ca1f5900d1f4f70412a6acf00cd5b1a4fe55070e00d102638a770650d00cb27c436649f2d100cd648516de08e9d00c5f8ef9481cd9ce00c3e267b4a2d727c00bb61c97d84ece110000000000000000000cd4cd1283e08be400cd557a85b2ca2eb0000000000000000000c9decf9dd225d1800cb1165ec738f9ed0000000000000000000c3196cea8c696e900c552d64029e362700d359734b197ff1100cfcaaf1109c2cba00d1e96a687f4d8c100cf386a41f54c93700d12fe4f9cc6b74400cd5b7f2f179ac7500cf3bb91299330ce00cb28022ab85de2700cbb84513710f2d200c5f8af498f6329400c32a435eeafd1b700bb5e2d55293a5db⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨593,91206,0xc9a0c9b42a0b1c8000000000000000000000000000000000000c7359be0389ba95000000000000000000000000000000000000bfc5eecc599ff3b00d178caf718bba8d00cd290eadb13d85900d102c6aa27de97500cb8a4f5306273f900cf377f7438f1d7600c9a976de1a61f9f00cd38a67411a155b00c75a2bc1094581300c99e4067104e17500c1dd1e3668609f600c10d3919f93825a00b7525cedaf2d20d000000000000000000000000000000000000c9a13d34662edb5000000000000000000000000000000000000c735a1937a20f8b000000000000000000000000000000000000bfc25e327a4975200cfc5738085cce9b00cd298934a45cfbc00cf393d7c64f13d700cb8ae0effe54a7000cd7a8970c47e7ce00c9a9ec5ef74f80b00cb7e8518d179dc700c75a37290400ed300c7fffa64347680e00c1db3f9cf9bb12600bf4f1f92569279300b7473bae8703866⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨640,92792,0xcd19b432608528f00c96ea49b35b8e5800cb7de619620f5aa00c7dc1a7053055ce00c9c0fc36e0a5a0c00c5eead97dc8fcf900c7b124a777eb79900c36fbf2bbc373c600c5052a7865fe29300bd5b91490f9545000bb47eac871d1ff200b1dd7ff800a61b9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,94747,0xc1f17258baac5e700c30179c6a18119d00c3073956f05590100bf17383c7a96d1c00bf4b38aa682637a00bf68d9e803db9e848b5cf874cd8cc1ea00b92f3728674833400b99aceb4e26b9a700cb142209fc6ab2800c5ac9884558c1d600c96a8b5c470a17300c50e03e7e3d336600c797326f8a29f8c00c30b23e7f626c1400c56c19fc637540c00bf7ba73a608691b00c17524f8fbe5d6700b9dca796704fe2e00b7c5f6160b69f5800af41be2768c197d00c1fa1aa9662a56100c305cdeef74015a00c30b8d7f46148be00bf1e85bf6ec52c800bf52862d5c5492400bf70276af809f9348b70c6ad0323ec2100b93aec3eda0171a00b9a683cb5524d8d00cd45f3ee29a532500c5b29b10173c22200cbabf460fd1b39400c511e89577421ce00c9e0a9d909e76b500c30f78104be5bd100c7adcaec9ca6f8800bf82f4bd54b4ec600c3b87794a7d85e100b9e85cace30921300bb0beeb612cc91a00af5ae80b44b907d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨765,96413,0xbf0c6c974679d8e00bf1583cb0b6b7eb0000000000000000000bb38d19c0295c8500bb71e49ae7888f70000000000000000000b359c14fc407fa500b5809efc81f623100c7320da06b4983400c1d794efc90fa1600c58b0855bc58bb600c123ebf5dfa210500c3b4de8d732a4d000bf1bdad31a5b20f00c188742df5eb2e500bb980419c4e55da00bdbd8611b31971700b719963205c2f2900b50ebd53800af6500ab800075d601cb70000000000000000000bf16896bd96eb9000bf1fba3fe3f346e0000000000000000000bb4a3a46048cd5d00bb83e32619586d40000000000000000000b3c2c6b0fc7c06300b5a5f75bc3295e200c9694575cca4d6900c1e5ae256a7d31300c7d24de6b443fda00c12d27f6154292b00c701d83a4c30bf600bf2622bd6b01d2f00c3cf42a400b98cf00bbaa61c0ac81aa600c106f3d9024ccc600b72d5cded22406700b73f961c00b4f0900abd9ae5715a9fb0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨874,97002,0xbb297e1ce30e6eb000000000000000000000000000000000000b77ded3be598d9e000000000000000000000000000000000000b1136b53e413bda00c34a6df2f1d26c200bdfbd400d406fe500c1a8a23d047be9200bd3957e6aa1d38100bfd5a460c3f80ba00bb31553301a06bb00bdaa6fa7946605e00b7b6d13149b5f7700b9f513e862aac1000b31174ebc2909a100b132f2162f1d06b00a776814aa26183b000000000000000000000000000000000000bb3c10dbb3f17ac000000000000000000000000000000000000b79f7a753219c3b000000000000000000000000000000000000b16a2335c5e224900c5860ba936d393000bf0a67ae1511b5a00c3f53f0266bb04400bd49f079997739d00c3152ffc7ca9ae200bb441ae93b5809800bff75faca07c2e000b7d9acbf5a2c4b100bd27bdb7effbf7d00b33935bb4ab276d00b36a53238fbd13500a7f24a2d4d42eba⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1050,97121,0xc1a30a2089da59100bb24b9f80e3ba2700c10cde69459a14200b96af2b8bf9a2c400bf28572218a86ad00b7640fc7ec4236c00bd0963a324ce31300b3f6d7d17c0ecfb00b9285c9a59481c100af1b294488509b000af5f82152d4184e00a3c50348e30fbb1⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨618,112949,0xb5275b3060ad20800b532b1328a42d0a00b53a2327501765900b122fa7ad9ba29f00b157933c29d708300b1758b44cf5dd5448a7e6e2f16a2ec6400ab2c120155f0d2300ab96af713cd998a00bf2bb33347ef64c00b96ec3933c55ca900bd4a7dc3c44e9b300b783469b6a60d1800bb368fe1f1b75e000b53f35ab315446000b7d7c333e1ac6c000b1888faa93b6c8a00b3b67b8bcb8e7c500abd7ef40c4ca8bb00ab048792e7149a200a114332de2260fd⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨305,111290,0xb13a54b964f847400b1457c4fa276f3c0000000000000000000ad4bb957fe3395000ad862348e797d0f0000000000000000000a55315fd62be44600a772f33bbd1deb000bb2dbbe85af717300b56e2f9845b7d9000b951ebf92d5618100b389666e8eedb8500b745012e89f419500b14d46677ee79a800b501cbb1d9d833d00adad21fbd4818ca00b10adcdb8fc9ae800a911e75504267f300a720d9d321768bc009d37191ac4b259b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,110094,0xad5e7f9e79d7a80000000000000000000000000000000000000a996fae0464a725000000000000000000000000000000000000a3033d6c276590500b73b2eec1ee301a00b17d7cb6fcc004600b5656dcdff4831d00af9fdc7dd3219ea00b35e1e06084d50800ad67e1c18ec1b1300b11c0c0138e4f0500a9d1cb43da6463600ad2d440a8eb533800a50338beb69e83000a340abc4e799a4c009925b7b1b746281⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,109603,0xb3548edf575957400ad99bc0f327bb9b00b18391b53574b3400abc01028d575ac400af7bb668d8255a400a982299685550ab00ad2f107b18c185c00a5d840df63ed84d00a92ca9bddda53fe009f880017e2f990c009f34d11eb25ef490093d944d6057a7d3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,110499,0xa572df223e6483d00a5808950689a90300a58982d1a239d1100a1653a0bba6133200a1a8019d6abf51200a1ce0e6fdc029344899009c2f13e7518009b5322c1251303c009bcc7b749fb542200af73a0a67d7a03300a9b9c2d382a4c4f00ada1e790128201a00a7dbcb3673ea91300ab9023bb05e449600a58fa017efe9b6f00a9315cdc1d7de0800a1e6339d030ac2000a50f38676af7c4a009d0b5fa7d45b3c2009b1d832d5a114c100912d18156de8eb6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,111554,0xa18a3fc2c3913e200a19809d492b36bd00000000000000000009d8e694d5d341ab009dd798ecf2970bb000000000000000000095804546d4d9bf30097a7f20617d275700ab8cd3c275888c700a5d222012c2693e00a9ba928dcea39aa00a3f250eb6ca448c00a7a66307666cf2500a1a1a96dacdda0700a5484e69f8086f4009f043e344f4d65300a1443f9360d4ba900993864db7a01efc00975467c53874117008d609449bfbed4d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,111806,0x9db2b431bd7cdfa00000000000000000000000000000000000099e43b6d9065995000000000000000000000000000000000000932b513e0c4091000a7a77856d041cf000a1ed95ce9631d3a00a5d82202784bed600a1082fe9925a48b00a3c4ecc0f76b5bd009dbe649831a8aa500a1651ab6c4e216d009b1685b04283eda009d6c46627cd00c200952a8a8f910cdb900938093e1a7c2e2e0089532e745275995⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,111947,0xa3c93b07b2a563a009f0865f7c1d864300a1fcf7a61bfc10c009d1a8cc14e1650f009fe679bc61bda470099da1c191b16e33009d798cb33d8ba35009718a30fce7496500996bf5f388814d6008fc912c697e0d3a008f76e5bbc667a5d0085153ed6998a81c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨293,112985,0x95c4afd9ced79010095d576bb1c623320095e07b7c3cac1cc0091aaadb81a9859d0091fa0bd4778ba5a009313a267f8ea5954889348e86b777293008b90567b0e8df67008d0ee9ff58b7c31009fef181a0e92988009b1af269e90d71a009f1027753e1cd64009929c85552dc044009bfce58fbf85bd70095e7fd3f12d176200997b0ec55293787009321fb9337d548e009549feadeff2337008d3a35ee7842895008b600af4e86ed7b00816b3420588c86b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,113927,0x91e135feaee29010091f214576bf35e800000000000000000008dde6bfd5bfe09f008f1ac95905b169e000000000000000000085d4d88b3b500c70087f9e6c7683021c009d065e98183cbce009728be43ea4e24a009b1e8bb38e1aa2e0095369ca6329fd9100990bc7c027cd6a20091fdda547e7ab5a009598067820c0744008f37e4731b3ce9800918c7ec24ffa3310089728124ef01f760087aa115df1fc989007dadccaad9de8ca⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨270,113979,0x8f0a0096fa277f00000000000000000000000000000000000008b24613b10e6f54000000000000000000000000000000000000836f5002565c93f009916c46266db6b20093395b7b4a00116009730f5b55dd93530091492bc75cd852000951f322f9d57efd008f1124ba61a2ac90091bd3cb392de0fa008b4fd5942b6a4a6008dc048bac915b63008566e733b65bd900083e471ab859ede30079a22a33fd8b0ca⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113936,0x952c9758d75f435008f4fc3d993feb19009348e26c8786b0f008d60c3dba8fdd340091353f0497dcccf008b2367ed1b5978d008dd91f8b708aa010087552bce4f7534b0089c3ff16cea3c470081195d3fba5cac9007fc89073cd6977400754618f92438a69⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114569,0x871b7bd90602a640087255b162ffe91100872bf1a38d3c8a800831024095da7b3200833eac28efbb237008358fa5452ba92f0079a3331445342c2007d0ae91fc44c470007d5c2186ad2782a009142fbe43b574cc008b67f3df6bbc513008f5e5afc5623c01008975e2036653e79008d441ace42c73970087304e86cd149dc0089df556cac951bf008369826d7036d6b0085a4c224b28c937007d8fa502f065d59007ba4fb67be7a4730071ccb8c3e3fb014⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114880,0x83280955e9ff30700833232db4ac41bf00000000000000000007f270100a6f1c3b007f5b7780aaddf7c000000000000000000075c3ee6829e96b700792df36ea1d3913008d4c6ced76839020087717424d468991008b67b88cd999fd500857f4b4fdc4db9e00894dd890582141b008339311363a0ff90085f9e8544297799007f7ded26f9612070081e9ced40df474a0079bcadec215a5b40077447d174f8d1640067f2756af7eb3bd⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114596,0x7f37a63af0f1f610000000000000000000000000000000000007b4ccde865b584e00000000000000000000000000000000000071d928d664589180089501dab0f929110083757b8aa7a612700876cf0623ab95330081854d5d1571e56008554ee0ca558909007f401e7b772749500830503eeee0ac5b007b813533c2d4ade007dfba0996ae91f40075665d9875274ab006d9aeb3129b4f4c005fce41e6a8e5fe0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114599,0x8554d276473c56b007f7ab146e9f05260083714cb163c61df007d8955314810740008155d799ecd614f007b3dc7a2308e279007dfa588e5e1459900775bd2e1983110b0079b4d4332d75890006f1401e36d3f5080063dca6c8b12f94600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116098,0x77044904cd030cc007712fa5b4cd65d500771b4c09d1a1dcb007174dbf6c4ad8c10071eb5e169ea5ab3007312db0ed39c9b70065550bd640084b90069a10c5e8cf523d006b1d76c9a61c405008152a76be2a1fff007b7631376e7337b007f67e2f39ed961c00797ae9bded23e4d007d3f563ef4a9afb007720f7290785f210079b0a7092647f5800732548fd3db3ab400751b4073008bfae006b4af34b07f0ea40000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118431,0x71cf3f04aa5be230071e7fc9d14d872000000000000000000006d3c3a49fc7557c006daafd556520f5000000000000000000006100e3f6d8173ee0065ae0c150c5f3a5007d3de298d3bc92200775c3b57bc94428007b4a6d7b066a3f9007557ea16688cff000791d075d3e706600071f860de8fdc68300757ae631cacd83f006def35a0189572700710fce0805fd86a006755440352bcd9e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120178,0x6d9f917fae87f130000000000000000000000000000000000006938661f6219ae60000000000000000000000000000000000005d08e5bed107ad000791d67959f5f99e007336a809d94b8250077244643dd040fd00712df53a6f4a0e40073f020483f0537d006db1a32a55478a2007147338fd93891e0069995643c19fb94006bf0ce7945ff3510063010e47472d39b0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121434,0x73f1a10e81d39ec006f0d97cd5430a820071f7bbb87664ae4006d029a6122c1c5b006fa43e347975f37006969ad467743d75006d0ca1b9cade4f900652da5489e7817800677f61e5e9f5d7300593cadc698aab860000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 521388813556198387792518638542871439001521732385453402994172

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
