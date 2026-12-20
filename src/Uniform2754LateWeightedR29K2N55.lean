import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K2N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,55,29⟩
def factors := Factors.ofNum 4294 5322 4478

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34e4a9da399cda000000000000000000000000000000000000d54e4a9da399cda000000000000000000000000000000000000d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨64,65538,0xd57ca0c51a9c95500d54eac341f10f1200d5fbfcf4ff03e6600d5bec3dcd290a5600d7527514f26f87b00d7282b44f63e5ad00d7c138c60dcae3700d783102a3b5920800d922a2bbe988a7e00d7ce553013ad9b100d91f0a08e53605100d1cc0832ca5ac21⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨52,65538,0xd77abcae6f1814800d77d5b6aeae4ba600d77f13f02367dcb00d73d53e9d6872fc00d74b02d5816eeb300d752cec017ac45d00d1dc9c66ad4729700d3f5feffbd73bba00d5428ea6fc3245800db7fc348f4f70ee00d7609f1c2ba551200dba02a2e6e6470000d77bcd3d5fe755b00dbb0e2fe1e664cf00d780400fc73f22300db9f648f70bac9200d757c1498d2175300db3d09f1876cfd500d56e5a20527640d00d5e355e70aa91b900cd64434b4045ca200d777140a1ec928300d779b2c69a95ce100d77b6b4bd318f0600d739cf0357a890300d7477def02904ba00d74f49d998cda6500d1c6d4a31c0b7f800d3eb1b1df4d5e6b00d53d1cb617e35b100d9134cdd055a43600d75d718687ab71800d92af72261205fd00d77850f4ccbce4500d9377e5a1b1a01b00d77c976b76f035f00d92bb3b1883bb4100d7543c630e42d5b00d7c92632891e9f100d568e82f6e2756600d349cad682727e900cd50a19e8297966⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨58,69321,0xd5fa76902c6f38400d5ff578f76f48e70000000000000000000d53bc89313936a600d54d114a8d54e5f0000000000000000000cfb43c40060b2b100d17ab9034d243fb00db91177bd1b24bf00d75edba6d11464900db712dbb2847bd200d73dd79e7b4d42200db3b64e56ccfe8700d701580e213ee0e00d9dc34633692e2300d558493f0df984c00d90ad2dbf25d12e00d1fac6d2bd64bcb00d1f1f4278fd1a8a00c9bbd676a0cacc50000000000000000000d5ee4f8031451fe00d5f325ab0854d0f0000000000000000000d530f2683a90bf900d5421702d35faae0000000000000000000cf72b2e29fff82200d15846f9140a70100d9229a63423e7c300d758139ff90d84300d90c4fcd860d96000d73749d90a0d6e100d7cbd35ba08b8b900d5f676d6f9ad33400d75ca5fe660a30500d54d380cdc1389c00d58786f5348f0ce00d1d74e034d2c28100cf645ba2d21303700c931242ec1251fa⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,76976,0xd3ed9ac80cfc385000000000000000000000000000000000000d30a4de684bb298000000000000000000000000000000000000cd9a135ca3476b900db05383d827bd3700d5b8ad1f378a46300d9af4beede8486400d563e54599b6bb500d9446a5e75953c800d3f2903441d9dea00d7a70ca84e94f8600d3188a92d7c3a2700d58ac9694c947bb00cf3c3328a472a1a00cf44bdaa26a152c00c5f6b7d4a04a574000000000000000000000000000000000000d3d3fb6d78d01c4000000000000000000000000000000000000d1eb459db27f390000000000000000000000000000000000000cd3bf59a55a159400d77d2cb8250270700d5a8b4f4cbd28f100d73bf6d4896683000d55535395e3f21200d5dcedfe6a8d83e00d3d8d6312c4d50500d538909ed2f2b6100d3038bf3b8ad5e600d324c7c7723cfe900cf091b642cbd95100cbd717edb32c39600c545962cb38d83f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,82698,0xd572993eb92a92900d386083edded2c500d51e2dff40a7bea00d320bfa5071b29b00d38ca71e202df4c00d1662e896b0812a00d1d5a164ba4084d00cf51ca71e81cc9300cf7e73329fdad4000c9f8656a07e80ea00c908ea966f5f0fa00c130df4105231ca⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,87223,0xcdbfb0e77d517a900cdcc5d9cc91bd8500cdd4b0a4db8b65700cb385afc89b8f0d00cb681f02a88cc7500cb83565f200f47f00c363831d2c7bc1500c5caf04f8367d9600c73389ff9adf09900d57695eea8099c900d12c9934db7e8b100d50ce4f12fba76400cfa195e1c19771600d352bd4df90bdb300cdda5c80614e3b500d15ec574f69599a00cb949b9bf1fca5f00cdcab29eca083af00c763518034a79fb00c5b4aef4f6dee7e00bd573d173d6e45000cdc0c67b6b23e3500cdcd7330b6ee41000cdd5c638c95dce500cb396da12eaa58f00cb6931a74d7e2f600cb846903c500b016cc36aefc6ed14f0100c5cd64973f3f6ec00c734c42378cad4600d3e7f818571ceb100d12d372d8d5accb00d3604b8b9d7e3a600cfa2751e846e80800d1bdebb98570a3700cddb72144f20a4200cfd1f5abdc45a9e00cb95ae4096ee0e200cd364bd8ad1f8ef00c7648ba412936a800c5176d27f9a768000bd5b9ee0647f087⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,90429,0xcb1c2baffd0abab00cb23c3c232ff0630000000000000000000c79492d4121e77300c7cd7a82a13a69b0000000000000000000c12547bbb5e4ceb00c3305bd85306d8a00d3014b8030de95c00cd97027a7062bc400d16453cf54b4c3800cd1056985826e9800cfb0a71db337a4300cb290b6950ea6b400cdb6f47ac82000d00c7f356c74d7716800cb2cd51c578351600c3b3b3349387f2300c30b626b29de00300b9a31660efe3c350000000000000000000cb1d70703dab2a300cb250bb814571c20000000000000000000c796944abe711cb00c7cf91fdfb0c45d0000000000000000000c124b9b558ff8c700c331d7a995727e900d15007a578647da00cd98b7267a5441500cfd418ffa5b2aeb00cd117d06b927cff00cf1d5aede23af0900cb2a558ef741b1b00cd2393f423e1b7400c7f57c3b7cad29b00c993e56a140ba2d00c3b56a3db39e17200c167f55c3b274a800b9880d66dd74766⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,91977,0xc76815dc5f78e9f000000000000000000000000000000000000c50eba8d16d0d3d000000000000000000000000000000000000bdec07c2183b51a00cf4acd6eafd26ed00cb03d596e6fb6fb00cdc2e3595f0d89e00c95649ef2ce743e00cd0db3b5f0a732600c76f94429be98f900cb0e9a7206a485f00c52d7278134458100c76dbb15d0df36400bfc39bc1335016700bf3b40f3d821cb200b5bba2e4427c151000000000000000000000000000000000000c76a37f95d5b25a000000000000000000000000000000000000c510300141dfc80000000000000000000000000000000000000bde7e56f10d86d300cdb08d47815fefe00cb056e240aed57e00cd287e4d8787d6400c9585b9ca5035fa00cb640a24971159f00c771bcc3c9781e100c9678d450752c5f00c52efce33ab272300c5ea77f9b2f547d00bfc379dde93bff700bda7e0f50a1fd1900b593b53215fdd72⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨549,92911,0xcdd9998c669b6cb00c749c6b4879941700cd3f27ea4e689a700c5aceebd3de118100cb776726721da8200c3c296df640997a00c96cf5ccd1c3c6a00c15b66ffb084c6b00c5c8ba598d15cc100bb970ebf90a432e00bd7e625c13f1d7e00b18ac56d2ad896d⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨770,94163,0xbfe166804bca5c000bff1585056159d100bffbd121b1a92ab00bd27cd419bba34800bd58ed37c15cf0300bd74ead43f6ad0b00b5752b2b3e6bd3c00b788047dc59f0c100b9030336cd2380900c7fde90ec6246f600c38caef147b2cd900c751fbb1d033e4700c1f9f28be7e672500c58310d565c6fa100c10179c704bca6000c368599596a8d3900bd86adde7bb8cf600bf9df86df9a5baf00b9299246e7d95f000b77b7d1f9a22b6d00af3886bd49d563c00bfe166804bca5c000bff1585056159d100bffbd121b1a92ab00bd27cd419bba34800bd58ed37c15cf0300bd74ead43f6ad0b00b5752b2b3e6bd3c00b788047dc59f0c100b9030336cd2380900c7fde90ec6246f600c38caef147b2cd900c751fbb1d033e4700c1f9f28be7e672500c58310d565c6fa100c10179c704bca6000c368599596a8d3900bd86adde7bb8cf600bf9df86df9a5baf00b9299246e7d95f000b77b7d1f9a22b6d00af3886bd49d563c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨409,95068,0xbd181ab4131c09e00bd20b63a18913bf0000000000000000000b96c4ca42edb48b00b9a4c8aed13683b0000000000000000000b314fec77b5cba500b507c3503293c4d00c528433f50f9e3800bfcb16804187c3700c38560c8d159c7900bf2270e66ff583a00c1bc16103533b7100bd26b5a70df708a00bfa481d50b6049900b9ca6d65d9fef6600bd09f14c90c69d700b573cc4d1547b3a00b3dfdc7679e80c700ab6bdb165f882570000000000000000000bd181ab4131c09e00bd20b63a18913bf0000000000000000000b96c4ca42edb48b00b9a4c8aed13683b0000000000000000000b314fec77b5cba500b507c3503293c4d00c528433f50f9e3800bfcb16804187c3700c38560c8d159c7900bf2270e66ff583a00c1bc16103533b7100bd26b5a70df708a00bfa481d50b6049900b9ca6d65d9fef6600bd09f14c90c69d700b573cc4d1547b3a00b3dfdc7679e80c700ab6bdb165f88257⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,95082,0xb950385be343908000000000000000000000000000000000000b5de3cf33b70a23000000000000000000000000000000000000afc279350d74dc200c1558d65bfd247800bd089d6f85eb48900bfc1b105dede56800bb4fea2a900f2cb00bf022afb4759a7200b9580d6c6e2551100bbf0069c20a97a200b70ca97f06881db00b940ed62133a5f400b188adc099007f600b1136e00203dd1000a782135f35a0bde000000000000000000000000000000000000b950385be343908000000000000000000000000000000000000b5de3cf33b70a23000000000000000000000000000000000000afc279350d74dc200c1558d65bfd247800bd089d6f85eb48900bfc1b105dede56800bb4fea2a900f2cb00bf022afb4759a7200b9580d6c6e2551100bbf0069c20a97a200b70ca97f06881db00b940ed62133a5f400b188adc099007f600b1136e00203dd1000a782135f35a0bde⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨585,94908,0xbd8c31120807eba00b9332e5bb8f164800bd052b9f773f00b00b7865e05c2ce87500bb2b8740e4613f400b58e0eb6461d5aa00b91c15fb40790d000b32a0ce9d21faeb00b55da694f0e239400ad662b2da600f2600ad2417740a678c600a360455063ed16b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨335,101010,0xb1e88c6c0d3b26600b1f8c6f95f3464800b301b7c853ac8ec00af1a3a0bd91a3f900af488bccbce44bd00af62f02f98226bd6ca73b60d0af1e89900a95eae5b652c50700a9d2ea1268f1a9500bb55c47a3431e5100b5d029659ba3d7600b9a621e943a5b2d00b513b46299e9f2300b7c23ab9eee593b00b305594494bf91e00b587532ee076a7500af73af8bda2bbb600b1a91992d55c31200ab0d06689605aff00a96980c807dfe99009fece3203af5150⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,102072,0xaf1eed03ec066ee00af27ab92659395a0000000000000000000ab5f30ea65e426600ab94b73fc9a06970000000000000000000a3faa078b62281300a5d93d6edbc5a9700b792703e03a4d8f00b30de788819ff8500b5ecd5f6ef5f7f200b13e50a092914e600b50637f99b9aa0900af2dc3796e6cebb00b1d08f93a41385b00abb860d41a3ba0500af141dac12e69d700a74f3eb1031d8b000a5d9097aeb83bdf009d34f51f6e7ebda⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨358,102243,0xab5c9547121e47a000000000000000000000000000000000000a7d05b827030092000000000000000000000000000000000000a19e2f64b8da7e700b3da85b11662eba00af3bbe8975b512e00b322a3146fa115900ad751a57ff604f700b136f1b3783176a00ab6493c5935aff100af16b9b7540658600a904536b78b03cd00ab5105862215f9d00a3630998de0a6af00a317b2cf723b85600994ed93a3b8901d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨450,102421,0xb11bffdff2a77ac00ab766f65a26230300af5b1667bcac55b00a9b94b7098cc61f00ad717f83432089000a7a24a575112ce500ab4592f762095cf00a523a358dadda7100a7750075cb7dc88009f4b9ed889e56be009f2b9ed7e6b3ecf00953b20d753385c9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,103487,0xa3bebe7cb9fad9300a3cd8bb589d052c00a3d7445c991bbcd009ffbb0a831e6c0f00a127159fc86bfb200a13e9506f54b3a06c991d5b6f03dd2d8009b3921a35d1fe78009b9fc97056e2d5f00ad5618320b888db00a7bc46577f54d1500ab9c9f1934e448300a701c1a24ba927800a9ae1b2c99eb16d00a3dde3dd320370900a76e0e108042e7600a14d7e2fad651ed00a387dd9ee3e2a02009bde9ce5438b91f009b51ab95d096b4d0091bc3078785462c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,104333,0xa107e3bf3772e1600a10fe0e0ca0b8e800000000000000000009d3ea5fae5b1772009d6e82507f09b49000000000000000000095cead143e3fa480097aa73c8a44967100a9926921bd8fc1100a502762e99a9c4b00a7e2572aea7078000a32a6e8d510f43b00a5f6e21116a3f3800a11571f1253d4ea00a3b5504154b1741009d8e641dcab780500a1005cf3354dd4800992ca6edb3960cd0097bc60105536067008f180ca8351cad9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨331,104355,0x9d42ce6f7b65c7f00000000000000000000000000000000000099a8737fddd7192000000000000000000000000000000000000937c71e4ea338f700a5dbc0ecc21056a00a12f81f72870cce00a51d9fde6f442bd009f5fa9249522ec400a32bdde79d98e05009d4a232e97a8f7600a1083c764f36aed0099db05fb8c66e36009d3b4d2dcd049d5009542193860c520c00950978553035b69008b336d404a7fe8d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104432,0xa31dfb344451c89009d69e0fba90ea8500a156ee8548a24c8009ba29d77eb30178009f669eb030632a600998635a2bf8234e009d36fa6e831327100970c95feeb37d3800996038f178379cd009131fca28a80f6600911e91ddf95ba6500870ed981c84981e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105100,0x95a860f123a6c6e0095b5990fcc2f2820095be6b73fec0ba10091e80e94e40aa29009318a912d44aa5b00932d5e872699f95008b0e4224b403e9b008d376d2eec72454008d8fc128baed9b2009f55085d27cb54c0099ae6cb3416f376009d953e5c4351f770097ec2f158f4956b009ba13b1c1b269910095c44307d6df9f200995fb2a88a8493100933a623bf84b0ef009579192954c8d2a008dc7c6b369d4f30008d288c81674c53b008389dcf8bb8b9b2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105373,0x91fa90bfaa4b5f700930496560e801a700000000000000000008f36f8ed5810bad008f628b967bc47f1000000000000000000087b82a58e38b2870089afa0fc5266475009b8c6c61f1bf7de0095f3c973946b6000099d6dfff5d606c700951e1ad9038fefa0097e826793ebdffb00930999d1124870f0095a7746363a410b008f7f19dfe0920380091f42d2467bb7a3008b2756f32b89d4b00898fd7e0a6833c3007ffd338ad789669⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104798,0x8f2e852d22054910000000000000000000000000000000000008b8dc179c57d996000000000000000000000000000000000000852dc33e89daf030097c5656f314194b00931e034b9a4fd2e00970ec6edc50083d009149cabeb40413100951b5daedde3d30008f353537ab1dec10091f241d686e073f008bbc70c950c56aa008f2836c90dadd38008725bc93d16e99000854979519b03a670077a2d50deb2ec43⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104606,0x93fc8a7b2dd7043008f40acf86aca13000932fa063a1b8626008d713cde822600d00913b92ac073a3c0008b55211a088ce5b008f0e1fa9e8b06ea0087c83a16a775801008b22c5855c2b99e0081738fd38d6c020007d291aa321eebb4006ff639fcde9f958⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105798,0x873cf328563475400874cb8ddf431df6008755a707fc2beac008326c6efd8c84f80083747f9b48249d100839ac31c2f6a3a50077dc92b6225a86e007d1ae5d0eabf800007d82796eb306b9800911811676939e6b008b5f837169b69df008f48a5ba3dd237700898bbd2f85ca8a0008d492580ed2af6900875bbcc6ef45ddf008b05aedd78fa7600083b2ef6ff4b8aeb0085d49797525fe0e007dbfb54b758d50a0073d08d9af8324f800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107684,0x833eb1e09c7c32700834cf430c942bd700000000000000000007f296c1ea665983007f7643c8d09937200000000000000000007366f99d5a037a1007923b71d3c66fd6008d24761e50a092100876c54fbbda95fd008b50a87e0f4703c0085918d59feee1ae0089499aa3e95d8670083566b64672b15600870348533535270007fa5a8e33d89e7d0081f4e58a76cf6bb0079ce056dd9d65b60000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108911,0x7f42ef29ad2733e0000000000000000000000000000000000007b47d0cbcf049dc0000000000000000000000000000000000006f7229f301b567700892617b016c2d1600836c98c57b26db500874ecee0f3e65f800818d4d17eddfdac0085443aac9fc6218007f4e448939f6f090081fb3fbfed44fa7007b8f309f0ef590f007df004825d3a96000755cbd2aa570c2c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109840,0x8520d9d51543a80007f64cb62b5479a20083457cea38a6229007d801feadc8cb16008135a72d89d8f56007b3a69cfb85ad39007dd1765961398a000774e239511ebdf0007992a3fdcdcc5a0006bba85bc1dbb4550000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 119945979784037541232329045149231524336414638097266813341015331

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K2N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
