import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R29K1N55

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,55,29⟩
def factors := Factors.ofNum 4294 5322 4478

private def p29 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d34e4a9da399cda000000000000000000000000000000000000d54e4a9da399cda000000000000000000000000000000000000d74e4a9da399cda00cfa1dd450c8040f00cf4e4a9da399cda00d1a1dd450c8040f00d14e4a9da399cda00d3a1dd450c8040f00d34e4a9da399cda00d5a1dd450c8040f00d54e4a9da399cda00d7a1dd450c8040f00d74e4a9da399cda00d9a1dd450c8040f00d9014856b0e6bd3⟩
private def g29 := p29.grid factors row 29 Table.last
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) (Suffix.last _ _) ck29

private def p28 : Recipe := ⟨64,65538,0xd57ca0c51afb2c200d54eac341f6863300d5fbfcf4ff845e100d5bec3dcd30776b00d7527514f2c6e5900d7282b44f68f1ea00d7c138c60e41b4e00d783102a3bc6e2600d922a2bbe9d96ba00d7ce55301442b5e00d91f0a08e5a3c7100d1cc0832d0aea98⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨52,65538,0xd77abcae8ecfcfd00d77d5b6b0a9d2ca00d77f13f04320c7200d73d53e9f70c3c400d74b02d5a1f7d8f00d752cec0383769900d1dc9c6799c96dd00d3f5ff003409e8800d5428ea737946fe00db7fc3491073f5800d7609f1c45eb3dd00dba02a2e8d2948200d77bcd3d7d2e7ac00dbb0e2fe40100d800d780400fe6f85e800db9f648f93ec6fc00d757c149adae00100db3d09f1a8f361f00d56e5a208de68af00d5e355e7d2e31bd00cd64434d9ede41d00d777140a3e7f8d700d779b2c6ba4cea500d77b6b4bf2d084c00d739cf03782c0b200d7477def2317a7d00d74f49d9b95738800d1c6d4a4087f08b00d3eb1b1e6b64b6000d53d1cb65341d6a00d9134cdd19105bc00d75d7186a1f066400d92af722773510c00d77850f4ea02e6200d9377e5a334d5da00d77c976b96a81c300d92bb3b1a19f8c800d7543c632ecdcf000d7c92632b9dacbe00d568e82fa993f1c00d349cad7171e62a00cd50a1a0e0eaed4⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨58,69321,0xd5fa7690cc466db00d5ff57901729c920000000000000000000d53bc893999a4d700d54d114b14aaca60000000000000000000cfb43c42c9fcdb800d17ab904c17b5f700db91177c34f938000d75edba72b2bf7500db712dbb8961d5600d73dd79ed28de2000db3b64e5c822a0f00d701580e717986000d9dc3463d82018200d558493f962410800d90ad2dc718b17e00d1fac6d43d034b200d1f1f42c04db03e00c9bbd67dbd4d55e0000000000000000000d5ee4f80cf4fa9e00d5f325aba6bd5c30000000000000000000d530f268becb4fb00d542170358e92c60000000000000000000cf72b2e555a21c100d15846fa8138e2500d9229a6389fe14f00d75813a05243b6e00d90c4fcdcc5a9bb00d73749d96068f2400d7cbd35c25128c800d5f676d79855cba00d75ca5fedba429500d54d380d6271a8600d58786f5ee4151b00d1d74e04c5a157400cf645ba604ce36e00c931243574de7eb⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,76976,0xd3ed9ac9c6cff1a000000000000000000000000000000000000d30a4de7c7aa9a4000000000000000000000000000000000000cd9a1362014b83a00db05383e3124b8c00d5b8ad206a0feae00d9af4bf0169e4dd00d563e546a7d4dc900d9446a5f7e413b200d3f29035fd029b300d7a70ca9ed8b24800d3188a941e9416700d58ac96b75ae52100cf3c332b7f2e75600cf44bdb0df8098b00c5f6b7e74a4f394000000000000000000000000000000000000d3d3fb6f252efe9000000000000000000000000000000000000d1eb45a01f344ba000000000000000000000000000000000000cd3bf59f5cb0f4a00d77d2cb922e21e800d5a8b4f5f71d9d700d73bf6d56cc838700d555353a6553f6c00d5dcedffed326e400d3d8d632d9fd94000d53890a0032fa4200d3038bf4f2dd2fa00d324c7c9092926d00cf091b66db51e5100cbd717f7766b17b00c545963c44882f3⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,82698,0xd57299424899dbe00d38608429d043bb00d51e2e022e12bfc00d320bfa8077318e00d38ca7229eebbf600d1662e8dca1abbc00d1d5a16af4df60a00cf51ca7767ab7f700cf7e7339a6236b600c9f8657d2778f2f00c908eaa7068c70f00c130df6479569b6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,87223,0xcdbfb0f6e30604f00cdcc5dac5669e0900cdd4b0b482db71900cb385b0d0b781d500cb681f13f15585300cb835670da40aba00c363832d063b54c00c5caf07d5e76c3300c7338a197e2101500d57695f7de32ca500d12c993c8d092fb00d50ce4f851f844a00cfa195ed65ebf3000d352bd58266132f00cdda5c901a5657200d15ec581d12737600cb949badf4251d600cdcab2b81dfcb4100c763519be7a60df00c5b4af4d57616e900bd573d2b9b7bf3500cdc0c68b1e5f81400cdcd734091c35ce00cdd5c648be34edf00cb396db1feaa5ef00cb6931b8e487c6d00cb846915cd72ed36cc36aefd7145030100c5cd64c5d8b586e00c734c43dbb4063300d3e7f8244bdcd6d00d12d37356a52ff600d3604b94e94c17400cfa2752a667ed8600d1bdebc6d76ed9700cddb722455afd3400cfd1f5bccd2671f00cb95ae52e7575ef00cd364be9897911000c7648bc024c56fd00c5176d630f852de00bd5b9ef54500dc7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,90429,0xcb1c2bc69e6c84e00cb23c3d90981e4e0000000000000000000c794930339dec8600c7cd7ab3a0884e60000000000000000000c12547ccacdd38000c3305c16b5f29ac00d3014b8ef2b20d100cd970292b8d97e900d16453e5711558800cd1056aa191b0e900cfb0a73c1a84bfe00cb290b804bf480800cdb6f49fb5331c500c7f356f97f4b66d00cb2cd53eb085d0700c3b3b37a9fd699b00c30b627e10cf2dd00b9a316914549fba0000000000000000000cb1d7087666030a00cb250bcf7312b230000000000000000000c796947ab8b5e9300c7cf922fd324b0c0000000000000000000c124ba0c67012df00c331d7e874cd83400d15007b8aae029e00cd98b73f79db85a00cfd4191c87c9dff00cd117d18f4c1cf700cf1d5b01d336d4e00cb2a55a67b20d6300cd23940c85b001000c7f57c6e8b4723900c993e597ed7a54a00c3b56a844e4e44700c167f57571d6ea900b9880e56095d714⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨466,91977,0xc7681624b52d05f000000000000000000000000000000000000c50ebad841b3a0d000000000000000000000000000000000000bdec08e8c0de7b500cf4acda043b9cd500cb03d5bf6a8fd5100cdc2e3a1e5c1faa00c9564a28ef1328400cd0db3e6806879400c76f948b61febba00cb0e9aab3d9c67800c52d72c51a7e47700c76dbb7ce6b9db300bfc39c92f28ea9600bf3b420eb4c829900b5bba323bbbbe90000000000000000000000000000000000000c76a3843cacc40c000000000000000000000000000000000000c510304ea84dc66000000000000000000000000000000000000bde7e6f2914e3cb00cdb08d881b92a0000cb056e4dee2396e00cd287e7cfcdc89900c9585bd8389625f00cb640a6470428b200c771bd0ea9c73ed00c9678d90d1317bc00c52efd328512f2400c5ea78840569f5100bfc37abdb1a4e0c00bda7e12b59fc94700b593b80370a940d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨549,92911,0xcdd99a3a9a7885500c749c7480ec326000cd3f28685cb0c9e00c5acef8b7f2f40600cb7767cd12291f700c3c297ddb1c50f600c96cf68de44b86e00c15b680660c597c00c5c8bba8bd91b9b00bb971176dcf8c6000bd7e6576ee7ea2300b18ac652d01e168⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨770,94163,0xbfe168ffffd225e00bff15ad909cefb200bffbd3b04e628ff00bd27cf9f094e5a500bd58efba54433d600bd74ed6bfc9922900b5752c9bb41dfc700b7880a0b08fbf3400b90306690cd516700c7fdeae87c964d100c38cb07069c412f00c751fd0665c0eaa00c1f9f4a46e88fd800c58312942c438bc00c1017b10567f57900c3685b97a14b3e000bd86b083a7265f100bf9dfbe7ac57a2200b92995bb04612be00b77b7ea3e853e3700af3888edd47efe300bfe168ffffd225e00bff15ad909cefb200bffbd3b04e628ff00bd27cf9f094e5a500bd58efba54433d600bd74ed6bfc9922900b5752c9bb41dfc700b7880a0b08fbf3400b90306690cd516700c7fdeae87c964d100c38cb07069c412f00c751fd0665c0eaa00c1f9f4a46e88fd800c58312942c438bc00c1017b10567f57900c3685b97a14b3e000bd86b083a7265f100bf9dfbe7ac57a2200b92995bb04612be00b77b7ea3e853e3700af3888edd47efe3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨408,95068,0xbd181dcc462674400bd20b95b688a4bf0000000000000000000b96c528f26edc6700b9a4cee31a4e42d0000000000000000000b315083c2ca92a100b507ca6c2dc3e4f00c5284590010e28700bfcb1a3c7355e7400c38564174dc726d00bf22737f50c920500c1bc1a5d18aeba200bd26b8cea6a3ada00bfa486bb6b21bea00b9ca73ca05bd3d000bd09f580eb9d8a700b573d468725f33400b3e03f9abf4d0f200ab6c28f1c9d0b150000000000000000000bd181dcc462674400bd20b95b688a4bf0000000000000000000b96c528f26edc6700b9a4cee31a4e42d0000000000000000000b315083c2ca92a100b507ca6c2dc3e4f00c5284590010e28700bfcb1a3c7355e7400c38564174dc726d00bf22737f50c920500c1bc1a5d18aeba200bd26b8cea6a3ada00bfa486bb6b21bea00b9ca73ca05bd3d000bd09f580eb9d8a700b573d468725f33400b3e03f9abf4d0f200ab6c28f1c9d0b15⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨476,95081,0xb9503febff69bde000000000000000000000000000000000000b5de4c42156ba8c000000000000000000000000000000000000afc2a1845a0b6d100c15592fd745a98400bd08a1f0c7e3ec700bfc1b8ff41f012100bb4ff06ce4e3d3d00bf02302c8caf61c00b958150ca42b9e100bbf0129ae0f0f1500b70cb1674e4482800b940f881a48365900b188c57c3ec71f200b113a1c9b25c52400a7825c489bd1636000000000000000000000000000000000000b9503febff69bde000000000000000000000000000000000000b5de4c42156ba8c000000000000000000000000000000000000afc2a1845a0b6d100c15592fd745a98400bd08a1f0c7e3ec700bfc1b8ff41f012100bb4ff06ce4e3d3d00bf02302c8caf61c00b958150ca42b9e100bbf0129ae0f0f1500b70cb1674e4482800b940f881a48365900b188c57c3ec71f200b113a1c9b25c52400a7825c489bd1636⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨585,94907,0xbd8c3bf5606705900b9333725655fb8400bd0533840a938cb00b7866a720c2b3bc00bb2b91b99bca7a900b58e1e1db03584d00b91c2260f056a3800b32a1d33dd8d2f900b55dbd64be812d100ad6655c4aade2fe00ad2451228547a3500a3608e025ba8dee⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨335,101007,0xb1e8aeb98b593e100b1f8e9e7a2ff9c900b301c9744129caa00af1a5878260589400af48acc1187894500af63129534c93b96ca73b96ba9c596d900a95eee2dcf8bc8b00a9d337b715966c200bb55d0f1fe30e1900b5d03e8dd5ec24d00b9a634592cbfb4b00b513c3305d2e03d00b7c2534533fab7c00b3056b147a51ecd00b5876f86b4f567000af73d2dbc79504a00b1a949dc8a133e900ab0d3175a528fdc00a969c888792aaa8009fed7abc06fd9fa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,102069,0xaf1f1166ccdb03c00af27d0797a236800000000000000000000ab5f7207c5b57c100ab94fc7ddb4867a0000000000000000000a3fb8f13da67d5000a5d9cbc503a942d00b7928e8ca2985ae00b30dfee49ced61800b5ed00e8288935600b13e7067f2af60000b506536de9fccbe00af2de8bbed22d8e00b1d0cc977e8edaf00abb8a8c8765e25800af14502c891657000a74f93ac205e08b00a5da0462feb77ae009d35d0b47d78b24⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨356,102237,0xab5ce3df676e76e000000000000000000000000000000000000a7d0ed57328f382000000000000000000000000000000000000a19f668219595e600b3dac80cc5e3d0800af3bf15eba6167400b322d182c67013200ad755eb77e15ed500b1372c72311ad3e00ab64e3252e0c4d200af16fa7653770f000a9049f7930bbf9000ab5170eccde5c0c00a363bd64b9b2a3f00a318da7be5c10e9009950b32450f355a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,102410,0xb11c49b6c4d0ddc00ab76e021d0f312600af5b7d5430067e300a9b9e2551973efe00ad72014140851f000a7a2f8cdd6b23d500ab46216e091a3a200a5244993ce6da4000a775ec25fe6ff06009f4d2a3aa0c3ef3009f2df3bb68a532d00953ece74bfcc044⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,103464,0xa3c0398772fea5b00a3cf0cecb10f24500a3d8c9a1bba5190009ffe420aa6ac38100a12875d28ba95db00a140029e6e10f0e6c9921351f3eadae7009b3bf27a2f4425e009ba314abefc226700ad56bdfacf45c6300a7bd4549920742100ab9d869f17b84b400a7026bc94da337000a9af3ef8ad9c3bb00a3df6be5800c71900a76f4da57d7b09300a14ef446e28bc5700a389ec38ac89efa009be23308c7e6e29009b56d9bc3b78f540091c5719d269c0ff⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,104289,0xa1094ec857d307c00a1115179559a40600000000000000000009d412e064a1d7dd009d713463ffe531b000000000000000000095d715116f0e72d0097b0269c663c8bb00a993a113e6937d300a50364ced412a7500a7e40f1a34bfdb600a32bb00996832d200a5f911e56b5d26a00a116e660b0b42dd00a3b7be765885e82009d9131b9cf595b000a10266c331a45d00099300954d5a327b0097c5b5ac08615ed008f1f91baaf3ed80⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,104286,0x9d45564f8ade60a00000000000000000000000000000000000099ad140ecb500ef0000000000000000000000000000000000009384d1bf7e4e28700a5ddedddbe4e09a00a131256557a8bdb00a51f291de6338a4009f61e0022671df900a32dd2159695dce009d4cb2fc4edcf5f00a10a666baae1a200099dfe5af8861bd6009d3edc59ad2e18b0095478688f7650de00950ff99acdf14e0008b3d16671549054⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104336,0xa31fe1ec236d750009d6caa7bfc309fd00a15995fa1467a0d009ba6591835f45ab009f69f17dc7b34bb00998a74128f1d3ec009d3a9139e3bd154009710778ca5c607d009965cffd3a2fbda0091399af7e4b0d9a009127c74b9f330ee00871a4c27fc0ac9e⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104977,0x95aec5528067bc00095bc223f5c2740f0095c50d3375cbf5d0091f1f0204fa4fb200931e215ada9b6dc009333236a53be94f008b1797795be44b0008d407b8d607aeab008d9b0285efaaf5d009f584b17531c8f10099b30a5e7ce832a009d99ae883bd85fd0097f23b58a24cd77009ba6a072f5c38650095caf50b59b5c240099654d9042707100093405743cd341900095815da1aaee206008dd46d2459967bb008d34739308a047d00839bc0c4afba0f3⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105225,0x91f0719fc4085b80091ff4064af0448e00000000000000000008f2af70e2dc3969008f5746836beea960000000000000000000874cc4eff2cdf4000897f91d74d96d91009b87249ddcf59610095ecf60d13acd790099d05edea49eb3e009519fe7a8dfe2210097e082dc3bc9fa7009304b500f9b24c200959f28339b62d5e008f744fc96a29de80091e31e6a59ae3e2008b11687306f708d008909db9284adb04007b5438db79686b1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105000,0x8f1b179bfc085460000000000000000000000000000000000008b660887b2d30a000000000000000000000000000000000000083692abab91c4870097b055913c3b58a0093105cf3211c9d9009701508be57c250009138b821e41691b00950b50f3ba45503008f21beafa933a5e0091cf36dbba33ed9008b94ae3781cbd30008f078e3275747b40085cf1f857e20818007fe83b77b706ed50073a26ec3adeb7ec⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105258,0x93dcde1945b2a99008f2c1729fe8b73300931a3e3e345c7e3008d55da3a224009e009120b40b1711c67008b34b926978e18d008ddefb1317bdbc0008785995ebed20120089dad45ee968268007fa75d801d570de007781952f64b914c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107063,0x870dd52dcaaf0f600871c1b52074c9a2008724304ea6301940081bc6a9b5f5c4c7008320943eab5375700834141342bd6b47007705905a7e004b6007b3fda742336641007bb5dee56a247d0008ffda6eaa5d52bb008b3e6d890c31f76008f267bea019808400895fe07b2fcf461008d1f17dcb635d68008729b212a6b18490089b12e2897abe46008355e5c82ab6e3300854b143ca28ddbb007bfba44c647c3be0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109641,0x81f838195bfd7b800830891f41af4fdf00000000000000000007d91f572b67f19c007f08219d859ccb20000000000000000000718a0ac10f7f490007749d2a0cc1d8bf008bfc16f0b853c3800873a3dbbd7f8d5b008b1df29151c2d5700855120523a47f0e00890da5ae0d17d3c008310d586a79dca800858d4ac0d7a362a007f2f0b94e300aa600814b27364a4e707007905bb6ffdd9e660000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111494,0x7dd97661fe0d4f0000000000000000000000000000000000000799efe2946d6ada0000000000000000000000000000000000006d9652e520991620087e06cf9eba2d72008326fcb21bb5c2a008709d9b0bca629a008136e0a0cd20eb60083ec85704f4301c007dec54f3dbe394400816793cb727d687007b07dbe4207bbe4007d38aef8444bc3000738a4ba8d56aa620000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112748,0x83b797b06bbc75c007f0c9a688a93fd30081e083dae79e4d2007d17221789a27c4007fb50ce5d7c21ba0079ae3137e2c7aad007d3466c924692d9007599dfbbf0ba24b0077ecd163f54c37f0069e5c033748efed0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 393359305718466056896435836767704771661818330838800827276543160

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R29K1N55
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
