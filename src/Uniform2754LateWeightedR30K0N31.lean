import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,31,30⟩
def factors := Factors.ofNum 5390 10206 6088

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d540890f810477600d540890f81047760000000000000000000d740890f810477600d740890f81047760000000000000000000d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨613,65538,0xd5c01a726bcffac000000000000000000000000000000000000d72326334c90d47000000000000000000000000000000000000d74f85fc1443e5500d904baa714b860b00d3fae1aaadec2c400d95c01724aa685200d552685d616fec000d9cfcb07a4209fe00d5c09c2849061de00db33d718fb1b31f00d724c90ae22ea8800db8f475e040c7ac00d75ba5fd405d75700db9c15e5a88f8c000cfb636802958c95000000000000000000000000000000000000d9150c78c774c3b000000000000000000000000000000000000d967d8f8e07bf31000000000000000000000000000000000000d99e09d6dd9c64100d76263b3fbec33900d73991eb37a3f1f00d7d8fa4dfa1dd1800d7a2968046f73ce00d93b0840add0c5a00d9155d45891914f00d9a19e264237ae100d969e2c9567244900db0cf33df34c6d600d9ad24f6537d7d100db022dfab26cff200d1ca5c102be1605⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨886,65538,0xd97d90a1f4a21ba00d93bbea825f5e8f00d99d598cd46ee9600d9530cc2334837100d9acbb8526fc32f00d954d676f7044bc00d998b75c248f38b00d92c3cf116ba91300d92e5da67e22b0b00d7212653095c5c500d3240e6b369815c00cdbee25c4d0100c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69789,0xd7975f728e03b3000d79d673e45984da00d7a15d2a060e5ee00d5c79694fdda37000d5f20b326242d7900d7051dfe1cd182a00cf2d123c1b83ac100d1e05e1a6403f0e00d349b12faba025f00dd53e639d18d40a00d92875c6adaccaf00dd359a8403852e900d909611a5dcf2bb00dd03d4c3393ddcd00d7a40ff111c05c800db7bccd1a125d3200d70ccada765939100d98e9fdafb6f5f000d38078d3cc34b8f00d1d2bffa9e5137e00c90d4f44b4667b400d7986d4ed58c0e600d79e751a8d20a8f00d7a26b064d96ba300d5c922eabd9b71500d5f39788220411f00d705e428fcb21fc0acf339c73d6b12f100d1e39fa9b7807a300d34b51f7555e6a800dbd87f96f2d784100d929202d0967c6d00dbafd57ccc44ef500d909ff3c475784600db6b9f97702f5dd00d7a51dcd5948b7e00db0b16ba3dd29a900d70d91055639d6300d919926a1f24e7a00d382199b75f2fd900d133f3c549f08b500c915573a3d445cb⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨623,77655,0xd569701e7f7fb4300d56f4c68c711b6a0000000000000000000d35b849b2b75e5e00d37bf0dcc6debb70000000000000000000cba6ccb695f5a9e00cf1bddcc37d557800db982bcd528545500d756a51f2067da600db4c0c1cb58b41c00d710497d01384c000d9e90d30b99bbbf00d573577963ad28400d93521a75ce299600d3914b112ac224000d710d0bf119bb3b00cfae22243f87d9400cd7374e81aaacc200c5227f861c9163b0000000000000000000d56b742572448ee00d571538e82a6c9a0000000000000000000d35def81879e59000d37e6ba6415f50e0000000000000000000cbb30d566f7f85600cf1f6d3545e06bb00db1dc85e85f0bda00d7584c279351cfe00d9d2fab56d3b90400d711a905c57397a00d9591361b328d9000d57560bf541e21d00d7b69061889179f00d393cfef7e3dbea00d58501808665fe400cfb2001e645d8be00cd08e50ff2a241e00c51b20f40576dd0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨656,83168,0xd30f17f4cc79056000000000000000000000000000000000000cfdc877e8f32fa8000000000000000000000000000000000000c94f78477341cf900d97312e46a00c8700d52f846f1ef5c7f00d918c1f05e53f2100d3beadceadd2dc200d77afb1931d718f00d3131ad48ccf66a00d5aed8a6266003200d102be4990cc12f00d3449397547569e00cb84ae6f4be9e1e00c997580bbfed07800bff5c997b68c2cd000000000000000000000000000000000000d3117d1e411c81b000000000000000000000000000000000000cfe18042aae5f44000000000000000000000000000000000000c957b777d5b60e900d9050d66604ced900d531dd4148fb2ab00d78cfe2424d478d00d3c24b55ded356400d70cf46065a807d00d31584ad4b111ad00d533b2326bd5f6600d105501dc0a2adb00d1d32117647c1c200cb89f16d7fa385100c926900f054d10600bff843e80e5c35c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨732,87457,0xd58eb00e201fda600d1c9d0076a16e8f00d51f10d6dc9c09000d13d46d7ef060fe00d369e4ce888371b00cf659945eb1ec9700d176949c59b8a1f00cd21e91e1d9424300cddb3c0cc43c2ca00c7073fdeffe862500c510962c5e1c53c00bb582f6fde8a430⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨614,91428,0xcb7945abd55b76200cb85ed18f9a30fa00cb8e3ca8fda942300c7ad9503683c43500c7ff92895fb467d00c917250a5278ab33cbf41b305d7d368400c1c2898638796b100c332c2649f65f2a00d37b5ebc39f320a00cf2ad6a3b0d27bd00d30231fccd340b700cd8719f2213ecc100d12db62da37e9ea00cb93e6277c8f54000cf16fb4fb90654600c925f796d6cd0c800cb1d2dfe41aa8e600c364a1e281f859b00c1365690a682a6800b7b5567d922059700cb7c796130dc03d00cb8920ce55239d500cb91705e5929cff00c7b3322526c1aec00c90297d58f1ce9a00c919f39b31bb60e3cbf5c416ac53b0c500c1cb4aa91dcda9300c33722f6121011a00d3788052abec2b300cf2cde234ede94a00d301f3f1970f4c300cd89da12f03ea4a00d12f3328ddf7b2c00cb9719dcd80fe1c00cf1bcd492557c8300c928c627b60fc2300cb2c0ff5b14255900c3690273f4a278c00c141750b4ed282300b7c0edb79e15df9⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨649,94666,0xc798c4dafea255200c7a6521ab4c186f0000000000000000000c3d723977140f2800c51822e296ca22c0000000000000000000bbdaab06ae7d55300bf178f09180750400cfbee7b86c7967d00cb5b03df8a599f800cf257c9961244fa00c9b53d794b97f6200cd49ec4e03983f200c7afc3eea475bf800cb2ac44d9d428eb00c535eb4d5cfbb3200c74ea8914d6c34200bf9df7ce3619f2e00bd718431928779b00b3ff3da8d786f180000000000000000000c7a003a84a5ff8900c7ada3dca90a8ed0000000000000000000c3e2fdae31b86ea00c51e49898e0cd630000000000000000000bd063a8266a864a00bf229263e1a817600cfbc9f3cd2879a000cb6007c79ee7a2e00cf2602af1a3775b00c9bbe2ed4efa14000cd4c43dda4d795e00c7b7229aae28faa00cb2fdc6bd9c5a6c00c53c36829eef02800c75b19cabd1153100bfa9ce65b5298b200bd7d9ab3a80365c00b50ad67f0113110⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨684,96336,0xc3c04e30734df75000000000000000000000000000000000000c11a838f02e5eb7000000000000000000000000000000000000b975cab50b951b300cbed91f6fbecf7b00c77c71e5518706e00cb3ef50725a41ec00c5d7e1268ee79b400c961d522522240d00c3cc20fdbab50cd00c74004447e5934a00c1467ea6feadec800c3715137892abfd00bb86cbcba9fe0e300b999d4fcfb9eb5900afe45fee6e1fa6e000000000000000000000000000000000000c3d5856d8af55c5000000000000000000000000000000000000c12ca8a099eb976000000000000000000000000000000000000b9bedf8c76f039e00cfaed982913982b00c78b5479fed678d00cf166cf415239bc00c5eb419ca514bf100cd34de84cda256700c3e17cfb609435500cb1759b9aa2aeec00c1591a41ece08ae00c74262dd728489200bbac10a909a0d2e00bd65c0a435c532a00b12211c8688d70a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1626,97087,0xcbcf2db5fa1f34200c3b36147a8d9b9200cb28f1c446ba18600c30cf80fba36cc900c945f5da3bbd2cb00c1055a9658b676200c720f117baa96ed00bd67fca78f26f8a00c33afeeeabc2df700b76d15b3ccf978300b94e2d5a4bf895500ad11766f1defcf4⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨957,118926,0xbdfdb1fc201052000bf096277ce2913800bf104e17c08508500b9c834c6f91115300bb102d57d45c74700bb294a3773985113cb14d7f08e7329cb00b39f44c41f76edd00b519fe46a1ed51800c932eb2b1a0b71800c368f9789e3e19800c74110231bc72e400c1688a9a6addaed00c51bacf2499831f00bf150516c146eef00c1914264b1fcf2e00bb3939bfcca71c000bd502db7666fe9200b5478066987ab8b00b354ccc3db4105800a947237261ea176⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨297,116012,0xbb000b97d894b8e00bb09f557ce252180000000000000000000b5ec6011d0fe76900b725e01e9743a6e0000000000000000000adb3fdc3a7247fe00aff3a133c4509be00c51f6b8db3d952700bf4e19e3d744d1100c33414ce0fb315900bd5682a072e36ae00c1190bf433bcb1a00bb10e378770b2dc00bda2bf365c2d94d00b745c06fc126b5b00b98d13e886b043400b174da6eba242c900af604754fda954500a561a26bcbfb1a7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨328,114225,0xb70f79f63c5512d000000000000000000000000000000000000b322c620def373e000000000000000000000000000000000000ab43287f67d779200c118d4a2d70772300bb4653e9863993000bf32409a63f8dfc00b9552b01bd1057100bd1e2b152bb907f00b71772c2862e7dc00b9b746887cce7c600b35189253956a7700b5b1461e07ea23100ad5501b94131a4c00ab789179e9fa7db00a141fb754c5d36e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,113351,0xbd1e55718f0884300b74b386130418a800bb3a73b7afb001400b55cb89add5202e00b9273c74c90668e00b31df6dcd3adb4c00b5c039e77a4e9e800af46fc7e8da830600b1a04d8d3f9a5a500a7de0bbbc6ee36f00a75c6a56dd257fa009bcbcc72d6d15b0⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨326,114006,0xaf05e1659e881ec00af0fffe633dd53f00af16a5445c2419b00a9d6b073ceb8dca00ab199520a33d45a00ab33eda1e2bae993ca1166224e6eaae300a39028db35b77d100a512122f47e9b2800b928fcd4c5f2f6300b353c39182ac3b400b7430d3c627e14400b1612f05d3fbd9000b5292711dc42b6700af1b2c65c3d957c00b1afc17e1b777ca00ab44a5740c4933c00ad6349356738ded00a53f5ab28507d8b00a329c5e430275f000992b56566087341⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨271,114912,0xab0b22ef31ac29500ab150d8261e1f850000000000000000000a5f5b9efb8ae77a00a72c93333b3982e00000000000000000009d979b361d0883f009fe6178d90b72b000b52eec5d3574ece00af56b4a72fdd1ce00b347560206f16cf00ad62396fde8a9ff00b12cb32e2b4beff00ab1bfa685262fc100adbe040bddf634600a74dd09dbdd471a00a99a908fb16832300a16c3ed409ec831009f5fe61f012fcff00955808a37ffd795⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨293,115071,0xa71b340cddffeb9000000000000000000000000000000000000a3269599acd230b0000000000000000000000000000000000009b382a6c239827900b1357a651931f2500ab5ba9112cdfa9600af4e9a8fa9dc80e00a9682ab4f2ce85600ad3549e3843ccb100a72359e8d1c484800a9d223137b0024700a357098323ac12300a5be4764814fe57009d4e8acc61f3656009b834deab5bd90100913f2ae6af7eb61⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨317,115147,0xad40583b44408e200a765454f6ed704900ab5a0a581fa663b00a571c4b40131a4100a93efa572d4982900a3294d2fbd1273700a5d9a265b61f2f1009f4b11ea940df2000a1acba5f6c083a10097d59a4040fc38900976bb9b5fc22fc7008bcde6bc90f92d7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,116167,0x9f0fb74234ee842009f1a3c76737894a009f21254838245b40099de233258d527b009b1de2542c5d50b009b388f109155f3e3c912103bf16cca07009390f8150deef1b0095112b3f1e8eafd00a94cf18cc8c97e200a36f2bb1092e95400a763503af22ae9e00a1764d0b1d12eec00a54049a65af5393009f25da5dee9cef000a1c75d1d1f35874009b497c55edf6117009d6e9129a9c3eee00953da702daa006f00933df7478e4533800893a23dce9980ea⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨215,117108,0x9b1549c5be1e77e009b1f95c0993e0a0000000000000000000097001ec7740ecf6009732840e767811200000000000000000008daf78082d1bd13008fef37d8a4543db00a5528a87756561f009f71b2fa40f95d300a366f8d1d75dc43009d76e67b80d119a00a14379137d0f26b009b26c6bb5b826a4009dd6af8e8c4d11200975435f7c548f550099a9f1e3d92972500916f690a69cccc2008f7ec36b00660c100856e902abe2193f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨241,117142,0x9726b105c7f666e000000000000000000000000000000000000932ec36dccbc2ee0000000000000000000000000000000000008b4d05cda28ec3c00a158b47aa4a0d74009b76736c86ccac1009f6e2f93d56f9a500997d28f0559d24f009d4caa9d4f8977d00972f2685040c8e20099ed543cec353af00935ff97af882fa20095d2c64ce5f3aca008d58834368e46e6008ba875c02f5f91d008159525b4244b46⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117035,0x9d641a9cbcf4fc4009780c29b16b8057009b7a9c79fe97282009588098e1102129009957d18f98503ee009336d1ec30340ab0095f81cae86d4cec008f574651c32c4290091c61cfa815a6cd0087f69dd902999ca00878466a37f07767007bf38b782991f2c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117620,0x8f1a4514f9a7f04008f24ccb0c955f13008f2bd39ab0c87d50089f125566fb0798008b27643d32beb48008b41dbedf9be41c007fba59177b3c7c10083902ca91ef8dcd008510a1a43b58efa009969d4b9e9eeb0c009385806205ae0da00977ced406205798009187b277d58a2480095534bc4a235525008f307ae6b81b28b0091dd5a0f1d8e353008b527e1f255d03c008d7e5363b54786400853ea4690a7861900817451c0a611d5c00731086b11e94315⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118205,0x8b13565a336aba2008b1dba2001e508d000000000000000000085ec37cfa2f64e8008728f8532cc3d8300000000000000000007b55b3e20140f67007f911cb235ae5fb00955ed56c4c962de008f785c7dee8321d00936fc27d2cf219f008d792e39fb5b7a70091477dece0c3f3e008b24e369484e86a008dd5220326dfc4000874a6e9bfd890f20089998cb6a63ad55008141199a9632c620077cea565b2ec8cf00698d8eecb36b2be⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118211,0x87133bcff02419800000000000000000000000000000000000083072b6f130d4230000000000000000000000000000000000007751164eecc50790091527eaa5697923008b6b1a304291d73008f63165fe92547300896c6f234bff378008d3d15c475364cd00871b7d036461a820089c84a20e013f7d0083380fb51200ca400858f858b0e507f2007bd2a07b2e9f8ba006da5829dd1105e100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118468,0x8d45ebc18aebc7b00875d497f56932ce008b5478d8d88aa4c00855c7bd0643367900892c657effda1120083094239ab4de970085a0535dc448abc007f054c1eea008e800813f8db490a490d007387c1b1ce951850000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120220,0x7d93c42a44f2bf5007dac4b877178f70007dba2eece1c0b8e0077f0ae99a3f92350079515e5bb3adbb400797d32d2cd7d0750069e412223f02041006f27f913bf27d40006f952dd8bee6019008932383704b77010083461747a281548008739129cde7f8e200813c4eca3fe34610085079a722ac5d65007dc3a5800cbbcfe00814a2213bb1141e007998e35f72414c1007b6043ee1c35f38006fd5bdb5a3c9ea50000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122902,0x794cce7c6b9a358007960a7b868dfc7700000000000000000007369d3b4e88cc970075057733675676a0000000000000000000656c9f67a889c08006b3132b489e4b0e00850ead8e4d22455007f1d78137ca257600830de9f9790e53e007d0d0f5c372ae7f007fb74ac05ff85d500796dca5d57f05a4007d0a867732bfc7a007537096cf5cd92a00772fc9f5a2cd8df006be461de4fb3a770000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125224,0x75110683e121cbf0000000000000000000000000000000000006f3af9433380ace0000000000000000000000000000000000006177fccd90fb499007fc61280bb59a3f0079daee1830356b8007dbbbde1e7e395a0077b59d5f50eb67f007b5fdc5cf44149900751ed4b3cec47670077a0cf625978acc006fc2c98772a44f60071f827c0791176200676cdb76e4290470000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127239,0x7b6d1d127c3c3b300757b2a798a8fd5700795e63bfbf54af20073560fd7dc3d5c400770e5fef615ce93006fae0cbfc2518cb007332bff5d10a844006b1a62648ebcad2006d6b06fc0f2f4a1005dc17c04298c9d70000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 19733224936666232605595060923567262522053695568030528586096788

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
