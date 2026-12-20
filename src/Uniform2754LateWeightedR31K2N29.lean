import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K2N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,29,31⟩
def factors := Factors.ofNum 5476 10506 6188

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d549f515adbeea800d549f515adbeea800d549f515adbeea800d749f515adbeea800d749f515adbeea800d749f515adbeea800d949f515adbeea800d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨688,65538,0xd5be28b3d8863b800d5bee7174cf25510000000000000000000d71fc05d99a439e00d72254699e9af300000000000000000000d73a88d8b88486f00d74e58ae354aca000d9040881e401fd200d3f98a0644ac5da00d95b14182d4a14100d551833e5926e8100d9ce8cdacf30e7d00d5bf68cd2a2878400db32fe5540de43c00d723f7413438c7100db8e11a409e75b400d75a78af61645a300db9a2134cfc7da200cf97692c5a4aa6a0000000000000000000d91c195a2c5a34900d91c936fa279a5e0000000000000000000d96e45a2688b43400d971942012a8ed80000000000000000000d98f9062222174d00d9a8f8dc9cb678b00d76bd53433fdeb600d74219585bcdc7200d7e595619f954e900d7adf96c8815e9700d9436c4af031d3400d91ce69c689ae4d00d9acb5735d3195a00d973ad472db9e6900db14026cdbc271700d9b885a81d9501600db0866876ffaeca00d1b625a4dd904c6⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨855,65538,0xd712db0291012a2000000000000000000000000000000000000d5dd7f8c5517ca6000000000000000000000000000000000000d3822c5a852373500db1602ff03ac2b000d5fec642bf68ee200db2cbeb8f6a8a2500d7124a59f0878d300db3759dffcbf23200d713c565b7a444c00db27c979e6cb9ac00d5e5be435c6514400d9b5104855a7fe700d3d3d1afda33fdf00d3ac18320b5c85500cb5b28005c513be000000000000000000000000000000000000d95e0251ac6a125000000000000000000000000000000000000d92fc78af20cdb4000000000000000000000000000000000000d5e7e5de3d5be5400d989bf820463e4900d9457005abb678c00d9aa94a1db01e8900d95d6fb6d620bf800d9ba6795a62e49800d95f2ee9f4e71f500d9a57ea090f766d00d9351101ff5382a00d9372128c6a23d100d7284d9b9e81d5f00d3202e1b33aebb700cdac85bf2e0eff3⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨544,69814,0xd986d021c0e151200d930331e22bf88d00d9653a223b0dd4300d9104dd17a0847c00d92ce12b97b2c7500d7aed0a116b279e00d7ba0e7c08b64e600d7122853926e3a900d5ccc2099d889bd00d3519a08f99693000cf00cdd58463c2500c90cbc7d7b7ad81⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨430,77954,0xd56226a60eadd6000d569c5fd1306cbe00d56ec792a3c705100d33878d17cbcf2800d35f3d51776373f00d3755429b2c03e338cb3255c7bfc78bc00cf0a92e32934bdb00cf7314adb1cd86700dba1351383fd10900d75dbdb96f3a41500db51582cd9133d000d713d5a27d2b87e00d9eaba907dc4f3e00d57230b5235d7db00d92e2594509bc3c00d3835886478343000d5f7a4489c3e1be00cfb30a38a98ec9900cd5f65e35e5348000c50ab8934a8459100d5632cf4c5c8ece00d56acc4bca21e2b00d56fcde15ae21bf00d339ba437039c2500d3607ec36ae043b00d376959ba63d0e338cb3fd6e7d1edb2900cf0c9932c06533100cf751afd48fdfbd00db2cc6bdb69dfcb00d75e9681a2ca6ef00d9e8a1e1b979c7000d7148760aee858e00d964d176057681700d5733703da7894900d7ba517b4add0fd00d38499f83b0012d00d5743b488f4e89a00cfb5108840bf3ef00cbf122c20ae0eaa00c50dfa782cb4ce0⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨662,83728,0xd30409f1a3aae2300d309966f41290770000000000000000000cfac7627244641d00cfdf5f9a501ef030000000000000000000c7c37f2dae9315800cb3b0280894ca6900d9722c9532fe5c600d52e014af4ae6a300d91610d8e54114a00d3b90760bbe2e5e00d7746e0d25228b200d30d6e8b975b39700d5a6461d922c96200d1008cf0d6bfa6c00d346fd8a6fcf4a900cbe32c938d94f5100c98582a19d2f1a600c12523113a948960000000000000000000d305a00521c00a000d30b2f8b2cb98150000000000000000000cfafcdfcc50eb0d00cfe2d1352a761660000000000000000000c7d4f686db51ffa00cb3f256bb272a3300d90c336f7103e9f00d52f92ad9570a8b00d794f76ef6fa5a500d3bb6d9cdb846ef00d71032d5abd1a3e00d30f09b87c831e200d5367fff3930f1b00d1024deb724b85a00d1e484a29ec729f00cbe7b13383a13bc00c9205135f27a86b00c127a09817bf626⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨704,87406,0xcf5f43180d983b2000000000000000000000000000000000000cd193973d4ee541000000000000000000000000000000000000c568da46182a60b00d716eab8b7025f500d1bf79c8ec0119000d590a874d8fe69c00d137951045816ff00d3fcb178316566800cf65902cc20ba8d00d30e5131733d38c00cd36662c8dcc63700cf79a8854a8248b00c7adc4db0fcfbd800c5ab04d101dc83600bd02d4fbd718a59000000000000000000000000000000000000cf62a035407cbab000000000000000000000000000000000000cd1c7d4ae14a684000000000000000000000000000000000000c576012e9557fe500d595636bde72c4500d1c33096226a4e400d524bd35fd7c98300d13a4b3033adbfa00d37518434d769b200cf68f4e4311335f00d18f2185845fc5a00cd39c908d85797800cf1959f77d6cb4600c7b4e88e456dae900c53fe24706bb76800bd07102316aa2ea⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨771,90292,0xd313393ec4cdfc600cf2eaf7262feeab00d17f7d6393e357300cd9507a4d0d3c6100cfd0e119ca0d2d800cbb4329df21c06e00cdccebf0a5cc37c00c94ea179785168c00cb16f0cd6b94d3000c31e1355e68a6ab00c127ad29e9319ad00b75e4e72a1b357a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨654,93318,0xc7b8dca9945a0ad00c7c84c1a9234f6300c7d26f4c26cae6200c3e4afd60cf2a6d00c521a98c6c2d52800c53c9fbada8ac6800bb55151e79f1b7600bde621aa964267700bf4b9f599223f5d00cfd8c6f2525977a00cb714dafa70a29000cf3af1c4c8ad9b200c9d8523bca513f100cd66a5bea72f47300c7d95762b273dbe00cb423bfc92ba82500c54dbb9b50537a200c73def974bdbfbf00bf81d1e510ebb7800bd42817b11f3f2d00b3c0202c0ef984400c7bc986300f205800c7cc07d3feccf0e00c7d62b059362e0c00c3eb0bc225c0c1900c524d78278945fe00c53fcdb0e6f1d3f38bb71cd4ec28854700bdef9550f00c18600bf50592cbf08ce400cfdfbdd5acb206e00cb73c677057346900cf41c78f89027a500c9db9af447f3f8600cd709b61b90200000c7dd131c1f0bd6800cb4f55ed816dd4800c550e9915cba87900c756914df670ff100bf868bb83dd090000bd55f205602f34d00b3cbe34c56d00bc⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,95938,0xc3d1e2ce8dbe07500c3e1f821c7b8e960000000000000000000c10478048c652bc00c137767d57f3dec0000000000000000000b7fd6559b80e6b100bb2b35d5f324caf00cd0a002e191951400c79acbd338ab4fe00cb587d06517f60000c5fdca4c02954dc00c97c9bc5e28611c00c3ed2f6a0917adf00c751d84ff4aa36700c1598e56324624500c36feff1042d83200bbbcf263bcf8ed100b989da5f2a90ba500b104786083e63f80000000000000000000c3e30cd5fda4e8f00c3f33843164e1050000000000000000000c112b587f57460200c145f54233899720000000000000000038b94b23a53962b3400bb458a8eefa818d00cfda23722b1cf0a00c7a6ec6abd7cf8a00cf33052d29922d700c706c5055dd200c00cd53363494aaccc00c3fe7e9a02e57b600cb2d19710265d3300c1683683bb6493900c747eb30256130000bbd82b2ccfceecf00bd5f0406e0c78c800b12a4f5e4dbeded⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1307,97241,0xbff51ae11b1d852000000000000000000000000000000000000bd33fbc0b699eaa000000000000000000000000000000000000b58ab7bf2d9f39500c91cbf13d18736000c3b53e9f4e9c3ca00c76c55ff1deb3bb00c30c319551d435d00c58efd65fe62a1a00c1016abefdca94c00c36340e7943172400bd65d86c9281d4d00bf9110ff3a4659300b79f45bd6b8d02200b59f793ef40e10d00abe88d487835cbd000000000000000000000000000000000000c10c37fb0cce2f3000000000000000000000000000000000000bd52f90483af5fa000000000000000000000000000000000000b71032053d1ff4200cbfb8d57036a52900c3cdbf15e8fa9d900cb44b584a6822dc00c31c4143c5a914100c96398066e7f97600c1133c4a5bfe5cf00c73c9d50642b31600bd85bdff9d042d700c36571cdf7c7c2600b7e3e624db2e53700b97248e70332a9300ad550b23e4f7068⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1515,97786,0xc90a6e556abd59b00bff2c86ca5d0b9900c752f180b09b9e800bf3248e0c2ac8a300c570352941c223600bd27445378ce2a700c3421fb43d48d9000b993be619a00d7700bf58bfbb47f18a000b3abca419850b7900b558c50f284d5b800a92e84badbfa836⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨891,121382,0xbb2cfa4f500294400bb397605206abec00bb41a8deff9b22100b70a74542b15de400b73d79c5c0b1cfb00b75a8c01408e3bb38ad6ebc02ad9b2a000afe2f6a3b0addf700b14a009fab026f800c587d6de609689c00bfbc114e97b808300c3919c52abf354400bdb28e28398b8e300c15bb581874253f00bb473ecde3ee5a900bde33b7238b800e00b76cfe9426e30bd00b993288d3e949ff00b1802d87c4fd02800af7bdeb15607d9900a5643d652d54688⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,118142,0xb72ee48b4eb7ec900b73a9d745ce44ef0000000000000000000b320b03bb3fce0200b35815d0171d46d0000000000000000000a9e06996f301e6f00ad1f01f9c5bcd1b00c16bf16cb7aa19800bb98b09f3c4ac5300bf7f32a0670d35100b99baae3c1854df00bd57baa5dbf9bd500b742cf7972a1b2a00b9f9097395ba2b700b37d1b9e3d6dbdc00b5db13093eb1cab00adb067b12ed742200ab893de6b97118900a17f96ec6233e2d⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨312,116117,0xb341b7a4e1ee07e000000000000000000000000000000000000af54533e3ee1316000000000000000000000000000000000000a7631cd7633758100bd62affeb201ab100b78e9fdf094851e00bb7c9bea43be66000b59a36c9567d85d00b95e437265752c200b34b25607bd0f9b00b709183c1e3598c00af8ac8a3b87cd0800b301cc1d15259f600a98482ebf31f00100a7a1fc4a8de5dfb009d570967d822b29⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨347,115160,0xb9696a7c2bf508300b3949c3c2f7dc8d00b786b124404a43f00b1a35c85f17768400b56918a72c215f400af5282e02c12e7800b30da137bdbf5f200ab7c19dcac6469f00ade9b9581c7128800a5059f00fb1238100a37c6242e9d019c0097cef29767fb6b7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨308,115884,0xab34068c95b1bae00ab400110adbd0ce00ab47df10ad5519400a70cadc313e70b000a7426d6a65a8cc200a7610d7a7fa4b3d389d264675621b071009fb1f8019bfaf7700a129f896ffa1e4900b5763116ccb040800af9e595c16326c200b3904f416e4d28d00ada781f8a079a2300b169c105373312700ab4d3b309a22f8600af01628795cf93300a7747c8054b00a200a998e7c1b2f263000a15b891afe69009009f39e8fb2798de000952f24cc96ee93e⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨255,116943,0xa736bf349c3a46300a742708d797de7f0000000000000000000a319b182809c14600a353167fe76d1ee000000000000000000099aad499eab572f009d051f28192cde600b17b8c9f14fa0c800ab9f9472b396acf00af92c3d8b4681c900a9a59874b060d4d00ad6a9ec5190801500a74a9b418c3fa7800ab068ab93d69ee300a3797a6a772f00b00a5d2b6baa7155fb009d89668c05e54a4009b7032dcc969d4100915914cf81eb826⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨283,117243,0xa3452383ee5c4550000000000000000000000000000000000009f46920b98a6a280000000000000000000000000000000000009743e309587a30800ad7ffcfa5adfcb200a7a16d78c3a1b3d00ab972a83c37dacf00a5a7cff300b6b8f00a9703fe9b09aa6100a34eadebe1191b900a70e8bd06ef140d009f7e1b82012415400a1f52a433df820400996447d462dce6e00978f6e90b4d628a008d39dfd9839a30c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨316,117407,0xa9885dcbee7a4ea00a3a76959b75086d00a79f5bbaf45aef600a1ad21d5a30b07d00a576514415e9832009f507ec466ce93a00a30ec5f07b33583009b6a93e56e50678009dda1f2249c627c0093e26eac730bda200936e15dc84262830087aac348a30d1b9⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨273,118500,0x9b2df6693748cf5009b39dea9f871873009b41b0ab56f70da0095ffb73dc88495d00973320ee4a49002009750578db0cf95c388d170064dce5786008f93e636982156c0091149eab92e485200a591c05dd065617009fac96c083889bb00a3a3ed9fbfbcc99009dab910037edac200a171bd16a928666009b47049f43ffd7d009dff4978eaee8d1009762e138208c61c00998afb7adc28a38009142518de0e3179008f2fe4dd4b6163200851c75775c48f91⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨221,119517,0x972eb54b183dbd100973a3bc7bda91240000000000000000000930c0fbf9b90b5c009342c673e5c2dd10000000000000000038899875ec0ec4e3d008be99cc2438d18c00a1921cde25fb8d3009ba8a073a8b8d95009fa163a6d055b0e0099a523b030436b5009d6f1be10744ac700974248fa373d5ac009b0390b64dd5f030093675fa103ee08f0095c303302b9c3b7008d6f1fc4d0b3437008b66e587298aff300814617374988a54⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨251,119617,0x933bd28898bf27b0000000000000000000000000000000000008f371e52e46ab5b0000000000000000000000000000000000008736bb116669653009d92890a963d8df0097a6ade52fc0a2a009ba25848840eb8a0095a4831d6512c41009972a7aa83723e40093452b7dd70a2e300970adf5a85af991008f6c09886e053360091e55513fff054600894f9c243f898d20087869cd5af6a914007d2b1d5bc6e06e4⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,119576,0x9998607c5afd1430093aa4fd651376a30097a8825107eba780091a841b734501ce009577abd9f0194dc008f46adfb3bc9e1d00930b1cfbd17017c008b5a7e7b2cbd40f008dcd60a2834e9cc0083cf926335d7bb100835b8a917452a870077988100b8776c1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,120241,0x8b297dfa43720a5008b348f21391ac3b008b3bf1d5470324e00870043d9e240ecc00872f85d3cb8ee3600874a3d10337a819007d36ac50bdc857a007fa66d904416f120081161f6af27368a00959d1bb8d8f8db3008fae408df782e3d0093a9aabc17655ef008da7244b670b9fc00917245dda37f0f3008b40d5ea845d9f6008dfb26fab944a6200875b0730c8fe72400898a062c4bba8a50081408f2d29b067b007f22266a833a48900751aba9c1772bb8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,120590,0x872cf1a3605fd84008737e1d118649c9000000000000000000083114417ed7481e0083450349c4c0e1d000000000000000000079b6287b2465ad4007d06bc6b3d589310091978f4e982019e008ba7f169552dfd1008fa39d43fc50be20089a148b23470929008d6f6880f7d2aaf00873f6bc0c2dd62e008b039917bc534220083670baff1c45380085c934ce01efbf3007d7abedbc2186f9007b622bbb6689c5000715055fca1de93a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119991,0x83376042b21ef050000000000000000000000000000000000007f369ba796b26c30000000000000000000000000000000000007711eb582875609008d8fc2f6094e0750087a01170ac3caa9008b9dfb557d5023a00859cb729694b9f000896eb74e6a411030083403afd1f2324c008708bbbf795ab10007f69728944ae3cd0081e5a74b820698100794ed6b58ffa45d0075ee13eabbcad0400671541d4bf72d2c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119525,0x89871acfcfd5d6b008397385753c14080087961995ab8d9fb008194e49efb1a7ed0085677223f0b9140007f381c957eaf7df0081fe63b216030cd007b488949f975979007db0414115e9c8b007346f4ef685d46a006be0ad550ee05c5005da2c4e02adbc34⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120400,0x7b00ba9c7ce57a9007b0f28dbed15465007b17548dde99ab50075769e2fe8306d70075e68e01aa986ba00770ed4e6de8f817006997f742386cd3e006def0630c96beb0006f52a79473b7a1100857bdd6127c0da6007f8a4350f335e5d00838584c5c5cdf24007d8153a4e4419cf00814e403b0828529007b1ce5caf3a3360007dbb375c4248cd40077203d3712f0dd200793025e2014849b006f8889985cc4ad10061cbc9de4e66f9e00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121963,0x75d583a7f4ccb210075eddecc564afda00000000000000000007152ce8df7fb7b80071bd4d8046f2a19000000000000000000065334c13d08da270069fe7416b198fc90081630d041d0df16007b6e743064f87fa007f6712822465ba5007960b7d866703ca007d2f523ba7da26a0075fe02192ca69c300799198c091d267e0071feecc2559aa870075303dbe28e2621006b94da9350a2e250000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122942,0x71b56160d3eca050000000000000000000000000000000000006d5dcd9cf6b1ce9000000000000000000000000000000000000613ce01050eb63b007d435b3776dcefc00774c94a3cc895e5007b449071918f8cc00753db54496543a40079106cb21cb353b0071c7687666357280075698041bddf99f006dbcd80538b0b1000711f4a6902f78550067311e21ca546b40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123632,0x7922100f50e89cc0073299b43742f46500772133aebf35f6f00711a0c660ae2fd70073dfc4a568e342d006d8c336148972f800713558fd5d366690069598b07a1eb519006bc4eb8c0b8ca8e005d7ad12c83afc260000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 275616740789136006593946824803631065481092836290891818324347

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K2N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
