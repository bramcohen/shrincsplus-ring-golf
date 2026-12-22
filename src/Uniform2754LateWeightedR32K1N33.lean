import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,32⟩
def factors := Factors.ofNum 5084 9094 5711

private def p32 : Recipe := ⟨0,65537,0xd165039d2ba16e800d11d9c7dbc8125300d365039d2ba16e800d31d9c7dbc8125300d565039d2ba16e800d51d9c7dbc8125300d765039d2ba16e800d71d9c7dbc8125300d965039d2ba16e800d91d9c7dbc8125300db65039d2ba16e800d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨394,65538,0xd7a0c442d1da40700d7a207ac8f6907100d7a2dc151eeed9400d7d687631b6278900d7e0a02b2f8704d00d7e660f12467d7f00d7264745d354ff800d777ba32f4f916400d7a3ef10167fa5000db1064a0d63475800d706e68beedba0a00db5ec6774b47d4800d7515cac0674d0300dbb9c1d1ff1822400d7a36ccb81e583200dd0b33866c0472a00d7ea0782d53c48800dd23e7ee37ba4c200d7befd13e23239f00dba25ae7d7f65ea00cfd1f1ebc7f046800d7a1812be2e545e00d7a2c495a0740c600d7a398fe2ff9deb00d7d7725974f97f600d7e18b21891e0ba00d7e74be77dfedec00d7275666678b7cb00d778c953892f93800d7a4fe30aab622200d94a6b8dd1e079000d70754713badae200d9a9d454308fd1e00d751ee832ee3dbc00db0c61f3ed2793400d7a429b492f088700db44e3a8625f2db00d7eaf2792ed34f500db60e950be909d800d7c00c347668b7100d9d428c58d50ba800cfe2821588faad2⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨536,65538,0xd79b61b1a7238b800d79de959ea61f480000000000000000000d73de72797f7aa800d7490475037c6000000000000000000000d3301f47a11674700d3d74ed9ea6a56a00dbde680753253b100d7b15e689766a7e00dbecc1f6e7319a900d7b9e779f0ae04800dbe0c33cc6000c000d79fa3f32b16df000dba94ed507d77ec00d75029aa86a05f700db20ac976a155d000d52801aec567e2200d505b7140455d8600cbc88b7515273db0000000000000000000d79cf02fd12cdec00d79f78efaa919b60000000000000000000d73f22d39192d8000d74a44d68f2a4d10000000000000000000d3313ad810628e900d3d8bded5f5812300db2617cbb732ae000d7b2e4e4838564900db2f890def0e32c00d7bb82edee36d5d00db28cc9fae8602c00d7a134476643aa100db076541073f83b00d7516d09155858300d9655927525587f00d528d2c691b654d00d33447cb3e4055500cb6c6679895e330⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨303,71840,0xd5d2b06609fee58000000000000000000000000000000000000d513a7e1540df4b000000000000000000000000000000000000cfb2131dd10a2d100db9bb8ed17c45c100d763b95803cc55900db6bfc3433078ab00d734a094e1d006300db2768aa4bbe14800d5d66ea37955b4b00d9a07a77b853cae00d51fbb62bf07f6700d7a091a7045b7bb00d15404a56bcba3d00d10a5b8e2eabf6000c740cb3857c2255000000000000000000000000000000000000d5d4760009df465000000000000000000000000000000000000d513c860cd05053000000000000000000000000000000000000cfa2fe58510b47000d9fefb23030a03500d76580d78cac2a800d9c55c85a10231e00d73613baef7c4fb00d9712e28d83b91100d5d837989d6142b00d9058987425f34e00d51fe59a92eb42e00d7064e6cce35b4900d14cc4198f2c04000cf409626980d73d00c71e7e29f6a0fea⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨412,79298,0xd91dfe7971b22c700d57ea6c49d6c92f00d7c93e8f334aa9900d5284c3b0c12ffe00d7481b38691e99c00d384156cdb708b900d58f26ed32bb6df00d1845a3760290bc00d34398cf994f2ce00cd2b1ac5278a90400cb0a687b571510e00c1d195fde963ec7⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨498,85150,0xcff1667a4ac8a6a00cfff220fed6e41c00d104137fb065c5e00cd5f7133c7d121200cd965b8e4e797ac00cdb5a5d06110c3040c53ec2779b9c6e500c7eb06d6f19540300c9521a71a46ab3600d7865ba1477c3cb00d33c5592289b73700d71f11dec94b87400d1c2a5bd078678800d57326408e75fda00d1072607a6542f200d38970778d1c29b00cdc980d62716b7800d1033070ad2d31d00c98ac4e455fb49a00c753342a0c4c3f200bdfa214bb33cbef00cff203d797c43d900cfffbf6d3a69d8c00d104622e56e391600cd60132d1620b3d00cd96fd879cc90d600cdb647c9af6055a40c5436d188ed961400c7ec827ce752a8800c952d8449f4967800d5ea33d10d6d9be00d33ca8109ee9f0f00d56a8629a924a2500d1c31f2d010463b00d3d6f73710f7b9d00d10774b64cd1faa00d1f7d0d7cdf2aea00cdca22cf75664a300cf52407b5c9479200c98b82b750d9fdc00c5b23b344167b3100bdfc7440bf06008⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨599,89370,0xcd37fb0914f617700cd4059e9e9fd3a20000000000000000000c9b4e6818f1b50c00c9f5b55bc9c6fb70000000000000000000c1d59f2fa5b279c00c529c96d3a8695300d5140cce5f1dbbf00cfb6e0dcac8a24200d382734c2f724d900cf28d21329a66f000d1d980fb99bab5b00cd462b47dcf0bed00cfe18fdcbd89f9500cb106c44c5fba6500cd43dcce576777300c5c0890d3e45d1700c3858bd580b0d8800bb1c59b7213cb780000000000000000000cd38b4e46e2baf700cd4115970f4eb2e0000000000000000000c9b60d3d99f5f5a00c9f6e9141fc16bb0000000000000000000c1d8abd45cffb7400c52a824d1e4b76400d35bd7334dd709800cfb7cf7f9a7fb3600d1e9d54de4d2e1200cf2976eddb4189a00d12d6069f738f3a00cd46e8325a78aef00cf34ca4ff6247f200cb110a3fae1508b00cba42a37ea7242e00c5c165b5b8ec8e200c1f9972924e34f700bb1b1cf0579f593⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,91729,0xc97ebf9f80dc042000000000000000000000000000000000000c71583ab2972083000000000000000000000000000000000000bf75a7b8be18f3200d1622da9d5a1cf500cd1693444b2281400cfe3349d51e3b3600cb6ef27a97cf08600cf2000031320f8900c986fd295e6ae0000cd1d1b61ff0ed3900c737e45bb22775600c97150c72deaef100c19c7aca573ba9000bfaf5732e5573be00b70473f2f558ed5000000000000000000000000000000000000c97ff1dcb694867000000000000000000000000000000000000c716587448fb156000000000000000000000000000000000000bf7696787b35aef00cfbf1c8eb46f0dc00cd17743e41c1f1800cf32d1361b8c44b00cb70195a0d4929000cd6f3723cf62b0500c988330d383339200cb6e148dcd1f1c700c738c54d6704ae300c7df5cb7510fb9200c19d0b5942ec6b200bf196b2dd587ff400b702ca42d68a177⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨694,93324,0xcd0fdfa8edcb33000c95152fb54b266d00cb6e1dafe3a6a6a00c7b2ca7cf47497700c9aa4c6743119ff00c5be519b9decdb500c795a06c9546ceb00c344f1983d4574b00c3dd4c126cdb0e500bd1e5373070e44800bb0a05638c3b5f600b162fda9329b256⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨497,95290,0xc1b669edd4989b700c1c6350e2b9a7a100c1d094770f9951e00bdde1c4cbd1eebc00bf1d011c23e3b2e00bf372f7bec5c44c40b567dcd7f21cffc00b7eaa835ccebbea00b94df677fa311f000c9f2ef2943835ba00c5824a013f149af00c9455872cb78a3b00c3e2ffcf3e8fbf000c769c8e96bb01a100c1d7a593f43e13000c53e863509c3f7b00bf47cc92042d99f00c13b336c01105f000b9843528f6d8a7800b756ba9d671ec6b00add9aca004938b500c1bd824455f338300c1cd4d64acf517000c1d7accd90f3eeb00bde9e75c9b77bab00bf22e6a413101a500bf3d1503db88ac140b5a02ef63baa08600b7fc8c17823495900b956e868d4d58a700cd2aa5dfb70554800c58743c5b6210f400cb857c3aad0594400c3e96cc00b4c3d000c9b11bbd3022f9d00c1debdea7598afe00c77d51ba4e88d2000bf4db219f35a01600c379573733e611600b98d2719d17d12f00b99a4bb79f0b1ff00adf7a8e6f2c8ce2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨770,97000,0xbdce37773a1893100bdde61464293f060000000000000000000bb046047a06acfe00bb363157d9d1e660000000000000000000b3077f38b11368b00b53176e57783f2200c70ec222294df2500c1a0229d5626e0700c55af77b2b19f2000bffeed02f6ae84c00c37b8b3e9253edb00bde9a80c2b43bd200c14f4d7751064ad00bb577d135e9e2bd00bd707eedc9f612200b5c3b70a7a31b9600b391777b37f9cf100ab176d3c3d3a5000000000000000000000bdde61d6a0a414400bdeeb5a658c104e0000000000000000000bb11f89d3f0fda600bb4442b28b9d2810000000000000000040b35d14dac81234200b54d2293f52509300c94422f7d56288400c1ab99e9bc6d81100c79f5e753b4137100c106ee331fd04e100c5c65e5a103ce9800bdfa1909fd1679600c39167c4eec780900bb65db398b1232000bfb92473badeccf00b5e112659bd03ae00b5e09d014aaad6700ab5451a693e6ab4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨891,97650,0xb9f45215247638f000000000000000000000000000000000000b7372020fbdd41e000000000000000000000000000000000000af9e0bd670cb86600c31ddccf1b4d6f800bdb61a23c032e3d00c16c7b287894a7a00bd0be114090327200bf8e683e18d289900bb0103043f95d3900bd639f3cc3cd13900b7682332605a4a800b995fc5fabe966300b1abdbca22f296f00afbf5b6eb7c2aea00a709b1f46c7a4bc000000000000000000000000000000000000bb089ccde98e96a000000000000000000000000000000000000b7509afe5dc81de000000000000000000000000000000000000b1120904709d01f00c55637ef0fb75ba00bdc9fa8159025e000c3b456101b1a36100bd18facef4a43a000c1dcf35b16c74b300bb0f9fb8d70307b00bfa9bb094686e9800b782a600f20573b00bbe605f8a85591b00b1e5e0420bb0a1b00b30bc67e99c66bf00a75c5abb59a5fb0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1092,97810,0xc1670fb2dbf38ea00b9ea84a431958db00bfc8fb7cea391c700b92d1a5dc9c8d0300bdf19f44a07215b00b722778b31cb38e00bbb5fe1bd93730c00b38e605418466d400b7db1e802a5455300ada59445d0eed4e00adf9e6fede4b57b00a3307002b06b351⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨652,115480,0xb3edc788fe4a61e00b500b790a9f56b500b5072bde73a59e100afcf7b01ffe790e00b11322337b924b800b12bdbc903d559240a7567b38a2d840800a9bdd2aaff8b4d200ab2fe6f857644c000bf104f4032b85bb00b945ff45cfb013800bd2550a1225a57200b74fab714a62a0000bb0bd549c0f72d000b50b91928fadeb400b788dafa13526d500b13b8c4ff45e3a900b35ac45e6b8a5d100ab617820c06a89100a9675a545c894ef009f6e574d5a7f77b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨306,113526,0xaffdc0452e64ee700b108557755c63180000000000000000000ad005220093ece500ad2fd89d778e1b60000000000000000000a3d4cea0156881e00a70e3f2fc638c5500bb08751d265584000b53a0d880cfed9e00b921f0e108b1a0500b349c43711334ab00b70fab6b1df1f6e00b10ef13c59f287c00b3a1884a63ebb3100ad4f9826be6d17200af9d02548d811ee00a793a5ca9ba2ef200a586f1f5dc58797009b9739145862aad⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨332,112157,0xad147a934ca4f57000000000000000000000000000000000000a9336305bc38a34000000000000000000000000000000000000a161eda0fd20b4900b70b3a9fdf877fa00b13caec5052809900b529159cc429c4c00af51f1bd1e8656f00b31c0ac1a09a73700ad1c4068a9a581b00afbfa904dc68c1d00a9628c2580ec0e600abc83ac10b47e7600a373bc1f522002800a1aa4a5b527fbaa0097762b7c53661f5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨365,111545,0xb3181158503b12400ad4a0bc9ea1489000b138cd995e54a4200ab61c0ad1d9a93600af2b8e75e9f0e7d00a928c8d733a1e3400abd1134bb8a456500a55d46b79a2af0e00a7bb5ce166df835009f0877762e80b0d009d8ea6c83cb2b4d00931435b06fbf627⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨332,112391,0xa514a2a512e893d00a51f232a6b6568b00a52608e8c911c1f009ffd6f3aee3e04900a1301b696a1439a00a14c3facb42fd7140974198c8efbfb8b0099c011695954611009b31e6caaecf81500af291a9398d73a900a959f8a5181749e00ad480b21df496cc00a76d5c71ae5fcec00ab3308fc2fdfe0a00a52abbe60bd82ce00a7c6fe7198b03e200a15e1b3dd2a58ab00a37fceeb027ca6e009b64015094bb05600995c0fc397a9c46008f635b7a9833e0a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,113457,0xa11dde7147a3c7f00a12845c24fd5d5000000000000000000009d12fcb8641ef75009d485acf02a1b24000000000000000000093d9ab64d53c8f2009712bc1fb7c71dc00ab34a1878f9a2a900a5631eec4461abb00a951f5e3cba2d1e00a374354767fe29d00a73b39257d81aa700a12f8948cd8464e00a3dbaf192370b33009d6c07a83e111f9009fc001672cde851009799562475b9b3d00959b2cd245d9122008b9a688ff5d1c16⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨303,113736,0x9d329261e94272600000000000000000000000000000000000099462a336b82844000000000000000000000000000000000000916c35efacf1c6600a740282998251c700a16d8ad8b10720900a55e639b6d315ab009f7f8e4a4c92d1900a348709d9c462ff009d3b3558d505667009ff701a54fe1b7000997a7830c356993009bebdb6990a502600937ccc2596db1270091c75146585758e00878043ce6d4951f⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨331,113885,0xa34fe0c1fedbf2f009d7c848b468b8ae00a16f054557b9cfb009b8e9d9da1a38e1009f56d89fd7fe86c00994562ffc64e29d009d028aadadc93d0009571e0bfcbced820097de25e8bda2474008f12b9024c78008008daf08c96a1e496008320447e07bd962⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨291,114937,0x952d10e2644d4aa0095389481eeb537a009540246c12bf73200910ef9dc613c13800914347703d543b800916114a316e8738408758afba4c84e740089d6e6bb77cf3ae008b407e3579a2694009f616e16fa8619b00998bb6bd19bffac009d7d6957ce2872b0097982f464c2f9ea009b5c5e10deeb9200095454b590ac8c940097f7628bc47cd09009173fdda5ae8db400939fe6b22685753008b748a2555566ca00897e80b112dd7e0007f7db07710ab83a⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨241,115903,0x9136d063e84f3a10091422b2e254550300000000000000000008d25f6f799f53ad008d5e943c98100b70000000000000000000850159834136dfc008723b0cb9e725dc009b6bf64cce87f680095933c69c39e211009986261404960d700939da5fee213fd40097642269a19fb1e00914a18ebf6934d70095073a4cffb6212008d846bdad57a9c7008fe797e3c6057f80087b006c6adda1880085ca0a8a402a6f9007bbd1464354b4cb⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨266,115972,0x8d4df8cf5c12b20000000000000000000000000000000000000895e74914bde056000000000000000000000000000000000000818dd44be09d22c009777721a3f78ec900919d75ca6ea2bb100959313a333082c8008fa999f9d20b486009372c760fbb1f04008d57611a3e93e69009117077416de7310089960e75201254c008d0d2f344c7bb86008397190fd54479b0081fe1f357f629110077a519a0c568727⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115922,0x9388ee1cc77b484008dae0c9d3cb35000091a5f7403d2a8ee008bbad5471e625d2008f83afa224a539e008963ceb9dcdbda8008d20152649d5a4500858fdb52006df85008907e17bb303f71007f2ceac8a1991b5007dd3ff14c101133007334c8ffbf28b8d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116555,0x854f4dc99a5bfc300855b5b8db5ef31800856366d6b40d69300813397120f5577200816a203987078ac008188f4c0f10130f0077aa55802de80f6007b17f5b7973ff67007b6ed30c1d0d6fc008f99f6d6e08a4820089bfad889855e0e008db47de34cf03880087c7b751f748c80008b8a6e78b4b7bd5008568ba8fd1b9a8d00891ae22b121d3de00819c54d30bce7ca0083d79c7798d0bbc007ba5eaf8c63107a00799bea4db32ebaf006faff58ee24b558⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116874,0x8154e533a15490d0081610faa199847500000000000000000007d43e27ba127aff007d80815cad07398000000000000000000073befc01f8f44d900773846a7313bd25008b9aa4f9e88b7880085bf2e826c077fa0089b42ec55ce4f1a0083c6b55afce682000878b82549416e490081697077b3c072a008522de8bd52e88d007da859087b0cdb200810cd8b68b7c31d0077cfed5f0dce33c007533060c148a62800659a8fe17357998⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116574,0x7d5eedf4386449000000000000000000000000000000000000079671b43781d1f90000000000000000000000000000000000006fd0053fdadb8e30087951a2f365fa5a0081b9131a27e55fe0085afd0ec9f58067007fc2baaf2ee4ebb00838a5e7cc7d0ede007d68de8027cb85d00812592ed0b8586a0079a2d8198ab3d48007d12a09477b99930073714b37078e579006b5af96c515427c005d5bebc5bf1d5b1⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116514,0x839130b37ecb6fb007db4e538b68d31d0081ab1f516e0046f007bbd51f44d501f5007f831829eeb321e00795efe4fa7e4a69007d1783418ce74ae00757319fc5f33e060077d2beed0eb5dc2006d0e7109974c7b300616cbdfb355967000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117920,0x751a1dd3e23a07000752a584aa47df18007533889000b0af4006f8767e6e3a65f6007102ec2ff1c7d6a0071220bfd827d8dd00634e2b3b4bf9f52006798a369de408d0006917b51e3f14969007f8660140acf3420079a6eda07cbb225007d9817dabed89e80077a4d494feb2674007b6319fe8bc842f007539cb5a2a55b0f0077d5f16ca092c52007135b5aa12e2e63007328c503b11649f00694446ce6fec4fc0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120151,0x6fef4e11cfffca60071052ceac54f9b200000000000000000006b45f72217ec875006bbb9aaaf84231c00000000000000000005df76b9a773ee870063a560057f046d5007b6816943295ece007582f369bec1413007970ad6a47d847e007378106ec30578a00773863cf982e1fc00710e21dfab103860073965c6cb91cc70006d02068cc13f55a006f1957bcf3657c400654e62465e5403d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121835,0x6bb6b3d8cc3452c000000000000000000000000000000000000673dbc4746811030000000000000000000000000000000000005b038e3f7c741cb00773e8974e0b8adb00715437a3449c47200754187d823c5b54006f45a58eee62ebd00730c38da9d8141f006bca41f83863728006f5a4cdc26aa1be0067a42b5bf4f38fb0069fd1d50714ee9d005ff7be86737438e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123077,0x7311ead23e401bc006d23410dfe1949c0071115db04ebbdc0006b132c590f6bee1006dc0646ae4991090067791aaf9b9b154006b18acd6b8a61bb0063309af6937f3af006586453fe99febe0057364af6cb37e120000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 206202512759192441379256000888370288480442619533748195075241

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
