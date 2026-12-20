import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,33,30⟩
def factors := Factors.ofNum 5314 9934 5998

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨550,65538,0xd5c14db64545e40000000000000000000000000000000000000d723f85c6f53035000000000000000000000000000000000000d750b55e78806f100d9056c673a1de3700d3fc38bb825245c00d95cee62a39a20000d5534d367abf4c200d9d108efa6af8ab00d5c1cf6c227c07200db34b02143ec43400d7259b3404f0d7600db907f154fcbbde00d75cd55fa499ff300db9e13901c5d62c00cfd5924be5a7b68000000000000000000000000000000000000d90e3f709b2adfc000000000000000000000000000000000000d95f0f34aa44517000000000000000000000000000000000000d9942ee4d6ad19a00d759dd01f5f79b600d731dcc7e6a4d8800d7cd98c9f332cfd00d7984c716922d6700d933752c893546b00d90e8e1617e30af00d9979bff5a38ffe00d9610b1cf7c2e5500db06967885cda5100d9a2e2f4429759500d9f93b3fbe4560a00d1deaba7eca8612⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨812,65538,0xd97537584a7c2e700d934c2dc884526600d9946882f4ec9f000d94ba72f9e79f2200d9a3ab9546a593800d94d9ee10fe656e00d99085ab653299f00d9265acbfceced500d9295db35d5ef4700d71e01df0aa319600d332da5aac0f87600cde20859a4bc505⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69742,0xd79148a43c9d1de00d7972fbf78acb2c00d79b10330b11cb500d5c33af6ac0168b00d5ecda99a1ac56900d7024904aad424a00cf39d76613a079300d1e32b0c66b1e8f00d34a1ea27ded2c400dd4daf857d3da4b00d92319b1213bdb300dd30381f49462c400d904da64e456b0c00dbff6518ae9ab8f00d79db459940df3000db76c97a1288bd200d709cf6049d165600d98beb97fd14c9100d3804ddef9e4cfc00d1f3e595bc79ab300c91db6780945d3800d7923af2745563e00d798220db064f8c00d79c028142ca11400d5c49f1c752100600d5ee3ebf6acbee400d702fb178f63f0700cf3fb99545b384700d1e61c23ffbb6e800d34b972e4a71ef100dbc37a148d7cd4f00d923b30f968dcda00db9cfc386cd600500d905687df89a61300db5c4397b08222700d79ea6a7cbc638f00db007e2a9dc388900d70a81732e6131300d9101984fb5c42500d381c66ac66992900d14094d17c04f5000c925789b15230ea⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨597,77561,0xd566c1914a249d800d56c859946f7c5d0000000000000000000d35b329e3acb00100d37b2b1e4794e560000000000000000000cbbb8135882ffc900cf20577a849ee4600db930a0b00d0f7600d7527a4dc00882b00db485b83be1d1f400d70d6d0e13670c100d9e4b2faecf32bf00d5707fdcc89b69600d93374c931269c000d39037f7313497800d7112230b87af8300cfb1c66dfbd482700cd89aa24901c08b00c53b3b8a16688d40000000000000000000d568903d78e570800d56e5712ae940f30000000000000000000d35d58fba0fc17c00d37d5fc266dffed0000000000000000000cbc606ca883c87c00cf236cdb500118400db12a54989d1c0b00d753f79fa54862b00d9c16e09e2ef35100d70ea9503ad728000d94cd6bfbcd0a8800d572533ed3b3cb400d7a87849da7bdb800d39275aa787c37c00d57aefb10ed459900cfb522ca401f11d00cd11a712a2cbe3e00c52bf8d8dc96f84⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨623,83045,0xd30f21e36e4aeab000000000000000000000000000000000000cfdfd70821b8676000000000000000000000000000000000000c96266f7e79858200d970e7446d49b5900d52de86038b3a0300d9179c14789740700d3bd31d3dd41de000d77a67f03c05a5200d3131a892af0a9d00d5afdd77e80a98e00d1043a6ac7aa71a00d347d0eb477729700cb8e551d9c1308800c9b6dabfea1924000c11371594145691000000000000000000000000000000000000d3114110d581a31000000000000000000000000000000000000cfe41fe4627cafd000000000000000000000000000000000000c968100d8303c8000d7f929f2e6e6d3800d530048fa18a81d00d780c73361d715f00d3c06deeae403b800d7055822511882d00d3153dea0ffe3f400d52c21c942d3f2100d10671f8b6f8b3100d1cb0425b9148a500cb922b759be8c9d00c934f72e504ed8600c10e976eff46929⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨696,87310,0xd58489ab47c1d8a00d1ca2a88edf90f000d518500ce13a09e00d13e322cf75639b00d36273277d03da100cf67f5fb609698800d170aab13f9c55400cd25f17ee6efe3200cdd8ec4ff3b07ec00c71507982c41b0400c521a7fec326cfa00bb7fa294a0c84bc⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨581,91256,0xcb7f9b21e967e9400cb8c57f50225ce900cb94b592c9c913d00c7bae2209bea60c00c90701cf5d5c84b00c91eb0c3197522740bf5d26917503c3600c1de914c64705a400c3450a4fd55cc6c00d37e4258930511c00cf2d56c151dd99500d304c296adbca6700cd8b6dced1d3a6000d131d4aa108555300cb9a68a46aa0f5900cf1c9ecf6e8523a00c92db818169d69000cb2823f9a52b8d700c3798622d77437500c1563caf216817500b7e6be0e98ec78e00cb82e14a5660e7900cb8f9e1d6f1ecce00cb97fbbb36c212200c7c0a7f19a5157500c909e4b7dc9000000c92193ab98a89dc40bf79312250966a600c1e7d5dfec7256900c349ac99995dc4f00d3741a52bc0bfff00cf2f69174f8630300d1ff05f39fd38b000cd8e3c9b61eb35300d12d69ccc53f57000cb9daeccd799f3f00cf1be41144af7b300c9309b0095d0e4500cb311c00bfd84dd00c37e286c9b7535900c15b41a64ef832b00b7f3b28d21e8791⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨624,94437,0xc7a465b5d35e68100c7b2209e55dcc9c0000000000000000000c3ecf37f58af64b00c523f4b7327b4cb0000000000000000000bd03ec62e12949800bf2bb0569ae08ee00cfc6374ec6b57f000cb610a80f18bce800cf2b2dc019451a400c9be64a0a597c8e00cd51efc8a4726c900c7bbb1e9835877100cb3476c5958f44000c54256e4a54588600c75f537e034e70400bfb98d92331b40600bd9a864a5e13fbf00b51e96e42d7db420000000000000000000c7abdf12ccd575700c7b9ad5d3058bbf0000000000000000000c3f94577d4aea0800c52a58f086f00320000000000000000000bd1db7cb66436d700bf375a836391cdb00cfbb3932e1c62fd00cb66311ca3852f600cf25f0478058eb700c9c53a0e9ba763e00cd4dbf32a99649700c7c34bdcdc8756d00cb3393c7ed9db5600c548e0b5324573d00c764eda2877d35f00bfc6175f3a1f0ca00bd9fd3050cc2ced00b52af1cb4879ea7⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨666,96044,0xc3d29d0da6f7e0e000000000000000000000000000000000000c12ae32898e4941000000000000000000000000000000000000b99c3ca013e65a300cbfad11998b700800c78725aac85309900cb48b7b81aa271700c5e73979982cd1600c96eb8340f3078c00c3deb0e49cc0a5e00c74e8344ce2010800c1581433401d94c00c387cec4a075cd900bba61dd3c08ff8400b9c9e0a747db0ce00b11306c2cbd8e48000000000000000000000000000000000000c3e8fef32bb41b3000000000000000000000000000000000000c13e2efed7b11b2000000000000000000000000000000000000b9eaa2c75d7dbbe00cfb1ffbea33df5500c796c1ff180047700cf197d12af0ecaa00c5fb947ed15f43500cd3a07ccd461ca000c3f538a243ea9ef00cb1e7378936285100c16bdacb38eb03700c74f83977047e0b00bbce5b4cec8d95e00bd8817583f101bf00b149a1c43b24819⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1570,96754,0xcbd7f899dd6c71600c3c57fe59451c3c00cb2fcf2e5b7d9f400c319763ccfa756900c94f8281a17b38f00c113af9679704d000c72c07da01aed9800bd8121287a8624900c34bf834509250100b793faf700c572b00b9744ddccdf38cf00ad3e42c4107e329⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨921,117288,0xbf06953448a549300bf113bee235fb3f00bf183ac40fff86200b9e34a16db862ed00bb1f7a075cc274b00bb399752b29a72d40b17a3c8e67725f200b3ca3176953f1d400b53637ac458636000c92c6415c82988000c36687ebea45cdd00c73ed2c169a8ca400c16ba7844adc3ee00c51e985abe6b98200bf1cfed9a69110a00c19dca1110882bf00bb4a2992313078700bd65292f8eadbe400b567dd36bfc747c00b385e48639a3f6700a9801477eb31d65⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,114586,0xbb0c12662325a2200bb1635198b2decc0000000000000000000b709186e2b7f83f00b73b0aa4621f9ed0000000000000000000adf2a34ef71798c00b11647277723aea00c51eb0830fcb6c600bf5239acd80fd2900c33758c6f5fd11900bd5f9cfb96542c500c12087adc12d9d600bb1d4a847d402fb00bdb60f9c96da08d00b75c6a4f923b8f600b9aaa73168d3ac700b19cfdd23614d0000af97751ab82f13800a5a19245ab7457c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,112911,0xb7206e2d209de24000000000000000000000000000000000000b33cf2016c21f04000000000000000000000000000000000000ab73fd8dce2379100c11d28ccb8c19f500bb502769d2c161100bf3ad0fa296f02100b96411aa011b3c500bd2a8819b3ae46000b728ae1a950da5900b9d25387fa46e3d00b36e4a55bf9a32000b5d6e7264830c2100ad7ed19ba8f32e600abb7669a28936fb00a18121710b597a2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨362,112110,0xbd279478b39f77600b75ac203d4df3f000bb486a4434ba19f00b571a1f2b6ae90700b938a9e78f22dca00b33410fe8f54c4b00b5e2a45194ee59100af68479ced3595300b1caa3707af970300a914bcd7c85b9c000a79c5c7dc140fb4009d1f8f958eb744d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨330,112801,0xaf1e948a466f5f400af297b42eabc59100af30a420966157200ab0813db8cdc49200ab3b05fb1a0024500ab580d346b39b0f40a14e514cbebb35700a3d3ea33ff7215a00a53f9f9fd4c26b000b9374d921167cda00b3691daccf6f3b500b7567a530c7856900b17bf0dea05b81100b53f5ef173be99400af3584d8b7f538e00b1d8194ab9b53f600ab6a78cb005091200ad8fa5eb373b34c00a5740d496bd635400a36a7b9dd5837cd0099732f16ba30be9⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,113720,0xab288d4b3645e0800ab335678e68bb8b0000000000000000000a71e182fce132c500a7554018c589a6f00000000000000000009dec9779e8f34e500a11ea383634f68700b5423d77e276b4b00af719589691238300b3601bf872567ae00ad829478a681d3c00b147dee0104094800ab3ade61c3d064700adeea2bbb33a87f00a77a1e0f867591800a9d357b47a8e1ac00a1ab6598ce9042d009fad1c31daa27580095abf3c57f6f892⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨304,113888,0xa73eb4d7b35db6f000000000000000000000000000000000000a353de4354a8ffe0000000000000000000000000000000000009b7aaaee926a07c00b14e1b520dc5b6600ab7c657e3fbeec100af6d3d61bb918af00a98ec10cd3d72d200ad562832313b81a00a747a9c4f39cd0400ab061ab81215b8f00a38a0599ff43b8700a700c1a36a0d140009d8d02dd6bac4c7009bdaa3c2bd88d1d00918f552cb590a50⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨334,113985,0xad5ee7307bd80ab00a78c7c00aebc72500ab7f267f7881fc100a59f162dc46288600a965c885e4668a800a352d36c09ab7d600a70dd3350e42ca6009f817353c061fc000a1f305828e3f78000991d54f3eb0307f0097bfc513a5cc4e8008d29953f036a8f4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,115038,0x9f39ad7de07dafb009f45aadba068c85009f4d8abad790402009b19d930a7edf6a009b505a7e99ec7be009b6f68e5a5f5db74091635b816bbd73f0093e799d7d78093500954c208102bb95e00a971bd8311257fe00a39cd6b9b61c98c00a78eacc7c2a3f7200a1a9851e56ed3e300a56be1cd73e9e4f009f52e821412162800a306b25eb9fb7c1009b831deffaae554009db124311257efc0095822efb0582bb900938a5d634e08ce7008985f8c0b22c667⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨248,116040,0x9b439ec0226d642009b4f72a53a0f05a00000000000000000009731291f834640f00976c1d94e67008b00000000000000000008f0831426baf79600912d1accbf7f9dd00a57d22d4fc65fb3009fa4fcefd1063c400a3980d58d5a4571009daf524ce3c6bd000a173fbe6e0afef0009b57b4ef087df79009f1279a512078b100979386155c12b510099faef6696beda70091beb850d6f534e008fd58331efbd1540085c507d6138387f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨274,116155,0x975b48d3cfa9b83000000000000000000000000000000000000936b1942d8b56000000000000000000000000000000000000008b975477b6da7a600a1894199e218be8009baf9ee99c33ba0009fa57d1f4796f890099bb863aa7d5821009d82fb021cf61b600976514e0cee81cd009b2288484d9a19c0093a4f32615cb8350097174656feeb9f0008da3412e83eb73a008d04a03e795ce890081aabc002ce9653⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116148,0x9d9b61ff238f6810097c093bfed5286e009bb8dd0f35b460a0095cce91013c41a3009994147ded61ae0009371541d3f69ba000972b5da0140a97c008f9d55d3715cc75009310f135dc269b700893386ac0bb97a20087dbf340b90b03c007d365fb14be3437⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116817,0x8f5b173a7b6dfcb008f679a41b9aefd3008f6ff3cbfad5d25008b3ca163814f5d6008b750126bad0474008b94dfb9942d3900081b0ca0b2d7bec600851d61a69ebc433008576275f2ff32450099ac93649caf0760093d235bb98d83ba0097c7362b65f7bf90091d960cd65a73aa00959a2ce21b65eb3008f757b57bfca54700932516193ea7f79008ba8e6fde5273fd008de5733337b276a0085ae750e4f86bc30083a078c9a10d7010079b1848d873134a⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117165,0x8b69665521236fa008b7601ae5307d9a0000000000000000000875cc7083b4356200879b57196e2674e00000000000000000007f3973f29191b3400816973f2f9ee5440095b345e67c32d92008fd8e3f1c2387490093cdea57e1d15b4008de081acbddde4f0091a2e35166c70f2008b7eb05e48cb654008f34a3537bcab2e0087c4764a4e47614008b20855f44f1e4800830226ce48a2ca1008102e0c487ba83a0077057d9afd99913⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116577,0x877f93f52e4655a000000000000000000000000000000000000839518e851df74b0000000000000000000000000000000000007b8e4e7d4a2f16a0091b6ab6f3107cc6008bdcdbeb42c400c008fd4356ef83563e0089e84281a9a373f008dad6ff5085c253008789ff9fcfb85c4008b42ea9470bb82f0083d371ccb1298a8008738754f85afd6b007dd176fd603b3d9007b743abeac31188006becd5e229bec4c⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116154,0x8db7da35af10e1f0087de4aeaf09adcc008bd68c65061e7620085eaa305291edc50089aedb189d0b3fa008388dab37ba8b7100873e173c6077832007fb2ae2603fde0700831ae85572aff330077dd8ac09458d280071987e1e55dfc02006398872daf2b9c3⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117078,0x7f4a82b20fdf8fd007f5caca33f887bf007f66f57333bfeb60079fa7339440ca73007b47469a7fb4004007b6bbb7c669287e006f2ad3b668d46ca007369bb5d421412c0073eeda005af709a0089b52c31c461de80083d9bfccec371ad0087cd7f334436c3c0081dd471f4d510180085993f7b92085cb007f6df7651903402008319d4dc610d882007b82c38d2b87f1a007d97f6c365d72c100751ec6895b8bf450067af1e13de7406700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118704,0x7b3376ed45c8237007b42fc3a0e0b0fd000000000000000000075d39680e0c6a72007730b2659bd9b04000000000000000000069c22da749ff206006f7501b23b758a80085a10fc5cc21c97007fc145eb1a4fdf50083b1c3fa3fb29ea007dbd3a6b7b09cd400817a1d24ea7f2c4007b4d45cb2600fb0007f0381f139a551700775c64d16eefc5100799d64af35b3a2c007127cab651835d10000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119735,0x7722e4e9d04f1ec00000000000000000000000000000000000071e92db7a1f201200000000000000000000000000000000000065d035b7ab18899008182cfb6e09476b007b9f1fc8e181024007f8f02e4bdc4299007997fed7b4ab0ac007d595309b800fac00772e877e7bc49640079da868c9df08710073344cc737d77dc00758a28cfc88f4ad006bbdebbd586450c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120463,0x7d60dd374e49c2f007779b141e7efefc007b695e5bb9163d90075700b2dcfd58da007934cc8123fcae300730b2e43cd18e0600759baba6892ec51006de6633820d932900713898cbe1f340e00631579e1aa2490d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2008574992287876874642202698208685182559117171799544575422978

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
