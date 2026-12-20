import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,32⟩
def factors := Factors.ofNum 5177 9468 5833

private def p32 : Recipe := ⟨0,65537,0xd173b259fe21d9700d1295b7b31b4adf00d373b259fe21d9700d3295b7b31b4adf00d573b259fe21d9700d5295b7b31b4adf00d773b259fe21d9700d7295b7b31b4adf00d973b259fe21d9700d9295b7b31b4adf00db73b259fe21d9700d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨468,65538,0xd7ad662d4b15f7000d7aeb6e402b3ad400d7af9408dcd06d300d7e2387a4d4d81300d7ecbb8fa249b9500d7f2b8e754b965a00d724d0e0c241dc800d7799d51df251ca00d7a7a399e435bc300db19d25c79b38dd00d70ff0b5ee959bd00db6a7579f2bbf0100d75c77daaa212bb00dbc7817495fca8700d7b02ab2d1c839f00dd127936d41a00100d7f685e86898c4e00dd29634bfb4950600d7c3ce7493204e100db9fafdd7e54c5200cfa9795812570de00d7ae5f01ba494ae00d7afafb871e701200d7b08cdd4c03c1100d7e36dc6016d57700d7edf0db56698f800d7f3ee3308d93be00d72633fca1ece7000d77b006dbed027300d7a906b5c3e0c6c00d963ef99ea213b600d71080dc178d1f900d9ca262e5041c1b00d75d37ab9c02efc00db202857449a26900d7b1238740fb8dd00db5b8a13efb5a2700d7f7bb341cb89b300db7670861000aa700d7c5319072cb58a00d9e40807e8de7d900cfbec6534d938b2⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨617,65538,0xd7a132422e2cdea00d7a3cde15d0918b0000000000000000000d73fe928a6655f600d74b542dabfbe290000000000000000000d3248b175ec5b0000d3ce6d354b3acf900dbe8de6c429d06f00d7ba90071b7750900dbf6490480e5d9900d7c20fc2accd54600dbe85fc4098652800d7a59622e87942400dbadd722441b0f200d752abad8d2565300db20eff8d15d1df00d524c4f51454a4600d3d793bf06c870b00cb8901923c474a40000000000000000000d7a34d0d087315700d7a5ea1c7ba6baf0000000000000000000d741b597466b14000d74d26cf43fe4f10000000000000000000d327c99ee41132200d3d2191dfc1790500db38ed36efb2e4b00d7bc8fc250120b100db422fb0271bad800d7c42f9c7fa31c200db39f7b58d2996700d7a7b358ecedf1600db153a92232d9e400d754823e2db6bdd00d974854cdd1ab3000d526bc61e64243f00d3210c1e4b99e6e00cb4390ed65f430c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨328,72006,0xd5d20ed70798490000000000000000000000000000000000000d5106e93a1c38e9000000000000000000000000000000000000cf94e7b19cacdf100db9f07631b9920400d7664922253923600db6dda4b08eb46600d735dc68add577200db27b07ccc1d7d300d5d5dcc57a00c9900d99e20283ed59ae00d51cab0e245587e00d7985db19cdef4300d145dd1c2580e0e00cfcbda5440bb62d00c70e4a3e1168845000000000000000000000000000000000000d5d5388d4d49ad6000000000000000000000000000000000000d511d42c7238151000000000000000000000000000000000000cf8d21db78450f100db0c2d914d831f000d768cac02fa186e00d9da87fdbcb2cba00d738092e895650300d980d5578c7a16600d5d90b036f63cb200d90edc304c7280c00d51e1e96df2078d00d70be4ba270615800d142862d9320b7600cf208fdce4eec7900c5f0daa9abe2b6c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨459,79500,0xd9285493fe604ab00d57dbd839b0ca1200d7d80e0214aa95500d52693be1ddfb9100d750dcd7d97973e00d37f9255e7ff0b900d59614a6479c90700d17b943105131b500d342afca6c9465500cd179bd649b4b6a00c9d5c98d5aa3d0200c1879c5c9a6a64c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨543,85421,0xcfe355cac533c7800cff0e880a4d7cec00cff9d297cb8e08e00cd4eb40575b9cbd00cd8460c5e8558c900cda2f610e2d05503ac5186d77c1202e400c7c3946f9143d0d00c938584369e01a100d780db0712df90d00d3377ee97b4026d00d719ee6d93a992a00d1b9ca87b72f97400d56a542bab376a200cfffe55daa371e300d37c3b2032c5ef200cdb65e41259267d00cfe93622cc2c15900c96d512beaaa24d00c7217f318e3818900bdaf6a68c354f8100cfe41d140f83a4e00cff1afc9ef27ac300cffa99e115dde6600cd4f7f6c0192b8a00cd852c2c742e79600cda3c1776ea941e3ac51e201440d92cb00c7c562a54ca113c00c9393f5e478ebb900d5f74862c01003000d337e7b3cbca1fa00d572cb717a2bf4e00d1ba64c025d253900d3dee3979e81b1f00d10056537a437dd00d1fb4d505ff654900cdb729a7b16b54a00cf4d0b55bcd2bc700c96e3846c858c6500c582662d771839c00bdb1f9bf19b563b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨638,89725,0xcd29d416a88e18500cd32018997592440000000000000000000c998277ac7fe65300c9d6caec39222f60000000000000000000c197c777365070d00c50dd84314373de00d50c35e7d71d68200cfa9be37c1c156100d375af95a1a7aff00cf1e5c36b989a7400d1c68eca9431fd400cd37b0e2e733c3b00cfc92e1b0b68ad400cb0041026e54bf600cd2d543933c674700c59a10e76452ff700c34baaebefbdc7200b9e004195bcc7f50000000000000000000cd2ac6f9563410b00cd32f6ba27b167e0000000000000000000c999c355c33fed000c9d87715b9ada6a0000000000000000000c19d7a89b8923af00c50f37d86afd85f00d35ff62adf6242400cfaaeccb90a82a100d1ed53c9b2b365600cf1f2f0c1388e4100d12d5ee0473771b00cd38a7a55a1f83700cf31727dff7fabe00cb011c43aebf24b00cb97a447248235f00c59b9c0d762427d00c1c015374c98bea00b9dfff2fc63726f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨678,92142,0xc9674cb1e87613f000000000000000000000000000000000000c5ff1a402ef0165000000000000000000000000000000000000bf4156bb2f195fb00d15298cd853362600cd09d5f85c01cae00cfcb85635db5d7c00cb5c1382cbe5b3f00cf0fcd6d5a8c31600c96f3d84dd7771a00cd0a2e1c6fda58600c7206b3f8fa075600c952c08bc04e71a00c1715314cf946a300bf6aa63a2b5fa2800b5aeb3713246513000000000000000000000000000000000000c968f6ee2650355000000000000000000000000000000000000c700e0ed5879b21000000000000000000000000000000000000bf44ebadd03a6b000cfbd2a10d46af3000cd0af9220ff9cf400cf2fe8986742cb300cb5d99e8257ff1d00cd690100f7933ff00c970ec7f0d1b85400cb641587d90026300c721cf61460dab600c7ca5b4a55aedfc00c1735370f3b6c8700bdec726fd43f61e00b5aef0722de93ce⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨738,93749,0xcd0a3eeb3ec91b700c93d2623e410a5500cb64acbd38fea5300c7966c38c5a43ed00c99c30f2bbc4f2800c59d41e6426c9e900c78402f701b98e800c327f67a6474faa00c3c001084871cd600bbece5fc17b92fa00b9c81538e61418e00b11a30e5c53fe30⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨539,95716,0xc18ea568726425900c19d45097be3be500c1a6dfbedb1a96e00bda8f543a017bf500bdfca8f742ca62700bf162d16c75cc8a3ab5275b08585b2eb00b7a0868904d71e200b91c8d87f374af900c9ce8b8d7743ecd00c565742102871b600c92c0bb3de19f0d00c3bc46696cd135500c74b0f919f016ee00c1ad6ad8df139d200c51ff7c7c0ffce500bf254eda6334f3600c1152cf6649df3800b94b3e36ff01de200b713229be496c4100ad75db1bfd3ae5400c194b8ddd0ca84800c1a3587eda4a1d500c1acf3343980f5e00bdb2f24428f2b6100bf0352fbe5d2aca00bf1b2b970bca4413ab5552b4f2dd021c00b7af04b4040967d00b923cc9d730dd4600cd184f8a471ae6300c569be10b18b0fc00cb6baa8f1989e0d00c3c1cdc2fbf98a100c99141f6b78074900c1b37e4e3d79fc200c75d070993e40bf00bf2a4d5aa7a26ed00c34ff267032391400b9527d4c7e9b03100b94d794a82a6dbe00ad88360e2164a95⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨776,97459,0xbd9cc63dd78367300bdab925f23cd9de0000000000000000000b9c4a93a50ec10a00bb0f4866bcb85190000000000000000000b1aa5766adeab4f00b3ff4ff8c444d8000c5edf70e68c1ac800c17ad795cac267400c53abb609161bdb00bfce223cc8f30c400c3555cafa3dc8e400bdb5e5e52c512b300c129a3df75c1a8a00bb2d577a5cfa0f200bd3eb9862436cb400b57cfdeea96dac900b33df9e2cc14e1800a9b39915deeee4c0000000000000000000bdaa5ae828d0f7300bdb94b01bdfe3330000000000000000000b9db18473ee1f2300bb1ae66cb35bc6a000000000000000003ab31d566355045f800b515843f805e79b00c92b5a0c7773fed00c18498af378f7ba00c77d776ba3353f000bfdaca38c6215cc00c59dbe3ec1d32a500bdc3b70951705fb00c368c026af71a0b00bb39368af8b8bcc00bf824e4c9d9489800b59437e4f84eab600b5816606eaeaaf000ab0680194794fbe⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨907,98158,0xb9b6ac238ea4548000000000000000000000000000000000000b709e30c1607832000000000000000000000000000000000000af4b5005ce18e1300c3004de53c6f82c00bd87f17d7da5eb300c144cb404afe3e500bbdbebe60a2fb0800bf5fc4521786e0e00b9c30dc4e47a1ae00bd35c3f1a51e44b00b735acad28dd4cb00b9598914024c7d900b161f115f4908e600af5d06395bbaea200a5960929e3a41bb000000000000000000000000000000000000b9ce74625e31764000000000000000000000000000000000000b71e7317e116a8c000000000000000000000000000000000000afb86e784b53fec00c536a6697fa807900bd9893467ff30fe00c389a97904e4f6f00bbf1b7fdea465ae00c1aa5aaa9f93f2400b9db1b13df9f03100bf777265b9e917c00b74b1865107033200bba2cd2cc86945900b18f417bf03b0ea00b1a707b3353624200a706f872354ecb5⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1131,98354,0xc14003f89691f1e00b9ad03230bed97a00bf94a72cb4c2c7c00b9054e97939750800bdb470d417bfc6600b5f1766256ea10200bb7adf3c87b95c200b34d2b41114812d00b79190deef744f300ad4ea6a31c9c2e000ad875e4ef35176b00a1bc66d302f8230⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨680,117729,0xb3b1b6a06d763ae00b3c37c0ece5b93100b3cf27fe7d701ef00af86d3cca5c2a7a00afd21697a5af53200affcf88c53b6cd13aa70443b0253e11f00a96251585c384f300a9e54056737f27b00bf013f6e4fdb5c500b92dc8d1429ea5400bd0f839e2c259b700b7300f60877ecdc00b9e3ceb4424ebc000b3d71ba7b2807bf00b758677fbe593dd00b10c1761f3585d200b32303dc3ed5b0d00ab1ab11ebba229200a90cb80b88b8228009f091d231ab710e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨303,115515,0xafb4fe8b4f55fad00afc5cdad1eb56510000000000000000000aba5d7f64c9857f00abf7618fca6a4a30000000000000000000a35faf424dbe67e00a5a73e24348791c00b9e57471b641e2500b51a88a57fd066300b9053d8fc40528100b322d939908068100b5dea9c040f4e7700afd18d8ff26a2b500b365fbaf414280500ad16f0a66910a6800af54a40dc47cdfa00a73ee1cdfbc590000a5207e23bf9e6b8009b23cfe4c7aba03⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨331,113997,0xabcfae652210746000000000000000000000000000000000000a7f0ba16bc4ba5b000000000000000000000000000000000000a106e213fa1ece100b5dd9535567f4c100b11588edb89080e00b504e7ec9f7681900af22badf3504ad900b1e88dad13974d900abdd3e4a9b0197100af7778f3ce1a38400a9205d1548a6c0600ab71de27086956400a31f9563c8f451f00a13617ecdf6b3810097069c2043495d0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨366,113280,0xb1e855993b4bcf500ad1a507c88c38ae00b10c4400988b6db00ab2957f8934490a00adf7c31640de67900a7e77beced25f9600ab7dd9c654a9b5900a5159fd51db671d00a7600ed00b3e54a009d85607018c18cf009d1b8af76bff3290091694f41ca71408⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,114077,0xa3bbbb14a086ae900a3ccfb1dcda842c00a3d84f71449b5e0009f899b494c2d68a009fd81f48ad228fb00a1026dfe80440933a95bf7b8b4b3e602009944c466f3b49d10099bd4d300366c1600adfa585f5f1828000a92150d63c8099600ad131d896dee06100a72c5a8fa3f02fd00a9f9048e873751300a3e0076a479adc300a76cf6ce724c07c00a1109fbb5e997fe00a326ff835b430f9009b0388e604d7a3f0097d9895030db65b008dd5f92260f27ed⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨272,115137,0x9fc08188aca1b1a009fd1591476fcac900000000000000000009b9e22b84114af1009bf2112b6e8694300000000000000000009345538bd19ff28009588bb4a3ed9bd500ab0139a4a2332da00a52280f14211b0400a91541bdf4f159f00a32b5c34c58e34800a5fb35965f4ad82009fdd1c76e002ef600a375483dba104d0009d151a2b17e95a9009f51e8f8a6f07b4009726f97efc0e0b4009515e6ec3c9d16e008b0d3df064e5c4f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨294,115423,0x9bd6ba3caf263fc00000000000000000000000000000000000097e203393ab188b0000000000000000000000000000000000008ff035f8cbc1cec00a704e951787d12600a124739e73580ef00a5191030c7f5e49009f2daf43fe51f2f00a3025b208ad46da009be47be7bd152d2009f821dc502f9af7009919ab748eb1c01009b6c853e82065e300930d2cc3813305c0091302bd3376a35b0085f05a1b23aca06⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨319,115565,0xa30b98c208f6b67009d29b38176b0e2100a11fdbab8e34fe4009b32a86494b6a40009f07c7d32f42b250097e95a657b21007009b847add0d5932200950d0350f231ef100975b6222ca550ab008d73df49c92244f008d1b5ecb19b1a0100815f19786f7bcfd⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨266,116604,0x93ba876e6f5f7aa0093cbd865ff991420093d737d82a1f513008f807ef2223fb42008fcc937a92c47ec008ff7ecf10ae78373a85c06024c61a9e500893b9c3d0a0f8600089aeb9da2b59ab7009f1368de78133f100992eef4c67f894f009d24a9f1241021d00973355c8e73ee69009b0640a24c913cd0093def7649d69a0a009771d0ffce3d20b009109b77f2b5367a0093258c92fa7518b0089f52d8049d81610087e80e52018a2c2007ddef78cfbed667⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨214,117535,0x8fbf987e8ecdd24008fd06f62974e65b00000000000000000008b97f68537693e3008be98a1672a9134000000000000000003a834cc6ee67d4c0a0085839ad32acd1e3009b15592befce40500952e1a4a0c22cec009924e29e93434cb009330f3ab94e0d4e00970672c9869eddb008fdc329b4c894ec00937b04a53471a06008d100beb4127b8e008f52ab4b138bc3a0087207dc2439b8a5008524c38af23a1eb007b16467f9708207⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨241,117552,0x8bd7b626d0753d700000000000000000000000000000000000087debc92b6972c40000000000000000000000000000000000007fffa5b8291be70009717c728aca408700912f2c657be56120095280c3be1b878f008f33410e693ada700930b836f59e05c9008be573e352b7255008f89e5352e2436200891707840979e09008b7097ea607d22500830c6429f81f9e1008142b80b7f4e7720077040eb81bc98b7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,117431,0x931e7093efe8830008d34bedfe17fcb700912f6487dd3b3e0008b394241bc899c1008f12194ea92c06c0087ed7c8bd3ef86d008b8f21b1cd8ebc000850da549d1f23e4008763b58513bbf96007d80b5f8a650a53007d24ffe90d99da60071714d1b8616b82⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118008,0x83bc5a51b41e8610083cd121db1588c20083d83a3cbb62c42007f82e70333ac87a007fcc74948b1e402007ff60952f21018f00754d91f39f3509b0079310c240d37cde0079a019b397ceaec008f20afcff5b27c600893606d94c9911b008d2ecc7cae604140087367aa9d657336008b0c551e0d703e80083df9da6721dcef008776d07110f7322008108158392c59960083283bd104c862e0079e689050e844b40077130931fb3833e00678437b8864f935⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,118585,0x7fae7fcf45395c7007fbee8edb914cab00000000000000000007b7c426b35cd7f7007bcbe34361bfc3f000000000000000000071008972b3eac350075316876e93810f008b15e67304c16f30085296c6d1161d4800892242a49b5a857008328de7e325202900870135b6a979e5b007fca3932d37695400836df73700bc21a007d002461e2e5cdb007f3bd0bd6b6c5950075e9b6bd0f6a36f006d4b1da69336bb2005f1309e63aa4f06⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118579,0x7babc1302ba347c0000000000000000000000000000000000007794cc920381dee0000000000000000000000000000000000006bf9ed69b9829fe00870a467f298f3bf00811cfa6dbf01e0e0085165dbee77f9c1007f1cecb0c5061310081eedb267fc23cb007bb8ba53a6c6ec0007f61e3fd38a4de40077e11a27fcc98f0007b33165b56ec9e900716342622d0e928006323f6b943cd6a200000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118811,0x81fd7b5a1de0e3e007d10675e4feb86d0081094636363789b007b0ed3ed3c5e390007dd22ce77a31b2000779a30d32301f1c007b415d7dd249dea007390e896f0ddff40075ea05fcb010092006925fd67b4305480000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120528,0x7336be49caf4aa3007349b56df358b9d007354726d1c6f665006d7c1498caaadd8006f025675ccaf526006f23f63da4acd7b005f6b44226558fc50063bc384d790a853006530100803d2745007ddc0967bdcff070077f9e1f4454b057007be558b5893c5550075e935c1ee976d000799734b8c0070dc00735bc3896c970520075fbc05d4fbd5fd006f393438cfca4b800710d382dd63a6660065608333aac1a890000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,123166,0x6dfed41db2c101b006f0eb92a0ca40bb00000000000000000006913e1fe7bb41f100698f6502dfcb40f00000000000000000005b11a0a18b1b479005fca10d2c4e9fa00079a2f1341c29cd10073b8ffbbfe700df0077a0ce00315234000719e9c24c6de4a000755234754004fe4006f18da8cb2e86d4007198efaa07f04f30069db66c9cea964a006bcf1696317000d00616b7ff86d6ebef0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,125453,0x69a20b02a3c3c5700000000000000000000000000000000000063dea67d557cd0b000000000000000000000000000000000000571a27f5bd219fd00755e35f5023d56a006f6da72015f1aeb00735591c00ae7095006d503168c2b57f800710e272b9e470000069b74b2873be481006d3eedca6ff00130065575e1c8fbc41a00677f381f9de2752005d11cdb3bbf3e380000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,127456,0x7118cb832260836006b231aa808f1913006f0cf7f71d28ca800690611d4ba784f7006b9e0b4a7ab99770065486109c2919e90067d40ede80d2595005fac284fca691a30063135c53551d1430053514fa65a858440000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 430407026151951993188298201837713255142502631419949349526064

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
