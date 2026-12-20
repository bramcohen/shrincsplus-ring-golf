import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K1N64

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,64,28⟩
def factors := Factors.ofNum 4270 5170 4433

private def p28 : Recipe := ⟨0,65537,0xcf95ee0a070b8cf00cf44be6e6c093d900d195ee0a070b8cf00d144be6e6c093d900d395ee0a070b8cf00d344be6e6c093d900d595ee0a070b8cf00d544be6e6c093d900d795ee0a070b8cf00d744be6e6c093d900d995ee0a070b8cf00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨40,65538,0xd71481845c32ce300d7153961282e74200d715b22298af2c400d753691575a850400d759268caab711300d75c6bd4b9e633d00d72df10c8dad7d000d75c3ef0c470f5c00d77560a74a12b2400d94ff613a32e16b00d545a5b03c453a700d9baaa4c3dd44ec00d5acadfdac353dd00db21405c424e52900d7160467b73759600db7489633f8d63e00d75e7f23c7b990600dbcbd01fba3ffeb00d784c223ad27b6000dbb8d010f38506d00d1a17c8c34d388500d7114d5effb7d3500d712053bcbb379300d7127dfd3c3431600d74f36142570e6200d754f38b5a7fa7100d75838d369aec9a00d7288aaa4c137cf00d756d88e82d6f5b00d76ffa450878b2300d5cee7bf7518deb00d54208c1f12463400d73106bb2ccf46e00d5a7d97bf7d9a0a00d78ea0ea9733d1700d712d0425abc5e800d90082f7d72330200d75a4c22778226400d93a8f1f6b9be8a00d77f5bc16b8db5f00d9196486c2cc93d00d16bad1317139d1⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨63,65538,0xd751625c8a5829300d7530d1fd34d9260000000000000000000d71ea1af259628b00d726643ae49302b0000000000000000000d397ee95f3e7e1000d51039a5bf660ba00db6050ea7bcaf6100d742544d824960600db7898002c2555900d75601752d3c85200db81abced61e5b200d75430a5105150000db6cbe9da9ba88c00d72b5e48c74536800db155ab411756bd00d53f3a06fec4f6800d70d07b6975c74400cf5867c3e88271f0000000000000000000d747c8854726ab800d7496e8ac0355c60000000000000000000d713d650a8b32d900d71b8350a6542e60000000000000000000d368255c2d8704d00d3ef004581b628700d7eb7c122dc529100d73aae0b64abc5500d90713e1cf2644700d74d66b739f963300d90de14487d4e5b00d74a8ed506ef46a00d7ffc9a8c599a9100d7206fb26f49e8300d784a6b8890a2e400d525fe3842054d200d369192c6f6783200cd63271e0ce49f7⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨48,69944,0xd5c841c75296515000000000000000000000000000000000000d52dc7f1156d15c000000000000000000000000000000000000d1822cd00bb8ba700db67b8c2d92b8b900d73a177b3ecf1e000db49be3a6297ce200d71b7c09e92312300db196480e753e6c00d5cb3eeb5c3c4b400d9ac2de2445b91a00d537db8b1ca774000d7f40a9375eedb400d1f5a3c51d7cda200d392c107b34998100cb48943596f987d000000000000000000000000000000000000d5a9c7e2ea7ec85000000000000000000000000000000000000d50f93c66aed530000000000000000000000000000000000000d11dc175f50e94f00d7fa8ce70513afa00d72b9969d756a5100d7d1bd29f79e7f300d70c79baf5296c300d78e8c73c6fdf1000d5acb0b9542c63100d7305cc0c26f02000d5195959f838a1a00d56369cf979250c00d18bc72c4394eb900d1102bf86b949af00c96c97e44b4aa77⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨177,77317,0xd74878fdd9cdae600d5666eee76acac600d711dd32b6e540e00d51ec61600c520800d5a2539df3e5cc500d38bc46b686173000d518ef2ac112cb300d1b237b7890b80d00d31667eacd0504f00cdc63f4952795fa00cd2731fd3616fcf00c57e055a4b5e057⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨377,82790,0xd123fb1fb23982800d12afbb7d92c03300d12f950af83e37b00cddf0cf8e1e204500cf0e39d2cfe363200cf1fb7f779ecba600c753d6632a5973a00c9acff6d831b85400cb1cce7d88ce75e00d79677f0efa0ae800d34ceaa9bc3302300d73515329c9f06f00d1ec915d1ecf1d000d5a409153fcccbc00d132b7257282c9700d3e2494f5b1e02e00cf2ad1a2c497ee000d179293cedd21a200cb47d5e430cfe2600c9ebeae1e9deda200c18719b6e33ba6600d122002098b74a100d12900b8bfa9cac00d12d9a0bdebbff400cddaa5eae434c7900cf0c064bd10cc4c00cf1d84707b161c100c747042df04003000c9a69652e60ecd000cb1999f03a4819b00d5219b3b0916ffb00d34af4643c9751800d3ba9b60be553a000d1e99f97919d1ff00d32df034919292000d130bc26590091000d15d1a8efab5b7300cf289e1bc5c14fb00cf13ee9f27a02f000cb44a156e24986300c7535eecc37ae9300c17896906569cef⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨434,86534,0xcda570fa48e89e400cdaedd5aa33556f0000000000000000000cb57dd5d74249bb00cb7f8c10f028c240000000000000000000c5225bb49e3f63a00c72515c8e012da400d5454172f11cebb00d105de2c8bc67f000d3d93bf61cf246000cf720eed1f4531600d332cfe5ab7a44800cdb566e9415e72300d1533f44aff004e00cb99da7279ae09c00cf077ab92ff3f9200c79cd8bc08417bf00c71ed50d7d790dc00bde6db0f2b99ea90000000000000000000cd9eefb5b0e6e1000cda8505ca2591b70000000000000000000cb505e75acc9ce800cb77dffb86a03870000000000000000000c50aa73c147a29600c7183ece274b75000d1d0ea9208303ea00d102968a4e5365600d153f22b9fdaa3400cf6d2a66e9d85f400cfba53fbe17ad6f00cdaed1ee6967bd100cdebe8401726b8d00cb9211b1ed40e6800cb80a8f0f40810d00c78f6712def3ad500c3979c912471e2b00bd99c41df436ac5⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨479,88677,0xcb2671d7a9ba2c2000000000000000000000000000000000000c7e8a38ddaa1bf3000000000000000000000000000000000000c1faca878b3ebea00d1db95b6f52eedb00cd7b4d9d653db1d00d151d15ccebb5e700cd05734d4325c8300cfaa6c58f2d64a200cb2ba2e179a88a900cdc913d8931089a00c90b4fa9612f03300cb50f963898b96600c3bfa45a180dd6900c362b11e4815b1000bb0541061d8d038000000000000000000000000000000000000cb1e579b25a4b05000000000000000000000000000000000000c7d5c2d863daeda000000000000000000000000000000000000c1c0d4aae4b21d200cf547704f752edf00cd7341fa58c605300cde63278ab1064a00cbfed123a45d39200cd33e8cc02e5e4500cb2379329929d0800cb4bf6d167ced6800c9019e4762d779100c7ecfb3330b26ce00c39f5046790144a00bff5b69c94438ed00b9a343173ff4a35⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨434,90361,0xcbd780c3f2fa61d00c9f79d381959a8200cb4a26491cf33f200c9522c6e1885e8300c9968f10dbe342600c77281316839b1e00c7a2f5ae5c35f9400c52c84ccb66e65800c51c03dc5a29cf700bf6ad8866dd1ab600bd25dd959df14cb00b567baad58690cd⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92387,0xc39d7238bb2080a00c3aa8e8f861e82600c3b32ae87a7dff600c1040fdad977da000c12e8ea17f4add700c146c5357f9b1077eb9295d1e5d0369c00bb59aa40d3cc2c900bbc9fc8dcecd6e100cb9d4cc365763f100c7440e0d7e6f91c00cb175a2bbc9011700c5a60ca5e653f4900c9475740b27c34d00c3b908b71d6f3cf00c737c5c478220bb00c156229ab933ca600c36c72879746fed00bd075d366f8953f00bb4258d78da7cd100b30b957b8cc18a100c3a5ec3546d119f00c3b3088c11cf1ba00c3bba4e5062e98b00c10ba9d68611b9a00c136289d2be4bd200c14e5f312c34f017eb955bef9e5430f600bb68622beee68ef00bbd8b478e9e7d0600cdae4d53cf3ac4200c749a5492151d3b00cd22d8195929dec00c5ad6e0129ed4e000cb54ce8f93d3e0e00c3c182b3a91fd6200c944991f353332600c15dbc9665cdaa000c57b709dbb3822800bd0eb92bfd1685200bd4f9b8f2bb39c300b3212ab871959e7⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93978,0xbfed64ac7b53a9900bffbf4ac4d89ee70000000000000000000bd46d586ab3069900bd7807e7c77c6f80000000000000000000b5f75fa943cd19000b7e29a104a606e800c7f7bf74b4a470600c38835906905a4f00c74f0b42e6c7d9600c1f6978f6bfaa2200c5837261a35595d00c1030c5f366ac2c00c373d4e641b8b5500bd98ce89e12660f00bfdc8e10a525c6600b9513f09bf8fea200b7bf8e6092108c300af59c4713307c000000000000000000000c101bf31d1a358000c1092048de7661a0000000000000000000bd5baa42f10a72400bd8d78a6b6ccc6e0000000000000000000b7310e4511562b900b90be445214e9b200cb063c467cd96a200c3967a2a532b9dc00c95cd3b17f5642300c304e4f112b934e00c79362ae3795b3500c10e4369f8d8bab00c58320c05a9cd6800bdaea24875019f500c1f028c8c470fc300b96d396b6445d1500b9d1f7b3fb12ca700afb4a5fc86fed6e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨708,94399,0xbd2e6e28fac2766000000000000000000000000000000000000b9b60303c7efb15000000000000000000000000000000000000b3b13afca0a868100c52c089c8e9157b00bfd253a2dbc3f0900c38e1a88a7de38800bf2a71f5d6a1a9c00c1cd78998f17bce00bd35359c13d336300bfc01c415d1333200b9e9f5ad0957be100bd26908b33ed6c800b5729b164ab272300b5164d21f2e057000ab80dfa4d854f99000000000000000000000000000000000000bd452530557cd4c000000000000000000000000000000000000b9e2ff8e5250a3f000000000000000000000000000000000000b51188d5499f16e00c73860573f4ec2600bfee36e9de66db200c59e7b10170614e00bf3d9ada23079fa00c3e07477a042aed00bd4c232c74881e400c1d28b6aed6f65800bb0c38c25c107fe00bf32aead6de848c00b5b0731d86100fa00b721bffe406621a00ad06daa37e40fb6⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨798,94389,0xc373cc86ba0e0cf00bd2e7431a692aca00c1ed4b9390120db00bb85f827625e0f900c11d651c1521a2d00b9988ed757a264900bf121dc22cf31e500b742d0c8d738e7900bb5983966e8fd9600b1cf2c542e45e7500b34072d6e50d37000a91a16162c0ec02⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨475,99416,0xb708ffd2d8e4b9000b7113058ba4b93500b71691486d1051a00b34e252e815b05100b37fc109875d97e00b39c053ddd5b3a87eabdc3dbf98ba41900adde7f11857cece00af39fb9b63f1a6600bf58c0e884e093400b9d6dec3a42d22700bdb241ce4ecdcd800b91e20fee1f8fb700bbdd725b0cb295f00b71a3b61626c61d00b9b3b867c4fceb900b3adf513d816c7b00b705edcf8e2741700af67b898421f75c00af17cb7c406e1ca00a5a13155015c2fa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100266,0xb34f3504bb0b66d00b358759c02cbcf50000000000000000000afbf9db5091a6a300affb7f57c16aee60000000000000000000a97430e3accd54900ab4fb77e3f0233200bbb3f051086499000b72544f77833f2e00bb10bbb407cf6fc00b5629d4d17a154b00b92be4a6d35676f00b35ee66d00eff7b00b716e6e293fdf9300b111a834ad4635000b3683f5aaa0fc3700abd1237942dccf700ab70d3c16e0572800a30457618a60a13⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨372,100363,0xafb40459f130026000000000000000000000000000000000000ad3818030dc575c000000000000000000000000000000000000a73c8ac306a8d6900b914736f77e84d800b370f3e6e62915700b75a1d5852f72bd00b1beffd117ab69400b57e3a9dbb4d8f300afbcf93b1d9d12700b365e26130bbb1c00ad58f9bc2b1a0f100afce94375b26d8a00a90437ec9ae718100a7c9a46ac49b8cc009f255c346d619d0⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨449,100666,0xb56396891dda8a600afd5c1bbe6876ea00b3bb5ef1921d50700af1b2e9862409a700b1e5abb4c9fd35b00ad167a9f616829200afbcf8c0ec9495600a99b886b298c97d00ad0f0b9e5944fe500a505d4ab499166100a506684f364d703009b29685b18a3c9d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨307,101890,0xa93dae5e46ce9d300a947890ff73990d00a94e01e54c3fbd300a57fb67e776c5a500a5b9e7fb0fbcf0f00a5db105d8a017577e9df78d9dd61972a00a103d95dc6fae5b00a154e690c2e345300b1ca0ad2586952e00ad29d419faa01a300b11950adbf0c7bb00ab60dba2a91080c00af2d20dd5c7209b00a9526aaf65a873f00ad0a188cb0b82a500a5f01aca38750cd00a9305d6ef64a07200a186813f7fdb61300a1385a2b7ba34e50097bc6636839fffd⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨284,102869,0xa58d4fd5caaa63c00a5986ae1841fb700000000000000000000a1fdd10983c50ec00a321b2fbab8b39a00000000000000000009ba4491ac163aea009d735774143ce2100af1ea93af632ef700a970939b5a43c1d00ad5d5ef9161992500a7b1c3d1450eef700ab753edfdb0392100a5a02613d48cf8100a94fda6643a8c4400a338d7b123e8f0200a5a0e465fdba8c3009dffc62a20295e3009dad358c50043730095228b8e3dd021b⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨344,103000,0xa3005d900c0478e0000000000000000000000000000000000009f63c2e3b1680460000000000000000000000000000000000009969d27f662ce1b00ab67ab2a34e125f00a5cb0a00ca0b05f00a9b6974c475de8700a50eae0483f389c00a7d703e3cafb41000a305b37b3a7571200a5ac51a00c109b2009f89b5164deb92e00a30d055cba77cb0009b23a80e499864d009b0de5da7ab1d5800914f46aa1f9b2ba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103175,0xa7ca089beae233500a321ac38421acdd00a7169e2fa1d7eab00a154b2206c6bc0500a529b5cb9d44994009f46bfa543e401100a30a574557b64ab009bd824d4e707486009f3ea32b508092c00972d7610726209a00973a1d8ed8eba92008d41f30f5ee1fe8⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103863,0x9b795c8577b83e2009b846e459f050f5009b8bd15fe8cf3b30097cba58e6d9a52400990605528a43ad60099183900c59bf5f00912848f3028f337009341d5107f33ebe009398da99a50367000a520bef9ff430ee009f6c3ee7d964b1a00a35c17e189fb19f009da79060ad0b0ed00a16e70f44d290b9009b90b5b8da00be1009f3f7bdefeab831009923a962be57be9009b6d7bcd6fddcaf0093d00c065afbb9100935d4d91285c6fb0089e1d30c07f01ee⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104117,0x97c771cf2ea76ee0097d42b71df335d600000000000000000009520e8d3e871c9600954860901813ee500000000000000000008d72288ff05f644008f8dc8651160fc400a1580db39a9b680009bb0deaa3da05b0009f9db93a596ca590099f6b2b7aa9a563009db49b26787d2650097dce456da355b5009b844235e9e476c009562360fdca6de30097daa491c179542009116998505925e1008f3de2d5b3681e40081e5456d6b1283c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103945,0x950d3e59ca18c34000000000000000000000000000000000000916380aa457dc85000000000000000000000000000000000000899aa9d8a8e32d6009d8c4f6e684dac70097f26051a415b83009bdd791039b2c4400972224881259fc10099f907fef7b6db00095132c897dfd6610097c0b77f430814e00918e22c4383aacc0095098c7068fafc6008be60c6f26226d300875b6e64a5f1734007b52baa176f9a09⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104340,0x99c60e6e3f8fa7900951d06304ebf5d600990f7f35a499d4c0093488ca619df589009719e965414377a00912ea1783df790c0093dd9c835481e28008d8ab6029b6c2a0008fe9e831230938c0085e327bd3c1c411007f3a9399dd5545900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106318,0x8d1090516e5b963008d1e8e58cfdbd93008d267a80d60ac0a0087d1d886e4cde7d00892c2a23fc5a49d00894d44dae280888007d2a80de07fd1e100816d06597ada7be0081f3b58fb2213980095f54e6823adee300913837777392fea00952410278574f89008f5c6748d114ee80093206c93dda0474008d2be072a69f002008fbbd44a4e99a050089622ec576541dc008b62f307da3eeff008321aab9a0994f10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109028,0x8904f35faa423cb00891160278f0e874000000000000000000083b30d01b8b8d9500851a287846fdc1a000000000000000000077c1b0d930912a6007d7866f4cdc4ff9009300d629d05a56e008d3c847ffd003800091231424743c115008b566b1a08189eb008f15a938417e5330089199ea78eb967c008ba0d0bec612c39008541fe9e215ef2400876a2829facfbc0007f2ab2092d8c0cd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110930,0x83f57f88c0318060000000000000000000000000000000000007fca58f5a06bee500000000000000000000000000000000000073cfb505b95c7f7008df1e0bc5e1f2fd0089308308991d837008d154700769f80f0087437c3734f5871008b03be14c217d1900850453adb7f1d0d0087822ecfdb9397100811f7ba4a1b8a3300835b0fe0e5eafac0079c1faeb88e8cf00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112204,0x89d283dba1690ad00851bebbfb986cd7008900874a232cfbb0083294e21d34378b0085d798bd29dee3d007fd1504ec927057008352295c2266c63007bc932419a20099007f14042ef33e9e30071152cf49ac78bf0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 4861329780401580885023904643124469405353254909529831795917468816

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K1N64
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
