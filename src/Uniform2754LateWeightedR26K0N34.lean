import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,34,26⟩
def factors := Factors.ofNum 5280 9807 5956

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨523,65538,0xd5c1e78a6d7bd81000000000000000000000000000000000000d72461bc7f18a6d000000000000000000000000000000000000d7514e0cd06459000d905c542516aec400d3fce44da59aa9c00d95d64df662b97000d553bfb495214af00d9d1a805701687400d5c269404ab1fb300db351ce73f3247100d726049414b67af00db911be5fffc3fc00d75d6e0dfc7de9300db9f160bb7d27ce00cfe57a1e31834b6000000000000000000000000000000000000d90b14b96c61bba000000000000000000000000000000000000d95af7f91b774af000000000000000000000000000000000000d98f9a48e07bf9500d755e520c5731b900d72e45d5c07e64900d7c84cd16d0fe8800d79381bd01d496c00d92feece89e7f1600d90b625d8436ef500d992f4075360cfd00d95ced63215c14700db03a178c35b99100d99e1e3947bf33900d9f4174ca32764000d1e8e096fccf797⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨778,65538,0xd97158c22766d4000d931860c764292a00d990447535d327400d9483a25bd5826900d99f7ae72e1154800d94a48ca4d0a5e700d98cbf4220ebd1700d923a624fab297000d92718b83db38b500d71ca4489c0a20400d33a5849bc9745600cdf42b4d31fa6d6⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69717,0xd78e8b2a30a3ba300d7946328e6b0db500d79839afbcc7ae300d5c16149a968b8c00d5ea9efa9c932b200d7010f4dbe350e500cf407bef4d8e97b00d1e4ee8b0dc9ecc00d34a942a2edfb1b00dd4ad695849973000d920a5a238e0dc400dd2dc312704ed6c00d902ca9859afca300dbfba6d77f20d2d00d79ad713495105b00db748fb7d6a3a9b00d70883f468d22d300d98adb903fa8d5100d380812bcfe3a5d00d3028088903e6e100c9264c6bae20a4600d78f6ff7aeeec7f00d79547f664fbe9100d7991e7d3b12bbe00d5c2b1c3a6674d100d5ebef749991bf800d701b78abcb458900cf460ef60d0d64400d1e7b80e6d8952f00d34bf8ebdebf64d00dbb9e41ec4d87e700d92136972e50d2600db9465c3b28038100d90350cf4ba5a0600db5546c44ffe30f00d79bbbe0c79c13600d9f75fc5f50d62e00d7092c31675177600d90bd8996dcbd2900d381e5ed7fc358f00d14718a20c4bee600c92de3361186fcf⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,77514,0xd565ad7f89014ba00d56b668942517970000000000000000000d35b4aae512cede00d37b0f8677483aa0000000000000000000cbc645af359785e00cf22d02b35a490b00db90c55246f343900d750a4f0c3acd4e00db46c10ccafdf3800d70c319fb994f9c00d9e2e0cdc30428900d56f592f085bbc700d932d80e7941a3e00d38ff9cc806cef700d7117f46a14f60300cfb3ef937e484c000cd9541b505b35e900c5487d67a7427960000000000000000000d56761cb2bebd6300d56d1d7a26386dd0000000000000000000d35d4ef2d94b4a000d37d2147dc0c9770000000000000000000cbcfeb4c343d7c300cf25a7758dd7cac00db0d98cb7deec1900d7520da13bfdc9000d9b97dc3b3d6c1e00d70d5c75d47ed0e00d94752e915fc36b00d57111ed54d702600d7a229ad410a6f000d392141cf527a5a00d57684b526e3d5a00cfb70a1e4d77ae100cd16558882ff3ea00c534ccd215c3e52⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨607,82982,0xd30f5ab50865442000000000000000000000000000000000000cfe1dedfb45f935000000000000000000000000000000000000c96c516e6dcd48c00d97016171f8c94b00d52d52bef4e660300d9173d7ed3ba52900d3bcc7a34c76e6600d77a66090ccde0f00d3134eff116adbe00d5b0b3dbd33978000d1052c6837fa1cb00d349b4bfcfbe70700cb938c95cb3650200c9c7b8f89b2409800c120ca94f33731f000000000000000000000000000000000000d31156b3d39ad23000000000000000000000000000000000000cfe5cde6be5f1a9000000000000000000000000000000000000c9709a3804a14cf00d7f19303be49ac100d52f50b3b97e73400d77b54752ecd09f00d3bfd31378ac02b00d701f9ba2a5cf9500d3154ef438dc89900d528d56b6b70c4900d10735e50ce28b700d1c7a8e3910a4c200cb96a1591426d1e00c93ccae6616c36700c1185d2964baf1c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨679,87235,0xd580181aa8d592a00d1caaf43dd5f47800d515627ec63360400d13ee5a4683b66a00d35f4863479f2ce00cf696c6bde1d63200d16e45294f7a1ae00cd2834a1af4116e00cdd874b7d61fcc800c71c424dda794b600c52ae69d431768b00bb9511b51ef519a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨565,91170,0xcb831e27fb9dd6e00cb8fe83b101665200cb984e8c99ad4c100c7c203d5e10b5c500c90ae48eb680ce000c922c22bdaef4c742bf6bec34559a10e00c1ed6977bb88c7d00c34eb34bfa4910700d3800290c06e57500cf2ed563e0ec69900d30641e47cb7bfd00cd8dec890a4af0300d13427682aeff5000cb9e078bfc2540400cf1fb4e183f45af00c931e71cf8adf5900cb2df909cffbf3d00c3848dbda3ffe5500c167873c099c92000b900c9ae83b3c0900cb866e8d187c1b700cb9338a02cf4a9b00cb9b9ef1b68b90a00c7c7e0111a069a400c90dd2ac52fe6cf00c925b049776ceb742bf88c21080a3e8400c1f6f46409f2a4f00c35378c2217dff100d37265e6cd07d7200cf30eda1b061abd00d1fd418c1b6c20900cd90c36e31e73a900d12ce9d8234150100cba157f1190384d00cf1c4d3a2a02b2700c934d53a952b94900cb340705ab1653900c3895333cb34d3f00c1693b31f912cb800b907a3f3292e1f2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨611,94322,0xc7aaaf57257f4ab00c7b88417dcfd5720000000000000000000c3f895b7be1ca8c00c52a45a386583500000000000000000000bd102f6c26d751d00bf36763b53fb14200cfca4b6fe9a245a00cb6463a0987394700cf2e511671b0f5900c9c36ac4d8de87f00cd564c9db6b99c800c7c227376cdb9f700cb39ae66464e33200c548fbec522f23b00c76834d05b9127500bfc840099d8588e00bdb108a53b6b5f300b52faec57467a270000000000000000000c7b24927320246700c7c0318664f038f0000000000000000000c50294b9ca9e9bb00c530cba48d0b72c0000000000000000000bd2a8bc6024bf8f00bf427a6ff6b958b00cfbb1dc4d848a7e00cb699d72efb7ff700cf264bc59e6384400c9ca5ad791900ed00cd4eeff8608279500c7c9e203bd5fea000cb35dbe7a40953900c54fa8168788b1f00c76a6094304981600bfd52a7fe6fa12300bdb29b49e205c6800b53ca856786e34e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨656,95898,0xc3dc758677629b9000000000000000000000000000000000000c133a8f2bc0c9b7000000000000000000000000000000000000b9b152d5f39962d00cd0103b7e2f9f8e00c78cf6fc72be12a00cb4e017927be87100c5ef8606a9d0e7a00c975aa82dfc1e1d00c3e8acfdb3f9bce00c7564b7b12e410400c161818248077b700c393df541d2ced000bbb70d9de51dab300b9e49392ca17ee400b1259704c208726000000000000000000000000000000000000c3f37d0941f0530000000000000000000000000000000000000c14797e37969910000000000000000000000000000000000000bb015eeb03da8e200cfb430c77cfe2d300c79cfa248ee49d100cf1b6d880b15d1400c7023600d34f96a00cd3d151ce657c9a00c3ffdaf3946a59b00cb22763503dbbf300c175ed861fc2a1400c756b6f6a471eb600bbe0eefc9deed1600bd9b32aa03b5a6b00b15ffce5fa7f71c⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1539,96588,0xcbdd23f8ac7789d00c3cf56cde46040d00cb33c29770b41b300c3203c9880454ef00c954e5c10623f5800c11b749da6e29c200c7323103ec3a3ae00bd8ecd92e4c92e300c35555b71382fe300b7a9b4d38099f4900b98a0e1d216654400ad58a3d83cc6ab8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨900,116524,0xbf0b6036359c53d00bf161e50a987c5000bf1d2c81197f5f100b9f2f39a7d1a6ee00bb28546062f4ceb00bb4306b8b94651e42b19484d04cc5f8100b3e2f472b52debc00b54669fe1e563cf00c92a70099c5ce1800c366b788673657500c73eef484a2650300c16e83612f4e0fe00c5211143e6c710d00bf21fb0c851d6b300c1a5881bd0ebd8500bb53f78d488890800bd714cd7268fc7500b57a655c2952df800b3a2f70f4c083fa00a9a354981224395⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨297,113903,0xbb134407355e1df00bb1d8c05888e08f0000000000000000000b71425207decaf400b747668fc8d3b2d0000000000000000000af0c8e499eb5aed00b1273343a2cb8fa00c51f7411d9b1e1a00bf5599b4219daa400c33a2c2982179e300bd658caebede80000c125682af18190000bb24bb3cf4fa58300bdc1a8d8530696400b769a489aaad34600b9bbf526585710a00b1b48d8a54110aa00afba003a27a85da00a5caf8c262d75c4⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,112263,0xb72aa08caa7cc28000000000000000000000000000000000000b34ca3c705ece80000000000000000000000000000000000000ab939e97f43df6400c12089c9f9a500d00bb569c833fb42db00bf40842e315a54000b96d4e260db911f00bd32368e486706a00b7330c4e500061e00b9e2a65646b01b800b37f7caf4f8d3d300b5ed8a2d198b24100ad98aff0dc11d4f00abe21721ec6860700a1ae83f44d999a1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,111474,0xbd2dc7888dcf8a800b764af7994938af00bb515e0a448018d00b57eb632345d14e00b943963c730839000b341cb2ecdb82d800b5f81cbf7571fe900af7d3e891a8d18f00b1e5a349eb2033400a92ee489e65e72e00a7cde2534c71dbb009d4f61ee8814a06⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,112136,0xaf2f173d018d8e100af3a7a501626b2f00af41f4d9b4ae72f00ab1c688b5bad9d500ab52519575216d400ab71093a51f72b242a181f231df2638100a504e00d47c148d00a562a3465289f0900b940da6ea9e8e4900b37736810ffe34c00b7634a252eaadf800b18d8c236c12b9700b54e099a0fd100300af470d36484c8f500b1f32ff2dd7386400ab848736dd51e0500adaf4171885068b00a59c0572639d2e300a3a82de40dca3e60099c17328fde782c⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨249,112974,0xab3dac949c42d2c00ab4906f0c1018cd0000000000000000000a7396191ada177e00a77424fed62c6a500000000000000000009f2264a2e648df900a1456af74bba20700b54f3ce921cf68800af84071949816fc00b370fe6d3cf176700ad991571c9831fb00b15aca196393bfc00ab50f3d8049ff6d00af08d75b9be35c900a79b68cd8bb459b00a9ff25d47551e3900a1e062a279629ab00a100fcf0ee844a3009707dc594763c64⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨271,113037,0xa75a18f75df79e4000000000000000000000000000000000000a379bd258e838cb0000000000000000000000000000000000009bc4784e87a781a00b15f35232b3255900ab93ff012a4582f00af8320f138f561800a9ab4dbf212dab000ad6e7d2fbea368100a7639cc1a90846100ab1ca3ffc0867ba00a3b3dee45616de400a71d0167f40e40d009dc8f1fea317529009d20e0cf1e782e70091f82e5f5282a82⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113024,0xad75227cd32db1d00a7aa7711d8b762c00ab9b3e38a16ceab00a5c2ff33b70047e00a9849267926203300a375735cbda7d9200a729ab8c0442622009fb2e376044277e00a31a6da0dcc8ac6009958436f30e90aa00990c471c08cd2c1008d792c50523f658⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113686,0x9f5a9f31453aa14009f6745f83a22624009f6fb75de00516c009b412b594594823009b7c7ba6e34d750009b9e03a6fc02a15009138dd4c455c2f5009514911c25605df009577f1aabab28c000a9842e10be313b800a3b9dfc2d392dec00a7a7376f0522ede00a1ccb87b72590f400a587b9060fce2e0009f754eb626d520d00a31f966cf67bc19009bb3164777b72d8009de6361ae9f64580095b6f939266d90900930bee6f5d103c20083bcbbea1fefd7f⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114357,0x9b5776b92fe1d58009b641d3b35534d900000000000000000009742e1fc44e8e44009783cb79a3e58b600000000000000000008be81996296412a009115f1e2fdd1ad600a57fc4334a289ee009fb330c9cd140e700a3a029d21de639c009dc3a28f6c8598b00a1807e58bbcec28009b6cd443282bbf8009f1ebfb00b55f0b0097ae7cb70f11968009b0700e191ba8fa0091bb8609eaa0794008963cb0b9161f0c007b58257bf4b2e54⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114460,0x975bdad5f5060b2000000000000000000000000000000000000935c773f84939c700000000000000000000000000000000000087e1fbb5de8583400a1789ec88c4aa04009baae7b2c15b7bd009f98505e98984dc0099bb32366e08623009d79bf73f00654e00976606fe2940ffb009b1a5e2a898f49f00939b49136bb79130097024777c941254008d436968fd32c27007f5a3095c8f331000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114808,0x9d6ffd7c872d5670097a09426788d73f009b8ce43a15090920095ad6703547baf500996a3de495f060c009352cfc8f13097200970435ad423f830008f5bcbc218dc93e00919f527fc71ae90008518137d70f9d5d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116612,0x8f045d9934db0e8008f1407e025b2a10008f1ce681ea915ba00894c5a3c92eab930089c2d9ef2288d850089fd30c44ba4066007b5a12e22417551007fa7323bdacf030008121ac13b269e7300995df1e9e7d4c660093897cf83ec313100977100498d18f68009189e367dbe6623009540f4ebeab10d0008f22f1ab8583aae00919fece0a0858d4008b1105eff1baf8b008bcd175f201364c00814fd43d52e07be0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119326,0x89afc2c1b0e00be0089c93e6678938c2000000000000000000083e808089664aa300855f6253484068d00000000000000000007704ad6c1451d00007bb46300890e22100953838d1abc6845008f5b8e9831442ab009340c42a35a7236008d51a5b058844b700910d42b655d85b10089da1c40ea25e18008d51830b9f1927c0085a175d3d5c604400878ff4ea590d781007d5a4be336597cb0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121660,0x8564111dd14ab230000000000000000000000000000000000007fabffe1f2a4160000000000000000000000000000000000000730ccd6b8d88938009107c064acfe2d2008b2318475733684008f0960b9c39dd2800891446c8d981e76008bb1d93a7cf6514008575def38a54f7b00890963dc9ce9cc3008130aa3b0dc249600834dccf0342d604007904d85c330a45c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123649,0x8baabc5c4f698e80085d392faf7c32ff0089a58fca90a147b0083b26b41e3d74d300874f5425c29fd8d008119fef703154c400838914180479ab6007b818ddf7096e42007de2e0f8b9c3e65006f4158dd2df0afa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8206334227198440891999951292859001643680524079943220319692411029

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
