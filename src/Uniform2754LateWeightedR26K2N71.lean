import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N71

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,71,26⟩
def factors := Factors.ofNum 4255 5077 4405

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33ee6f9f42500600d33ee6f9f4250060000000000000000000d53ee6f9f42500600d53ee6f9f4250060000000000000000000d73ee6f9f42500600d73ee6f9f42500600cf8ea0b8712e40800cf3ee6f9f42500600d18ea0b8712e40800d13ee6f9f42500600d38ea0b8712e40800d33ee6f9f42500600d58ea0b8712e40800d53ee6f9f42500600d78ea0b8712e40800d73ee6f9f42500600d98ea0b8712e40800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨42,65538,0xd5d7455c39354c4000000000000000000000000000000000000d7334c469b480d2000000000000000000000000000000000000d767fed2b8a837400d911fdfc2cc59e500d50a403a6285d6a00d96dbb1450c3c1000d5638b3b1637dca00d9e7bd53cf496be00d5d7c712166b6f600db447ff3a89711d00d734ef1e30e5e1400dba86701f64d60e00d7741ed3e4c1c7700dbc98fd441b61b100d3206a77565a9af000000000000000000000000000000000000d71f07d2e2ccc62000000000000000000000000000000000000d77613d7494e606000000000000000000000000000000000000d7b4fdc9d15788b00d572855dec878ec00d54483e3d9e626400d5ee892b2b73c2700d5b13f97804eca000d7499dfdca7331a00d71f583640ad5b600d7b6044e1d9115600d7781aff20f191500d91c90d28e2f46e00d7c405354550f8300d91f9c3e968943500d33398b60d4c1fa⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨128,65538,0xd79ed7577f092c600d7562157b64a72100d7c41812e8e010c00d7720374658c51e00d7da5fb1f1af28200d7797373a73372100d7cfa69303095e900d758562a9ba4da600d772389883c732900d58a1eb62501caa00d3b3d2d6bffff2a00cfe77c226a51b7a⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨417,68744,0xd5ff6103c6dd96300d7030752d2af7f300d70538be090816c00d53e40ff34b093f00d556997cd13ee0000d56478acfc3241500cfbcb90a094227c00d1bf25a0afc114400d31c932668e782800db8d17e94a5905e00d75bfc22943c0c300db70e980370535800d73e9ddf9c65bb100db3fbb76f3e4e7c00d706b73bb27dcb700d9eef9acb31061200d56d4621e41869d00d927cab756c19e500d341e87a4e721ab00d3d405210e12b1200c9f28baff76239600d5fb9a659d6fd6600d7012403bdf89f500d703556ef45136e00d53b5aba2d8422200d553b337ca126e400d5619267f505cf800cfaecbdbf6eedcc00d1b82f09a6976e900d31917dae452afd00d912500434056dd00d759a2750ad97e000d7ff232cf89e68a00d73c6f9d7ad38a500d7bc23ce64ddf0900d704d3ec9dc6eba00d758fc00e7161bb00d56a5fdcdcebf8100d59c63d7bce72ea00d33e6d2ec9dd47e00d12d80b8ec37b4000c9d1f5a08c3f584⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨645,75729,0xd506eff3ccdc8b000d50a87d7997893e0000000000000000000d31d5de1f384c7000d3323e845e4e58e0000000000000000000cd4a4d350e47bc400cf3104faf386ecc00db0b3b9162a048d00d5c4ac92c4872f300d9c06c72db9e17400d5746ec2f34208f00d9599e634ad64c100d50d01b705caa6500d7d44d960d10f9b00d33ff03c848423400d5d37f7e790b78a00cf9ffdcdb2a3bb300cf4d9c751cd9d0300c7304d2355fbc8b0000000000000000000d5027c141e73df400d5060e615412cd30000000000000000000d316f27cb8c9f8600d32bb55e19bb1300000000000000000000cd2ec67deab581500cf222f16ad1edc600d773a41f7d3eac600d5be34232c0f18700d738f434d31a52900d56ed9f972b73b800d5e3bc1ce94e99800d508847219ac9c100d5490f77b28e69e00d3395434c01380600d3493c19e8ec3a500cf907fe50bcb46100cbc51db6a25017b00c5e2838aa25f2a6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨498,80838,0xd1c4fd7191825df000000000000000000000000000000000000cfbeeded1186a8b000000000000000000000000000000000000cb1ab01a6c8897d00d914c22e42e138f00d3c9bba51a944ba00d7b18eb9bd2328600d35e0e7547db63800d7334283c4bc13200d1ca8f5aaef3c0e00d576ca55feb1b0a00cfdc6f974fa2e6a00d340919c656add100cbd7a17f8b4cee500cb9f0324b2ec23c00c33deaa5323535a000000000000000000000000000000000000d1b6c9914497890000000000000000000000000000000000000cfaba3a6db9bf3a000000000000000000000000000000000000c9ede16a11bc95e00d5829ad924fa87400d3be8c834d5da9500d5302204e1ff5d000d354bf887b3797f00d3b078bf5f383fc00d1bc474cb3ad19e00d30924e22f5c70a00cfc8bc59967672300cfc7aed498dc6f200cbb0142ad6f204000c91cbccc11e478400c1f00b8e2f538da⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨402,85031,0xd35099bc5c3268900d1768de43b5830300d1f65e285f112c300d10d0e25cf849ee00d14db01a2be640100cf418a9726c51b500cf762e53984327200cd21897b3dd36dc00cd17e146d1b235200c78fb3f2680e8fb00c55330b232988aa00bdc00029eae898a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨274,88771,0xcb894ae709bcb5d00cb94abb0fca8f8e00cb9c24ba4efd23800c90b13719003bc900c93404ae83ee93900c94b58bf886700e8cc15b0432c235d6500c3846755e98a60c00c50011380e0245e00d35a8d5fa64aedc00cf142c825a3422100d1e89b54d1b43f600cd784c32931ba0100d12d3bd4d7c581100cba13c1110d585300cf30397f0eae29500c95a26684c1780b00cb80c5d7346e5c000c525edee9d43cfb00c3862fce66f232900bb56e5e1d6fad0d00cb8a441a0c65b1100cb95a4e3ff51f4100cb9d1ded51a61ed00c90c01560f81ec600c934f293036cc3700c94c46a407e530c8cc160fe48776427100c38665c3c19ad1000c501106efa0a7df00d1b83e0bb60711b00cf14c2137d904af00d1382e880107ea200cd791a64e64641d00cf82d479b12c06000cba23544137e80700cd8a6a50e1590b100c95b144ccb95b0800c9fd0ac6d61549c00c526ed25894c07c00c1ffccbc1cc320a00bb5a2acbf08c124⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,91452,0xc7f276b402ffdc100c7ffe62f262a4730000000000000000000c560353ef5100f400c590ee640df4ec00000000000000000000bf31ca33b52df3100c11660825868b8800cfd12cc06a20e2a00cb6e4741a5876e200cf3e86c822ef0e300c9e45ee5353c0cb00cd7df074618e82400c9049f216b4b7f400cb7eaf9bf9ef1da00c5b15986194d4df00c9045a3f9a6345c00c180c97f653264100c11ce23c6a9f64900b7e15333c83f2c60000000000000000000c7f47cdabe5a99300c900f90c916309f0000000000000000000c5617e0650d82fb00c5924a3dd5cd5a90000000000000000000bf2dabec00da41e00c11686bdc788ee200cf281682564f1a400cb6fd0a24922aef00cd97e7bab96ca9600c9e65c2eeacea0a00cbeb2c3e5176d7400c905a70cf400da600c9efbd3fe08088800c5b2c17a16e88e100c755050663ec91900c1811fd70c4478300bf78980379baaa600b7b47259b7e6905⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨473,92533,0xc540a2514acb0fe000000000000000000000000000000000000c1e8d9928f9b935000000000000000000000000000000000000bd0cf9969855fe900cd2940b49dd9e9400c7d1e14c65a5a6e00cb931f75c01142e00c731589fed6d6dd00c9e08618019f89d00c5473aafae28d9f00c7e2c656529270600c30edfd380cb5f600c54ce439006e0e300bdb76020e51069b00bd71232f762807800b518f2a0c138475000000000000000000000000000000000000c54938568283bf0000000000000000000000000000000000000c1f7b8c8d62a57c000000000000000000000000000000000000bd18818a0bbf32b00cf4cd95c3ee109800c7ddbdd7122b68500cdc365b231d954000c7390db0d19f88a00cd0d089368c8a6700c54fd5eed4b9e1500cb0e4b334c72e4d00c3165ea43da2c5600c774c16d73e33c100bdc5029ae95acf800bf9d578e1d2642900b50ff044567cd32⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨941,92904,0xcba2ee54cdefc6b00c532cc06c1d288a00cb1ad1b524edc7500c390d4987a6b5ee00c94edcaf713de1b00c1ab7be86abc66b00c74b41d67654cab00bf58b4c6be433f100c3b514cf03d8cf700b9f9377bec1b4b400bbdef9b64a8b65000b1608122f580610⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨599,98216,0xbf197ee8cef0b0000bf21f983cb9588200bf278b1b3ba69a400bb6c1fa0294835700bba0b991485769100bbbeb24708f8b6200b51182497997bf300b7125cae6a1c11300b763981e5a8b8df00c75e586df686baa00c1e425943f4059600c5bf0be7aa81f2800c12a373cfabe5c700c3f31665f1fbf0700bf2b565a340c19200c1cfb644579a15600bbd1b71aa61838c00bf1e36619799e7400b7954f19682d4d900b74feaf9853d4ea00af0dcd7132b2572⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨335,99306,0xbb6d3750848134000bb76f5d35c8ad980000000000000000000b7f5d4ad8e3de0900b91b0e4eaa774610000000000000000000b1c326c3147d79300b38d047e8e02b7900c3c9ee35334734e00bf366fc13df69db00c321856f9e733bc00bd7ba64d47a3b6200c142a2163aba18d00bb7dbdabd7e80ac00bf313ec48558cc100b9306a3c1957b2900bb95816dbd46c4800b50e31df5d44e8800b3d082f8027118f00ab53305cc314888⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨388,99471,0xb7e7c5b2bf13495000000000000000000000000000000000000b56764228c86935000000000000000000000000000000000000af89e2365f9ea0200c12a95b6ef3eddd00bb91492f4c8629700bf7997d1b0250fd00b9eb88f9153c5d600bda6949cb7fe39a00b7f165a1dd05b4e00bb92d04c3040b3100b58b3b34a8ab47c00b90c2bbd0fd8d3800b13aeb963ee394c00b128fa3e310192c00a78d56bf7f21d8c⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨458,99764,0xbd8b06736542f7f00b906a912c3562a200bbf1a091d9dd8bd00b7404b66f101c2100bb146937424d47f00b540971fcdfb34300b90253f88dedec900b1e7e529af5e9ba00b545df4a85287a400ad4cb3e53e59faa00ad6142502b49dce00a3a5edadeb22c7e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨330,100921,0xb17a5c6408931f600b185b490769b69e00b18d27f14356b1a00adda256e0b2ecef00af0f919d803f0eb00af2339577d56ed98ca74ed154efca34600a953cb813db336e00a9bac91176163d500bb05f7e5e5a653f00b556eff088b481400b9455a9102712a600b39b57f8a5d739d00b761b3418d4815a00b1923b6d26e9cc100b53f9e899560fc600af2fb24b837c64400b17ce8389d408bc00a9f9d1032d9c38e00a9a90db40d243f800a13f6e034dc76e2⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨302,101845,0xade8da65d54ad1200adf5ee32647f38c0000000000000000000ab457dd5ae5fa3f00ab6f825004b798b0000000000000000000a51ca582d0abcba00a5f236d4565249e00b7528d29592029000b1b606adeb2e2b000b5a16102e62e51300b10513acc997ca200b3c5111b92575d200adff07aacc29ca200b1a0bbec6fc162100ab8b6fa0afa79b500af0bf28ec9ceba700a7533c33b06ecda00a72bf1a69ebb4c0009daa68abfc5eadc⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨360,101970,0xab455d74f25d1f2000000000000000000000000000000000000a7d276fb33ffb41000000000000000000000000000000000000a1f8e7dec0ed61400b3b720f4070fa6100af19dd72144825600b30ed179b21783e00ad50a6dcbed7eef00b12762a5b4c3bd900ab4bd03c0f7ac4300af1230686db171600a9009851d05a8d900ab636b82d0fa8bc00a38fc3871c904e800a38a7a44ce9df1f0099fc036249b5a27⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102187,0xb1210a9451684fa00ab6f8642264277b00af637f44d6abc0800a9b583734c2d1fd00ad8186a322e9b6800a7ab749b4ed474e00ab5fe35e5b18a0400a53deaca748c6db00a7b2c76dc306e81009fadf8872afb826009fda7ba2d2d0b340095fc180efcf9038⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102897,0xa3fe4fbc432d4d000a506656fd12b0cb00a50b3a6a654ac2e00a140ecae416c5ae00a16c48e1f8996a800a184cc0e68aa6080099c0544062664ec009bd7e57c7f8f0e2009d2a01d8b7b40d600ad782aba62e268e00a7dcfbad9707c4600abca5be657efac300a718a95e647322900a9e9b2f9c644c5f00a50e6d94ec116a600a7b3c97212b837a00a19433b2a22fa8600a5022e106ce8354009d515e2b3a9924b009d11510a2ce06bd0093825cc49f31504⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103167,0xa14bdbc21cb396b00a1545e3b8d851e100000000000000000009dbe05992bb4930009df40b439a9fc0b00000000000000000009789cdaeaf2626500995e6d73e8d373b00a9dcec2ea140a2e00a52e0a7a55d691000a9226da09bbc5c300a363d6b91cbe89300a7384c35872948400a15a3253eec4e1200a51d5408e494f4a009f0bb0e487054fb00a16f568e0cef8a60099d147ae184951b009986f27d5079922009108b234acf687c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102628,0x9daa13ca80e05ad0000000000000000000000000000000000009b2ef7c64b5789b000000000000000000000000000000000000951c831e5efcf4500a7272301659f43100a176084c15102fb00a569337cae2b751009fbb59244df282200a38753d965eb587009db269c1c02390a00a168c92c15f88ad009b4d5b757ea9a3f009dce3b6532372770095f2983d601509a00956157e8b45995100892f6bef8fdeb98⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102585,0xa361d59d230de05009dbffc91f67f5ee00a1b02606e8b8a98009d08933ff507ffe009fcfa887d20f16e0099fd0fe13ec288a009d9ecde09f3e37800976badc8e550cbb0099e04968e7db26900916707dd39289d4008dab9d90df7c9b00081c0c895f916bf4⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103931,0x95f6ecdbabcd7310097073b228f5bc7300970de4f05abf9190091f9be6e6bf814b00933ad3bd622c7d8009359542c553947f0087dae9d618e184d008d132892283e9c0008d773def6d10c36009f9e3332176621b009b04c5b3f04af00009df01f9b19dc2b300992c9041a0db50b009bfff1f8c326d6b0097126f3d322fb720099a95709e2e06be00936c992a4c03ca60095a0925e0fc9cb5008db2691f1de3cf30085a1582e1c25e8700000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105944,0x930a12ab58e65d70093151a5e029360500000000000000000008f0d6bd06097a10008f4c2bfad850d9500000000000000000008365b994a7a49f500891bbc1db867da3009bc90a2d5b35dd100971d7104f332cd8009b0c134e249491b0095418c55224c86200990de9eddeb556a00931c6e96c72a3bf0095ba607663a691e008f72e5c80aa85750091cb7566ad0efd50089c097d698675990000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107272,0x8f19a146f0152410000000000000000000000000000000000008b319f30c4ffc7e0000000000000000000000000000000000007f70dff0b1b1fdb0097e3a072c8d2ec500932c75fc339ecba0097182a0d624fbe000914e1df2dc148940095165fa8487fe40008f22be9fedb47270091c32f5789d5eac008b6d4f2aa9dc3cf008dd07a4f52bb2ff00855332cf2b132ae0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108383,0x93f17f8b8c019d5008f33ba4c9b7ded100931c968af873a11008d511fb66cb03cd009114a537fd5d404008b1bdfc9f8c7a1f008dab981402017c700873bab583afe80b00897dd6d094a67d1007bb8fb3773738d90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 48428316836409646247749110398864623451954335886735219078253210715

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N71
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
