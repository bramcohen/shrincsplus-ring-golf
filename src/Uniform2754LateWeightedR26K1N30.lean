import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,30,26⟩
def factors := Factors.ofNum 5432 10352 6137

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d5451ee98c8b94100d5451ee98c8b9410000000000000000000d7451ee98c8b94100d7451ee98c8b9410000000000000000000d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨649,65538,0xd5bf80df230c945000000000000000000000000000000000000d722bd527b2bc77000000000000000000000000000000000000d74eef2859f417a00d90461ad63de70400d3fa3603f6ced2000d95b8ae3397edeb00d551f5e7b572f2a00d9cf2c10c34d5c700d5c002950042b7800db336abe39972e500d724602a10c99b900db8eac56c8453c700d75b0f29860da7c00db9b1a8b487737200cfa6bfe270a5151000000000000000000000000000000000000d918b560da17780000000000000000000000000000000000000d96c940d58a5cd5000000000000000000000000000000000000d9a359e87c6ef8b00d766fadb87a218e00d73db791b2cae0100d7df1afba2bd50b00d7a81fd0552197800d93f1c61759af7e00d9190755829c6cb00d9a70228fc71cc000d96ea554c636bed00db106152bdaa20500d9b2ac59f7a946500db05323901f157900d1c03de8e24bcb5⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨927,65538,0xd982139bba3fa7500d93f8491f7cc4e000d9a22f76139815f00d9570cb1fa4f8b800d9b1a3f32207c0700d958bf4eebbdb8c00d99d2b32b2a007300d92f70b1cb27c1000d9311e7db871ea600d722f2082f1b6af00d31cbd732e53d5a00cdadd9eadc8bc5f⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69813,0xd79ac00116e566700d7a0d9820af9dab00d7a4db0f1839eee00d5ca1f62501812c00d5f507eabf4e98300d706bd6082eb30c00cf26ede695a590900d1df5852a1d934600d349bc9a0fd9c5700dd574a8d741a83c00d92b63801dedc1300dd388db60b4429c00d90bdcfdf8711ff00dd061c95afdb58a00d7a795c28e09f3400db7e9cd9f07b90d00d70e7f319aa93a200d99049b2c2933f900d380db55d16cf9b00d1c2acf55969cef00c9057402a6cf47f00d79bdbeeeee9c0200d7a1f56fe2fe34600d7a5f6fcf03e48900d5cbc0467f287a300d5f6a8ceee5effb00d7078dd29a736493acf2f2d0d3b3e99700d1e2c2e14e359be00d34b71e16607f9400dbe40d334e6920d00d92c1683329c36100dbba3367d44f9f900d90c8347283bcac00db741510718242100d7a8b1b0660e4cf00db10f0b03df853300d70f4fa3b2316df00d91ed93ee6541b900d382909d279b2d700d12dd2cad0d871500c90d9691d303e51⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨638,77701,0xd56b0f5545cc57f00d570f8ff52507cd0000000000000000000d35bf1f52fc8b5b00d37c9ee26d0c4ba0000000000000000000cb9cd0f92f4455700cf19dc2fed5d94b00db9b0f448e86af300d758ffe1f0a63ea00db4e27380a3ad1f00d711ee7d5b2f2b500d9eb9c03c4fa66000d5750d527bf97d800d93635897a98b8000d3922440336792900d710deb1bc53ed600cfaca86ad8908fe00cd68c78ca23030900c516d2ee107cad30000000000000000000d56d2e612de265e00d5731b53a7cf7890000000000000000000d35e7f5f998822400d37f3d02e74e5290000000000000000000cbaac921eb12c9800cf1da7bcb117d8700db23ef3bf20ad1e00d75abc006178e4800d9dcb1049fa3df000d7135fe4a72e02a00d95fde97830ac2100d57731e3655295a00d7be6fcf985fae700d394ccfb627b28f00d58ab95272d194400cfb0c665eedd30200cd04b169c36695400c5130f078b37cfa⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨675,83230,0xd30f48d0437f924000000000000000000000000000000000000cfdb40c42ed5b5e000000000000000000000000000000000000c94661eab241a3c00d974716a4f4497f00d5308e1c146957600d9198c067132b1700d3bfc3dbe69db6c00d77b8f8b4c4c17b00d313519d613b0b500d5aeacab9d0a77f00d10234eb7f3768800d34339b50b41db600cb8038359329f6f00c9886223a074b1000bfe05ebc4921b49000000000000000000000000000000000000d311d0e0b86393d000000000000000000000000000000000000cfe09019b48b0f2000000000000000000000000000000000000c950438beca415900d909c7205c626e700d533055cbd1a53400d793d5176771e4f00d3c39238fe4ac7f00d7113e34e51b57f00d315de9be20e0a900d53802ad50f314c00d104f334dfe9cf100d1d7f1543e6262800cb862902f213eff00c91fa60dd13027e00bfe6b813330a319⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨750,87531,0xd59474ba051b0d300d1c9fc47a6bd75100d522eecd8708c4e00d13d0fe0ff9956b00d36e37ed6430bc500cf64b2e8367764300d17a2384f3bfe5200cd2021d0e2683a000cddd1c846de0ac100c700e02819ff99e00c509043c8c3f59c00bb465557568aa95⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨632,91513,0xcb7673964bf5c2a00cb8312dc976ac0c00cb8b5d12069a86100c7a77a3b595ff2500c7f8f6fd7b6e2e800c913b295347827a3abf34ea72a5ccf1200c1b58e2a0d9c8ad00c32a4b9ab23413c00d37a3a6eebce77a00cf29d4488fc67b400d3011ffc63c8d3100cd8543b7b870a6c00d12bea2cd2f283d00cb9102eac0e9c6c00cf1470cacc946d100c9226dda6bd96d400cb1821dc400f68100c35af5f71aec35100c127a3d8da738dc00b79ec17a8edbf8900cb799ec35c7196b00cb863e09a7e694d00cb8e883f17165a200c7ad04a8e12aa4e00c7fe816b0338e1000c91677cbf85d80e3abf4ec8ef118693500c1be12c396d79d000c32e8de776d19ce00d37b39c7a7396d400cf2bd69e9a7c00900d30387de545df6b00cd87fcf92e93a5500d13082df30bc60c00cb942e17d1659ac00cf1c28251afa1ce00c92533112fbec6800cb2a07c4e365b7500c35f3843df89be200c1358f46b60b65c00b7a9bb72aa7d06e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨662,94779,0xc79373cb84b63ab00c7a0ed3c658e6af0000000000000000000c3cd0fcdbb8959700c512af661294c520000000000000000000bbc5ca5efbb160900bf0e4224354797d00cfbbaa018c4e58700cb5854ee4cd282300cf22ee9050d34e300c9b11d15093190500cd464854e459ca500c7aa516ea8c2bb600cb265196cb353a000c53032737c1e79f00c746f655662c5e400bf9137c475ac45f00bd5ebaeb970d3ad00b3e31fd59fe369c0000000000000000000c79a979fa09d1d300c7a823d2a7077ce0000000000000000000c3d8b2c68b03b2f00c518b9be218d7fd0000000000000000000bbf6c1b84a2cc8000bf18f88a07ab9b700cfbdf1274f0b92400cb5d489e2d0645500cf267679d4dc23200c9b7ac4d9c092e800cd4c0288d7fb91000c7b194cc95dce2800cb2e7ad6537b99d00c53660e009f79cf00c756d59dd56040a00bf9cbbb24b6a99e00bd6dea1c1f33b8700b3f882270029239⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨693,96480,0xc3b7e1c1068a905000000000000000000000000000000000000c112f51cd74732a000000000000000000000000000000000000b9642bde6f770b600cbe789084bab73500c777900bfe0fe6600cb3a7e16f9696c400c5d0d9cebf20f1300c95bea18408f13200c3c3973e75c2d9100c739570d449f88b00c13e62c67692a1c00c366f31daed62b000bb7865c0b21602600b984008598fa17f00afc6fe60741a737000000000000000000000000000000000000c3cc903bc307eb4000000000000000000000000000000000000c12493aaa68a9e0000000000000000000000000000000000000b9aad719115a76400cfaded1710ba70f00c7861cb6484f97300cf1554b0c270b7500c5e3c700a88242200cd32cdaee2ee2b100c3d869f8e56bf2100cb145083f343aed00c15075ece727ac800c73c88e36ced5c700bb9c5078bc4028300bd562775cfa68a900b1105741c77d86a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1655,97252,0xcbcb9626b917dfa00c3ab104fe498ea900cb260dee705203300c3073b3fa2e178700c941d415c5818df00bffd8a2a495c01400c71c0957ce1f77e00bd5c73f69d5102b00c3335d70fec0f9e00b75b70a8ba4020200b93d23909b0307c00abfb830ae71681e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨974,119807,0xbdf7ac08d0f37bf00bf06597cde1911d00bf0d412b2bae88500b9bc6647cc7720300bb098775159e60300bb2237b55535b583ab139d698037198300b38c284fa27c6d100b50d6532cb3530d00c937a9b79f0fe9400c36ba8f3b296e3400c7438760064193000c168470afe7fdbf00c51b4519ba86e0e00bf11f57a4f64c4400c18c6a68221336100bb31e2501e5aaf800bd470f0a065c49600b5390aa91d113b700b33f58af3f653c500a92e96842d4e36c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨293,116771,0xb9f603e7e06c4c900bb04d7954855b290000000000000000000b5dbc811cd3fa7e00b71c9bcae3366780000000000000000000ad98fc6e423631f00afda982caefbd7700c52107da6d924df00bf4d5404287b57300c333aeacba96d0a00bd5338fa9d5e22300c116623b52ebe5600bb0bb7e71e0be7900bd9abff819d810300b73bd78b2a8093400b9802c91985e1cb00b1631a064d7c07a00af48b034ab2531f00a546ae9fd02cc70⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨323,114919,0xb7083d32c85ae98000000000000000000000000000000000000b3175deab82cf0d000000000000000000000000000000000000ab2e91d26be0fb100c117dca57fb0c5e00bb42bf0f7e225ec00bf2f3fd6fa81e2400b94f22c1bc475aa00bd193616172cc5d00b71019af96bc48d00b9abcf22682002500b3450297d01325d00b5a0f60dd45030200ad42ef0a1d371d100ab5e99ce04229ab00a128b89197f5a47⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨351,113998,0xbd1b069889c05a600b7450528a62333b00bb34f70cbd4b40400b55407a00b15ff700b9200a795dfe91600b31490f0f69b5f300b5b1ac5aee188ac00af38c1f6cca1d4000b18e5d98c9cc52800a7bf41eac29daa400a7440c6d3ac59c3009ba1d00c1129409⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨308,114614,0xadf7510b80ffada00af0571e3803948b00af0bdf576f317f600a9bf71b00650e2c00ab0bf2ab2ed31a100ab2525b0a6920a53aa103490446e238a00a3766ebb44c5b2500a500712fae6e28500b92369cd7014da800b34b1cab4f15d8f00b73b38e5f71cf5000b1562707d46278900b520078f3b2e1b600af104060a794d7000b19f212e3794fe100ab352346e11d09400ad516f6bfbe444900a52acf16800110500a314389130fa968009915a1f72318a99⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨255,115478,0xa9fe9086b5870bc00ab08d5d835d1d220000000000000000000a5da573e2d3139900a71c9bb88916c5200000000000000000009d7bc6cc5956e38009fc6b798890ff1500b52719eed00692f00af4bc6b9937804900b33d3effbb34c0600ad550eba793d1fb00b121a70495562c100ab0f81f60c7621c00adaa7a98457bd8c00a73c54dc12a168e00a9847b4772a912500a154c1a70d11df6009f47a8a76c447f800953ea55d5921504⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨282,115593,0xa70d340e1d33b94000000000000000000000000000000000000a31565a7eb0445d0000000000000000000000000000000000009b2227b70ff81b200b12b6156b2ed16100ab4e65aa872540000af422660f49d83200a958aeb12e87ff700ad281a6029040c300a7150529956c8e100a9bb52b62acddc500a343854c54185b100a5a4d9f546d6c85009d38602215057bb009b66472f8d642bf0091250bd407d0103⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115628,0xad33c2faec898dd00a7556800586e30200ab4afd8333632bb00a55fb5c00577cfb00a92f87d17beb0dd00a3191776d84587500a5c0021be8f9a92009f368da94ae0f9b00a1928078607d6450097b2303bc6c81ad0097404587714ff3f008b92d2f224fbfb5⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116346,0x9f02372819f5eab009f0bbcf1abdb536009f1217ccff6801a0099ce106e9c7e283009b11634efbe901e009b295521fe9e33d009125cec7f4f747000938d10d57ee0dca009505335b892481b00a93aa9c63d8f20700a35c28924797f4500a74f3416ee9660f00a1622852326fda000a52dd7867f837ff009f164d2800c206800a1ac853b565d682009b38616de745db4009d59e46725471a900952cf284d5f5aa700930d03d7f39f2420089172ae7dd4fe00⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116761,0x9b007a0a35cb351009b09f044a45c1a0000000000000000000095d95c78b27e1a900971b29abdfeb94e00000000000000000008d2c2347e241059008fb571da40a79df00a534c415df273ca009f549388ff5de9f00a347ddb83c531a4009d59bb38de1c28300a127eec5e27e8bd009b10755e34ba33f009dae6f4b0d25fe1009739bae88e1ec72009982b1a0836c86100914781b21e0a380008d840cc3319cbc6007dd48f20427f7bb⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116529,0x9702ac00228f3e2000000000000000000000000000000000000930215f85ac5e22000000000000000000000000000000000000893554be230f81a00a12a7632719e2b5009b49140d5ca3781009f3dddc28e1403f00994f88f0dba4990009d20de10e3fe9a700970a463181dbfb60099a997929e3b23900932f54f510bedbe009585a313118f99b008d01e99915f8879008389469d4f9613f00756b6bfbd111029⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116466,0x9d217b213cd4dd900973f3d90ebc8161009b3400608a447d0009544ce5df003ad5009915ff2a54edb8f0091fc1fae95102e100958e1f6310e9bdd008f07e266aa5102b00914742f769e883b00856854e039e249b00797702c85ff607c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117792,0x8d9124bf3bf212b008da8a30da0ce8af008db5f05f7860fb70089124d6125fade300896c3615e627e3f00899879a43864ec8007bbd3d9eb4745db0081103b3315a0979008174ad64ef5bd890099144b14042348a00932f3593dae2349009720e6dcff4b55600912d74469187bdf0093f55b46dd34cea008dbf00b04df0c3a0091498e42a9ba9800089b4705f64afeb8008b98d4d5d2c6bca0081b00f76181129a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119901,0x895bb1ac772e5fe00896f14c75fc23ad000000000000000000083c13cfb37ede5b008533ef1c0eea60c0000000000000000000774f5fc9d8a7c07007d18b76343065320093f5688d7150c73008f1101e73977c210093010c4806b9327008d09768bce04dd7008fb31624ca5198f00897beb22fce766e008d19a63d5ca28fc0085673cd081faf6a00877f307ccc83df7007dbd86f5665c8bc0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121495,0x85305a58802c07a0000000000000000000000000000000000007fb054fb329d6700000000000000000000000000000000000007359d3ce8c51d8a008fb568f89fc8b6a0089d99086c636cfc008dba74d49396e750087c5d724c7f05df008b70e5c55ceebb900853e3d5fd9c30280087da2f03b4c970e00812062020a39c9c008357641efbd546100794f9707be152820000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122701,0x8b7359ea844d4120085904aaae2143bc008973796d567aa0000837abafaf62e5f20087308ae68fe49240081029a810b2109600837bafb6e9d11a0007b9b942fbbc927d007f0586d23ee5d17006f9d6dbe1aec6f10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 915182296187187617529032566534660916420915706206306582108096957

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
