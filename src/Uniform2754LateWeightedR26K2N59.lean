import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,59,26⟩
def factors := Factors.ofNum 4282 5249 4457

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d349b4c39812b0e00d349b4c39812b0e0000000000000000000d549b4c39812b0e00d549b4c39812b0e0000000000000000000d749b4c39812b0e00d749b4c39812b0e00cf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨57,65538,0xd5d0021cda88d78000000000000000000000000000000000000d72e2d22569a01d000000000000000000000000000000000000d7600721824e7ff00d90de126159358200d506445292f1f4d00d96838385dd993100d55e331f6f9e93700d9e041412bca01600d5d083d2b7befaa00db3f3b050be597200d72fcff9ec37d5f00dba03d25869a66d00d76c2722ae6810200dbba0cfde6ca05700d1c6d309f1e9400000000000000000000000000000000000000d725054ac52e539000000000000000000000000000000000000d77d69cf1d7c38f000000000000000000000000000000000000d7bb3863c8ad6e100d57952b25b93ab600d54b702fce7d1dd00d5f795ccf927f8f00d5ba74f8cbe3f9f00d74f8d60fdeaac500d72558675493ebd00d7bd7d5b1198a8500d77f828d82a7ca800d920800238a938300d7cac2274940f0600d91e830a2e3f4ed00d1f11ed652fdb30⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨159,65538,0xd7a0c380859079e00d7581170610763700d7c53b79792708700d773302665518d600d7d9ad3f2fe661b00d778c42518fa71a00d7cb154d02cacd600d753b9e6be5cb0700d7658c61bc1080300d57086e11dbab6a00d35471859ab002800cf5afe1cc8d9636⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69094,0xd5e94a463aba03000d5eff4ce0f9c66e00d5f4559afc00b7b00d5263ffc941e40500d53e450765b3fd600d54bf4ab564e53c00cf504691a15654100d17a5391431c62f00d1ec6812e3f50a600db85365bf0251f700d7547c9bf125da700db672e32f43fa8b00d73562d39a3098700db33f7b108c138b00d5f75133035635200d9d3db4d0c3f5bd00d554a3f42f021f200d90c3eddf4bb64e00d3191cbcc44fa3300d34ee05c6f6123500c95a0c72ab0736c00d5e66c64b75a24d00d5ed16ec8c3c88a00d5f177b978a0d9700d524168bff0043f00d53c1b96d09601200d549cb3ac13057600cf46585068683c100d1755c70a6a557000d1e770f2477dfe500d91612d1d68928300d752add9eddfba900d90163fa985c47700d733b744b7194ef00d7baa115e0216bc00d5f473517ff656d00d7518c8f6425c7700d5527a8399e422d00d5839c85fe1565100d316a12c76141d400cfbf39c2b9c4b7b00c94585f6c6f6f86⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨604,76369,0xd3ded5ff0c0983d00d3e5c3cd358cad30000000000000000000d1f40ea9f6e002200d30dd5cf1b88b0c0000000000000000000cbe405542dc9be100cdeb54038bd0aef00d9f7ed1af3ec8ea00d5a97c68267e3d700d9a27498c4d3c1d00d55a09fc9b1659400d93db388c10c6e900d3ea8a92bf1d62800d7a4db5c44b319000d31ad8075d2b95d00d593db99561f98900cf59ae15324ce8900cdd0871e5a5e4d400c59780e178c735c0000000000000000000d3d867ea9e4dd7300d3df4d3c7ffec700000000000000000000d1eb102f18e0a1b00d30940625fb4db00000000000000000000cbbfcffc5f7f01400cdd7b1d042a2d2200d76a7d99b329af100d5a4aefb4fc4a6900d72e2ce891f879e00d555f028d21071900d5cc32157c1023f00d3e40e3a13c068900d5322aaf40c167f00d3163486c002ed000d326b253b84aab500cf4f652c555228300cb4719d3acdd71400c54c1c84c52523f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨485,81612,0xd189afd318690a7000000000000000000000000000000000000cf764762bd259f6000000000000000000000000000000000000c99206c97ae2f2000d7f366cf369652500d39b6ef8213544f00d782b19c569155000d336a8b5656b9f400d70dacc06d4ba8d00d18ed5c5a01eff900d54171da94dd32500cf9137fde9683da00d307d352c8532dc00cb6c7939797ba4600cb15e4ee92ccad600c18fd4e5f1405d2000000000000000000000000000000000000d17ff6683db1874000000000000000000000000000000000000cf697c6b24e4f8f000000000000000000000000000000000000c9655bd57563fbb00d568dff7e75396300d393824975cc56b00d518b3239b5f9b200d33026c556fe99d00d388d931668992000d1850db3c9da1bf00d1d6e0dd5bf1f3600cf8422879ed462300cf849b9912e640800cb5392086d23f2b00c78b3e26d7e6e6800c1438b4c98a7ff1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨445,85852,0xd32c94cf2fbd40800d144c58a0acc82700d1bb4b2f8908f7900cfccc3bf44a3cfb00d1216429d03daeb00cf0db835ac1c09000cf3c1ac1fd627f100cbd4393e7f699d400cbc0b399f4b798400c71a3548e18e46c00c3b6e966c83f91600bd0607808792951⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨307,89707,0xcb38ed1dcb6762700cb427875d82942600cb48bd2dc25d09f00c7900f8fb28aead00c7d2454071cca6a00c7f7fef43fa397874bfb0f276ef8f07e00c305f9f16d2e25b00c35d55fb86e6be800d320ff9f3e7a23d00cdcaa6fd16850e200d1925b31cc156ab00cd33fe49de166fa00cfe6b4921cf6e6b00cb4d027670b458000cddc74d5dd97e8300c907f7b15ebdc0a00cb18818ed0485bc00c392ccf5f706c8400c1d07554bb4761a00b9781fe83d0474c00cb39b1ecfe8bf6000cb433d450b4dd6000cb4981fcf5819da00c7917ad052b05cc00c7d3b08111f218800c7f96a34dfc909674bfb956eec778b6100c30759144c062d400c35eb51e65bec6100d1764b9116b84a000cdcb9a141860a1700d10629ff64123e300cd34a40cb05ab1700cf3ecb79437a3bf00cb4dc745a3d8eb900cd3b5bf9a95908f00c908ad51aed079900c97c79297f182fe00c3942c18d5decfe00c137663da9886d000b97bf5725f532f3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨420,92590,0xc7773c03ac7a77a00c7821ca3dd3bfd10000000000000000000c3effd6f213b22500c51e1d6d939cc8d0000000000000000000bd69d759370f77400bf650c24a954ec500cf72331aa089e1900cb220094229176f00cdf37240690f16600c978f388ec8211000cd24b3b56468eb100c789aeb4df8ff7900cb1b399709b604300c537848c10f5add00c7698444a52ad0a00bff8ff7fa12b87900bf3f3225130beb800b5ed674d46e11e90000000000000000000c778dce5f149b1400c783c2133da20870000000000000000000c3f240c6ff6915900c51f4da9246a0d20000000000000000000bd68d662d4feea200bf6633531ecd84400cde0891baab5adb00cb23373350a581800cd463111879b18e00c97a8691102f3f400cb8014f53fcf7ed00c78b573e07abfcd00c976abe7cdc572800c538be050da3f5e00c5e4c21f0c8c64500bffa68df52cb32f00bdaefca1eeb19ca00b5da3a7f891306e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨458,93849,0xc3c8bb254d1454c000000000000000000000000000000000000c1477a93df1f875000000000000000000000000000000000000bb32c8a14d6eb1800cbc12b70e30a62600c75de7a100cc31400cb2b78be34c6fa800c5c1eb226130c0500c95c407e375db7f00c3d2f6bb80f4f4c00c751b4cbba75a5600c16f769bd4759bd00c3b71f5dc2683b800bd0dcde89b1108f00bb84b335b84015300b31914cbee0c8dd000000000000000000000000000000000000c3d40894053c423000000000000000000000000000000000000c151341bd61e1fd000000000000000000000000000000000000bb4448381000d8d00cf0031cb0f3f78200c765de827ae666b00cd559f14ba249bf00c5cc2ed94d9727200cb8d4471fb18a0c00c3de4c8a72e9c3900c9813cc6070c04700c179495499a0c3b00c5f4ed7fecacf7300bd177098f62349700bdbb688edfd6da200b314dfa25bbb8f3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨980,94323,0xcb311ff7caaadbe00c3b1c4f56bd710a00c994b935539b78800c315c700c451cdc00c7d3168cc1c505500c11eada678fe81300c5bd70ec625dcfd00bdb59942cc6b32d00c313dca9fd97fda00b91888605fe0c9200b9e9f3f906a42e900af404cc61fe8fcb⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨587,100202,0xbd66a7fa4fdae0d00bd723f0b1a5afc100bd79dbba28cf4b500b9ae468cc8f85a900b9f1e6f96f2ed9500bb0c37adc599f4f74b31a9369362d70000b520ae8887e5c3400b57b775398976f800c5e46f7c42afc6e00c14ae15ea3b855000c52e098b8d951bb00bf8d44da285e0c900c34686b2bdbcda300bd7f0b5a37fa78800c121c200bef1c8200bb187178824938100bd48fb80d929c3b00b5b306e2ab20bbb00b54267d99b004b200abd7b03dd6717cc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,101331,0xb9b38138f9a58be00b9c0385cd00de8f0000000000000000000b7156a80cab25a100b73d38422446dad0000000000000000000afb30f976b7bab100b18d1f57f4090e300c328589061dd47b00bd8d44c0598c5cd00c16e20506ad72a600bbd9613fabae0f000bf8b04439c58f5b00b9c913c2165c2bb00bd65735cfd4da2400b757b78cafe3cd400b9ba07285da854000b314fc56d1efab800b1a3f5405db267600a91a94718687e42⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨368,101483,0xb71132c35294dc5000000000000000000000000000000000000b378d8c6caaadbf000000000000000000000000000000000000ad6843640bcae4000bf6938bf1465e2700b9e04e96bd70ea000bdbe7ef294e7a8900b91ec97e6f6cac400bbe45d8e1da7fbf00b717278da07943300b9bb04e74be64d100b3a389712d7959d00b714e5d5e95d09100af2df316b04e7b100adf1676586850f100a535f1b680888be⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨447,101684,0xbbbf21975e16d8d00b7266846221883c00bb13987021c5ddc00b55e7819ed02c7b00b9293d95f787f5800b351fd1903498ff00b70adf2dcd4896800afe51d0b60a70e700b33b6ca104e018500ab240ffefb635c800ab14a553db0716e00a12cbf9bd43f75b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,102793,0xaf74c20bfa0f92600af80b7d432e1f3800af8892b8463a96200abb44b054a155c600abf8e41f918548d00ad0ffd199a5ee7c74a509070d48f367800a71944217cd75ad00a773ad17ea89eee00b9160432f9cbcfd00b36895de6dec27e00b7520dd31d1a69700b1a65ef6761bdf800b564c34ce81ca7800af8decb9f14420a00b3352988e9a9b5800ad1c63d947b9e0f00af55d88b0c81ada00a7ab0200cf8c64200a741031ca35449d009db4565288a674d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,103692,0xabc473c49637da900abd1a286167c56a0000000000000000000a9191f56137102e00a9417dc901c45e30000000000000000000a1b34566bba577000a386ccc80f0fc9000b550d9a2f358b1e00afb025966d3f83100b396c020522871000adf74892eb34b9a00b1acdb48ddc8c1600abdad0ffc6fd53100af7af185f6bd9e200a95c5d735d91ab200abc869fe1df7d9700a510ea103ce003600a3ae4ce36426a35009b172ddcb1f94ac⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨342,103775,0xa91ba992301d068000000000000000000000000000000000000a57e4b165af4de90000000000000000000000000000000000009f6bb6c58da18a300b1999737c74010c00ad04e6c3bddfafb00afef1aebdb6013900ab30a6d9d82d06000af068a1aa05465e00a921d84bd3ee3ee00abd54deceaa605000a5a993e7e150e4700a91e904c1aed39500a12c0f0b41d97b100a102a4d27759788009736cadef003b47⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103922,0xadf9f248f24323c00a93f724c1ad40c700ad3127caf85aef600a7741a19606236c00ab420f26a70395e00a55f2ab1cf9fd3100a91b0d27cb576b100a1edc92c28a88f300a54848b80db05d8009d2862d66cbdbb9009d225a1fb05db2000931bc81fd4f0204⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104625,0xa1883a7886be68500a1941ffd58c954300a19c106a718c6bc009dce8a821dc3969009f08f19df87fe96009f1bfae2ea05b030097114e6f2f93cf60099336b3eaf95009009988f9bce8239c100ab356de1dba27e100a585ac4f2062a5b00a971c71d506d3db00a3c09a194f07a5900a7803ab96cfcffd00a1a1525a2035f8100a5489217ebb2cfb009f27f17fcc2df7900a16a8544ff884ae0099bf3d4b20ea318009935c873135502e008fa15a7e0e45c54⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104904,0x9ddfd8a8680577d009ded3968b1097ff00000000000000000009b2e21b3d042149009b56b7266556c39000000000000000000093c67b633f3dc860095b1cb991a4509800a770c395356064100a1cfdffbdca3e9a00a5b87a95f0c704a00a10b52e35e450e100a3ccc9ce842d4b3009df6669f0768b8500a1953751d4e2c32009b714c4c101b675009dea43cea6cedd400972673163b716e90095a86432202da97008d11c7340cb12c3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104341,0x9b2490519d93cb4000000000000000000000000000000000000978900f4d5d055a000000000000000000000000000000000000913c05511f0f85f00a3af7e54df04212009f0f921a580009d00a30314fb4d6a675009d3b21f27d7f72400a1116c5a0c30e57009b2ace5ab99fc50009de6ac4a8cf89110097b515ad51bf2fa009b2725d1b26314300932a9cf61c1a4750091668b149732d7c0083ee47a6d018015⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104199,0x9fed793d19e04d2009b3665f09b9cfe5009f28095ec889fcf0099676bf8aeba885009d35fab69b69d8c00974f636b348349f009b0c3d5ded82a540093c85957ba3cf49009726284e34d586d008d877ec531745cb00895f19830f09046007d3a76662c8e702⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105450,0x933d015a701334600934c831c71afa2f0093554acd062180d008f2cb1dc7386e07008f7a6fdaec77d19008fa0b5fae040d800083f9aa1783591da00892a83d8e68dca0008997a5f6027e633009d14934f807bf5100975a2e02a417f95009b45dd8daf84f88009587a5b8fe5366b0099488b798f2ac2a00935b4654c1dbd22009707f723f998349008fb8e3f695443b90091e3a45bdd7f6bb0089d82acb6daac6800812465cda6060c900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107390,0x8f43390802c6cea008f5161ec627416000000000000000000008b340646b1538f9008b8160315f012a100000000000000000007f7ce34c1bb9e79008533d1c251adf08009925562741fe21400936c5846ca1bc69009752d4f0225f771009193483cd96b36500954db770a217849008f5ac8e1a757ce40093090603a2a5d64008bb11781141aa17008f04c7b498586bf0085e7558beae0ecd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108655,0x8b4b7be79737e8900000000000000000000000000000000000087564e63e5bccfa0000000000000000000000000000000000007b88c27a8e4a4b600952b2bca2084c0f008f71be91ef0c7e00093559e3dff23d36008d946fcdcc7930500914c957dcf3c670008b56dbcaaf6561e008f06443f4a478ea00879e9bf2163a5ab008b03c5ee1ef518600816ffdb1a13fcc30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109635,0x9129a197468410a008b6e6de5610e189008f502f4e3350c5a00898bb258b953abc008d412f2fc929689008745e4e87dd54100089e5bd718a6277400835e3d548e413b80085a743de24868ba0077d58901cd034930000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 9282782824272928151629262002991913925703871470461924840026839148

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
