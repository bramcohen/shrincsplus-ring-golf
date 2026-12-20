import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N36

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,36,26⟩
def factors := Factors.ofNum 5217 9570 5878

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d52c8f91c6088d600d52c8f91c6088d60000000000000000000d72c8f91c6088d600d72c8f91c6088d60000000000000000000d92c8f91c6088d600d92c8f91c6088d600d177b376378ab0c00d12c8f91c6088d600d377b376378ab0c00d32c8f91c6088d600d577b376378ab0c00d52c8f91c6088d600d777b376378ab0c00d72c8f91c6088d600d977b376378ab0c00d92c8f91c6088d600db77b376378ab0c00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨474,65538,0xd5c31b1199f4c9d000000000000000000000000000000000000d72534b612a8402000000000000000000000000000000000000d75280e1219640e00d90676b06fc8eaf00d3fe3afe01c346900d95e518a45b52a100d554a474b6d9d4f00d9d2e5f89b039cf00d5c39cc7772aed000db35f69fa383dfb00d726d78da84614400db9256f6fc5423600d75ea0e24dafd1000dba121a4371af8d00d102d91c935ef5a000000000000000000000000000000000000d90530438e1a700000000000000000000000000000000000000d9535c311b4a0ec000000000000000000000000000000000000d98718f5c3e9bd600d74e841d954ad8a00d72797b93e01c9c00d7be737cdd1d00e00d78a96fb962931500d92961186955dd900d9057c07507877400d98a4c9555e30a400d955457d1482bf600d9fc48012943e6e00d9954319227e5a500d9ea9cb69b9f34d00d1fd672e41bf926⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨718,65538,0xd96a2e9076445c900d92b86f84d9386e00d9889b577d1dcb000d941e35cd1c4dfc00d997bdcdc429a8b00d9441fca978662300d985cd8dc0f328c00d91eae89a1e4b0000d922fdd5f870b6100d71a4c2698363dd00d34983300e6fe4000cf0cc3bc871ac2e⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69668,0xd789a1abc698b9500d78f5dc39a9c81f00d79321f732f2a4b00d5be4a75918ede100d5e6d4565ced8b700d5fded82be4280600cf4e39e1806b40500d1e920f269b2b6800d34bf3975d8984300dd45a109d24696100d91c29f4aeb255500dd29497fc4619fb00d7fe16b51a2a3dd00dbf4e5369cc542700d795b2dea302c2500db70a287479ee7a00d7064ae6350595f00d98945bbd41613000d3816ee6cc58ce400d3141b267492b2300c9384cd33690f7200d78a6c0222e1a9700d7902819f6e572300d793ec4d8f3b94f00d5bf7463f85cf4300d5e7fe44c3bba1900d5ff1771251096800cf5330e09bd1b3f00d1eb9c71f765f0600d34d3157246321100dba866e60c0ea9800d91caa53355fb9d00db84be6e079d3bc00d7ff0428f0ff68800db488f71e57436800d7967d34ff4bb2800d9e5f157b1e675600d706dfdd686ca0f00d90437e284a723700d382aca693326b100d1547f22ef8e50700c93f7cb4329c366⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨565,77419,0xd5640146f49d49100d569a6740b7277c0000000000000000000d35bf21db7076c100d37b5b4911cfa4f0000000000000000000cbdc8963a06018400cf282e52df090b500db8cc914cd7b5c100d74d70c2b807e2700db43fe95f5f835900d70a18a47e791a100d9dfe483369ba9e00d56d8b55e0e676600d932090f80305e500d390081724b9aa200d71299f09e3d93300cfb8e164757b1e400cdad63b371fb29c00c5644cdf03a53850000000000000000000d565815f097bed300d56b28e30af94570000000000000000000d35db274f57026a00d37d2791a174f400000000000000000000cbe4659c53555ab00cf2a87404fd00d200db0471671fc5d4100d74eb0a7482c5ed00d9ab21cd7725e1f00d70b210db91943200d93d63a0f5ddcb500d56f0f5cea2046d00d796e448760217100d391dbf3c4bdd6800d56ecd733640ee900cfbb7637ee3d67400cd1fefa1bc6f07000c547263d1cbb5ba⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨579,82856,0xd31029f0010db8e000000000000000000000000000000000000cfe699fd153e6cd000000000000000000000000000000000000c980dcce57f817b00d96ef0b1c9efaf900d52c8dfbfe585d400d916df7386ba2dd00d3bc8b39948678800d77ae41a3a7f74b00d31416e88f63b0000d5b2f8153b76cab00d1076d50845859f00d34df75f8b1ddbc00cb9ea5998c6867600c9eb4db26649a0800c13d0df14656b61000000000000000000000000000000000000d311df2ca4d159c000000000000000000000000000000000000cfe9d218a6e2df8000000000000000000000000000000000000c98243c6357657200d7e3fc467b7473b00d52e4f9b5d3d02000d7719f6d2942a9c00d3bf3554dccce0600d5f80c8361791d100d315cfa2baed00d00d5231b5d2c222bd00d109190f4c4561300d1c231c09c87b6700cba0265758e473d00c94cf630103776c00c12cc1e9ab08015⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨651,87086,0xd57854b92f586c900d1cc521716f1fe800d510533d0ae6b9b00d140b8670b1418300d359edbea9a29c000cf6cd5c30ccf94500d16a74be1df026500cd2d251033368cb00cdd8aeecc8c54a800c72b38425c5b31c00c53dd9e2ef73a5500bbc1eed23722698⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨538,90998,0xcb8aaf775a084d500cb979871e041b8600cba0130f6c7fba300c7d0fb71a1b5a8c00c91313290159cba00c92b56a6a55367646bf8a72c21e4c94a00c30616fd048de0200c362b724193563700d3840488f6f7a0100cf32395996449a500d3099a7ca03bad500cd9373aa30d705400d1393992b5c239c00cba5d9e2d0c659e00cf264be600b606000c93abc3d82ce21300cb3a25ce3afd45800c39b672d002879c00c18b73f803d95d400b91cff24e82b23400cb8e146483cf24b00cb9afd5f0a088fc00cba377fc964691800c7d70504d1b467400c91617f299592ae00c92e5b703d52c6a46bfa8e38bc50969f00c30b2406ea1282800c367c42dfeba05d00d36fd564cb5c83900cf345d32caa0f7300d1fadd56f3c912900cd965aa2c72c1ae00d12c92552b60cfb00cba93ecffa8d31300cf1db7ee048bf3b00c93dc1071acd80800cb3a72449667a1300c3a07436e5ad1c200c18606d5f0c9f8c00b92622ba2fa1be2⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨590,94097,0xc7b7e8416d3099900c7c5f5991c045690000000000000000000c50861005b5483300c5376ca4eec45650000000000000000000bd299a8aeb5f06700bf4cce9fad5ccd800cfd312eab32daef00cb6b92ac9d8420300cf3503f6cc22fa500c9ce1abb9c0fba000cd5f86d261e9b8300c7cfbfcb0a5010700cb449dfa4548de400c556d6a161fc47700c77aa9d3d293fc800bfe6b87fc181eb800bddfd971d48d26900b55383373adbbf80000000000000000000c7bfc2cbe0ff13f00c7cde43b96fac990000000000000000000c50eedde768832800c53e377773f7b610000000000000000000bd44f9a4ac42cfe00bf599f37f6d662200cfbbd4530ff210100cb70f22cf39a67a00cf279db126238e000c9d53f71434ea5500cd51fd0c26cd0b300c7d7bc1e1cc640f00cb3b04f6678360f00c55dc8c45a64f4900c775f0f1f244ce600bff47cd7e24f7e400bdd94d7aa66db7800b561de64241cb1b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨641,95615,0xc3f0f4d27594708000000000000000000000000000000000000c145d5821db55fc000000000000000000000000000000000000b9dd061c668acf000cd08992c5872f5500c7992e399bb7a3600cb591636e67a99d00c70071491389ed600c9842a100c21f3300c3fd7818bd017e000c7667a684aac56700c1750f613c643d400c3ace5fb40e1a2e00bbda2bd935fad8d00bb0de832c6f385000b14e7641fa9a8bc000000000000000000000000000000000000c504a5072a905b7000000000000000000000000000000000000c15b12a8a02514a000000000000000000000000000000000000bb1a39da148544f00cfb968068a4d46900c7a9fd21119e9a600cf1fd6cf7aee73300c70b6edf0eca62d00cd43c535b29eb1500c50afa7e85b780400cb2b0249cd890f500c18ace51810ea7b00c765bf343a7634700bd03bdc522a676f00bdc2432b35049df00b18ebae5abbc367⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1491,96268,0xcbe84d82b7d559900c3e3b12b522686200cb3c30389c300ad00c32e3d6b741177800c9604083e2e26f800c12b7f97822589f00c73f09e99fdc8b700bdab04d7902238a00c368b5c64ef592700b7d66db4582509500b9b7e8dfbe8269000ad8f9bbaac1cac3⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨869,115128,0xbf157bdb03db3ad00bf206ed4cc0839a00bf279fbed9f54b700bb098324871b49300bb3a7db19dcbb4a00bb5665fd3b48bde46b1c9fd1e6b4904b00b50aa7ba503dd3800b5676511c2a5f0e00c9282950ade859500c3686458527c34700c740895f24fe5d100c17539744521ccd00c526f90b518a79c00bf2c85f2b55497700c1b6176ee57a78200bb681b80ba81abe00bd8a58bb1c65ae700b5a026f7d01426e00b3de80f702f898400a9f24ff1da44bf8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨296,112682,0xbb2212972f3a16400bb2caa97e3579f20000000000000000000b72a8411c69250600b760798122916e50000000000000000000af338410c0abd9e00b14964202526fa100c52260d294d70c400bf5d63db497069c00c34107dbda3688400bd723858932400b00c13004ecdc8224300bb3411348003a4300bdd9d76d9b3a94b00b7848288f8f092d00b9df5877df7f1c500b1e44b407e29b2600b1013399d8a4b6500a70e865fc53f689⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨321,111130,0xb73f29d6b996cd9000000000000000000000000000000000000b36be28c32ff529000000000000000000000000000000000000abd0e3814bb38fc00c12862215065d4200bb643a38cba30c100bf4ccfd9dfb4bc100b9803d3a278240400bd4226a18a2754100b747f11920a51b400bb01e7ca9c6461400b3a1cf9fc3c50e500b70d75b034c194500adcb978758046da00ad1946b082f782400a300f4e735a6c96⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨343,110399,0xbd3adeec9c31cb600b778a0c2450281000bb63a7600ee818100b5989446fad1fdd00b959654380e400600b35c98a681f120900b71120cade79a6200afa597515b5a40d00b30cc5e1f544da800a95ee2f11ab790c00a911507098e2418009da1c93af259a4a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,111087,0xaf4d79d3163f46700af59cfb30a9ecad00af61e9b38490a4500ab40675b4884d1e00ab7c04f334ade8000ab9dfccc39e4d3e46a1cfa5a46866a5000a531768f8c8b7df00a59e15206c5de4300b953beb07ab329e00b39209f4c59c50d00b77c06369dc92d800b1ae9a226380cc300b569c04dd96e52e00af676eb46eff9c500b3129ee3b3c91ae00abb38adef41d9ad00ade75ad885801f400a5e08ef9f67032600a5021a07add80c2009b165b188d37120⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨252,111924,0xab62a5e96e1a2e000ab6f10c6cef09240000000000000000000a766e2220a12b4d00a7a8569d53ac0e800000000000000000009f5ff80f750c03000a180d153bb1aaab00b56825c43a7253300afa5ce2d5b7bec600b3906abf1c3236a00adc18569619c3ac00b17d06c99d1936000ab77bb66e5f9b8200af279e3ecf7347f00a7d40efe1dd42ff00ab245aa9419903d00a31a79fa666037a00a13a6e394a43dab0097494497f0ea507⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨274,111982,0xa787e4aad545a31000000000000000000000000000000000000a3b5f494b9b13350000000000000000000000000000000000009d1404ba24b077700b17ee5dc269caa300abbda6411d3477100afaa5822cbe001300a9dc7ef4f2fed4400ad98a8ae7c775bd00a79269d551eb2e800ab42528d147f01a00a3f734d0038d5c700a749de2e0ef0093009f10684943f5f04009d64dea65edee0d00933efd5b758eca9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,111974,0xad9ce876845378900a7dd72dd11e609b00abcba8be16d646000a5fe5ae3c19178f00a9b7a9741bb4fdf00a3acc283738885400a755ef4e9b1b94f009ffddddc2140e8f00a34b7dd8118e9ce0099a6a650190341600995006193d0697e008dec15685fa6ef0⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,112636,0x9f93ba78fedb440009fa240ec32a30bb009fabf26de301b95009b7eab493756d30009bc4357acbb01c9009beb856d798c3d900918a3fae425ad24009556136ef4fe1320095d0149e2b8bd9800a9b369a62a8b3a200a3f56ecf85d0f4400a7df7532220fd8000a30838319e3d92900a5c13fc202be413009fb25dc2b90428100a34f0a77fcfce22009d021d1097ab544009f22aaadd673c2500970ebb0f8e3383a00935b53abe33ea0600853441f61587875⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113312,0x9b94b1cc04723d3009ba358f945feaaf000000000000000000097857833a92dd7d0097d20a4f2bd406900000000000000000008d360de66b6dd9e009158906ea85ae0f00a5b3ac1fbe966e8009ff3d05c3a5c99200a3dd1f399880be0009f061a49071574000a1be24f6369222a009bad704e03c153d009f51cab9a05006200990231826777350009b3cf7b6d50e64900931226d4be276490089e5cc30f5c822e007bf427d8e5ba072⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113431,0x979e09bb7495b4700000000000000000000000000000000000093a76b210c61ede00000000000000000000000000000000000089327148a6cd6bf00a1b090a22714051009bf0010a2bd334b009fd97d41c68b03e009b041e72348b480009dbb1e7192a09d00097a9ec241362911009b4fdd2d511e36d0093f1eed22225d0e009738edf32485020008d91025cd6c0b18007ff23f82c9b2f5b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113820,0x9dab39cd5f8ff6e0097e929c02ee5d2a009bd0fc1117d5f9d0095fd195dbc85f610099acec4962eb59e009396a2b0d34e47e009737ef662994c8d008fa85dcd61b77630091f9517c5542c1c008564245919172190000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115676,0x8f3ae016e83da30008f4dad26719bd60008f5852521c7956c0089975cfd58212f6008b13f9af7c0a455008b37911f592c58f007bb8105c191796800810d10e7094e00e008170581e83e158a00999a05ddc7f6f820093d23318300d35d0097b3ff0fccaa3b40091d6d3361865d7300957ee97e1aebb57008f5f93325a7ecb10091f5b605f139a75008b4e0d4a152d99e008d1a29640542b8a0081ab096eadfcb130000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118448,0x8b0650ca96027db008b15ab88dd38eee0000000000000000000852d051cce1b58a0085b02e2dfd2e6040000000000000000000774b798bdac5f0e007d1573d5b0844fa009570790317e1209008f9ea5b79154a6a00937d73fb6273431008d960d08bfefe3f009142f868a433795008b1fd58446c326b008d98d17e9ac2c67008700735624c30430087ebd5b857917ff007db858d8801152c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120823,0x85b281a7c7213170000000000000000000000000000000000008109961d38efc610000000000000000000000000000000000007355ce73615d5b100913904581fe11c6008b5d2a3e8d2a7eb008f3d347ba445bf200894de13233d93c0008d05691a67184d90085c809e41df2ded008942edd2a5ae0860081787f486e9403d00839c686684f5b9d00794bb02552ceb380000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122819,0x8bfce7c66d55843008719c4b75e2d9480089fa46bbba8b055008507bbb190a6fe100879604e3b314923008159b102d7136450083e0bf06afbed2d007be055b1ab53cba007f2b5edf7861219006f989f2bc58eeb90000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 11665109027083447468694943687309181455614786484405289226586784396

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N36
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
