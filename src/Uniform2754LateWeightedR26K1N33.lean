import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N33

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,33,26⟩
def factors := Factors.ofNum 5314 9934 5998

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d537fe28a024ce100d537fe28a024ce10000000000000000000d737fe28a024ce100d737fe28a024ce10000000000000000000d937fe28a024ce100d937fe28a024ce100d185fdb2c82e01900d137fe28a024ce100d385fdb2c82e01900d337fe28a024ce100d585fdb2c82e01900d537fe28a024ce100d785fdb2c82e01900d737fe28a024ce100d985fdb2c82e01900d937fe28a024ce100db85fdb2c82e01900d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨550,65538,0xd5c14db6de7ec53000000000000000000000000000000000000d723f85cd8e098b000000000000000000000000000000000000d750b55f09c76e600d9056c678750abc00d3fc38bc2359aff00d95cee630e490fd00d5534d36e9d555d00d9d108f03a297d100d5c1cf6cbbb4e8600db34b021a9c077000d7259b346e7e6cd00db907f15dc3fe1b00d75cd56035e0fe800db9e1390dde0f4e00cfd5925861c1a7d000000000000000000000000000000000000d90e3f70f811d49000000000000000000000000000000000000d95f0f352a43f26000000000000000000000000000000000000d9942ee586d8a1d00d759dd025c1ef4100d731dcc848478f600d7cd98ca805613f00d7984c71efd81ff00d933752ceac161700d90e8e1674c9ffc00d9979bffe0ee49400d9610b1d77c286400db069678e2b499e00d9a2e2f4f2c2e1800d9f93b40be44a2900d1deabb7106616b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨812,65538,0xd975375b7019f7400d934c2def42246500d994688686a8a2d00d94ba73259105e100d9a3ab993795e1000d94d9ee4096126d00d99085af881130600d9265acf08a77bd00d9295db7403e94d00d71e01e46024f0d00d332da6e7915ec500cde208901dcb6e8⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69742,0xd79148b1366601400d7972fcc7feea5100d79b10401b2cfba00d5c33b0ab9f41a300d5ecdaae1de134600d702490f085805400cf39d7b2f278c0300d1e32b38ebbf0bb00d34a1eba67278f900dd4daf8dc81a60a00d92319b8c53e62500dd30382757bc8fa00d904da6c3606c5200dbff65278852fe200d79db466aa306ed00db76c986a2f113500d709cf6abb4415d00d98beba9ce1ecd500d3804df7e5d1bbe00d1f3e606d74569400c91db686a5cf15100d7923affea7704500d798221b33ffa8200d79c028ecf3dfec00d5c49f313aebcde00d5ee3ed49ed8e7f00d702fb2248d3df200cf3fb9e53997cbf00d1e61c520f4e91900d34b9746f8ef52800dbc37a1fbf7e27100d923b31788df2ad00db9cfc4353c8b9600d905688592fbfd400db5c43a1c4d4ad700d79ea6b55e4171f00db007e332fb6e3900d70a817dfbbfefa00d910199137742cf00d381c68477997ed00d140951f2755e9300c92578aa921ea87⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨597,77561,0xd566c1afa37270900d56c85b7c93feff0000000000000000000d35b32c60decb7300d37b2b470d48c220000000000000000000cbbb8221a23b5ab00cf2057be52641f300db930a24d382de100d7527a6490db7a800db485b9a508fc7500d70d6d21a6668a600d9e4b31fcccebd100d5707ffb66eb74b00d93374e44443ccb00d390382092daefa00d711225000036b000cfb1c6b7d8bfbe600cd89aaee6ece47000c53b3bacb93fc7f0000000000000000000d568905d32cbfb700d56e573292e501d0000000000000000000d35d592512cec1400d37d5fecd2a36160000000000000000000cbc607be3f5b18600cf236d2141cdacd00db12a55b154f41200d753f7b79a7840e00d9c16e28a8081c500d70ea964bf4239200d94cd6d8f66897500d572535ed50761a00d7a8786f1dc210d00d39275d584df3d000d57aefdc87fcee600cfb5231666412b000cd11a723b52acd700c52bfa1c0dd53a6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨623,83045,0xd30f22240796baa000000000000000000000000000000000000cfdfd7a1f44deb5000000000000000000000000000000000000c96268b6eeac3bf00d970e786b6816dc00d52de8997ff4c4200d9179c4a570a0f100d3bd322edb39e4800d77a684118c9e7500d3131aca0993d5600d5afdde342f391200d1043ab90b5d54900d347d158cbc87bc00cb8e5612279c3a100c9b6dd551e261b900c11371a59d2d0f5000000000000000000000000000000000000d3114154e8b9ff1000000000000000000000000000000000000cfe420873241c84000000000000000000000000000000000000c9681200040ca1700d7f92a4d69965bf00d53004cc1a2a86200d780c77d384288100d3c06e4ea00840700d7055859fbf80c600d3153e2e6b9e1fb00d52c2213b7ee2c200d106724b8674fce00d1cb04bfaf063ba00cb922c8484d50ef00c934f75ba4b2b2a00c10e9aee85385e6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨696,87310,0xd5848a5e6aeda1f00d1ca2b742b98b9900d518509832eab6500d13e32deac65ba200d36273ee092bcd400cf67f6e998c63dc00d170aba98d9fbfe00cd25f28abcc302600cdd8ee23d9923a200c7150a996ca828400c521a884cc8eb2600bb7fa45992fd80f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨581,91256,0xcb7f9db0c501ac500cb8c5a8c4bbcfe500cb94b82f9cae9e300c7bae708ca8849300c9070469544db3d00c91eb372a4d6e9540bf5d28fe1a1c8aa00c1de9bfbfe267da00c3451095c2cc86800d37e440e7285e3700cf2d582e0f54d8300d304c3ddc5b26f300cd8b6fe0c66db2400d131d666058456d00cb9a6b45032063c00cf1ca0d99e0a10c00c92dbad5539bb5200cb28277f3c5fdfc00c3798cfa8145f5700c1563ec2ab5867300b7e6dfc83684ae300cb82e40e183ac5500cb8fa0e99ef617600cb97fe8cefe7b7300c7c0ad390f4bff700c909e78176af8ef00c921968ac738c4840bf7933dbe05757d00c1e7e1362b373e200c349b332d954e6c00d3741bfb333932900cf2f6aa501cdab200d1ff0870aaf251c00cd8e3eda424fd6300d12d6b7f3928aa300cb9db1a256597cc00cf1be61483fb02e00c9309ded75fd90400cb311f8760937fc00c37e2f9797ce55c00c15b43c6ab5e4c300b7f3d51b7275662⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94437,0xc7a46c16d1f1b5a00c7b22711b06ec6c0000000000000000000c3ecff8dc68fec100c523fb0a07da5050000000000000000000bd03ff929ef49a600bf2bbe91ddef0d500cfc63be8c994c2600cb610e491ec6bcb00cf2b3116346ae7c00c9be69f406339c100cd51f429446dc0600c7bbb8698421aa100cb347bbfc4307e400c5425d68da2422400c75f5becbb6032500bfb99ddbfa4530b00bd9ac3edb3c738b00b51ec11f87b4e460000000000000000000c7abe630e48eab000c7b9b48edd3a7ea0000000000000000000c3f952cec3ba36e00c52a5feb6e9618d0000000000000000000bd1ddeecf6a557500bf376a14a08920e00cfbb3dab127324700cb663563696f87900cf25f3890ab683c00c9c5400a881938800cd4dc37d9853c6100c7c3531c04fb80e00cb3398b31bb53bc00c548e7e3e5d3e4300c764f610fa60e8100bfc6290eb030c6100bda010339606dd500b52b1e65069e59e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨665,96043,0xc3d2ac01750dd32000000000000000000000000000000000000c12af19d1c8fc69000000000000000000000000000000000000b99c78b0796597000cbfadc3619ecc0300c7872eb9960144000cb48bfa5f2c96f100c5e746085be9cbc00c96ec272f6b8fb400c3debff9702541600c74e8ecc0a1f50900c158232c904d19100c387e24aa3ea7f100bba642e69c2329800b9ca48ae573ecf900b1135cfede86421000000000000000000000000000000000000c3e9126fbdb5364000000000000000000000000000000000000c13e418aca75db3000000000000000000000000000000000000b9eb012aa9a934700cfb20942740334100c796ce215b3f8aa00cf1983dce2ff6e200c5fba513a514e5700cd3a1092e23637700c3f54c43524f3d000cb1e7d57c94b00b00c16bede71149a8800c74f944f5a8d76000bbce89abeeb6d9500bd88706d0ac5d1600b14a0172ab6b560⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1567,96752,0xcbd80c44543278300c3c59aad7f7da7c00cb2fdd2fcf4034b00c3198895180fb6700c94f94885cd3af200c113c552d1e77be00c72c1c0d858972900bd814bb904d4d8300c34c19ce298524c00b794681905bc4de00b974e0319c5488100ad3f0d84663fdd6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨919,117281,0xbf06b6146a1b78600bf115da5401972600bf185d085e4f96d00b9e3b03a024473100bb1fb229ab9a5ad00bb39d257ddb437240b17b090a9d609ed00b3caeb64407623d00b536aa8d2c016d900c92c6cccaaa64a200c366a012e5eebbc00c73ee2131c0b72600c16bc7979a8873a00c51ead99f86200800bf1d217e26a03a000c19dfa1a9e4c43100bb4a666c36fdd4000bd6576339d0cd9700b5685d810e7593000b386d3c099a755d00a9817e657ec05e3⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨298,114573,0xbb0c49ca46795d700bb166d92512d8360000000000000000000b70972f495d3cba00b73b6ca3ee6eb620000000000000000000adf46a2d025617100b116ee58c840f0800c51ebe41ecb57fd00bf525d5a406b31300c337727690298cd00bd5fcf4aeecfbe800c120acab3cd7c1000bb1d83bd553b31600bdb664a91b9e61800b75cd13ca5ebf3f00b9ab2f21f0087e000b19dcf4387385fe00af9928941b5433300a5a41405aed6885⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨325,112891,0xb720d1d2025cef0000000000000000000000000000000000000b33d9a75adc62c1000000000000000000000000000000000000ab760ac354c938500c11d49c8dc39ba600bb5068c43d9212500bf3b06138940f6f00b9646b633e8442900bd2acf4304ede9800b729130cc30432c00b9d2efe25ccd97c00b36efcc27eac38300b5d7d7c7885902f00ad8029fc179d74d00abbad9602717ae400a185596be32f8a2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨353,112080,0xbd27d954778eaf400b75b3e1337284a900bb48d27a6b5313f00b572481f813c71400b939306a296673200b334c89f43fbc1900b5e3c36ffc5dd3900af698448237cee700b1cc4f97d03dfc300a91704b322c704e00a7a23ff3ec6c96b009d25a370424ffaa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨313,112750,0xaf1fe0b4567299b00af2acdec6ea902000af31fb0e9c67e4f00ab0a0a37c0b00b300ab3d291eb62a63300ab5a49dbb8dc26640a156d11c90b26b600a3dac16bb1784a300a543bff85b3b8a900b937df112be4c8100b36a12818712b2500b7574d11d811e2100b17d30a2472061800b540662d79a9e9b00af36deaf0f869e400b1da3a6c2458fb000ab6cc5a31532a3d00ad92ba38b3e424a00a5789c3ec324b6400a374f7177005c9d009982746b1dd673e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,113628,0xab2aaa2fb39041d00ab357d86628f6f50000000000000000000a72165c2168704300a758d3d0450236e00000000000000000009dfd048588ad1b400a1249d383d53fa500b5431e48b7a352a00af731a186846c0e00b36169f083b1fa100ad84960875d983000b14986f1d423fcf00ab3d0c7725f4ad200adf222647f3943900a77ddfee253badb00a9d8907d443613600a1b2d048ea2155f009fbdb87b5e8a4ff0095c06a6f1242258⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,113746,0xa741f2ccf7f0bcb000000000000000000000000000000000000a3591ca859f7aac0000000000000000000000000000000000009b88fa73596380f00b14f762e58bd71d00ab7eae0b4aa6eed00af6f4024a4fb5ff00a991c892344b31b00ad58b463a91c47200a74af448ffe1b5e00ab08c939a8daa8100a38fa15fbab701400a704b00ad35a532009d970c9d6923d64009bef2e1a9f134b30091a53f003d3e5d1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113791,0xad60f50d9ff12fa00a78fce89491e9ee00ab82248337e2bf000a5a3749166284c600a96980ae95f8dd500a3577d65c06004f00a711a225ec64833009f890b95a53756700a1fd831ef39bcb3009928d4ead1bdfb30097c3cb9b70f7360008d307ec846d27f1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114508,0x9f43638a263d765009f4f067aca7c13d009f56ca7975a52a2009b2ca6fd357c643009b624251755c535009b80906654c1fd20091a1808b466acb000951365e44ef72010095691550d9100c000a9712d2fe4a95ac00a3a115e634ef53a00a7900ba97467f2f00a1b01a65c6115e500a56fd3fa9a04087009f5beefca3a6f4f00a30c1fe4da6578b009b939bfa0e5416a009dc422a204436ef00959f6dc1f5e05f9009389ef679aff5780089a917279cbcc4b⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114917,0x9b47ed25c7ce5ba009b53aa08515d9b80000000000000000000973b2c39d25e3f4009776a1976c2efa600000000000000000008db3d9a5faeed660091328d7b89b3d0100a571f1ab337190b009fa0a8b5e6ca11400a38f8f90e9f3aac009daebb5c1cea75400a1702f2c52e3929009b5bbf6b99033fc009f12cff3182afdb00979db6adb5bdc73009b00ea895a0bbf00091c801d8802e4ab008f23e701e5cabd8007f8bf7326a198a9⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114696,0x9750980a12b919c000000000000000000000000000000000000935c817a80c5ade00000000000000000000000000000000000089c3e916ca721f000a16c808195469e7009b9a5be770235ba009f8ad0b11651d9e0099aa0758673a2eb009d6e2a0d76ef26900975a2b5d01774c0009b1481a703bcae0009396fa6d5bd624b009705da10a9f8e47008d6a587e75ec8c20085443dd5802ba3800774ac916563b93e⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114674,0x9d68220b3e430ad009795758f07ad178009b857e852f049fb0095a3c114732a38700996663a41e7ff4000934fb69a84a1ebb0097068934fb63045008f678667ba479550091bc2f65f7ce5bf0087075a2ab53bc4a007b4f4abc598c88c00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116063,0x8f0d117e283cb78008f1c9718c39a4e4008f2560f6d3f740500897a4a9c9325a400089f4c95a1763704008b188bec8254d05007d4568b3a2645b200818ded22e532d4d0083106010e10edd200995d7d792d2b9fc009387708e48ebf87009773245750c03f400918b9a24e94fbdc009547e6fe48ce403008f2b5dfa6b6cd5e0091b85099a77548f008b2b9892a3e4064008d199b449d999c600833bc6a94b4a0280000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,118250,0x89d76f1f0772b650089f143393da88770000000000000000000853a2f09df656960085ac13c21b985ae000000000000000000077ea3944222c5d2007d9a544556ab081009541945064d0c0a008f6544e7a990b6900934e81fb2c38995008d60b5fabad4ef400911fd748c62fe6f008b012f41d52114b008d7c056aa9406ee0085f237671c3b52500890a7a7921df154007f459e4d52d31880000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119897,0x85a0c3d095f79d20000000000000000000000000000000000008131a017ea5938800000000000000000000000000000000000073f980dc342fd5600911bda2c58c2218008b397260203e91d008f231e943c6068e008930cb9979f72a9008bed4a5d21a73010085b3696c005c9550089433616cdec50a008194b94e2fc46350083e17a06a9d79870079ea8a03a649d6d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121115,0x8be72f8b918529300870bcaa6ddf9a600089ee05e70ce0bf30085010950214d38c00879b7fad52dd73400816593f1a2f463c0085057378b1d1309007d24abbc5bacafc007f70b430df6d4d800712e28a924d2cd80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1592560774199557151658560667477627151532379482508939396349166962

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N33
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
