import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,35,26⟩
def factors := Factors.ofNum 5247 9686 5916

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨497,65538,0xd5c2811ffa68787000000000000000000000000000000000000d724cb0c562e344000000000000000000000000000000000000d751e707df2c97800d9061deae64901f00d3fd8f8276f249600d95ddb1d88ca73a00d55431f91d7d58800d9d246d657df79e00d5c302d5d79e9ba00db3589999f066c400d7266de3ebcc08500db91b901f62283b00d75e07090b4627a00dba01a7c3c9354000cff5809b9c47d78000000000000000000000000000000000000d90811d48223f28000000000000000000000000000000000000d957146fc182d8a000000000000000000000000000000000000d98b40d17fc0ba200d7521f9b851d37600d72adbf0d3164b600d7c34415e7308e900d78ef331f49c29100d92c953df17216500d9085e835e22ebe00d98e877af7980e600d95903aa0839e5600db00d2bca8a00f700d99996e8e29533c00d9ef3ba9a72551300d1f31ca9923a301⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨747,65538,0xd96dada773b7f7500d92e742e612da3400d98c58107da641c00d944fb18501e68d00d99b83aeed439e700d947209b12d35fd00d9892f090ef051100d92119337b9dc0c00d924fa615058de200d71b68dab5af55a00d341e351ae489bd00cf03523b774ca92⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨451,69693,0xd78bffb284ce24a00d791c964a06cd3600d7959687488f34a00d5bfbcb2bb4837500d5e89e0f236602400d5ffe9143b9a4c700cf474142600685300d1e6e9657bfd64500d34b2ff2b1ee89d00dd4828bad908b1600d91e571cb29acb100dd2b74f151c176300d900dc14719148d00dbf8290722f676600d7982d84e189a8800db728403e36fcb000d707587fb2a2fa500d989fa3949905ce00d380e13222310be00d30b33437e7d16400c92f3653dc96a2b00d78cd72dfcbc2c300d792a0e0185adaf00d7966e02c07d3c400d5c0f9c61699da000d5e9db227eb7a4e00d7009313cb75f7900cf4c85e84514b1500d1e98bb86e847a600d34c811c2b3214d00dbb0e4ed2badd7500d91edfbc483079900db8c579e2afd52d00d9015a812b0807500db4ebaa30b4849c00d79905005977b0300d9ee635bb4b220f00d707f709604bcba00d907e5f5457e9ba00d382325b9b7496f00d14db6fba17e5d600c9369cf5b4d6c14⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨574,77467,0xd564c2cd7142d8100d56a719496d5ea30000000000000000000d35b89bda20da1400d37b1eee176d8670000000000000000000cbd13f010de8c7500cf256ae753f2d7f00db8eb0886dcca9a00d74ef7bbcb0277a00db454d44fa27ec900d70b15d73be4bc500d9e1470ea5788b700d56e5d1e3d9d00e00d9325eb89a1929a00d38fe94584b09e500d711fbeeb69429f00cfb64bea59f4b8500cda12afef83bf5d00c5562eb5a4c50a80000000000000000000d5665ce8f5ad8f500d56c0e2dee98de90000000000000000000d35d6c05742939000d37d0debaf7f9410000000000000000000cbda01f7137260f00cf28037ed9a853200db08e059e5fad8b00d7504bf1be9c47e00d9b2147f8a00ebf00d70c2f64f82313500d942304c46aca3200d56ffb6a213957000d79c51e6ef3876400d391e053d71770f00d5727c378fe711600cfb92410bcbf4b900cd1b238fbb52a7c00c53dce3a11dc0b3⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨593,82919,0xd30fb186a231a30000000000000000000000000000000000000cfe41c4d0868ce2000000000000000000000000000000000000c9766c7d199bf1f00d96f6de6f43a17400d52cdea17bd402200d916fdea33dfef200d3bc8eca917dd4800d77a8e149d0148000d313a1edae4d41900d5b1ba8c0eb7c4600d1063b9e23e9e5900d34bbef382bf72700cb98f6592161f0200c9d91a84b24e35400c12e81742040ea5000000000000000000000000000000000000d3118a33982d81c000000000000000000000000000000000000cfe7b05d10a0ea3000000000000000000000000000000000000c979486d6c1b25800d7ea88138a779c600d52ebe6313b04ad00d7764a28386bfbe00d3bf698cf68efa100d5fdc0486ee0e7e00d3157e545c07db100d525d4bb94b2ea700d108167aaf0e4d800d1c4b8cfbaf878e00cb9b43320aecc3f00c944a939736df3700c12256031374aa4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨664,87161,0xd57c0763824f0a800d1cb635744c973100d512b93eda92bb100d13fba06cfd228300d35c710ab83e24c00cf6b0801864715d00d16c31c64a6a34300cd2a95e30bb950e00cdd85a4c19fdb1f00c72397e688cdf8200c53436bc5b2e85d00bbaaff44f47dc14⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨551,91084,0xcb86c4e8150627200cb939d8ba327b5900cb9c0d6dee40b0200c7c94cb3c30141200c90edf24b0f0b5400c926edd87e1db8144bf7adb4ff9bc09200c1fc6fac062e18000c3587b9f477455100d381e73a04a026000cf30709fcd71a6d00d307da052abbafb00cd9090bd3e8827200d136972431414ec00cba1ccf1a2e4ebc00cf22e5c13a7607300c93631eff5c9ec000cb33e9c2e62ac2e00c38fb9c797778cf00c17915f461473e500b90e6ac67dda4f300cb8a1ef41cac4f900cb96f797aacdde000cb9f6779f5e6d8900c7cf3e688ec321700c911d7ff16d1a5600c929e6b2e3fea8444bf987a8038d1d7500c3031fd23f16ab300c35d639b8373f4400d370f5a66fe55a700cf328e54be7dd2900d1fbd822a94338700cd936f2ed13faf900d12c9d02ac3edd100cba526fdaa8b14200cf1ce269a3e2a7800c9392aca5baadc200cb3715fb741849600c394a1c3d3772c200c17750d48b979a100b915febaa4aefd4⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨601,94210,0xc7b1189573ebb0600c7bf08823ee82fc0000000000000000000c5022c48ea6dfb700c530ab49dd96ccb0000000000000000000bd1c787e4ea8bf800bf414e39439bae300cfce84174d28f4700cb67d8c55ef14a600cf318c50a2b0a1700c9c894056b3e92700cd5ac40b53fbbf600c7c8be6360c0d6a00cb3efdf6b925f0c00c54fb8a27f4fb1600c771314c794c7f800bfd7125506d760e00bdc7806dca3946800b540cdf9610e1e40000000000000000000c7b8d0afb06b22e00c7c6d4741a9fdd10000000000000000000c5089576ef2222400c53751775c8b8220000000000000000000bd373c61ed0ceb600bf4dae17036f13900cfbb447869e5ba300cb6d24317b0111a00cf26d10e1b9357600c9cf9cb0357cd2700cd504c49fbb04cc00c7d097d9f2d95ae00cb38467d72eaf9700c556858503ed1fb00c76feeaa2880c5c00bfe45ef67c1c43700bdc524e9527cb9700b54e6778bf51b4c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨649,95757,0xc3e66563ef32b92000000000000000000000000000000000000c13c7925c31dcdf000000000000000000000000000000000000b9c6492ccdc30b400cd04adf388d7d4600c792deced2a85b300cb535e405b7b0fb00c5f7edbe697907100c97cb10eb6c875800c3f2c181f65a99b00c75e24e767a0c5100c16afd39604da3100c3a000d850571e700bbc7ff0e28454c600b9fee354278586100b138dfd862b1c16000000000000000000000000000000000000c3fe094c994abd4000000000000000000000000000000000000c151043712910a3000000000000000000000000000000000000bb0d3bf5788ecbb00cfb68f66a7489b100c7a341ab419a15600cf1d78d072f3cc700c706aae54a2fa1a00cd403b9038912fa00c505463749d3aad00cb26895b0793a4d00c1800793cf76fea00c75defb5f5d4c8a00bbf379106b7db5100bdadc089d21eb9700b1760b893fcce2a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1517,96429,0xcbe2640b9ea167300c3d92440b39fc7e00cb37bf51d7887db00c326fb6492c169200c95a4c461843c7200c1232db22101ca200c738536195fd74b00bd9c59b43b7488200c35e96eefe207f700b7bee442b32472900b99f874dc507fe200ad721457a1e6044⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨887,115809,0xbf0ff24016c56cc00bf1ac6a4b75f4d500bf21e378ce4f27100bb00ea40ea39f6700bb30c1be953152b00bb4c04329b60ed644b1ad12cc756e27000b3fa522ebff979200b555c44718e766d00c928bca2796676b00c366ea6027d546700c73f2b229d3f04c00c1713cf469f6cec00c52383df49aaf7e00bf26bbfd7a04e3d00c1ad057d1ddb52300bb5d50794ee87a700bd7ce875deb388900b58bfe939b99de500b3be2eb3d4c8e6100a9c70d42e7fb4b6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,113287,0xbb1a024d3ba2de500bb246ddb0182c970000000000000000000b71e6b35906982b00b752ee09f1bb79b0000000000000000000af1deef1c4d610f00b136bc4a8c6b99000c5205da85e1762d00bf58d1fdaac9e3600c33cfc4b1f60fc300bd6b244781e3fa800c12a1812dad99b000bb2bb5ac1c6857b00bdcca718118385e00b776013ac8be94600b9cc3432c11eb7500b1ca6e4bbb4905300afda12ca50fb2e500a5ee2008739cc41⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨328,111701,0xb733de66abe65e2000000000000000000000000000000000000b35aaf0c8bc98ff000000000000000000000000000000000000abada2c12983e9200c123c72b2e63b2f00bb5c8769ff8056200bf45d705f761a6700b975b93f1088cc200bd3949a96167f6e00b73c737b16208ff00b9f189ebc56b5de00b38ef48098eff2800b700f24bf0ba6cd00adaf0edb299c11000ad016112b37237800a1ceb154675c54e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨357,110958,0xbd33569cc0da75600b76d4b0c44faa2800bb594225208c75000b589fa9a5bac72300b94d1241ec27e9b00b34d7b38a45f9e200b70535d286a778d00af8e9cd05e111dd00b1fbbd8e4026c4c00a941e3a18b55cfd00a7eb7899c17ce73009d6a94846e972be⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,111665,0xaf3b68eccac041400af4735e03e0f5fe00af4ef5f33c9362200ab2a2e2ccb7bfdc00ab628bf2218759c00ab82a9d51772e4c44a196e55899ca76500a513d0cf5a432a700a577756ffded9b100b948ac0ee557fc000b3824bc7464512100b76d892e2f5da7500b19b300388a3cf000b55971170bdd9a700af543dafc551d3e00b303b3210c59e7e00ab970b259357af200adc497c40e3764b00a5b470ee07092a300a3bfbb9de0ce6800099d57c8367eae80⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨276,112566,0xab4b8b23ae1b7b100ab5756d19a42eb30000000000000000000a7490389fe859bc00a78685072cb8d8600000000000000000009f2f53d26e673c700a15625e60ee6ee000b5594ecb0469fb900af915bc2738f71400b37d7c0ca850f6000ada8cb13162a06b00b16811c73c6372f00ab5f92b2f62ade200af14554b7f92a7e00a7af9d619f6aa3000ab0c44e245a5ef800a1fa9114dc4b65400a10b56268ae95d00097113a3dc74ad72⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨299,112707,0xa769dbb9f5b2e34000000000000000000000000000000000000a38c5c8b5d22f820000000000000000000000000000000000009bd6202f4dda17000b16b87d8d58d61600aba387e09e9e9b100af91e507d9a437000a9bd1b26caf2ecc00ad7dba5296b367100a773c47878d431700ab297efabb7f63d00a3c941ed87245ca00a72ac0319e2d732009dde9264dd0beb5009d2b13ff94d8948009302f673616d004⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,112785,0xad83c68fa453f5200a7bc302e37af50a00abac40bf093c71e00a5d6b88c0b045ab00a9957d236d6962400a3869ad2860ea2f00a737224161b2ec1009fc7405cd964f3500a32705fabaed6ac0099648f074871497009912f5ad9b8a1e9008d7edac5c4192dc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113529,0x9f7467628be845f009f81a2eec0c688c009f8a779c9504d3d009b60e12c5030beb009b9ef8746f9883f009bc21262d543ac40091fe4dc228e03cf00954d02bdfb540df0095b3efe71caa61a00a99abc3bb73b1de00a3d533eb0f2c10500a7c129cdb85097d00a1eadbdbc849f8200a5a191889a9d1d8009f9050b43ff7d7200a334926e00a2b67009bd8219b61ae781009f09c388e2708340095f537bca1105c60093e7b629a2a75e3008b0c0efde402ba9⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,113960,0x9b881bf1dcc9ce5009b958fa8431e1ac00000000000000000009788f12395a16700097ce2a367dce9e700000000000000000008f74e3f8f3a68ea0091a86bd3ab20ec700a5a720c0930e9e6009fe29349f36997f00a3cde06ece4e2b7009df8ac8a710354100a1af95f6e2afff9009b9ed28caa7ff57009f484fddcffcf540097fba7c179a73af009b3e78005f8043a00932e2c55daca581009130ec6b625282a008744edb980f8755⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,113458,0x97a3f85fe4e7a4e00000000000000000000000000000000000093cbb21b058d1a80000000000000000000000000000000000008bdc6aeb8040ce300a1af67a7b1afd06009bec2e8613ce4af009fd94f9005a8184009b032418f7eb706009dbeea00d1096980097af2f73fb83b2b009b5a917fc8bda410095088239533e9d400975b21f585d02ac008f1245a67881d23008bbabff78fbfc95007d3feab5fdd8bff⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,113101,0x9db4a7cbc9c084a0097f23ca4b8b6497009bdfec30aa41e2c009706aa0e6e42fc10099c411a614f96680093b14bcbb6e4c08009757e2c61e27ed3008fefa775ce9710800933c2038cdc63d000891e0d93c6028c60081f996466c737040075114e1c8521e2b⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,114048,0x8f6f4c2d49acefe008f8354ccd416386008f8eaca4a93c239008b22e1fc18c5729008b7752210f3f468008ba0e4298d310f3007f666a3d2a8a6900083b177618f1edfe008528792d8c056780099b5914c5db378a0093f17b0104417770097da58ede2b02900093017241c0e919c0095b0803fa9a3063008f96674352f0942009332be455a69f11008bbb27494387f02008dcba43e41d7fba0085579d803105e8f0079133e52e10579100000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,115676,0x8b57abc4fea0d59008b68dc8ea13a3e30000000000000000000870e69e4d05470600875f70e69933a7900000000000000000007b0df92ec81f09c007fbefa18bcd7e770095a45fedce04855008fdb05f172c59140093c0cab9ec9c3eb008de365e040d2cdc00919206f00f94ea0008b7441cff5d04a1008f1bfbedd4d5ad50087916160055c18a0089d3becc1f1f9c90081626d55738d19c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116709,0x8746d7db175f6e2000000000000000000000000000000000000831c1e56f266df80000000000000000000000000000000000007716635ad895d0d0091884a75056809f008bb994f239557c4008f9f4751ba6279d0089bd8b9cf49324a008d713b3f6ab15f8008753c922b62e9f4008b04fe5148912d200836518f62d69e6a0085bf63032bc70b5007d0b2ce2c37b3e00000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117438,0x8d67e2c53d68fbe00879401ddf9f3c12008b7a270ebff4f62008594119b0897d3600894bdf8f57e792f00832d943b85b8f220085c6e3f5ccc0ea4007f1b1791f4875b50081638197eae997200734cce7c938ebaa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 667488962374170508481121569613278079645138046793804983228768640

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
