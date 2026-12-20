import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,30⟩
def factors := Factors.ofNum 4259 5102 4413

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34078fafb9968f00d34078fafb9968f0000000000000000000d54078fafb9968f00d54078fafb9968f0000000000000000000d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨44,65538,0xd5d60ee110088a1000000000000000000000000000000000000d73270671e1868a000000000000000000000000000000000000d766a54d7813fda00d9114e87e3048b600d5099642c67ad6400d96ccfd763c52b000d562a71d4cfd13f00d9e67d5d81cbcf200d5d69096ed3ead400db439dbe7cb3b2c00d734133eb3b63cc00dba704f59a3c75300d772c54ea42d8dc00dbc6e2d20b2210c00d315e59a9b0bcf1000000000000000000000000000000000000d71fd66af875fcc000000000000000000000000000000000000d7770c5edfb4158000000000000000000000000000000000000d7b5ba117b90f8600d57369fac13debf00d5457428fb3359700d5efb8eb2c8de4600d5b27eccaa8862000d74a641d091d3e200d7202733ac6b64400d7b6f915342d75000d779161528310d100d91d06fe91f287500d7c4d46ef15f4fc00d91f356498052c900d3296bcd164c3e4⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨133,65538,0xd79ee594f63c3b600d7563b9e873261500d7c3fdaa017c7c700d771f79af67a25a00d7d9f1251c9651b00d779152b402bbc900d7ce9024a24494700d757521389b5ac800d76fcdf83bf352500d5857d4fab1a87400d3a3121805d68e800cfce0e53a356983⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨418,68804,0xd5fb40c763f7b2400d700f65f1b5703500d703273e1550d2200d539e610629edde00d5522c2a5de949b00d56000e030f91f700cfa92654a29b42900d1b2b82ebc7134000d315a4f3f493f7200db8b7eb480811ef00d75a7b5ad0fed8900db6f02a47812c0400d73cd4ca8e5c16300db3d81a951c83d100d704a55c3417fbc00d9e9fa04d7773ab00d568c7aefa701eb00d922cdca8fc0fc300d33a89fe23cdfc600d3bbd895e4b31ec00c9d62549ba5dbf700d5f7a2ba34aa1b200d5fe4eb107606f700d70158377daa06900d53721289a8b08300d54f674295d573f00d55d3bf868e549c00cf9bf29a0a184be00d1ac1e51702fb8a00d31258054e7339700d91291e13fb95c200d758398eccd35ab00d7ff0d2574c717500d73abd1ff86ec4e00d7bb46ee2e240d600d702d6559c7130400d75740dfcaffec300d56602c7325c49000d59798f13521b3800d3373d0f7dad3ec00d11f71b1595a40300c9b7bc8f8b99e38⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨639,75836,0xd502aa99f02c78c00d5063c39c8f5cce0000000000000000000d316f81cdcf6fa000d32ba5ebdddab6f0000000000000000000cd3a20e164601a700cf262f496fdca6e00db086cc7d3295bc00d5bfaf39801aaf200d9baf16647f113600d56f9d3e7698a3100d9548990accb02700d508b1d2a87971700d7cbb174f0a310800d339370d2ce44b800d5c7f110144505700cf932d3c0ebd42100cf3aacc227163d100c71d65aa225d4340000000000000000000d3fcdf4c4d9919400d501fbeb72504cb0000000000000000000d310e66c075692a00d32577d05f20b2b0000000000000000000cd205b9d00745cc00cf18486659807c000d7719574a87e5fb00d5b9822c61c069700d736b164587294b00d56a4bd7710ec0000d5df0d2a82b317a00d5046dde9264afe00d544ad06263849600d332f6e9710d29800d342cac1c816d2600cf84a711fb5217a00cbadb1ffe56aaba00c5c61c561572801⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨496,80966,0xd1ba34c1dea2743000000000000000000000000000000000000cfb1ac8c10a1c38000000000000000000000000000000000000cb0b87df0954a8400d90fd7b02b988e500d3c152805e6484f00d7a90b36dc5ed3200d356e6224065a7b00d72c6d78b805fa700d1bfb2f412ea10700d56d12a64ecc48500cfceb6672d1d93c00d3362c059bc781e00cbc3d93ed17550a00cb85139c7bf0e0300c3271d9506c865b000000000000000000000000000000000000d1acd40c4c257ec000000000000000000000000000000000000cf9f982dde46880000000000000000000000000000000000000c9d4a5265fd932200d57da6cbfab0cbe00d3b6baabfcc052d00d52bac58bc33d5400d34e1a168256dcb00d3a9031aef7d5b000d1b23f0e3f96c1600d30399cb154bb5600cfbc3e978d232db00cfbb3c783746e8100cb9f107d39b91b900c90c5b0c60b86b200c1cee390c400f4d⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨408,85165,0xd349db0453eeb8900d16d7d4d31452da00d1eb565ea6dcc1800d10600eab161b7600d1457029d30a08d00cf38114b8dfb02700cf6b61336db413600cd175a11f68f34c00cd0d88357e13e2a00c779bc8acfb8e4a00c53c21803cc275300bd9b2bb51f2cada⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨279,88923,0xcb7a707323ef91900cb857b6abfdd99b00cb8cbc16948d83900c7fd1ca36df1ee500c9260eda677c20500c93c90d646e8c2088c1417e6f18a9ca700c36c4df9f63d3fc00c3e13c506308f6e00d3500004eb34b2400cf0b94212f1663200d1d8c243fca258a00cd6bbc107954c3000d12290178af1ff900cb91ad069f3f4d800cf23fd90afd163e00c94ad92f7499dc700cb6d37aec9b14c600c51466305a30bf700c366e275a60221400bb374fbc329be4400cb7b600d08f776a00cb866b04a4e57ea00cb8dabb0799568900c7fee3a002a478200c926f258b1d565400c93d7454914207088c147234cdd8520c00c36e2e71976d4e900c3e31cc8043905b00d1ac0da610745d200cf0c249eae4a1e400d12eee0c1b0725900cd6c82e601785aa00cf7639c8fd6ec3b00cb929ca0844732700cd7bb8e18b36a2400c94bbcadbef321600c9e4f43cc402bd000c515566c2ac8c6d00c1d8463d0833c5d00bb3a5041b0781fd⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨387,91635,0xc7db60acdec0bc400c7e8577c1ee96280000000000000000000c54c6f76495916700c57b31b27d8d5f10000000000000000000bf195b37028afad00c102ee7b42c417d00cfbf934a0b0a69800cb602136e99160400cf31bce6508244900c9d0605041adaeb00cd6d46c23f5502e00c7f15be96dd77fa00cb6bfbb1bca558c00c59a5030723c21700c7ea6052a3a33a200c1673bf2b63598a00c103dc5bceadf7400b7b0c4928225ab20000000000000000000c7dd550653b1d2300c7ea516003076410000000000000000000c54db32aa0e9b3300c57c87a3d2fbb6e0000000000000000000bf159681da07edb00c1033075c05335b00cf1db40274791e300cb619b7ea8450bc00cd88ac17a1aba9700c9d24a5af5fbf3000cbd724aeda7b33800c7f35993b09f0bf00c9d8f90a97aeab600c59bb1b48dfc6a200c742448a80d6cd200c167ab3677faaf100bf589a6e2dde33500b78b8e43289d5b8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,92741,0xc52f13391656e5c000000000000000000000000000000000000c1c9b62d0d379bc000000000000000000000000000000000000bbeba9073ad41a100cd1b9aa9d75e40100c7bc11bd0cb786900cb7f94a685f679c00c72229c5749454d00c9c771fd71fc51d00c535651161b73b500c7c70a09ace12e800c1fc31aed03c9af00c536e3b96e6ceab00bd95c5944df5ebc00bd4cfae657d31e300b3f68fa850ff8aa000000000000000000000000000000000000c537178b8187ac1000000000000000000000000000000000000c1d79693a7cb1e2000000000000000000000000000000000000bd00abd82cb8cf500cf3e6e7812c0e2d00c7c72da950d858a00cdaeaf77b909ee400c7295f40c4911f700cbff600d01abbe000c53d6e6e8c4861800c9feeb553d0c15d00c30517d2a6597aa00c75d115083ec6ac00bda2aca6f32167600bf75def6013c1b400b3e6ec40dc3eba9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨949,93128,0xcb8d37cd0ce63e900c52194290584ece00cb0b680b602304100c379259398e917400c93b5591fa0772d00c1902651d95d73e00c73623b0096823200bf3fe4a08712ae200c395251c313f3f700b9cb19aca8c5bf000bbad9c8be75ac7400b1362163b2e83aa⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨599,98526,0xbf053d5c13118ee00bf0d32e8326465000bf126d1c1e94dd100bb4de36481ff47100bb7ecb84a53983100bb9aa9509b33b6d00b3eaff767c410e900b5edfa63f182a5700b740e02dd00440400c74960e17de2c9d00c1c6557ee14c05800c5a2c33c02dcc8600c116b746a6b5aba00c3d1222b358ff2c00bf15fcd186bcfae00c1ad044877825e500bbac582a9d3900300bf054d73580541600b76e184e72796e300b72828858e415f400add78131911d3e0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨331,99629,0xbb4f430b34ae01f00bb5856e1178ef590000000000000000000b7c728415ff586600b901465c92931960000000000000000000b18f71a7b01077f00b3624988958f61500c3a9f4dc156177200bf2038047d9bea700c30c4d33249689600bd5f0261986161100c1296fecf49d1a100bb5ea837642b03a00bf17675cf35ab2b00b91503e399f4b0300bb6ef578ac69d7400b3e43623713aba200b3964d04e464b9200ab25a054ff5786b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨386,99795,0xb7bb1a3f789e190000000000000000000000000000000000000b5430666c2308c9000000000000000000000000000000000000af59b1f1dbf818900c112a6b2737101f00bb70763276e3c1c00bf5a0a81d1e6d1600b9c17998890d03a00bd8151fa6f1340200b7c3fd91d5c373000bb6cd8acfd3683e00b563ec4c97add7500b7e0d169162a81300b116de513edf71400b101154c8e962e900a75399e707e0be2⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,100076,0xbd674c453d4b66700b7dcffd481049c600bbc300e144d2d9400b721ae3ae28d9f800b9f295525891de000b5202bba1a3941500b7cedd7e1f2607c00b1b24d8b805449b00b520ba06cc4afad00ad21aaeb09a952000ad2d8503ab6ad6200a3619c9d5448e8d⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,101238,0xb14fcf77cb2e57500b15a01f5633dbc800b160b47440508e900ad9f90038d3cef300addcf9c67772c5600adfff7d2065d80988a71cd4492d88f2100a923d649786644700a97d81778d2262400b9d72db431a876100b533da4c484a81a00b92385f575884dc00b36fc00a642e5eb00b73b49e0b24df9e00b1654487487212600b51accf80d6cbc400af0b1623276a83200b14c6fd3c8fafe400a9b4623a6bbcd3d00a96662ab54110a700a107e6157315341⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨301,102180,0xadaca59b0a74c1e00adb84d784b23a330000000000000000000ab19a5e0f78d76a00ab3eca1b0c829c10000000000000000000a3e062d048ffa9900a5a6a1b92c2442100b72cf6bfe868f5300b184aa07883183c00b5719dce717671600afcd51ca03ac15700b38f0d976ce55ca00adc06a13526e39b00b16c488e1fb8a8d00ab577bc68df619e00adce977e04b440e00a7216889be5de8e00a5f45bfe97989bb009d5d0f17b39392f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨359,102321,0xab19f99941fa563000000000000000000000000000000000000a78f59f340b3d9c000000000000000000000000000000000000a1a4fb800c4235d00b381c68349d58b000adee4c7a5319f1e00b1d9f1ab479142800ad25e242695459a00b1010d0f18c1a2300ab1faaad89ffba900add9a5e4f2ee39d00a7b8586dad2d5e500ab2f51d6119d59800a3500d18f76561500a3430c4daeac9b900999b593d510d9e8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨429,102543,0xaff5fbc75b5aa4600ab3e8c10280dbab00af3378978b9cdd000a9798711221354f00ad4b9bccb47c45e00a76e4b05e00176d00ab2c5b9cfc4183d00a50d62045482a4500a76e65df95b5e99009f641067e0a2841009f8147a393316140095b87429a66fce3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,103594,0xa3acad4753a339300a3b9a37728db07300a3c226c174445a400a105293af4b47ed00a12b40e3573f0af00a140f53fe5ae22588996b2c48599dd2e009b6ce2413c33f3b009bdb1b20a3719c100ad4850e85c8a8d000a79ab1dae6416db00ab8d24218d8411600a5df9d01d14665c00a9a41580c67c39700a3c7f37dd36516a00a77129a8cfeba0d00a14ebb1e0d95b6600a3abebda01bd704009d0f480b50dc52e009bd7ebf3e89f9670093505f2fe6def9b⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,104371,0xa113d15a4a505a100a11b3f286139dd700000000000000000009d66383b3193924009d94914bc7613c90000000000000000000973655c2a2b688500990c53b90b46eae00a9a3dbd2eb0cfd600a503e7ce913d59800a7f91259314b36f00a32e426318c21b900a70b5e34d8b890b00a1206aa1557f8a800a3dfbcc6f10b63c009db35fd337d0a0200a12cf63cd569f6b00996ce6470cca4f500994d5242cb51edb008fc36db4f195be9⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,104347,0x9d6e71d84040fcc0000000000000000000000000000000000009b00ca303c941fd0000000000000000000000000000000000009512a46b1114ae300a70e61c5eeddece00a14c8ab5052529f00a545eaaf8c4657c009f841f5558fd57d00a35b5a00514c987009d75bdc3d67e9ba00a13b211e7da2eb4009b1a8a1703acd89009d8f8c970fdc1ec0095af91680b6ce5d0095b4b75f7a04d65008d0e59c38279301⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104444,0xa36249a8d19e8b7009db0153efbdc3da00a1aa5e678ea0a23009bf74c276656180009fc475b69217dd00099e12f8f1dae733009d944ac2e3c36fc00975e8497279d8ad0099e9ba50e6243210091d3d65b1ec3f860093079e0951087bb00891101995aba303⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105085,0x971fa0e975e571a009727c7788c3072500972d37ef77eb3e100936356ccfbd5148009393254590a9bb70093ae2beeac3fbea008be9ed6d0ef73fb008f0141a22ff4c69008f44c7e06d002a1009fcc757b5bbf794009b18197c022476b009f12bcb115cb664009942d6c281665d0009d1f8c1fd47c936009730d211ad4fe2e0099f5cc0a8a355c70093bf27f95f156a40097244174f25ec2f008f6f9b98cf5e042008f31b5f8c078d240085a00c13498d66c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105294,0x936560b94239e3d00936ef751bb3a7f000000000000000000008fcbc877e88988e009103bad7c8ad8ed0000000000000000000893bb74139e92a9008b450e2d4b4f3cd009d1a5123950e6410097569de0cb4c7fb009b502918d3c8ed400958a80f9ecfa14d009960c35b218a252009375887c3b80a68009739b834718b5b90091173f2d0ac597800938454f92fd2897008bc21e4d6900f3c008b202f509c0499d007dd9681516cf5b7⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105127,0x8fb0365f43d1e010000000000000000000000000000000000008d1fd768ca7dd2e0000000000000000000000000000000000008563bbb4b10e4f200994d883fc57636b0093948e6eadff57d00978dcf51c0f50610091d2de9e9e15df20095a210911cc015f008fb95c199c2a862009372b5f72c44ad7008d409f693b8d09e008fb9d594b618153008790c4797d7423e00835ea2bdfd6ae0a007764ef9847ed111⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105605,0x95873e881d21208008fd9a077f145e310093ceb1ef94a727d008f0e38116d905720091dc893d54134ba008bef302631f5556008f91e6ea16caae0008943e38e5ddd0ba008b9e125541d043b0081a3c1d32c58b69007b58e48fcd01e0500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107716,0x87c6a2bd37c6cdc0087dd87ef4f667140087ea7e90143d0470083871ad86959fd70083f5754e780ead9008515e4c4e4b615100790355affc83de1007d3d209d64f5929007db22392c9286540091b8d3ed5329ddf008d08a0fa577288a008ffb66de9fd0ed0008b23fb3d7298038008df06dfeb654dce0087f353cf00e12f2008b7c18cd40782710085270e0b641ca0f008733a1607a78070007df750c0b6fa99c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110544,0x83ba44e12e260b20083ced34a0bf0a2800000000000000000007f74c3aa3704335007fdf93526b120c200000000000000000007386af0def75f2e0079470309db5d440008dcba300acc54d6008910e946dd0558d008d0118af1ee9d73008723b66f9b112a70089e59cbb4124a650083dc78040e232e900876a8dbb46295be008110b5c8d6653f800833dc9cb4ca1c4b007b0380677ccb9280000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112502,0x7faf5de721ed7760000000000000000000000000000000000007b8d9a6c2cbc2580000000000000000000000000000000000006f92dc6648ca6f50089c4abba768876200850ac2af7267c5e0087f194fc1d6bdf7008317f0c4e7e0bfc0085cd66a78664dcc007fbf666ff5e923d008354fb349d6a13b007beeaa85401e50c007f3349c49f1c154007586ef6819fa5f20000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,113815,0x85aeb42f58eeadc007ff917a523f003b0083d3549a7ffffc3007f0527cc49c88a20081a8f95b5419a6b007b95901398f81f9007f2e73ead2cbe6100778ef24b601cf5e0079eb6f6a90bbd0b006be19c6a7f1ce990000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1296379316404157462214821904051445587809023083384059386926509166

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
