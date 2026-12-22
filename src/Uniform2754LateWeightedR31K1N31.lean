import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,31⟩
def factors := Factors.ofNum 5390 10206 6088

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨613,65538,0xd5bf5c0ef6b388200d5c01a726b1fa1b0000000000000000000d7209227472057c00d72326334c1710e0000000000000000000d73bb62696d5af000d74f85fc139bf2100d904baa7146081200d3fae1aaad33c9100d95c01724a2cb5900d552685d60f062900d9cfcb07a377c1600d5c09c284855c4e00db33d718faa649200d724c90ae1b4e4f00db8f475e036ad3d00d75ba5fd3fb582300db9c15e5a7b050300cfb636801ae26ae0000000000000000000d91495dfc31933400d9150c78c706e9d0000000000000000000d964a2a726751ec00d967d8f8dfe44000000000000000000000d9855b18d3a7e5500d99e09d6dccb26700d76263b3fb74bcf00d73991eb373115f00d7d8fa4df97841500d7a29680465858800d93b0840ad5e04000d9155d4588ab3b100d9a19e264198c9b00d969e2c955da91800db0cf33df2de93800d9ad24f652ac3f800db022dfab1d54c000d1ca5c1019dcc81⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨771,65538,0xd714be88fa256e0000000000000000000000000000000000000d5e19f139512255000000000000000000000000000000000000d38a65306015d7400db17a2d58443fa500d700e34641adea400db2e94eee05c38200d713fc7b317b98800db396a6892aba1700d715a987154dfc400db2a16b7bef7a0300d5e9e320b42364800d9ba1702085addd00d3dc4352222208900d3d06a0bd555af300cb83dfe10c13947000000000000000000000000000000000000d9562bf4e3f1229000000000000000000000000000000000000d9297cc4421194b000000000000000000000000000000000000d5e3a288bc3997500d980bc30c9429b000d93dd6934bb456a00d9a0ec18a57f10200d955619b020072900d9b09b9056ff1fb00d95750b8d7e6f9400d99c9ecc4e06ad000d92ea2e84e83daf00d931afca71192c500d724d09b757553f00d32fcf732bf6c2a00cdd095e3c775f28⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨528,69765,0xd97f67b60cc180300d92a6dec795e22f00d95ec9e714bb87700d90b70aaaa8744f00d927efece758ed900d7a8077e2d6199400d7b4207427f922700d70f1d0c5afe5d500d5ca0d43e02c25c00d353aa978b98db200cf15dc1fb424ca100c925cf17dff4c03⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨401,77844,0xd55fd978847e4e300d5675a135280cb500d56c4779455cfc500d3393ef448c77ba00d35f95426667c8e00d3756d51095f97d3ccb4331d65b6ff9900cf0f7bb3ed4c3f800cf78a11cce4449f00db9bcc58c13091200d75960197b173b300db4d8ed56742ab000d710f123a7948d200d9e691b0f0d7d8700d56fa2db1b4d75300d92cfd93b3fe8d000d38349d5e3f8f1f00d5fab75250dc83100cfb8faca90bd66b00cd7bfcd1a406de700c51db2eb5ea32dd00d560c932af4985d00d56849cd7d4c03000d56d3733702834000d33a6585f423c1e00d360bbd411c40f100d37693e2b4bbde03ccb4fb18c2e599dd00cf115b5d737529100cf7a80c6546d33700db205eed5e1208d00d75a266405a4b5700d9d548c5656354700d711938bc5803ea00d9579f5dc1d311100d57092954618ace00d7abe7f4cf7fa0300d38470678f5538400d56b8cd31c892c100cfbada7416e650400cd04ee022e1aa7b00c520f5d1f5a6c79⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨632,83570,0xd304c9430ad154f00d30a4913e109e880000000000000000000cfb19a1211465f200cfe449e59c5df190000000000000000000c7dfe09459818cc00cb440ba7e41caac00d9704b030fde24500d52caebb5f2525200d9154828e1ca48e00d3b83a19f993a2b00d7749e8298fec3c00d30e184baf1e35100d5a89141754342b00d102edc9228f72700d34b8c13146939000cbeddb421104ec400c9a1c24b92eb10200c13bf3b052fc9bd0000000000000000000d3063c7617796ca00d30bbf0c84cf3390000000000000000000cfb4a32e221b73300cfe76a9f4e4ff390000000000000000000c7ef59a10cb597400cb47b5fa431ee6000d9032eebc83ae7000d52e1f1c4cc31c500d78838c5a0d95e100d3ba6cfe988863c00d7087ffe500634700d30f9027c34d1f400d52f2d34f4da69d00d10485a4270061a00d1dcfb82d375a6c00cbf1e0001e2553300c92cf55c882f29100c13db19a04c4d9a⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨673,87226,0xcf6350659e42860000000000000000000000000000000000000cd1edba2aafe21b000000000000000000000000000000000000c581a727428164e00d717e08a7daa06100d1c15f455321dd900d593009530ede1d00d139be8a3f9c3a000d500b4396c0c41100cf699b74fcc8d3700d3122181869fdd000cd3c1524e84386500cf822cce7cab22b00c7bdb239bde199200c5cd990131328b900bd1ae185a01bee1000000000000000000000000000000000000cf665f75e34977b000000000000000000000000000000000000cd21c9980c8c332000000000000000000000000000000000000c58cfc34f64b2a800d58b1c1466be9ec00d1c4c8061a26f6200d51dfd230de2fe300d13c39930d1851a00d36db7aa7fb56e900cf6cb1784660ffd00d189167c1417dd800cd3f1f58e22b03c00cf1756645d0745e00c7c3dcd27e9cac000c550665658e4d9a00bd1e2e58ed3e7f8⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨737,90103,0xd30e8587453309300cf323642cbcf49700d179d6f6c33d84900cd9ad19c6dd451700cfcba35bd4451f900cbbc5ef5daa40b200cdca22aebcfe75b00c957ad302bf530000cb1843388bbf46a00c33121d2612852d00c13b4bdd931536b00b78994ee5e53c76⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨618,93117,0xc7c5d80cb4ad2bd00c7d59187e1d7af200c7dfe55a07704e100c3fa10e8a93e87f00c52da18a8abbf7600c549524d7cd74233cbb771c64f1c50a600bf05a8fd7dba76100bf641dad476997d00cfe1df0fae9e1d300cb78bb83925766b00cf41d4fdc9d8be000c9e3432c52e87dc00cd6ff815b73db6700c7e6ee91b315c5800cb4cdd35f8915c200c55ae493989175100c74e5c5d3105e1a00bf9dec7557129cf00bd67e8d7b14590d00b3fa355f687192e00c7c9b665e46ce8d00c7d96fe111976c200c7e3c3b337300b100c50058b8c7245a300c530f1cefd410db00c54ca291ef5c5883cbb95d4648515fb500bf0abb7a8b612a600bf69302a55104c300cfded956632cdb600cb7b4a425882fa300cf41fde1f5b05a300c9e6a8f35b29f3100cd724f464092c5f00c7eacceae2d582900cb531ad48c4a68600c55e34d80b168b500c76035588aaca9300bfa2fef264b951500bd7562724f8545200b503bb35938ef0c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨572,95691,0xc3e52395a57eead00c3f5a20212527740000000000000000000c1140b659fd309f00c148bfb23b940750000000000000000000b91ba7235bed7ee00bb452680c99693b00cd1198a5c3817e200c7a6f933bb5356700cb63700ed0b150900c7076a83444da7700c98aaa4cdde71eb00c50091110bac33200c7612e4d90edcdf00c16bf95fa94a69f00c3873d57eb344f000bbe10c475b5de2000b9bc9df1576f24600b128a4419e079740000000000000000000c3f75c8d94c6ce900c503f8f06ccb6160000000000000000000c123482a00580b200c15840782570c65000000000000000003cb96e052007d99d500bb61f061957d7ca00cfdda86fe602e3400c7b3ccb268da82d00cf3645396ebc48700c70fbfeabc2f07e00cd588358c95458300c509c0cd97c5bb800cb344ce3459b15e00c17ba54d0ada99100c75585d45718d1500bbfecaeefe7be0b00bd841dff444accb00b15592391d9261b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1276,96938,0xc1081230ead9be9000000000000000000000000000000000000bd4a1d713bb8caf000000000000000000000000000000000000b5ba6b812fd7bf000c927f6c879588b800c3c70f49c2fe45e00c77c1c5ffc453dd00c318578980389a800c5a2ac3283858dd00c10f2b32cbb763d00c3780b995b9324600bd7dff4d659ec7f00bfaf10db0eb281200b7c6c921da299da00b5d90b9a7f5cd5a00ad19f6b6c9f56d3000000000000000000000000000000000000c11b19ca34b196b000000000000000000000000000000000000bd6bda0fe907323000000000000000000000000000000000000b72fbca0bfe543d00cd025ab44fad02f00c3e13f1c0458c9900cb4bcee4e9be91300c3298c717fc2ed200c96d7840b83efd200c1225c180cbe8fa00c748426006a819b00bda0b33120e065400c37849beb87c62000b9098ba6fd0421900b99ceed9055d91900ad8b730824e7062⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1460,97443,0xc9126d35eb63e0400c107394f342d8eb00c75e901fe0d538500bf44d738a30290000c57f309f8f26d3400bd3bcdbfc41f74d00c3524689ebc5ac400b9b65c84eb8fc5800bf6fa35d6f30a9700b3e0f888e58d41e00b585eee54bb53d400a966f9efe9bd50a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨856,119514,0xbb393a9194a497300bb45f607ac7c6af00bb4e52c03cf325700b71dd013f77608e00b7537b7f8f1b64300b7721008529ec883cada6fa3327cbf0500b10e4c85992e5c700b17042d518ba9d200c580d5c375c5f0f00bfbbc2381e55f7b00c390deba268471200bdb9c36df72a16700c161c5394c4924900bb540535b41099500bdf6e9bdc65832600b78577bd578150300b9b14e645e411a300b1ac36f798d52c800afba1e4e446396d00a5aa0977d3f7e23⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨286,116503,0xb740966d73f57d600b74cb02f1ae78e90000000000000000000b33aeaf03c2032c00b375a2158d1f0740000000000000000000ab176d07215cccd00ad4477701324b1800c16caed94965c0800bba0b59941b0d5c00bf85ad834b6580500b9aa5f730ebac4900bd63b9cf4f48d2600b75525408ab441c00bb0acd1c194a39500b39cdbd72d7d0a600b70243790b5ad6900ade5f2e004329d100abce60bd347491100a1cdd116be936c1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨316,114608,0xb359c480d60fd6f000000000000000000000000000000000000af77ea7b8935121000000000000000000000000000000000000a7a01279347c55e00bd6a3a3a576d4c400b79e038e47c60ba00bb8a1c047e645d700b5b056e654c217a00b970a966aa16b7a00b363a01342f9ab600b71c65f3386df3600afb2176c45854b700b31b9cb43878e4500a9bad38f8aa745200a7f0689650a3429009da2dd50816d7e8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,113741,0xb97796f5bcddd6300b3ab72305dbcfa800b79b5ab6c67b2d200b1c13146879e85000b582140ccbf509500af71138bddac38200b3258d0ecfd70ae00aba88e7735aa81d00af1137203938ef300a534769b6e5b1fa00a3cae2189631653009928cfc8c84cc10⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨313,114511,0xab555be029096ea00ab626b469f4464200ab6aff2021e47c400a731f4e187d9d8d00a76dfdd2995078300a79032d6004c2e83c9d6920e92d12e5200a1029f0e6071b2500a1621bba83fcdb000b58b26e236e04e900afbcb340e6348f500b3ac1c02fb500ca00adccabf202f6d6200b188c40a0b127d500ab70d724a73a7fa00af1cbe086682eb500a7a5e7b8f9ec97400a9d285a71ab37f600a19c8c1250633e8009f86e9745442410009582102e68f86e4⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨261,115582,0xa75daa8f917631a00a76a8ade64a8afe0000000000000000000a3468e78488e84c00a387220d5e5b67c00000000000000000009b08a5cd7dab0fc009d3a6f7c1974ee900b1971251c09b44d00abc4e58b60f677100afb562820969ec600a9d195bb1b8d67200ad8fbe51c1e094300a773889d474c40d00ab26e0f60b075fa00a3b24fa6c7685c600a70dc4ba1f0e1b9009dd6ec763b3ad38009bcd45cb74c0ebb0091bb19811db39c8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨286,115880,0xa3736deae44b0a90000000000000000000000000000000000009f7fc2a2a586e760000000000000000000000000000000000009794ce4f7ffa7a200ada25573ea5c2e900a7ce063403c03f900abc126beac20bd400a5db5dee5b6f70a00a99c6168c90477500a37e0da4e2b168500a7349ce9e14167d009fbebc63f7483a700a325639a94fe6490099b0d1cb4f2869f0097fa77afa5b4515008d99d1c54cd24fe⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨316,116043,0xa9b254244bc155c00a3dc2523c7f2e0900a7d18aeef46525500a1e9054afd92a9300a5a9df716cfcbb5009f8640dfa4a4b8400a339c2c1ba779c8009baf5127663368f009f19da8dff66b4c00952fceeb949d8830093d8eea2b3ba7ac008925f2ee135a78b⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨272,117122,0x9b6493603f42258009b72629d986a3b1009b7b7475bb2c5b8009736feee2a83546009773fc9a2202415009796bd0f2992bb33c8d7089be39fce6f009101f8e7f24f7a800916004aeef0bdcf00a5c3f0dc20a611b009fe9cffaee7e8dc00a3de5a09829b8be009def3ec844e468200a1abae53968df6c009b81a2511cc1c2b009f2d87968bb29410097acca6e925b42f0099e15649cf7fdf3009199934268d356d008f982d5614e707f00858925da5e7111d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨222,118113,0x976b93236e4b5b800977916b6cc189030000000000000000000934c7c262461be800938e1a6898da1cc00000000000000000008b1184047cb20a4008d3cec3a83b994300a1cbc38f195f06d009bed47b16a31711009fe3538adfeb1a60099efec7ee174db2009dafc3ccc1471c500978286e7dd3e1d3009b37596e6748fc50093b9fa335e3179400971705d6c1ced82008dd7a9ab4a6e2df008be745593ef34020081c7b6f78db66aa⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨249,118187,0x9381cf822947acb0000000000000000000000000000000000008f88011808cc26a00000000000000000000000000000000000087a45686dbabbb8009dd412d5439116c0097f365f60083c33009becc9ca97314870095f7c4ae31abbec0099bb94d3cf5f12000938ce8303e03c44009745bf366a0b057008fc80784d703e13009330cb4b9ac117d0089b73996940549b00890ce5d09e8e038007daa0e1bff8f8e9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118125,0x99e32cf5ba368db0095004878f0e321c0097fce3e132b9e58009302a6a892425af0095c99b93556afd1008f95f49534fc67f00934bec23afb3f8b008bbadf6c246ac61008f270d92475defc00853c37c4354df0b0083e7d56e0d1e3a500792fe8dc0157a4b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,118763,0x8b7934ec89c52f0008b86f599df32810008b90231fbb5ac2700874f586de01b37500878bbf8134cd76e0087ade519d0ebb20007db6505cc82b542008123c53d89b90b400817f0d4549a04c20095f18c5e62790ed00910750cd8e03e08009503c7da4f511dc008f06b58672997470091cb79b2df63e54008b96370d3591315008f4177d1bc0c4940087c35ac4dd4a4b8008b02f50f60cb8520081b8f25621f54b7007fa48dc32a393b20075a763524f8c702⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119085,0x877b0221003bc8b008788c4e3fc5f2d20000000000000000000835c9635fa18e8300839f526f319f84e000000000000000000079c5f8212f7634d007d4386bab6c50f40091ec68691edc67e008d03dfe1a55372f0091008169a3f51fb008b0302ac53f3b12008dc74f864fef9dc0087923faec140c0c008b46c8fc76d20c10083cb31ea6008f5f0087248b6881878ba007de27310efe2da4007b34dd33e0af8a1006b7bbce661833b6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,118772,0x838252e3bbf67c60000000000000000000000000000000000007f7f81cb7801ffc00000000000000000000000000000000000075d5a086f5a0ab4008de081786de77490087fb1b919577468008bf66bb0da977450085fbff0699240a90089c13c9b4a81adb00838d78159ae54450087469bdf4454900007fc0e36b74957b5008328ee4460dc8fc00797e0ea17090d0500714b99c972cef90006334ddfe4b8abea⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,118684,0x89d6e9ea704c1f90083f120235ad2f860087ebf43053e11100081f0efa145046630085b4ca12d53d54c007f7f16362fc7aef00833464e97efd933007b8a589cc810dd2007df5e28234bdcb40073119eb0dda9b5400674d7e69b96506e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,120064,0x7b31537df9f1f23007b4309d29d4eacf007b4d112ce82d77000759d0c4336df5b1007711b418f1b3ef1007732c6fa878e1a7006952189da288c56006d9d70d8e9af512006f1afea6306f6610085c5f5d4acd7540007fdcd806d7532130083d1e82ae002933007dd19792c276b8200818d72c630b9260007b53e68478ceb2a007f01609c15a74d3007747abf23f13ba500793c6c95324da86006f48166db169e5a0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,122273,0x770a6cc742b2fad0077191dec17c1b3a0000000000000000000715541aff1241360071d20608a992edf000000000000000000063fd5633048cf9a0069aa53c6710809000819f7bae3bcf592007bb0fa8c17cf5d9007fa1e1a6685a7c900799d312df15e846007d5b676dad9ef44007722d8c398f252c0079baa648914171900730f6da453421db00752a5ecadffa25a006b52504e4f704cd0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123944,0x71d555a87958b140000000000000000000000000000000000006d4aa6cafe4af7100000000000000000000000000000000000061069b26654b035007d6d207baf1938400777a3dab7a58fc2007b6a2bdbb0b36090075639e8ace8b06a007928846a2c591530071ea7c88856d2090075770aebdc6c892006db70e825ee9a6300710cc03bc0293da0065fdaa187b81f8c0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125192,0x7938166c0e87998007341de5e08c1ae700773218674f25ea800712abb24ac0e4e20073eccc8dd962b35006d913c530637d8100712e3d3ccc0365200693bf4979960d08006b9ac8a54eb2127005d39f083b25c0cc0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1512267446803734804416774045798288042113550471585196659364675

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
