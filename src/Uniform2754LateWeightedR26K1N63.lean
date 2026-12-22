import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,63,26⟩
def factors := Factors.ofNum 4272 5185 4438

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨51,65538,0xd5d26cd5d5aa135000000000000000000000000000000000000d72fdffbd9f2589000000000000000000000000000000000000d762a60f829cb8c00d90f401847b495700d5079849daa4b6500d96a0e50b0869e600d55ffaf5e4614be00d9e2bee77dfaddf00d5d2ee8bb2e036700db40fa68bc5cf4400d73182d36f902cb00dba2ec88d3c593100d76ec610aeb648e00dbbf1368e303bb400d1ee5da311ae6dc000000000000000000000000000000000000d722acc4e295170000000000000000000000000000000000000d77a82654917e57000000000000000000000000000000000000d7b8987396dcd1700d5769daa65c87b100d548bccd255cc8e00d5f3fb1df1c4f5600d5b6dcab49c7c6800d74d2e47ff7a7d100d722fede064043000d7ba78a52fe07d800d77c94984fecffc00d91ed61eea0c4a600d7c7f1b712bfed800d91e7cf8e8c4af400d30baf967d5673e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨147,65538,0xd79fa403bbde78d00d757056b38daf5000d7c4522b540f8c400d7725b7752a17b900d7d956a73e72b4a00d7788920cc4b71300d7cc05726539c5600d754d23ad11964f00d7693d8a80c5f6e00d5786e9191ec62d00d372dc1dd2941cc00cf86a14a19dbe47⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,68980,0xd5efe20fc8f3f4b00d5f68b8c4e128f200d5faeba9aa7044c00d52da751768b5eb00d545c02e398715600d5537b1d3a6177300cf720b59034f69300d18fb82a093582c00d3021f8f179c79700db87551f562266100d7568953907f06e00db69ee3b205b08d00d7380743cddfa0f00db376d59340ea0f00d5fde6ca15b56f000d9dc139931cf20900d55c3190a3c71c100d914c4abb75dcee00d325c7f475dabb000d3781f89f08f25c00c987f37b96118fa00d5ecb95be925fee00d5f362d86e4499500d5f7c2f5caa24ef00d52b41df18f853e00d5435abbdbf40a800d55115aadcce6c500cf66df4a737f7bf00d18a2222c14d8c200d1fea916e750fc600d91425dd003b9c300d7548d64015ad9c00d90027b975aa94100d736316500130ca00d7ba084f2c6581300d5fabe1635e779300d75326ec5081d0d00d559cc1e463411400d58ab8b8c65dea700d322fcf0d1e6bf900cfefb641fc7ce5f00c96ff39d5a867a4⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨620,76157,0xd3ed596350352dd00d3f45a82526146a0000000000000000000d304faa0d2afd9200d3191bb0da65b7d0000000000000000000cd0d1e2e50de55900cf07efcb143adc600db009ac3f18ce2c00d5b1c4e2472f29200d9ab9f9d7b8739d00d562215ed9ffe6900d9464a8bfbcfa5c00d3f92e6e82ef4ec00d7b383ab5c7c6b000d32652adfb04dfb00d5a78720498649700cf6f5977458db6400cf06c34137bd5d100c5d3656e3fa39c00000000000000000000d3e62523f12522200d3ed1ce932c4c610000000000000000000d1ffc7a24573a3700d313ec4a15bbf3c0000000000000000000cbf06441feb477300cdf93b0fbc2b55400d76c988614ea6ff00d5ac6fb32f06c9f00d730f315d91f3bb00d55d8fd94cf321000d5d2b76fa38c95e00d3f1ea768a69f3000d538d20f31cc44500d32113ac9469e1a00d3310dffc1dd08a00cf63806ab1654a600cb6d2e841fc59c700c579174c59e494f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨490,81353,0xd19bfea35bc3f51000000000000000000000000000000000000cf8ca6dcabd74aa000000000000000000000000000000000000c9c392d0970e99e00d9020cf3c0e34ad00d3a9b9b19af7a3c00d79129d4484d06500d342d33bfb792a300d719475f503628e00d1a145b09522be900d551e40a60aeb6000cfa8615f8f90f1d00d3193b727bd498000cb8d204f1074f6f00cb3ea6dcac939cb00c1d484576d52a61000000000000000000000000000000000000d190e7bde542c8c000000000000000000000000000000000000cf7de7b164c42d6000000000000000000000000000000000000c98effaf92dde5b00d5704f52f7c1b7c00d3a0ca477badb5800d51f9101317bb6c00d33b748d41d997300d3949c8a301ca2c00d1961e6884bff6100d1e8b40a44c067300cf994e457d14de000cf98e149c02e9eb00cb6fe56cb9a231000c7bf4a3a9dd915800c1764aa7dc330d7⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨429,85575,0xd3375a1d94c64e300d154215f76ccc3100d1cd05bf871694900cfe49ad2ea3d1d200d12ebb11a83023000cf1da98b491c0f700cf4da25ad28b64100cbf63006b43c3dc00cbe233ab7aa5e8f00c73db055e0ff68f00c3fcd5a7e07405300bd3b3477527fe38⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨295,89388,0xcb516fd19b7490200cb5b8b95c67240e00cb622f27eb722dd00c7b899a0fc93ea600c7ff9cd0c3dab4e00c9140988b4d30bf7cbffc9c172ff912e00c32b81a006bc5c000c38dd963225788500d332aaaaee23b1f00cde7664cca546b500d1acc99d6a0f2cd00cd48e87c865833300d1050aad8d1c17b00cb66b50febd27f700cf024dfba85384300c920e005961bcfe00cb37e83e89cfb2500c3ca0929c77d88200c3156711543827200b9ce1d0031a48fe00cb5244bc87e638d00cb5c6080b2e3e9a00cb630412d7e3d6900c7ba27366e73c9300c90095331add49c00c914d0536dc2fb47cc10309c10fc155a00c32d1099ba1973800c38f685cd5b49fe00d18a5b625d00d1900cde86acb934d6e100d115601b846a4eb00cd499abfb33f1a000cf5377a431a36df00cb6789fad84428200cd5353a1b039ff600c921a6d04f0bbf300c9a334e24328ce700c3cb98237ada9fb00c170f7c7d6673c800b9d2b8bb877ba9a⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨405,92199,0xc79c65e3368402400c7a80eb5f8c789e0000000000000000000c5171390ca4ade100c5406c5df920ae70000000000000000000bdb18bd3f33c9b600bf9f3694ccfa5e700cf8f1c9092d9f5000cb3933d2108094d00cf0e9d14f18917b00c999870587c162100cd3fb0afcc8c92000c7b02b96d5deec900cb391f155c7290800c55bf6392695ba400c798cfbcf9080b600c12350bc66afe9300bf85c26bf533bde00b736835254b8af50000000000000000000c79e2704ba28f4e00c7a9d4c3f46144c0000000000000000000c5184435d3ada5100c541acf2f184ce00000000000000000000bdae28f135c935600bfa02fee5d81f3200cf012e038369a8d00cb3a84096652f6500cd5ee8fae293ae300c99b3b19c10e15100cba0649a9d221cc00c7b1f4ff912a10900c99b099f115098100c55d40eb19bf11200c70fbbc9c6c136500c123f3041e9998800bf051b0266df7c900b72460f8ca3421e⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨464,93391,0xc3ffa87dc507859000000000000000000000000000000000000c176ea8c7faf1c8000000000000000000000000000000000000bb7413a3bc75bef00cbecee92ff4459b00c780c9925a6fe0600cb4a93e74bffd3400c5f2179943e8a5c00c983c0316ba999c00c50564bf59e6f9400c77cb4002c99ba700c1a2cc7628b798300c3f95d5d1357a5600bd3e6af94074b4600bbe4680af7209a600b364ba78852d41e000000000000000000000000000000000000c506584e1e759b8000000000000000000000000000000000000c1822a4a530815f000000000000000000000000000000000000bb8738066e1472000cf173ad4fce1b3f00c789e781b72955800cd7685e0a3522d300c5fde05214b4f1500cbb74bd5fd817d500c50bed52ab488fa00c9af4fcdd2878a000c1ae2724ba2d18300c71e45c72d68f2100bd49558083d581c00bf12667fd62553e00b35bc779e8541d5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨966,93827,0xcb52f0c58c4b61700c3e7129bc10d46500c9c45dd546f144500c33a167582569a300c9076153dde2fd600c147e8cfc97805600c5fcd310da7c4c300bdfe577551b32b200c34228c2802bc3c00b95705e660142a400bb34555b883a87c00afa473ae975881b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨592,99497,0xbda16c6f40bc11700bdae96832d863cf00bdb73be2158936f00bb011b76b41a4a600bb285b851a6315000bb3eb8c3eac0a4000b362a970a92fed000b56786653f357a300b5d645d8eda916200c711e3179e4e15500c177aed0a63123000c5584e9612ab5cf00bfc729fd7daf55f00c37874e0b83e14f00bdbd1fd679a9fc700c1537fa20a159cc00bb4ce9ccfb7efb600bd8cfd39c4dc12700b70d069600554f900b59b571dd20acf000ad39e1957c03d04⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨318,100617,0xbb035327c7049f300bb0aa98c764564f0000000000000000000b7535f78654f21b00b7822b0e916187c0000000000000000000b11613090d7e7df00b1f76e194cdb5e500c356e47d65816ef00bdcd81f8dfa24d400c1ab1738cbf551e00bd157acb3d0673500bfd20cc8f741acf00bb0fc58162e600800bdac62be783754b00b7a14d1eb7ce9d700bb0fb0f112eb8d800b35c1438b5e9b1d00b3131fbda04cf3700a97e673c30687e8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨373,100772,0xb74c911c55ae974000000000000000000000000000000000000b3d5bc52c067466000000000000000000000000000000000000add691a6827bbb400bfabe1c2d69dd2f00bb1d90ac446eb0100bf0a94435bc4b0700b958155858c47e700bd2463793c365d200b7539135ee0651200bb0f6007386ab7400b5044c729c8438100b75af203982196300af84a043404aded00af50562df6425c900a5ae5fa8aa63e8e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨448,100999,0xbd0f1a87b47e9f000b7664ccbb6168da00bb50c8c415bf1f700b5ae33ef1e34f6c00b96f17b3fffe4a300b3a47408d0c012900b74e5c2ae8a50d000b13434d55f3166600b3948b90b4804be00ab83e5bc706489400ab8050795c30dff00a1b0d499f435ad1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,102116,0xafdb722a19f3abf00afea52faba474e900aff4188007e577c00ad1d4a5bae938d700ad48df6d22e193d00ad61b4925113dd77ca57173b93ed8e6100a77ef47ca53d52800a7f7080adf72f5b00b95914c88e7958700b3c128de3c2fb4400b7a6d288dc0022700b30953e569d79e600b5c30b08ad7c92a00affac0c4f96098100b38cd5a98c2420d00ad717696848364500afc2e793d0041b100a9204274023583600a7c7af641735f91009f42178200e8bd6⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨283,103010,0xad27579468f184000ad2fad67c6b58e40000000000000000000a978cacd278355c00a9acbc9a959149e0000000000000000000a33344ab4357e1f00a5104d999fc176300b5abf9726e27ee400b1137b7fb08d1b300b50460cdb7c97d800af439979347172c00b3158026d42237800ad357b0f703b1b900aff1c7b04f9c7b000a9cf4bcd9b7209300ad3350bd2f2bbf700a57823570cf057d00a53793a4f806af7009ba37ed077f4dfd⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨344,103089,0xa97ae9cff51677f000000000000000000000000000000000000a705a7787474f1f000000000000000000000000000000000000a1072c82333637400b30a791cec34ac200ad549aae148605a00b14496d9d84f5cd00ab91279ae1bbf5600af5bf3ac8b8648a00a982e0a5cd5bf8800ad3b94b8997c6b900a721e2a0d67e1b000a98aa31584d6a1100a1aa06d87e30b4300a184dd7645d3a780097e0ea908bda461⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103234,0xaf5124ad00b179800a9ab209be143b7e00ad99d52cc0f33cc00a7f5d9876a93f0c00abb540cc1807aa200a5e03e0e82982a800a98639129bd89c900a35989d0e9b5a6c00a5d0a144570a548009db4d1a61f6f485009dc1ac445097cfa0093ca1b045105ab1⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103910,0xa313995433b419500a31bbbcc10da08800a32129881f5d242009f4e0f81cc00033009f7d301d217e16f009f97d47c3dc1b710097a893318a9d10f0099cff708f8cffd9009b2707a779a73e300aba685c33944aef00a70af1e724cb96e00a9fd011d74d20b300a5361fd3d07932b00a90b852caae28a000a324c1db857838e00a5d14568c6f73b0009fa892c1d90bde500a308a9de38aee34009b4f047632765210099f09c4d43e0e69009155ca368d79381⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104160,0x9f4af048f956f73009f54406e52ff3a700000000000000000009ba1d8f48fe2718009bdb70432752b7300000000000000000009507ca318bc426500971da91f548a92500a7f4c7f2418efc200a33b8f19dcbb2f500a72ce5adf383d9100a16e23c7d9a1b3200a53d194a0866ea6009f5aa2d5781b59e00a31951ff4fbb8d1009d0091e9e63a5ae009f565c6ed661789009790f191ed707fe0095c13b67dea9b3a008950d98b8a8c8c4⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103981,0x9b85bdd1d852a9700000000000000000000000000000000000099004f9ac3bf54e0000000000000000000000000000000000009123e625d2b38a500a51f1db160ee9b9009f69ade2dd0c14500a359b8e21b6f6e6009da4cca6cd8b4f500a16d3d66b9c0053009b8e62fd83ada77009f43e03dad9824000991f53a1b1351ce009b7dfdf8dbf4c2b00935c89dd2527d5d008de1b46d08920450081cfd84c4ff80dd⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104361,0xa14796d86cc5e33009b9c016fbb20e1c009f879dc8a4ca5050099daabccb952bf9009d96489512b0d350097b49eb66cb5720009b57a294bc7523d00951bee5b0033a1000975f6a08991db16008d57447cb442a4e0085adc2ae22e74eb00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106319,0x9387ef968b2029600939c1f8dcaf183a0093a78dac426b500008f4dcb06e51473b008fae88428782d20008fde28a5fd2c8ab0083a827db3d9126200890356df60af35b0089630755aa0a23d009d68656e35f371c0097c1bec2b3f35a0009ba3df93d4ce7850095f5b68393f288b00999e5e453c0f11c0093af577894e00da00973e5ca4bb4e3fe008ffc3f364b56a470091fb01ad78d25b300899b997c64601ca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109014,0x8f7634b0cad5a2d008f88190981af97600000000000000000008b369dc40685dea008b937e16be0500700000000000000000007f3f7df6d11193600850b6c31941820e0099702bdebf58a880093c6962dbaf40930097a1405342eea530091ebb2651ab012100958dce19d0944da008f93f8041c5eecc00932a2f34d2c5ff1008bccbc4100ed0c4008f02159f40447c80085a86db8d5301b30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110911,0x8b66a55a267903d00000000000000000000000000000000000087468738934302e0000000000000000000000000000000000007b4973417bd6d8a009563ddaba058128008fb425094dc400900938c6311b11a864008dcf4039e8ab96500917321786eaa41c008b7468ff2e7f71b008f138c4a36a3c8500879a36c6defeac40089eddc0cc5455ed00813fb29700c76600000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112182,0x914c902ca85fdea008b95937c12b5fd8008f6dc3d3939e1e10089a8a6e371caa47008d5010ac552805b00874bff04e3318b10089e177b8e76abde0083455c9bcdaa990008588609d56cffec007789d9a4e3049520000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 53429143050287537612202143175765944112349207715195585545295847883

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
