import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,30,27⟩
def factors := Factors.ofNum 5432 10352 6137

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨649,65538,0xd5bec27b35700b000d5bf80dea9dc24a0000000000000000000d7202946226c10100d722bd522762c930000000000000000000d73b1f526979cae00d74eef27e6400de00d90461ad27da81f00d3fa3603787470400d95b8ae2e6284d600d551f5e75dec69000d9cf2c104f9555300d5c00294871247c00db336abde95bdaf00d7246029bd009d500db8eac56592e2b500d75b0f2912599e000db9b1a8aaedc0fa00cfa6bfd877317af0000000000000000000d9183d1536b5d0300d918b5608d851d50000000000000000000d96951f7be7f89000d96c940ceec55000000000000000000000d98a50c5a30c6c900d9a359e7ea38f6500d766fadb34e01f800d73db79162f544d00d7df1afb2fd8e9300d7a81fcfe68714b00d93f1c6125d7d9900d9190755360a12000d9a702288dd749200d96ea5545c5641800db1061527117c5c00d9b2ac59657343f00db0532389810da300d1c03ddc4792361⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨812,65538,0xd713cc6fd16dc62000000000000000000000000000000000000d5df8e07c08357d000000000000000000000000000000000000d386440871579aa00db16d2db17a8bad00d70023200ebd89400db2da9ad8d8781100d713233f2490a5a00db3861d3bd742f200d714b7207f55f7600db28ef791409b6d00d5e7cf69ebc301d00d9b79132ec3308d00d3d805bb758cb9600d3be1f9f18c917f00cb6f333acab6b67000000000000000000000000000000000000d959f89910ff89f000000000000000000000000000000000000d92c88287ed23eb000000000000000000000000000000000000d5e5a0a9ed990d800d9851b7a17684cd00d941869deb5237d00d9a59b33f75b52c00d95949f2e3ab74500d9b55b37e27be2a00d95b212b54c274200d9a0ea90dd8eddb00d931bf7845a5b8500d9344ec6773acc200d7267877d2b516f00d327f7d42c2552e00cdbe5ca83e976e9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨536,69790,0xd982fbe91980d3700d92d3779f0881c400d961e4fa39336d000d90dc908a2d178900d92a5063a0b375000d7ab49898b7ddd500d7b6f4a7503899300d7108d692761d8e00d5cb4449ba03a1f00d35288dc4c2d7e400cf0b3552d5feedb00c919020c7abb216⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨415,77899,0xd560e55651044b700d56874b2dad2b3900d56d6bc9e92b0ea00d338c47983306ea00d35f4ede58dbfac00d375449aecb3dae3acb3aa1b9e7efa3600cf0cf09a80e8d7d00cf75bc5325bb10400db9e609536f973100d75b73fd86d952000db4f59b09481b4400d7124e4d7f1aadc00d9e880dfc586f7900d570cdc61bbc63c00d92d7ac1c5272ff00d38333f528cd11300d5f906f9e3f7ad200cfb5df1d0d5aca800cd6d7139debeb4000c514103875a354700d561e04d0e97a0100d5696fa9986608200d56e66c0a6be63400d339f86af8ba55f00d36082cfce65e2100d376788c623dc253acb47a1f9ff6ffd500cf0ee390df8203300cf77af4984543bb00db2657b224d820d00d75c4383175759f00d9de96f504f554e00d712f859b345f8b00d95df56deb5b07d00d571c8bcd94fb8700d7b2cd6f5c190c800d38467e69e56f8a00d56fa729a909b5c00cfb7d2136bf3f5f00cbfd40d4eb911e500c5175377a324232⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨647,83649,0xd304560e7f5a80800d309dbc8cc3daf00000000000000000000cfaee6b6fed0b1b00cfe1af78123e4b30000000000000000000c7d178913f4ea0f00cb3f6aa1789c1c200d97120640e44db900d52d419c98ae34d00d91597db49d058200d3b87fe4df4b11d00d7746a6c692811500d30daf27595361c00d5a74b77a2a24c500d101a96f75d990000d3492a6e0ca2ddf00cbe85a4d34e5e0400c9936ffc2c8444d00c1305cacad899d50000000000000000000d305daae79cc7e300d30b634fa06e2400000000000000000000cfb21742073b4b800cfe4f8b338691a30000000000000000000c7e1f8407cb91b400cb4351cdf28e47500d90780fb9da091000d52ec27c2394de400d78e50d8cd713f300d3bacc6d84933bf00d70c2af9083d40e00d30f38a846e34f900d532a3dd3b3196c00d10355e24b6180000d1e0760fe4a510d00cbec9f88c1bd74f00c92677e3b73019c00c1327f4b1a7caad⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨688,87316,0xcf612e59af3a171000000000000000000000000000000000000cd1bf33c8316b62000000000000000000000000000000000000c5751216d5c678c00d71750eeb6b807000d1c04b24be5223c00d591b6603ee36d700d138922e422912000d3fee5d9568b3ea00cf6779f19dde7d600d31023c7c8bd03c00cd39241b99121de00cf7dca0ad86429000c7b59120416908a00c5bbfead89f264a00bd0ea3f4490148c000000000000000000000000000000000000cf64649e13f3c97000000000000000000000000000000000000cd1f0c7c0279b86000000000000000000000000000000000000c58156371424e9b00d58ffcfd9aa84a400d1c3db072d5e5bc00d5212de8c41e2a600d13b2ad9a9b514800d3712d61d2b94f900cf6ab77c858e81900d18bdf9c9c5c24f00cd3c5afd01ae60e00cf182ff99b24d4800c7bc3a367abad0d00c54801135106a6f00bd126df2fe53414⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨754,90197,0xd310b56eb54871800cf305bda7ab693f00d17c70b9dc0f7cf00cd97cd2758de9ae00cfcdfe5116b56c900cbb825a3bbda98600cdcb46522d9c1a500c9530a6a5bf8e6300cb177508da1c7ea00c3277849ccfa3fc00c1314064808b16a00b773650dcbec8df⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨635,93217,0xc7bf3377e1616e900c7cec6af8e06dd000c7d901604bccc4700c3ef2ed9ee0c18700c52788b203e3a4200c542d9d6470550400bb65d667f3a1a9500bdf8704b564f32c00bf57af224dd7f0b00cfdd2d3e7a5ec2e00cb74e6d7db10e2800cf3e498f9b824c400c9dda378ba02dd900cd6b304958d87a700c7dff978ee3314a00cb476f0b0402cc800c5542f6f1748c6300c7460291d8b45ea00bf8fa94d033c2d500bd54dbc77cbc62600b3dc8c9c885f06e00c7c30063e8d856e00c7d2939b957dc5500c7dcce4c5343acc00c3f5acc5cb15b2600c52ac7a7f26871200c54618cc358a1d23abb838c94aaf01e900bf011dd9b9b28e300bf5c94d65c62e5700cfdf0fcd1fac34100cb776a993f82c2900cf41bb06fe4874f00c9e0faaab65996000cd71488c7edf70c00c7e3c664f5a9fcf00cb511087a370a6b00c5576e6505cd93100c75b3c129c0d20f00bf948f0111c722100bd6569ec67f62ec00b3e90a354caabc5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨583,95814,0xc3db549ae7757b000c3eb9d1b0ba73870000000000000000000c10c21a0ce8576300c13ff64d1134f040000000000000000000b90cf76c2f87a4f00bb37f843040e44600cd0db56391f8efa00c7a0be8910a5c0f00cb5dd795377df5400c7031080d9207ec00c9837eb76c7a73b00c3f6f7da401088300c7595f9fa96584900c1629bec480ea4700c37b665e58e899a00bbceb68506545ec00b9a2c8b581309c200b1162cd5fb938aa0000000000000000000c3ed050cf69d8c700c3fd640cc8d41a90000000000000000000c11add8b0de33e700c14ef4d5a79890e000000000000000003ab95c5c1055366d800bb5383b40d4351600cfdbad691bf28ac00c7ad382dd7d8f3100cf3480dbd5af53200c70b2ac8f78bb3400cd55b4fe3fe8fbb00c5046710029e93000cb3090130ba145900c171c4baf106e2e00c74e9185b2e71d700bbeb2e4ba59125c00bd714c7e0eac9dd00b13f7aa7eae77d7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1290,97088,0xc10132e224e2ced000000000000000000000000000000000000bd3ee084504c942000000000000000000000000000000000000b5a2331a9eb9b1200c9223f83fe4ecf100c3bdfc33d4a016600c7741446dce2bfa00c31228bed9ce95800c598a91c2cc4f9200c1082d667ea13f000c36d7a60f89763b00bd71bac46060a2f00bf9fd372271820d00b7b2b47bda49ba900b5bbb666b919a3e00ad06bb20ef2dd43000000000000000000000000000000000000c1138a91b0965b7000000000000000000000000000000000000bd5f39df1b57df7000000000000000000000000000000000000b71fbd4eaaa9d4500cbffe7054b03fe200c3d7534e898e5b000cb481ce17d48f4900c322ca20ad0717900c9685f20987ab2a00c11aad3a333de7c00c7424aab033780300bd9303d718ff0bc00c36eb0b5e9f987000b7fb1dfed2883c000b987481915ba5c500ad6fb59a637e227⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1484,97612,0xc90e502b2c5335b00c10034b69e33ad000c7589ad331bf62500bf3b6d8b8e540af00c57788e4deb909800bd316384191d77100c34a0cda82928a200b9a4ce7ccd71d2300bf6404029dd650000b3c603181ae1eea00b56f132b31af25a00a94a5a073227ff6⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨872,120421,0xbb32fae0077f33f00bb3f95198a58b5900bb47dbfde9539e800b71407a89e9377600b7485b3606d415300b7662bd064529a13aad8a7c4aaec82f100afff83621b3a4a800b15cf2ceb9e079400c583eab97f58bb600bfbb9974d3b9e7300c390e74f7be670200bdb5edbbf89e94b00c15e840d261d1df00bb4d7f942d9553400bdecd3393e031de00b7791730b09b62000b9a20a5091431a600b195fb8f9e9923900af9a9557fbff99c00a586aa4fcd15b7d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,117294,0xb7379f341a411e700b7438749ab9bdc30000000000000000000b32db17708f94cf00b366ba71cb7956c0000000000000000000ab03b27f2e16cae00ad319a313cc7a6300c16bf798c1ff63d00bb9c7247d731e0000bf8225d1c0be31300b9a2d25f746789400bd5d85be7c01e0c00b74bd9f53a46beb00bb0389641ca5dfa00b38cd6a16a13e1700b5ef95acd79e26f00adcaf5ff50a0c9700abab9586acbc02e00a1a67b4b319b20f⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨312,115331,0xb34da3d300910d2000000000000000000000000000000000000af6607697cf54ed000000000000000000000000000000000000a781a2eb1a5edfa00bd662a99078f01300b7961c500eeaccc00bb831c8689a8b0100b5a51c5172d507500b96748deb1b25d100b3574780d8b5bbb00b712a3bc2c636ab00af9e5348f5f4cfd00b30e9e9a645823b00a99f98389fa94a500a7c96a114c825d2009d7d5271cbee61a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨344,114415,0xb97043a0603937100b39fe2bea420f1400b790d5644143e5f00b1b22f1c37759a400b57578ce84e2cff00af61c35aabe09b800b3198c6fe69f5fb00ab925d2c18b295200af0310da73c1eca00a51d582c37acdee00a3a4c42f04ebf56009908fccbe6bb146⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,115153,0xab44e025397c46900ab5164d3542a2b100ab599d91569944f00a71fb400113f96a00a75899925da59aa00a77904d5ed7c01e3a9d49f481227c584009fdd36ef1da7b7b00a146f00bd0bff5500b5808895a7eab4500afad89d8cce184900b39e288fd5e1ac500adba31806821af700b17950aaba9d01700ab5f3783b6da51e00af0f335d8e5510400a78d97403d5b5ff00a9b64f35ff8878b00a17cff21fdb6096009f632a784918c5700955cefb3523cb00⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨251,116200,0xa74aa289d7d595100a756ec5860dc69d0000000000000000000a330e826fe3aaec00a36ded33053bcd1000000000000000000099e2a69679e7ebe009d2158f5a55413c00b1893e5f014ffbe00abb269fc20aff4100afa427babad239a00a9bbebee4d9077600ad7d6bffab5886300a75f813b75a2af500ab170dc2763b29900a396bb9025e037e00a5f858664698164009db1fcfc6d79349009ba3849fa8ef10c00918f889843ca0b8⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨279,116477,0xa35d01fae95e8b60000000000000000000000000000000000009f64714b20b6e1c000000000000000000000000000000000000977016739f652a400ad9130d75beddd900a7b8171f1400ea900abac6876fe0992300a5c23040dd4a18c00a986c936a674bf500a3671929bbfb17d00a7222c9b64d8f6c009f9fc360065569d00a310f435ec130b600998d1cecd16daad0097c9f5b98cfddd7008d6eaa4b1593598⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116619,0xa99d81a35ced6d900a3c259a9a3f715a00a7b8e740d46d0d800a1cbf58b33072d900a590d2c6a48270b009f6c66ec008e09700a3251d7f88aa215009b8eb509c93185f009f04b3b72b079f20095131d141edfceb0093983bb87ca11910087f6542596d30fc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,117409,0x9b4e80d4ec6da13009b5ad92262e2715009b63162950e31bc009728228a1d8c12900975e838e9bba80700977d41655de48f3008d7320722c28593008ff695062a491e500914ab4ffc597ed300a5a729917618912009fcb90960334a7f00a3beab65c41e5de009dcf320d8ab543f00a18e798f0ab8f1f009b688ad33e6b046009f181ac077193420097909335038e33f0099bf3a6b5665a1000917d13846030fea008f5614a1d13708d00855bd99811270b6⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117866,0x9754234bc484217009760660a2ba7c830000000000000000000933d1506911c69c009378b8e83d38def00000000000000000008b06989dda74de4008d394d2803c375b00a1a51be6adb7c5e009bc89200872b609009fbba9a94e4efc30099cbfeaa3cf45a1009d8dd1269e7b723009768d8e9203427d009b2003e82b5ceae00939ff18dd3b91a300970444014ef4338008dc31ab238ee552008ba260d7238e80000819e7f323a61048⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117364,0x936143d4720ecac0000000000000000000000000000000000008f69692eb1579710000000000000000000000000000000000008748fc72ce80b38009d9f9cbe931def80097c2bcfebeb0ef9009bb8173869793e80095c946122b1c0ee00998edd74e18c1ee00936b3b447040df5009726c3805270db4008fa41b7c3fd2d64009315211cf14991500898fca8d8168956008724d334ffdbce500775b851935c3282⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116963,0x99986bde75dfe0e0093bb09e5ba047790097b16e4ea19de9f0091c24c99259d6f80095884ba614eae9b008f6323161be2f1f00931cf4f36084311008b7ef79c80b17d2008dee60a614b569b008388e5888bb619a007d216a3b36b8a62006f099a84bd5d415⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117854,0x8b24fb958c14966008b356717f631f7c008b3eb3225ff3e120085b5e007fa673c100871c2dbb6d481c900873c4c4ce3510d20079ea686c8a0bfad007f297345b10b74c007f96f9651116b0200958e1612a52a1a6008fae678df7c928e0093a113477160da5008daddce63ef00af00916dda01d02bce5008b4508d880809ce008df0325ea0e587e00875096ec3d7d01500895cf17296b2ba6007fd7b95a618286700731817be44d16c800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119409,0x870c80ca324a03a00871a61e48ce80660000000000000000000818d11ebaf06ca3008304a79c544cf29000000000000000000075716561f72b2a4007b32b8b02dbf64d00917524fd8e83406008b91272c2e572f1008f817c702f9414c00898a7a607430ee2008d4cc7e1632712d008723943a32a0bf80089c287f6004bfe000832aeeec5ce851900855da263bf6acea007be6873f6576aca0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,120382,0x81f54041b35b9ae0000000000000000000000000000000000007d9aaa0d58e92a1000000000000000000000000000000000000717ce8de47fda9d008d54a89564b31a100876cef92ab4b78a008b5d3db861e42bc0085641eb4e81bc3100892b87e490c0aac008304ea5d21462e80085965d26f8e692f007f04d15eeef715000814a92b6dc701cc00776eadae1b621110000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,121067,0x893240e4f5da8fd00834743ee5f864b2008737d8feec94de800813ccdfd1398941008508477bb36c2df007dc6df306a91a6200815c5b9af06307900799602f4791b047007d04c94f005597c006dc75e65382a8e80000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 88121021069811119977943033548947031453246183989713595772000542

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
