import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R32K0N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,37,32⟩
def factors := Factors.ofNum 4982 8673 5574

private def p32 : Recipe := ⟨0,65537,0xd1547c8589f83be00d110639e07f9c9900d3547c8589f83be00d310639e07f9c9900d5547c8589f83be00d510639e07f9c9900d7547c8589f83be00d710639e07f9c9900d9547c8589f83be00d910639e07f9c9900db547c8589f83be00d9014856b0e6bd3⟩
private def g32 := p32.grid factors row 32 Table.last
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) (Suffix.last _ _) ck32

private def p31 : Recipe := ⟨321,65538,0xd792bd2587e9b6300d793f196657c35800d794bc29a269ee700d7c9a0ad237e84800d7d341cc1de034800d7d8be63c01cced00d72849c7be425e100d775f76da7a584800d7a02062e46b02e00db05e3e6d0815d700d5f9aa3f966e98a00db51c5629081bf900d74500f719b94f300dbaa7a7d054d75e00d795462cfc6787a00dd03261cf2c1c4f00d7dc39b18dc623b00dd1dec1ce6fb01e00d7b9edc4326569f00dba5ef4bd5dbb4200d1043c228001d3500d7932adfb01486200d7945f508da705700d79529e3ca94be700d7ca29533d8bb4c00d7d3ca7237ed64d00d7d94709da29ff200d728e878fe5df6f00d776961ee7c11d600d7a0bf1424869bc00d92ef3f72cee4bf00d5fa2a64b10387100d98704abe2ba62600d74555c666081a900d9ee2012724582300d795b3e7249257900db2c6cdeebcd33a00d7dcc257a7d353e00db498e9d15ccca500d7ba8c75728102b00d9c2a3969e9016b00d1092fb99a964da⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨451,65538,0xd79576e9793260000d797e8615aa2b590000000000000000000d73c55a9476bba300d7471cd023c47540000000000000000000d33ff20e8109b4c00d3e434f7c6077ae00dbd32af5988391000d7a784a4879607200dbe2a45694d92c200d7b148e7ea6c8df00dbd8e1e19d70cb100d79993cc8d8c2b700dba4fbd9024519300d74e0a41f46120400db21418e29c82a900d52d22b2d064e2500d529a6f966dd04000cd12f9fb4a630f20000000000000000000d7964590d8c878000d798b7ab1f856d20000000000000000000d73cc84204737b700d747922602d65e90000000000000000000d33df8fde29d7b200d3e26cc86c1cde400db11d808dfbdde000d7a8667261add6000db1b7aaf1d3ef7100d7b23067c954d0f00db1658176ad487800d79a6384f60b25200d9f11fa991b7f1800d74e8154bd646f000d955567f7b599c800d52c4d904018d9d00d34e8eeeefd512d00cba66937339bb66⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨273,71645,0xd5d5368a6bd467b000000000000000000000000000000000000d518e80de5698b2000000000000000000000000000000000000cfdb7c7c718345c00db990d8105468a300d761c83f7d3ac3000db6af1c35a50f1a00d7342ee7971de2400db282339b2f8ae900d5d8e470ddb62c000d9a51a3377331e200d524d26bdb713e100d7ad22ffb60c86e00d16890c9750284500d140367feff7b6400c790368d5e1dbc6000000000000000000000000000000000000d5d4fd8c037de9f000000000000000000000000000000000000d5172c5108285db000000000000000000000000000000000000cfc13f6c8ada4fb00d9e410f7b94206900d7628a21ba8dada00d9af04d89f5b52800d7349b504f6268b00d960d5c0e9db7df00d5d8ad3374d4ad200d7f824fee3a736900d5231a94e8fc97900d7017cdd3c5f75300d15b5e39ef3fa3300cf6ee18e96d363e00c757beb5ef03a6f⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨383,79042,0xd91385aa3047dec00d5812060b8e0c9300d7ba996baa171a300d52b88d76c146e500d73febdd414cee800d38b4c9a5f137e400d589e9e2447401600d1914ad1519836600d347d8d64d82fa500cd46ae57ba193fd00cb3ab6c2ca8175900c322a2fabbb5a91⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨449,84800,0xd102fcf3e06df9400d109fb6d54740dd00d10e935c05aaea200cd7774d698cfaf500cdb0339d42e4f1d00cdd088c5e9e0df648c57802dfee9dc2a00c9120a79f23368a00c9772ad7541fb3900d78ef7cf2fac1fc00d343d2c6e54bd8f00d726e040f484e8700d1cff96387859f800d5803560e92b41a00d111b483aabe8de00d39c9b7e69ef8c600cde50d2948d427500d11815455f9eedf00c9b50ebc5f40c3600c79fe149f47cde300bf3c21ef5a7c80b00d1032d267ce159a00d10a2b9ff0e76e500d10ec38ea21e4a900cd77d9369f9a8ea00cdb097fd49afd1200cdd0ed25f0abbe948c57b01dec131aec00c91284c5e7eb17f00c977a52349d762e00d5ddae2f5231f7000d344050348249e900d562ff5aff4812700d1d04370a412a8c00d3d0b4e2c7b348d00d111e4b64731ee600d1f76c9a0f36c4600cde571894f9f06a00cf5bb300326d12400c9b5890854f872a00c5fa3c6d1443df400bf3d74d7de7199e⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨553,88913,0xcd4c6e2b248ccd500cd55166b49d93b60000000000000000000c9de60e1947791a00cb112a88629a82a0000000000000000000c31a0f3bede978200c5532d9ff90a9b700d51f9114b45386400cfca1fa767b119c00d39511a735d979900cf380a500dec32e00d1f4f707318b1d200cd5b1a524d6508f00d102638c668428b00cb27c439169e66c00cd64851a8edb2eb00c5f8ef9c476099c00c3e267b74118a3300bb61c9985a8f0270000000000000000000cd4cd12aa2c911400cd557a881c6daa40000000000000000000c9decfa2f25e7b300cb1165ef1996b3f0000000000000000000c3196cf4425efa500c552d647279545000d359734cd767b3000cfcaaf1381bb5d400d1e96a6b2b62ae000cf386a43cb85c2100d12fe4fbae8f5e700cd5b7f318498dc900cf3bb914f36b6eb00cb28022d6c932d600cbb84517fa7da1e00c5f8af514aaed6800c32a436088ad7f600bb5e2d6fb9aa015⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨593,91206,0xc9a0c9bad5e0a50000000000000000000000000000000000000c7359be749d8ded000000000000000000000000000000000000bfc5eeeece792cd00d178cafb717c5ad00cd290eb14a8e45e00d102c6ad65c92c400cb8a4f584217e0200cf377f78a6a474600c9a976e4d1b854300cd38a67967bb66700c75a2bc84b6b96500c99e4070fc489aa00c1dd1e4af45b47a00c10d3924023d5f700b7525cf6a11f21e000000000000000000000000000000000000c9a13d3b1a50c5d000000000000000000000000000000000000c735a19a887b0e7000000000000000000000000000000000000bfc25e546c16eff00cfc57385bba7c8300cd29893847cd20000cf393d804bf112300cb8ae0f545e703900cd7a89761ed2bd100c9a9ec65b709cf200cb7e851f4f8c12100c75a3730437824c00c7fffa70640459000c1db3fb145ca7cc00bf4f1f9d9e8210200b7473be4ec64ba9⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨640,92792,0xcd19b4395f3eb6d00c96ea4a4e1bc20d00cb7de623b30899500c7dc1a7e20f05d100c9c0fc44c085d3900c5eeada91b7d0e300c7b124b7d7eac5500c36fbf3dac6350600c5052a86d583d4f00bd5b91763102cd500bb47ead2e77dab800b1dd801a3425fdf⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,94747,0xc1f1727ff06435a00c30179da8a7a0ee00c307396b0c9c00900bf17385fb52e3b700bf4b38d02c1a38b00bf68da0f39cef7048b5cf8775ef28bd600b92f3770e6a5c5d00b99acf0b5a3b33100cb1422189aac15d00c5ac989c2f2b91f00c96a8b7157d9d3600c50e03f897ca91300c797328b002028900c30b23fc3560f2a00c56c1a1b50f0c8400bf7ba762814369a00c175252ba864d2a00b9dca7f574eff5000b7c5f63b198083900af41be487a1e63e00c1fa1ad5c9932f900c305ce0577118bf00c30b8d95f9337d900bf1e85e72747c0900bf5286579e33bdc00bf702796abe87c248b70c6ae974520c000b93aec8f4dac29c00b9a68429c14197100cd45f3ff6b1401f00c5b29b2b756867100cbabf479dae370400c511e8a8774e34e00c9e0a9f97435f6000c30f782721f86fc00c7adcb111e9b39500bf82f4e9f35ceeb00c3b877d078d683400b9e85d13dbf659000bb0beecbf19531b00af5ae82e237d286⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨765,96413,0xbf0c6cc305c210200bf1583f75c8fe840000000000000000000bb38d1eb2f562f800bb71e4ee987b9c80000000000000000000b359c22850124f100b5809fa66c3a6ed00c7320dc22eb8fa800c1d795267f7fa7500c58b0885a103f9e00c123ec1b8e7a81d00c3b4decac2dba7900bf1bdaffd02e10800c1887471c7a382000bb9804706b5343f00bdbd867f56851c100b7199695b1cee8f00b50ebe1d6aa121700ab8002671c227ce0000000000000000000bf1689a0fb588d400bf1fba75a70d5630000000000000000000bb4a3aa65e4f08100bb83e38b537dca50000000000000000000b3c2c6efb0590cb00b5a5f82d954c9c400c969459da786fa500c1e5ae68acb20ab00c7d24e1f3d00e1d00c12d28240d9ccc700c701d85e7bf1d4800bf2622f39d3bd3400c3cf42f40ed851d00bbaa622916a1eb900c106f419b7f8a0100b72d5d57320dad600b73f970a594e13900abd9ae9e978f34c⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨874,97002,0xbb297e8d5c78dfe000000000000000000000000000000000000b77dee103a3b84f000000000000000000000000000000000000b1136d11e45324600c34a6e4a827a20400bdfbd48eacf178200c1a8a2b7b00fe9d00bd3958470d3572700bfd5a4fc04a830400bb3155a4656d73500bdaa7051f84e36a00b7b6d20ce39340b00b9f5150127ae15a00b31175f7bd7a73800b132f518c2508a400a77686e56778582000000000000000000000000000000000000bb3c116cb7c6db9000000000000000000000000000000000000b79f7b85d7aa9b6000000000000000000000000000000000000b16a24fcb7b4bcc00c5860c1093e488e00bf0a680a6f26f2500c3f53f933423c8e00bd49f0f663d300500c31530581e5fa4600bb441b7b558132800bff76075c24ad3200b7d9add866d86dc00bd27be5da68367300b3393706668e89300b36a56b129df72500a7f24b74e2ea5cc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1050,97121,0xc1a30b2699826c600bb24baea75b0e1b00c10cdf209dbc90600b96af4007305bf100bf28580a4f246c800b76411481ce51bb00bd0964a31633d4300b3f6dab698a45a800b9285e4359de74100af1b2c61fa9313600af5f8acf4949ff800a3c506ea7c1b93e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,112949,0xb5275dd57f0fa0a00b532b3e3e3e898000b53a25e0b24347e00b122fe66cdb292900b1579775a2be90400b1758faa73a4c6348a7e727f80a94aec00ab2c193c12b511a00ab96b7d83a2424000bf2bb505f83865800b96ec5eac85c20600bd4a7ff63eb2c7000b7834958936eb1600bb369244365567400b53f386a0c98b6e00b7d7c7aa7f16f7a00b188942c3f3e8e700b3b6819cf24d44c00abd7f85f83cfa7600ab04abd26d8f59500a1145d825b58669⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨305,111289,0xb13a5975480a34800b145811fd89b3040000000000000000000ad4bc1ca5d5806700ad862c3f79921880000000000000000000a55339f7e54e15c00a7730735766c22200bb2dbbca8710b2300b56e32323d53ebc00b951ecdbb55fe9c00b3896a76faf7f4300b745033649926ed00b14d4b45c24def500b501ce933a1f7cc00adad2b492138dac00b10ae26360918f900a911f2a9b3be2c700a720f8f3f4455f5009d374ec247d3454⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨329,110092,0xad5e885ea37cd9d000000000000000000000000000000000000a9970b70667f1cd000000000000000000000000000000000000a3035fded7041fc00b73b3032e1de18e00b17d816020ac08700b56570f075790cf00af9fe3abc98ab8400b35e23303e5ea2a00ad67ea9ce31fd5200b11c129519625f500a9d1dca0e5cd99800ad2d4fe178bd7cb00a5034cc8f8141d700a340fe7905817cc009925f6ad5509953⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,109600,0xb3549053202d6fd00ad99c46761a0ac400b18396bddea343e00abc01d706587a3400af7bbf81e14844500a9823a40d656dd000ad2f1c7992e830300a5d8612634211c600a92cbf0d2418ad6009f884542b5f37e3009f350b7e18d63430093d9e87f854b62f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,110494,0xa573001c906344000a580aae1b2700c700a589a4c612dad9a00a1656fbed6e33bf00a1a83be0f10567300a1ce4b4d213a1394899010f367fce2f3009b5384cc0cf2d19009bccf2e8cd6acd300af73ab89eca4c1d00a9b9d7ca73ef51d00ada1f94e9a4983400a7dbe8ad485e85d00ab903c0723072b500a58fc24fedab98400a931781c2ac66b700a1e67220bd9fb7300a50f631e714d73f009d0ba1ef36091da009b1e0f94612d2f700912df7e2fc64cfa⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨282,111546,0xa18a836bb5909c700a1984e7a56cadba00000000000000000009d8ed839021831a009dd80f321fa4dda000000000000000000095818e5c2f7dcf20097a8c9630c8a0c500ab8cf09ad2f891200a5d2512a19062c300a9babc60a82427100a3f28f5b5a0d2cc00a7a697ee2e3964e00a1a1eec236ef98100a54886af88ce525009f047bc148d169c00a14495cf68f0d68009938e5dbd5c3dc7009755b8fa8a5c118008d62882477b8073⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨300,111793,0x9db34070a3f5b6700000000000000000000000000000000000099e5291308c4afb000000000000000000000000000000000000932cfa72bcc592800a7a7baa528041d200a1edfb0daa0e1f900a5d87d9adad47b300a108710a1b47f6500a3c55c99d4a289c009dbef24c6a295a500a1658ef9d305953009b1701f8b4e497c009d6cf6e9e4c663000952b8b57c2704f100938369b3aecd4d6008956f1b95a75668⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,111924,0xa3c9ccc25ebd2ab009f08d19bca8d37e00a1fdbcb45003cc7009d1b154ccb13a78009fe7666c38f501a0099db41d185865da009d7a7f5c9946534009719a13a53605c600996d6072ccffecf008fcd1240cd77c5a008f7c8e1bf5454fe00851b4b497d7e288⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨277,112939,0x95c6fd3767cd7ce0095d7ce7d78b7bc90095e2da121c5f8210091ae3afee15db8e0091fde0fcdd1fd32009315a176aab594f48893cd46b8e3ed9f008b96d752321bc48008d12c8d4794b9b1009ff050900ce7f02009b1bd7134f6f8fe009f10f91a964f80600992ae7b5d84ff67009bfed86e05314500095ea607b842f39100997d0751f789e3b00932407a09cd6a5400954ce0a07a8ceb6008d3e75b6b6400c2008b6abdc2011651100817b35fb3ae3527⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,113837,0x91e538f5421c9240091f628e614d85d700000000000000000008de4ca084588afc008f1e34caf1640cf000000000000000000085e5d7ea5145a50008902f8ccf095df2009d07613356fde7100972a413c332051a009b1feee2916d58a0095388a2d47b16d900990d75c28cf8927009300fd86289c78f00959b7d5fe59f7c2008f3b778df4e749b009191aebe697f9bb008979d634fb6d0350087bc2ec33cd4e31007dc4c733035c952⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨253,113834,0x8f0d43648c661a90000000000000000000000000000000000008b29b6a04cd82fa000000000000000000000000000000000000837efaf3d906559009918651072389a400933bc33e3f7bb7f00973334c2985fdfe00914c41d0181074f009521eba158ee0ba008f14731d8ef6f0d0091c2d99600f649c008b557fd1730a87a008dc88bf0201363f008571897e05981630083fca98e2e9ab7a0079bd2efec0f98a9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113730,0x952f28fac2c7437008f5377d131a42eb00934c65073637211008d657cb78372470009139723848db89a008b2863db44ea893008de19424bcbaca500875d6088ac199e80089cfc76385da520008126b49c360d1a1007fe52741cf53e4000756184b2ea63560⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,114307,0x87196ca84afc5fb008723771f0da82e800872a2a850a5324b008309ccbb1c138b7008339735e6bda9270083546382cd3f8860079190b40bc9db30007be01dec246dae2007d4521431fc367100914124c07c1f389008b6644499eb0d40008f5c9ef1bf516550089745f78fc9fcdd008d42809710dce2800872e9a829e426510089dc4d50a52dde10083655166a644be800859d36badd6cfcb007d7b160cacd817f007b0269b6581c7ce006bd1a019971a80d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114905,0x831c737a780f89e008326a1f2ffeb58b00000000000000000007f11497e572c19e007f46076f29b027c000000000000000000073bd339dbd51c330077e498856c4b16d008d432f5c5a5be9e00876746ce32925aa008b5d35d7b6eaab5008573fa5902c69b0008942b98dc25483100832da499675cf390085e458c5c388976007f68b32680b1a130081c59674c70753e007980a3ae6b003200071793cf507822c800638914272f558be⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114970,0x7f2556228f31df40000000000000000000000000000000000007b2ae5ab77aa7060000000000000000000000000000000000006fb861283ec8d4f0089433c913cf35570083673b33cb8257000875d4097ededee90081741d625fe54e3008543239bae7bd3f007f2da474d42f5700081e55080a895f65007b5e769cbe30eba007dc1c54fd0fe4ff00751a0b3d0bb63900067947e8a2dac46100000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115360,0x8541bcd9f7e1b24007f650bf524a5a86008359a1027dddc68007d6eeffe92898a400813b1579e1b5494007b220585d70e351007dc597b0b3e0b4d00772c98f891e58cd00796c6b8ad79f150006bffcd1932b83e80000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117277,0x75c3f165606cfea0075dec2f63afaa300075edf24479e1967007121aec4c6513d800718819b219f93640071ba85c3dce7fa400633c3391d9cd600006782aab7ceb3d65006908ab16ca129ea008136f899f6b7280007b56a7bbd8765ba007f463f4f4adc55b0079558ddb55ebb5c007d1afcd94c1094e0075f84affaa5a95900796ea251f029e390071da6076234454b0073990cde9c37373006932d74e84241e30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120144,0x7179fbd78cdd93e00718ff57a0cddc5200000000000000000006bae7ab980750de006d343da91b191b400000000000000000005ddc5a485e2f75400638eb802da19269007d1910335a37f2f00773274acb68fac4007b1ee9fe8ce7d0e00752802deae92ceb0077df7aedc352c2a00719e81c410ab65700752bcb6062692ba006d6d7a823a13955006f65f35af8c6fe300653c67a747d512b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,122596,0x6d3a2e54f2c9919000000000000000000000000000000000000677dbe02014cd7400000000000000000000000000000000000059eb33326c4a9db0077dfb30acda86820073033258e9912e10075df2f898ca3218006fe8c51edbe891200738599660ca3406006d49a283aea01fa006fdb742e262266100690d9be3bdeb0d3006b2d54c25a01edd005fdca8befa251250000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,124635,0x7387848c0d2f134006da3ff26f8aa84b00717fe9f0e98c2c5006b839af4399f460006f2fc595521c93c0067f5dbdd81cd7cc006b636f69d92d0d400635a50cb595de960065b6cb792a957390057259bf18da7c600000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 2295224463186077779248898012775201101310796914586219025121481

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R32K0N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
