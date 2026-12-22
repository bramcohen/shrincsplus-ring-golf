import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K2N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,65,27⟩
def factors := Factors.ofNum 4268 5156 4429

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨49,65538,0xd5d2e47fd7cd5e600d5d3a2e34c397800000000000000000000d72e2664bacf22f00d730ba70bfc5dc10000000000000000000d750295604ca16800d763f92b819059800d90fefbbc7e112000d508427060ea4a200d96af9a8c5ec4ce00d560df2df66043d00d9e3fe6cb61613d00d5d42499296f9b200db41db28035e92400d7325d485563b0300dba447f8adc537d00d770192cada9e9b00dbc1a4f28ac01a000d3014920457ade60000000000000000000d7213159d82af3c00d721a92e30d17d60000000000000000000d776052ec7f2de100d779440ae9327090000000000000000000d79e9794b2987d100d7b787f32ee90ef00d5757684e6e2de100d54790ef3e0bb1500d5f2726ad71f6e000d5b54dc474850e600d74c2c9cb0f9e9900d721fad1c7ac30500d7b933bbb4c2efb00d77b5346c9485cd00d91e29f9f205b0000d7c6cb3ca8ac3ca00d91ea63ed9053da00d3157a841e128dd⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨62,65538,0xd735c958227c572000000000000000000000000000000000000d716396819abc27000000000000000000000000000000000000d5154a3dcc5775400db33022b22e920500d71a3e3631348f000db4de9bdc0d76ae00d73105c152c6e3000db5d53bd602ef6b00d736be2f3d8186b00db5375984ed13e500d71a87a4ec41fdf00db0cedd8509964400d54026bf3c2a40f00d735dce4144a65000cf738908314e253000000000000000000000000000000000000d77fb77475df347000000000000000000000000000000000000d7582e434b89677000000000000000000000000000000000000d553741b396d73c00d7aab0d6c8edf9d00d75ddf79ec0b06500d7d0b395d51a33900d77a06c8e5fa38f00d7e6e4c0eed884d00d780eba83ba27bb00d7da3ddcc85ab6a00d75d99bf5b9f03c00d77700a0a02dd8200d589682d28708ca00d39b508abe841db00cfbc7d48030b4ec⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,68868,0xd7c59c2e78cdab400d761931a949bf7a00d7a66b026463dd100d7438547ce83d5900d76f2cc8e0e9e0700d70a9b313ed004800d71e02dbd04437c00d57242f6a3559be00d55730ec4dcde5a00d3318571f66dcc300d10e77828dccb7b00cb8097d8c08def2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,75860,0xd50307f157a82e000d507bf83584c8e200d50ad89c57c719e00d30aad3b1a8c51200d324daf6b5eb58400d333c585081e28b00cbea19ce95b55c500cf28c757a8e94f400cf875ade432b42200db0e42d71990ccd00d5c976049ffe5c000d9c4143d45d5f9c00d576f4534d9c73800d95a674d3a93ca700d50cf4f15d55b6a00d7d09541472e85000d33d3ca3697e9f900d5cb64a04bbf46400cfc13c86041095300cfa43955dbcc32500c719971e9d682ef00d50147b7ee0a65200d505ff49eeaec5500d5091862ee2951100d3085c93b4de23100d3228a4f503d2a500d33174dda26ffac00cbd812307e319b500cf24457023085ef00cf82d8f6bd4a51f00d77dc165219cf8d00d5c6b4a3220865a00d7407eb1225244a00d574a9c04c9564800d5ec99d1ff70e5300d50b34b7f3b7edc00d54bd276655d96800d33aebfc03d071900d349413ab1bf40a00cfbcba9e7e2fa4f00cd197224898bd5700c70a4d78737abae⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨499,80841,0xd1bef118d836a1c00d1c6bb3af9ee7880000000000000000000cfaa4b6f0ff7f8700cfd1232b962ff3b0000000000000000000c98ccff0163b7ca00cb8fe75d1a712ef00d9144f8f5afab7f00d3c8ce3a6f4b7a800d7b0c58584d369100d35d7c31c39f92200d7338c34bfbca1500d1cc1e0b2e68c2000d57b9347b293ea400cfeabeb7c3060c300d3518e68315b6ac00cd19475923a046800cb8d332b8da822b00c35ee3843e070660000000000000000000d1b80cacf9b351200d1bfcc71a0bf72e0000000000000000000cfa15204c1516ff00cfc7fa3ddcd54040000000000000000000c96b614fe8f514800cb7dcca0f0ee17000d5880410046d7ea00d3c2f6f6e69fa6c00d5344bd530a680b00d358c8b91a33c1400d3b776c1d40fe1400d1c52832090a84800d31075b444992ca00cfe177a391d2cb300cfe6926a2e420b700cd0fcd3854328e000c914cf115f7c34a00c3211d04cf0ff58⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,84387,0xcf5b131bc18f8c5000000000000000000000000000000000000cd3ba6f92afd64a000000000000000000000000000000000000c758a7c6af0c62800d5e207ef5cdb92100d1880f295ad0d1900d568d943b1824d000d11dd259e3da8a100d3e4ed59f1984da00cf60247fd5256b900d3167a76023cbbb00cd54707508f37cf00cfba57fb46fb9aa00c930b36dd7b7dae00c7ee67671a5c96f00bf6ea40ea199b03000000000000000000000000000000000000cf5156bfe5124ee000000000000000000000000000000000000cd2f59fdfb6bdf4000000000000000000000000000000000000c72f73a7026bff200d356f2682325c0b00d17f86fb5de02f500d301f03c815cf3c00d1170cc33669c7600d15bc6d1433cbdc00cf56582ec3104df00cf91a5cbc5a151900cd47d7fb396bd8200cd40e2253e9b66200c919bd83f96f20800c55acbc926d392f00bf24367579c23c0⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨427,87457,0xd10b46b79d0053c00cf225e1c3dde27400cf8327b8750bc0000cd94345f91d459600cdeff735553a4ec00cbcf440f5ef224600cd0a68fe11109d400c98af49603e3d7000c977f49f1cffd9c00c3ea8ecd6bbfece00c193753420305c200b9f220d9d1e030f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨291,90532,0xc90c381b64429ff00c9146a6e36b300100c919cc8ca52c82c00c559bc63f0ac31600c59195c5d5588a000c5b16839e988a7f80bd95e6e3c4d837900bfd44f8d156263900c136154c6624be900cff94c34d8d18ac00cb8f7ccdce8834b00cf5cbb30da7f44d00cb09f44626b58bf00cda2863ad4e0f7500c91d7773da9070d00cb9851cfc9bc8eb00c5c599ac6730e2b00c7e7892676e251f00c1648d39659d2cf00bfbb7d70ab5cb7900b774337e09b14bd00c90ce22a940b27e00c915147d667b88100c91a769bd4f50ac00c55af5070ce0ecc00c592ce68f18d45800c5b2a0dd05bd63680bd9d35299657a8a00bfd6ba58eaf5d3400c1374ab250ee76600cf442b064e856bf00cb90531821edc4b00cdc233e9026742300cb0a84d7d79579100cd0f899585682d300c91e21830a58f8d00cb0b9d49561623700c5c6d24f83659e200c746e399cdea8c000c165c29f5066e4d00bf265bda58a576400b777d63a1881e22⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,92856,0xc545b7a1cc37c2f00c54f0bf8a9fe22f0000000000000000000c1b67e4db92fb3200c1f7777e031aa090000000000000000000bb6493993e0002b00bd48174f6ed7bca00cd413c03e471f5300c7f6b5cf817f0a700cbb0904601fd8dd00c74643843db996b00c9fb2b8f8f1854600c5558a45b69652f00c7ed6ea81eaf02900c3115f25e54ae5000c540b78bb0cb9ce00bdc9e62720c2a4500bd420ef8083f74200b5037894cfef20a0000000000000000000c54e0c2b05d392800c5576470a31518c0000000000000000000c1c53daa26b273d00c30327f5724fa780000000000000000000bb780d08fcf567e00bd57f3ac48392d800cf6acce7e56134000c9010051d768bee00cde888f110ff7cd00c74da71ce01212100cd1e65c9413e2d200c55de56b93af01400cb16a3cccfd3b3f00c318d350296417200c76a374ba40bf5a00bdd9fcd700a989000bf6bbb27e050aa100b3ff056ddaceaaf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨806,93728,0xc193cb6b74d6964000000000000000000000000000000000000bf27d21e5173e98000000000000000000000000000000000000b9315b49762dce300c98855df3a6e0be00c531cce004c6fcc00c906333557bb6e900c38a73fcdbec18d00c73282c924e26c700c19ca1de9f5514400c52c49b122b008100bf4a4c60ecf37f400c18f32a808c013b00b9fbfc089ae6f6e00b990420657c3daf00b11018194e4a649000000000000000000000000000000000000c1a94fbd9792c36000000000000000000000000000000000000bf3cd3cab92edb7000000000000000000000000000000000000b9600c5b536404000cbbb19fbbcdd89400c53f7bc1719ad3900cb2820959eb58f400c39ce37819bd92000c95a2bf56bc838a00c1b24959b82643e00c75324ba2e4d0f300bf5fb71501dd29400c3c2da1606e1ee300bb19b5deb0c8b1c00bbc40c9169df12900b1633111323a3ab⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨896,93961,0xc90be61cdd55de900c18c1b294284f3e00c76525eb9831b5c00c1000566c11022100c59fad5e3da491300bf0cff991c474e000c39202d16af689400bba9f34620dd21000c100183e1c73f4700b73210c268243b500b7e83eed650e04400ad81dbad8988e7c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨533,99196,0xbb5d71ac0d44cfd00bb683689239a74d00bb6f492a352813300b7ba68d0b13684f00b7fbce63ce4ca7400b91088c15ee033a80b1407305592f11f00b3405c56c4375e600b3a3157f0dcc5c900c3c3141d03c63a600bf34e3cd6a41aa600c31cbcd50fc1fdc00bd7840bb7fa4a3800c139d297c2f4d0400bb741abc01dabd400bf1f2efbfcecaa400b91c5b58ed1d88800bb5ad0566c70a4900b3df80e1032ea6100b37848e9c78f2a200ab1e451685a5c12⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨322,100117,0xb7bbccbfb1476a700b7c7fd29d7b3a1e0000000000000000000b529c6283a3791100b5515207283bcea0000000000000000000adf6f5d8691703a00afc352a0eedcb2700c11eff00efbc26a00bb828a62889d66900bf67aecf58f7fda00b9d4358597191d300bd8c52ee83a53f500b7d0794051e67d500bb719fd6778885000b56b9d0d02b0ef100b7dfdd75155c60600b1378ce6d7e18a600aff3bb3c05c0f5700a762b40dbdf10a3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨376,100224,0xb521daecd707240000000000000000000000000000000000000b1a0fdc469f0b1f000000000000000000000000000000000000abac598b86aeaa100bd6d8f9ad2fd21300b7e8525f7bb610900bbca65563c8e09b00b72852944166caf00b9fb505b91cad7e00b527c5af16ad5f000b7dc6e7d34a15ac00b1cc8843e8a800900b5357a7d81d9f9900ad5e9decfcff9c600ad370cd579835f700a390da2b86de623⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100525,0xb9d838900a4cb1300b5382ba9f83a50000b926de0e83f330700b3790a238fe44b300b743b73c15d336100b173d0a9e41968800b529864fb28f06200af14017361a552700b16c6b8ca294afe00a962abd5f4b836400a965716471e47e7009f97af582941e4e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨315,101747,0xada9e1c31ebedc400adb709f8e2831bf00adbfae1dbfc750500ab02632e526819900ab296a95650e83900ab3fa78c6936eb780a354c7133b1066500a56001bb182381e00a5cdcc39884a3d000b7315bce2a7637300b18d60792dbd13300b577ad30744499800afd7a2e3c69378e00b3930582a0480d900adc5913c2f814f700b1653ce9acf8a5100ab4dc419911424000ad9ac50442010f600a7087ed1038e70000a5a7ca30bf35710009d2e97e44845052⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨290,102738,0xab0b31fa22e7cc700ab12a10cf6b96b40000000000000000000a7582ad29a5356300a786eae3eb06f1f0000000000000000000a11c5b84a588dc600a1f6dd28fd8481d00b37fcb64107840300adedb028d1a986e00b1d469d60d808fd00ad22f5f20f6099c00aff562ac86b5a7800ab17cdce647cbfe00adc44bff1e667b800a7a603914d90e6200ab19be5b462906800a35a8c2759a612300a3232c64c5ddbde00998b42cedb76bd7⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨351,102893,0xa759affc3104ae9000000000000000000000000000000000000a3e0f03156053370000000000000000000000000000000000009de9bec0da9f25e00afe35b8d302bbea00ab3483be7ae1ad200af270b3887d5a1000a96c4c14e570d6b00ad3d53f5346d87a00a760d9a1e52deb700ab21159c8f8043400a50a017797e512000a76bf30ee84824a009f8af13fa364f81009f6e417a517a81f0095c7d4d9215d2c6⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103101,0xad34c609c3f637600a78683eeac5995800ab77ee9a27b5ea200a5cbaee6bd5708400a9921595eec7a8d00a3b96333bfce31600a7681e302ea6e6800a13f594c2c1173200a3af58b65d9a9aa009b982185f3ab6c9009baa480f4cb63dd0091b422a1e02fda9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103820,0x9ffe613a26b298e00a106aa9889b0e1800a10ba7e432b89e4009d3704cf2aa38e5009d6292ff9b82aa5009d7b326e4c6bd0b0095910ea1ed396060097b3ad5d6b293ae009914bed1b05e23700a986254b8a11ec100a3ec0d29527ad9f00a7d6894d744567400a31e3a4f63f90e000a5ef9c74e66049c00a10ef5c1ab0b0a500a3b05a39947f964009d8aabd4e6519f7009feeda8a7b1679000993a1b5392692c20097d92e73eb1ba00008f46176a9ae7902⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104099,0x9d424acb5860cc2009d4ae4dbf5dbdf0000000000000000000099a3a4f2ce833010099d90b47f04dd670000000000000000000935724e619b6ebe00953b8d08df52fce00a5e0312c077835700a12e7827ff8d0c500a5216c567741d06009f604830d88142f00a332db1533e6bc7009d50ca3032ab4a500a1130a7fe09d4870099fbff44d73efc0009d57833c01a5e8a0095a775dc69c07eb00954b55a53b563f6008bb554541ea7ed3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103549,0x9993affc42a1f220000000000000000000000000000000000009717230f3d3de010000000000000000000000000000000000008fe6af30bd8582400a32147b33e629c6009d6ca5d7b5b9f1e00a15e7c0e4f5c6c7009bab6ed894e5dfa009f769f3e8b6c7c700999beb2b7398a6e009d5349d6fe3087a009734aad103d20b70099a71621c72ff830091b9be08b8886d5009121d0fd4444c0d0083bfd2598fbbcba⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103460,0x9f5318e5f52e0800099ab1b11e065da0009d9a389c3bf48c70097f3356b101a089009bb298f78a0d0b80095d8d7f807e018200997e474b868c5cc009349b3c53547c020095aec9d9916bcc6008d303d9a2fae02a00893d5ed1e19a5fe007d348337b2deb7c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,104765,0x91c9503596032d50091df2cede58a7050091eb8dcf6eaebb1008dbeb501b5c09b0008f178542e8d9848008f332c318b85ef400838d754f9b3dad10087d11720c34ef3800893d5af72f7cb15009b84ce2fe839c810095e720d6bbaae6a0099cd8fe2b5e0d86009515f31324dbb4a0097d687568c8813e0091f3fd0581ab9f30095804c39262a257008f44a45264d6a4a00916c2bcfb5c54cf00896f7e9b61530a200811f80c360aff8400000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,106749,0x8ddb52b46b37de4008def8e9f16ab457000000000000000000089d3259a811216c008b21f8024105ca800000000000000000007f2b61e50de27610083df962d8b1fe1a0097a4f1fa53f77e3009305a0954dc07fc0095e9a318a0a09e5009123f016c9eab0a0093e74bcf979d098008dfcff558fd7bdf009188f6ea2f5d8f2008b44c3e8b1a7314008d8d6b73c8b045900857b6419a7080920000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108048,0x89ef945c448914200000000000000000000000000000000000087066c67b719b600000000000000000000000000000000000007b34b6ba3c027a50093b59d930f6903d008f0e98cea6250210091f6f7b75a660c2008d2a3a0c5b009c9008fee63eee4be99e008b00094d612773e008d8b145c9cfcee400873b9d116b14ea400898f0151fe0817300811eaadb055debe0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109094,0x8fbb0746e99986f008b10d1f55c95d0c008df73f8fb89206a00892888042e287bc008be4b0d22d8497a0085edac53d57a2a50089725e88d95fbf200830ddc07b1cf243008546a07d5c43cf40077710f6b9c6b39e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8689990481404244936551065780298540578274919554748210330240193842

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K2N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
