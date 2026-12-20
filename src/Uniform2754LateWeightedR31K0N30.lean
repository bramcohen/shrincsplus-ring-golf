import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K0N30

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,30,31⟩
def factors := Factors.ofNum 5432 10352 6137

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d5451ee98c8b94100d5451ee98c8b94100d5451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d7451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d9451ee98c8b94100d19666a3efae79200d1451ee98c8b94100d39666a3efae79200d3451ee98c8b94100d59666a3efae79200d5451ee98c8b94100d79666a3efae79200d7451ee98c8b94100d99666a3efae79200d9451ee98c8b94100db9666a3efae79200d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨649,65538,0xd5bec27b22a736700d5bf80de97135010000000000000000000d7202946156f70800d722bd521a6629a0000000000000000000d73b1f52578aa5500d74eef27d450e8500d90461ad1e8d13a00d3fa360364deb4800d95b8ae2d93d6a300d551f5e7505b5db00d9cf2c103da591800d5c00294744973300db336abddcec3b300d7246029b003fdb00db8eac5647f613100d75b0f29006a78700db9b1a8a970ceb100cfa6bfd6eb679ff0000000000000000000d9183d152ad76bf00d918b56081a6b910000000000000000000d96951f7ae164d600d96c940cde5c1450000000000000000000d98a50c58c62b8a00d9a359e7d38f42600d766fadb280c44b00d73db791569569700d7df1afb1e09f2800d7a81fcfd5624b000d93f1c61197adbb00d91907552a2badd00d9a702287cb27f600d96ea5544bed05e00db106152653961800d9b2ac594ec990000db05323887a79e900d1c03dda536ca1c⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨812,65538,0xd713cc6f959e90b000000000000000000000000000000000000d5df8e0742346e1000000000000000000000000000000000000d3864407875b12400db16d2dae76bc1700d700231fdf74fe900db2da9ad563c24300d713233eeeaab4c00db3861d37f4a6b500d714b720437d49700db28ef78d0b144600d5e7cf696d1f86c00d9b791326539ec200d3d805ba882eb8200d3be1f9bd5b6c2900cb6f333434540b2000000000000000000000000000000000000d959f898c5915b7000000000000000000000000000000000000d92c88282f31ca1000000000000000000000000000000000000d5e5a0a8c6c6f9b00d9851b79d42be8300d941869dafac4bc00d9a59b33aa3dc3800d95949f29faf0f800d9b55b378bb176200d95b212b09484e000d9a0ea907f58a1100d931bf77f5cfd4f00d9344ec61896e6200d72678773d2936e00d327f7d1e94a3cd00cdbe5c9ffc1606a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨536,69790,0xd982fbe7bf4e08100d92d3778ee6724300d961e4f8e6fbe9100d90dc907aa3f3a800d92a5062673256e00d7ab4987cb488f400d7b6f4a53a87bfe00d7108d67bd314a000d5cb4446baff42500d35288d8cc1508b00cf0b35488ca075500c91901f6443e1c6⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨415,77899,0xd560e5519d3fac300d56874ae1f1ff5400d56d6bc52842fd100d338c47367de50d00d35f4ed80a5299900d375449480fbdb43acb3aa1b2ad0b58800cf0cf08fb99409a00cf75bc474901b8b00db9e60913c3585800d75b73f9fad3a9800db4f59ad18d8f5c00d7124e4a740beda00d9e880da13ce3c300d570cdc15747ef600d92d7abd93d062400d38333eeaa907b600d5f906efe60f52d00cfb5df1086dd2f900cd6d710a652038100c5140fff6ca8b1200d561e0482a5341400d5696fa4ac338a500d56e66bbb55692200d339f864a162af300d36082c943d6f7f00d3767885ba8039b3acb47a1f29c59bc500cf0ee385b4a61de00cf77af3d4413cce00db2657af5368daa00d75c437f6380eb700d9de96f01206b4600d712f85687801ec00d95df569dbc825e00d571c8b7e45b84700d7b2cd69581eacb00d38467dfe414d9c00d56fa7226f3c8dd00cfb7d20681ef43d00cbfd40bf6840db300c517533dbb9e9f5⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨647,83649,0xd3045605d9e4eeb00d309dbc01759bcf0000000000000000000cfaee6a25a3be7500cfe1af62ce2a44c0000000000000000000c7d1782f24b022600cb3f6a7ff52671a00d971205b409c9a600d52d4194fdb32ba00d91597d41907c3100d3b87fd8b773b8100d7746a61849f82d00d30daf1e99db12600d5a74b68dc9deb700d101a964a04446d00d3492a5e1c5a9a100cbe85a28704dcca00c9936f81242565f00c1305c2a37bf0fe0000000000000000000d305daa563a6a5400d30b63467a4a5c30000000000000000000cfb2172c7201b3a00cfe4f89cfee06990000000000000000000c7e1f7dae42dfd800cb4351ab386e33e00d90780f55aa800500d52ec27419bddaa00d78e50ce896b0f700d3bacc60b3789c300d70c2af13a3fadf00d30f389f15c95ca00d532a3d295df55f00d10355d6f98b08a00d1e075f8bfff05a00cbec9f62b3b7eee00c92677c8507d43e00c1327ec7bae7d79⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨688,87316,0xcf612e37eead186000000000000000000000000000000000000cd1bf31610ea549000000000000000000000000000000000000c5751142377bf7600d71750db847d4be00d1c04b03f34ad7500d591b6424fec50a00d138921551a71fd00d3fee5ae574244f00cf6779cfb450d0300d31023ac6983f8100cd3923f4673852e00cf7dc9d4595c8a900c7b590a72ebcd5700c5bbfd300812ae900bd0ea27a872a021000000000000000000000000000000000000cf64647a5ab1cbd000000000000000000000000000000000000cd1f0c5390f109c000000000000000000000000000000000000c5815559c7e54c000d58ffce234f1f8500d1c3dae43e0f3a400d5212dd351d9e0100d13b2abf2a4421a00d3712d42e156d3d00cf6ab758a14c4e600d18bdf74eff7f6600cd3c5ad3c89f0ee00cf182fd1acf630f00c7bc39b88494f3400c54800d2324b1af00bd126c73035ff74⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨754,90197,0xd310b53d64876d600cf305b9c65470ec00d17c706ef2b3e0300cd97cccc2f0b63900cfcdfde8e75ecaf00cbb8252d8f3f44e00cdcb45d294043a900c95309ea75d6dee00cb1774912deef9b00c32776f07a3660d00c1313fa6be4047e00b7736411b83f79b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨635,93217,0xc7bf3241f5f397800c7cec5757413c6e00c7d9002372c358d00c3ef2c9959918ad00c527877fa3b573500c542d89998c358500bb65d5562a5afd500bdf86b88e553c3300bf57ac562fa686f00cfdd2c656fee5c000cb74e623b0b84c600cf3e48f038e54c600c9dda277bb74f6100cd6b2f75532a7fa00c7dff83a362773a00cb476e176ebd10400c5542e2bdeff52b00c74600f97a59fe000bf8fa63f790134900bd54dad0a2e150a00b3dc7e61c6cc86200c7c2ff13a8e2f8b00c7d29247270328100c7dcccf525b2ba200c3f5aa574a6012a00c52ac65e9c1cb7500c5461778912a9c43abb838b606feab5d00bf011b52ba2672700bf5c91e4772317a00cfdf0ef42e2ee0700cb7769d3ec5072400cf41ba66ef0cfbe00c9e0f992cbc688800cd7147b6812ed2200c7e3c50be916d4c00cb510f8fb41a17b00c5576d0ad76696a00c75b3a6cae7188500bf948bcdc07dc5500bd6568eb7ca309400b3e8fba0315674d⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨583,95814,0xc3db51adbbd114400c3eb9a251ce6a810000000000000000000c10c1eebcfc92be00c13ff374e53114f0000000000000000000b90cf588fc459a500bb37f20c127ad0400cd0db44d0c6820500c7a0bcbfe41c8a900cb5dd605c9f4c0200c7030f42d8a2ef900c9837cb269e119900c3f6f4de472b0bf00c7595d5d4bb83d600c16298fd1fef12500c37b629f355c14900bbceaf62a0b84d400b9a2c2aeefee90400b1161b35395e58c0000000000000000000c3ed013dd90029100c3fd60344c3abf10000000000000000000c11ada1295428a600c14ef1382a6ff4e000000000000000003ab95c598c2831ffc00bb537bf2fc89f2300cfdbab7de361a5100c7ad35c900a0cd600cf347f7b9ad794900c70b2925708948000cd55b33654de40200c50465208a2656300cb308e150585b8100c171c1054cb887700c74e8e37e54df3000bbeb259801ba79c00bd71472dc4149fb00b13f769363b28c8⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1291,97088,0xc1012f9f9c548ec000000000000000000000000000000000000bd3eda526d81cd5000000000000000000000000000000000000b5a22063e36d46000c9223d0ab6ba53100c3bdf82c7df7fa000c77410c54468c7d00c31225f958d472200c598a49ee96488700c1082a1c51c008400c36d7562d44d0d000bd71b455fafd9bc00bf9fcb24128a0be00b7b2a500829fe2f00b5bb8e1478d64ea00ad069a259e5aa06000000000000000000000000000000000000c11385e9762eb65000000000000000000000000000000000000bd5f311cd98ee45000000000000000000000000000000000000b71fafea1d4cf2800cbffe2a865459db00c3d74d6a6493a7d00cb4819c9f51366300c322c61ffae053100c9685b2b225067300c11aa8886de826b00c7424643e6b6f2200bd92facd107c4b400c36ea9630f593c000b7fb090941507ce00b987248a8d8efbd00ad6f86574ab4fd6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1486,97613,0xc90e4b75b009a1c00c1002e021e6b01900c758942e9d13c4000bf3b6471054fc5400c577806ed78c6ea00bd3158dcf2c449500c34a0381f5ca7f200b9a4ba0bdb134db00bf63f4e7dcfda5500b3c5d904cfdbdbf00b56ed1b18f11cec00a949ec9ad352a4a⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨873,120425,0xbb32eb844f70fc300bb3f854d47ce07d00bb47cbe7bce1b4000b713f126912062e00b748422944c8c3d00b7661150deeda033aad8a199d794d3ec00afff346d96259ff00b15cc2b184cfea800c583e9e91292d3600bfbb8eb6684cd6e00c390e2a6a4e5cb700bdb5deaef6da2c900c15e7bc9706784500bb4d6f4ba5c5b8500bdecbf1186d74c500b778fbc5e555b4600b9a1eac0dc2733a00b195c6294b472cb00af9a1cc8b73a15300a586135c4742a91⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨283,117301,0xb7378842be6ee0500b7436fd275353860000000000000000000b32d8cc1e153c0100b366923c9fbe7b60000000000000000000ab034ecc678508600ad31577dc24fc7400c16bf7815fb9d4300bb9c654f41f40d900bf821f77bf0ef1d00b9a2be07af6087900bd5d7922ba4360f00b74bc220efc8d1e00bb03793e2beb10700b38cac1bd107a7700b5ef607ca36241a00adcaa21c27d8bd700abaadeff71a1a4800a1a596492f3b0dd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨314,115341,0xb34d7cc1bcef672000000000000000000000000000000000000af65c57728a9cba000000000000000000000000000000000000a780d30a44421e900bd662549fa7a30b00b79605a6ed010fe00bb830da708fbeed00b5a4fa4d6253ef100b96730b6f89b95800b3571fdde03628e00b71286e50c2d07800af9e0cf546199be00b30e70c3934bc8600a99f13df14eef0a00a7c8223293f65ef009d7bd2c50fff20a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨347,114429,0xb9703263e36c32900b39fb6aa49f85a600b790b4613df8f7400b1b1f0a07c6f1e300b5754946fe88a2600af617c9a328290e00b31956fbe4e490400ab91e326f187f3d00af02bf72069a7b600a51c7887d46a6f400a3a2b2e13418f4c009906fa116c9d600⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨310,115174,0xab44604d22569cf00ab50e27a4f2dd5d00ab5919935ffb4fd00a71ef3d0be7a78800a757c821ea3902000a7782990a86429f3a9d46dcb157a414b009fdaaf485306f6300a14566fd89a291200b58058f5907ee2600afad2e9670a606100b39ddd1eaf2001000adb9b7695164ffe00b178edf50e3856100ab5eb266f6f544f00af0ecaf96d6c76100a78cb5bde2fd74600a9b520182440d0900a17b4bb52976487009f5f6833b2b9c3d009557b63411502eb⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨255,116237,0xa749e1c9185777200a75627ae49d5af20000000000000000000a32fbf6fe85560a00a36ca9910ba8754000000000000000000099ddae36b7ab11b009d1f5eb4895afbb00b188ff02db7d27900abb1e5afe79afc200afa3bc101a3b09e00a9bb3691456869500ad7cd9f959fa64800a75eb9dc6d9aec300ab166ed288eddb500a3956637948e37f00a5f67ded0b3e1c9009daf7793b98f7af009b9e84c089d9fbd00918a1cf85b74544⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨279,116530,0xa35c037406ccbc20000000000000000000000000000000000009f62e22886eaaa3000000000000000000000000000000000000976cd942b8d39af00ad90dd9584c5ca700a7b76dea9cf521600ababd8d3b05d61f00a5c14499a3c1d1000a98606114399aff00a366160ba72fb2200a721598e2c9c26f009f9e11d1d48f60900a30fc575ca7c60d00998a6e11912f4260097c63e63d2a5e12008d6beb288292d28⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨303,116681,0xa99d26fba08eaf900a3c1a89709b39b900a7b849c8576396000a1cafc5427491f200a590006f4d4b156009f6b5c42362ffa200a324443248c9d3b009b8d21e0f337546009f03a71200b993e009511c6600659a080093a83433fb1c749008901c2085cc2bc7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨249,117738,0x9b49f681744725c009b56d2203d7f35e009b5f43f7cd3ecbb00971cc6c5ed9da7d009754eef5d0088b5009774ee50c1a608c3a8d4baeabadb0328008fd18819491564600913d83c87875c8300a5aaed2da4d4963009fcb91c965c1e1000a3c165ba47d0bfc009dcdf47bb01dc6f00a18f2a164d086f3009b6504d1049caa7009f172e254a8a1f90097893c4179f53710099b862bccdbfeaf00917161c0af8f5bd008f6e0f7701dfe9800856112cd2e1ad15⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨199,118683,0x974ebe73f8aa9c000975b478b212e32e0000000000000000000932f151eea91d8100936b5fc4a916ffb000000000000000003a89ee395a9b94073008d1e64c8492399900a1af46b7837d2c2009bcbeb1d838555d009fc31ad340f4b1c0099cbebe2e6f9883009d90964072e2b82009764090053d570d009b1ed2d2741f245009393b0e8aa3e39e0095fd0dc3d047a8b008da9e4743470027008bb8667e9f28c3e00819ae8be1d36ecf⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨227,118700,0x9361afa1a7da2e40000000000000000000000000000000000008f6475a1d7cc7cc000000000000000000000000000000000000877c65d859304da009db42515d83fc690097cedf46c8cb882009bc91d48b270ad60095d0b4a309e8f9b0099994e6c246568400936bf086b35cf5f00972ac39206599d3008f9f2a210e08d440093158574c1646f800898d375de32529c0087e62e705a6b255007d810489401d54e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,118569,0x99bf773aaf8cae30093d889e81517c230097d577105cde6ce0091daf952f4cdd8e0095a44bbb17bffa0008f72e4132bded5f00932f66c19d72640008b92535b95d2cd0008f0c697829ee47100851e55d2b688c460083bab3aab572f5a00791309b9545d637⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,119149,0x8b4ed3c86621b1f008b5b645c5447455008b63c6f1693d0640087217bfb838f74c0087585b56d0fde8c0087776099a229800007bf2ded81efcc6f007fc6aad4e86f2f8008135fd2ab5fd6960095c40a89f62ee67008fdb9e6d5de9a470093d5a90a05e45f8008dd7e188ff4733700919c72da3673227008b69547a21b2b39008f1da6bacf6a93d00878adf4bec2564f0089c0a4a894e006300816a69a44411f8a007da271b2110bad0006f2495a9d845f83⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,119732,0x8745142c7379a240087516e909cb25400000000000000000000831d2e874cc9d3c008358a6a85bad6140000000000000000000778030a931119ba007bc75e172bf55c20091b41aa6bdaedbd008bc9471fd7f1d8d008fc331b3c65dd110089c42c2f2cb2905008d8c3417555b714008759f298d3c72fa008b177bbd58fa78f00837fc7d9ff6a4290085df08c9d554954007d6ce9ade38a4230073fcbe66ab572c10065a272c44c672ca⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,119728,0x83439f0d3d3d8280000000000000000000000000000000000007f3005903443a6d000000000000000000000000000000000000737ae3bf1648093008da2c13516b31a10087b7139ba282ab1008bb19e0390b6d3f0085b2e2bfe6d82cd00897de962ae97e6c00834d66e837d10e000870ec25598aa3e9007f69108c5ce59e70081d2474a0154719007908db096f34f920069c58c10b088c6000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,119969,0x89916c10198a3b50083a4899e21a000500879e05d42a0391d00819e2698384cce80085686b60a4d00da007f36d3ecadf2f150081ec7df4f2e5155007b2d577139743dc007d7450fa966d87c006fb856b6b3382ea0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,121714,0x79d7a2d1e51ee490079f460ec8bfd43b007b02538d9f64c7400751de8db219339000758494ade0cee080075b720b2bce5b6d0067100ceabb7cb46006b4cad457f8c651006bc76cfc791a01e008577ba6f22752ea007f8728f6be5a6b400837b5df5abca1cb007d76a3da855426a00813b49632056fbc007b07deede6dc112007d8587a9e79087a0075d70f942c489a50077998426d77291a006d07ff3e10414020000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,124395,0x75840114104b6a700759b393e57eb3bd00000000000000000006f9f87902fc2e3c00712c9ee4598275e00000000000000000006199d702150a2de0067570bc46ce481700814b20094d33852007b55728dde31a00007f46326b6789a1200793de1a5ba416f4007d062177c5c2bf40075aa96c28ccda0a007939f5eb95af268007165c34938e227400736081c6d59413300691039ba6cb63930000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126717,0x713dc6194ea72510000000000000000000000000000000000006b68dc9dd30599d0000000000000000000000000000000000005da69d3411d0d66007d15190901d2b0300771b66d2263084f007b0b937e424a1ab007501ff355a32e7f0077a3227016aebd700714de677d5af5ce0073ea1df4be392c3006d02ab2b1b3b585006f23f59c4eb6a1b00639a1a84031bc210000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128746,0x77bcc0126d0c4d40071c3a54101877d10075a5c5e15b2b2a9006f9293240f8b35c0073417746d9ac98e006bf3a43eee291dd006f67fa47420cb9e0067430648c000f4b0069a3da667d9c6cb0059f939b57b3e2000000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5315054032013076346739150719214252377273293880528549744527287

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K0N30
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
