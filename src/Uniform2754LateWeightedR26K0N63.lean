import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N63

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,63,26⟩
def factors := Factors.ofNum 4272 5185 4438

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d345afa23d4f15e00d345afa23d4f15e0000000000000000000d545afa23d4f15e00d545afa23d4f15e0000000000000000000d745afa23d4f15e00d745afa23d4f15e00cf971b8acca2db600cf45afa23d4f15e00d1971b8acca2db600d145afa23d4f15e00d3971b8acca2db600d345afa23d4f15e00d5971b8acca2db600d545afa23d4f15e00d7971b8acca2db600d745afa23d4f15e00d9971b8acca2db600d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨51,65538,0xd5d26cd7014da11000000000000000000000000000000000000d72fdffca509056000000000000000000000000000000000000d762a61095d607a00d90f4018ea4946100d507984a7db835800d96a0e518cbe9c000d55ffaf6c15d1df00d9e2bee8a8aeb5900d5d2ee8cde83c4300db40fa6986ee74d00d73182d43aa6d9700dba2ec89e670d4e00d76ec611c1ef97c00dbbf136a5757f8000d1ee5daeb8c0bca000000000000000000000000000000000000d722acc5a03bf3d000000000000000000000000000000000000d77a82664a2d499000000000000000000000000000000000000d7b89874f3428ce00d5769dab465ccd800d548bccdf3cba7100d5f3fb1f21e58cd00d5b6dcac61844c000d74d2e48cdb98d100d722fedec3e71fb00d7ba78a6479d03100d77c9499510263e00d91ed61fa7b327300d7c7f1b86f25a8f00d91e7cf9e9da13600d30baf9ddd6d426⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨147,65538,0xd79fa40a6fb1e1300d757057036762a700d7c45232d164fb400d7725b7ce0aa91a00d7d956af6a9d2e500d7788926cc4f4a800d7cc057aeab5c7c00d754d240f1df62600d7693d928f1389f00d5786e9c77568c400d372dc33bdf2fc300cf86a16c77e64bb⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,68980,0xd5efe22b144bff700d5f68ba7b497d9f00d5faebc522cee2400d52da76714fbb3f00d545c04446e235300d5537b3386ef8e000cf720bb487089fd00d18fb85e020217900d3021faac3c099300db8755311036cac00d75689638b9eb6a00db69ee4c46db9a000d7380753179a7af00db376d690bcc44300d5fde6e59a3d19100d9dc13b4605b01500d55c31a7186fca300d914c4bfcae2d8c00d325c8112a3995800d3781fd430a655000c987f39373a43b600d5ecb975659da5300d5f362f205e97f900d5f7c30f742088000d52b41f355a9cbc00d5435ad087904d000d55115bfc79da5e00cf66df9f69b8d1b00d18a2253735a30700d1fea94af8d94b400d91425e97ce828d00d7548d72dbb0b1300d90027c590cf5d700d73631733df8e6f00d7ba086599a863f00d5fabe2feb8ebeb00d75326ffa27196b00d559cc33591de2000d58ab8d5753116300d322fd0be2e5a2000cfefb6ab61d892b00c96ff47b1c8c503⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨620,76157,0xd3ed59a8dde19e600d3f45ac836073e70000000000000000000d304fad02d8728d00d3191be138152e80000000000000000000cd0d1ec8f8517dd00cf07f0225f8b7da00db009ae1301b7a000d5b1c51532bfe6300d9ab9fd0dc548d400d562218ae21f24f00d9464ab67ba60e000d3f92eb4a1627a400d7b383eb4fd414600d32652defefd81b00d5a7876dc295ce100cf6f59d55e0785900cf06c3d4ca1c76f00c5d365b11800f6f0000000000000000000d3e62563e9b2c3500d3ed1d297bf1d250000000000000000000d1ffc7fb01c2bd500d313ec77688d94d0000000000000000000cbf0658365e297a00cdf93bc35c971bb00d76c98af887ad2f00d5ac6fe1886f20f00d730f33a5d6dafd00d55d90018712dcd00d5d2b7ac3f948ba00d3f1eab70abec0b00d538d23d0a3b59f00d32113da84852a600d3310e37ca6913100cf6380caffb60a900cb6d2f65b2f201f00c579192ae798e57⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨490,81353,0xd19bff456b42f50000000000000000000000000000000000000cf8ca7a502a557a000000000000000000000000000000000000c9c3954a6b2b16b00d9020d45821ad0800d3a9ba3cc96e5fd00d7912a5a2d93c7200d342d3abba24ac800d71947c556ebf8300d1a1465341f8a0100d551e4956dbaf1600cfa8622b08efe2000d3193c07674af8e00cb8d21a5cd156a400cb3ea8e45b22b7200c1d485081f3c00f000000000000000000000000000000000000d190e85266261bc000000000000000000000000000000000000cf7de86ccd8d649000000000000000000000000000000000000c98f0222109517000d5704fc7609eb0100d3a0cac5053b01500d51f9160db061a500d33b74f2a330b8c00d3949d1c93a98ec00d1961efd96a809b00d1e8b4d32726aa200cf994f03d759d1600cf98e2238a68a9800cb6fe6bfcb3ca9700c7bf4d62afc93f000c176501f695976a⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨429,85575,0xd3375b18a356dc300d1542266bb0753000d1cd074978d277600cfe49c670d15a2e00d12ebc2f223e38300cf1daaa19c0f18a00cf4da3ca569702600cbf632947d8d9da00cbe236873fa529c00c73db455aed941200c3fcd6fb3a14f8100bd3b4026807b689⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨294,89388,0xcb51734452dd8f300cb5b8f1257258bd00cb6232aaf40ec3c00c7b8a0a216278af00c7ffa42e507e1e200c9140d51d1ba5d47cbffd19e3b81e35900c32b8aa03ff71e600c38de3a0489435500d332ace89d6efc300cde769fea4722a300d1acccfd7b214ec00cd48eb335cd773b00d1050d019f7763e00cb66b8975c985ef00cf0250ce41e1a2300c920e3df699d51500cb37ed7d8e0f28400c3ca1428e3cd9e100c315ac671b373bf00b9ce91c7fd19de200cb52483e19a9e0d00cb5c640c1df1dd600cb6307a4badb15500c7ba2e53f8ec72a00c90098f019a182e00c914d42ac31cd137cc10349d3912ed4500c32d19b903d1d7100c38f72b90c6eede00d18a5e41661ed8600cde86e8f408feda00d11562476a9022100cd499d82d2b073200cf537aa6b93ef1300cb678d912364b0800cd53574ec816c2900c921aab85affc5400c9a33bcba4d486000c3cba341a7a856900c17153745abb88200b9d32ec7e83f1af⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨405,92199,0xc79c6fb9776e10a00c7a818a46533ce10000000000000000000c5171dc9148813000c54076fcf9b12c90000000000000000000bdb1c2ec1dcbe0c00bf9f569fed7a85900cf8f235085f211700cb39395214e973100cf0ea20a77e50e400c9998ee7397e55400cd3fb75f4c7c54f00c7b03595e406e1000cb39271d447fe8500c55c011b064473400c798df708d2430a00c123624df02084000bf85fab8013599700b736c42115a41ec0000000000000000000c79e310aece263800c7a9dee2aa8ac6a0000000000000000000c5184e8eec0afa800c541b7b3e410aa40000000000000000000bdae80a210f952100bfa0501c463c50a00cf0132587dddcbd00cb3a89ad61aa2c200cd5eef5f60d156100c99b4329cce5ce600cba06d41d8ca90700c7b1ff2f24f714900c99b141349ecc8600c55d4befa49cc5000c70fc60dccb3f6500c12404a9f9b620d00bf053d982b3cb3000b7249d4c46f6604⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨463,93391,0xc3ffbe52208b8e1000000000000000000000000000000000000c17702021422f67000000000000000000000000000000000000bb744fa2522f5eb00cbecfd4f129d2ac00c780d584017a56f00cb4a9ec4c85c18e00c5f228d5efed53e00c983cef8a23b10e00c5056fc22affd0000c77cc60fda3065700c1a2e4ba9491f6800c3f980510cb312c00bd3e8e1a95259da00bbe4ce8ec33b0db00b36551061eddb32000000000000000000000000000000000000c506643e264886f000000000000000000000000000000000000c18243954979b9c000000000000000000000000000000000000bb8786fc0da2caa00cf17432dbec74f900c789f4d5177086800cd76922fe11e97400c5fdf35d99444b600cbb75c941f8bfb000c50bf95bc898e2c00c9af644425a9a4700c1ae414104cc80100c71e5993e975a0700bd497a88782c03d00bf12a09216cf7fa00b35c5bb23ba902a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨965,93826,0xcb53038df13431800c3e732683bcd6ce00c9c4796be43f34900c33a2d1ba2bc41b00c90773edc3a205800c148053b21580f000c5fcff9d150a02900bdfe93c873d52b100c3425209d8eb20500b9576110b4a945b00bb34d3471e8a72100afa54dbf4b0d10e⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨591,99492,0xbda1ae4ede10d3800bdaed986def24d400bdb77fa59b20fc800bb015ae102517c000bb289f9322a239200bb3eff76b31df6500b3636669b3d66df00b5681d4584b161400b5d6fa282cc6b7900c711f78ab4d41e700c177d464cfc66b100c5586e4e7f8d58100bfc760678b9193000c378a14a18676e100bdbd641cb0531eb00c153b639077560700bb4d322d34e75de00bd8d6408edba4a400b70d69bf5bbab9200b59c4f9ca070be000ad3ae180c23ce4a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨316,100607,0xbb039e27d39454f00bb0af58735546400000000000000000000b753efbed2cf26600b782c382cf866cd0000000000000000000b11746383fad2bd00b1f8ca683ed7a3000c35718727ddaac100bdcdd9381fe67a200c1ab654b6d8878100bd15b8e233195d000bfd276cd79e05f500bb101229607480600bdace08b91e6e5900b7a1eaef263018700bb10224b16c209000b35ce133765549d00b31470182b1839000a980c8ddba9d8ed⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨369,100756,0xb74d3f0f968e977000000000000000000000000000000000000b3d710d3a0457f9000000000000000000000000000000000000add9ac19c39adf200bfac64f666565ff00bb1df90e7dcf89600bf0af3a01fde8d600b958a67fd3f814d00bd24e13415673fe00b75440bb43df77b00bb0ff13ae6a214300b504fd4e299fcbd00b75bf1f0d3d715600af8661a414fadaa00af532ce3a5ed2e300a5b386005463512⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨439,100972,0xbd0fbe6b4b33a3d00b767494eb750c0700bb51b221704929600b5af8d5187ee11c00b97045a27df4bb100b3a60f4b6c35d3600b74fb27f83b8b3800b135cc161e2879600b396dc069f9a9b800ab87edda497aaea00ab86b53b20507d300a1bb33f5e5868d3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨294,102065,0xafdf287c448cc8800afee17da6e344ed00aff7e6ee8f3845d00ad209f7dc7714ff00ad4c6e25c900aa900ad65641b120bf807ca57c4bc60a5f7f000a786a6d873e5b4800a7fff9e66c9492900b95aad2eabb4bab00b3c392ed9f6839f00b7a910c171332b300b30af5283260e9800b5c5e82ff98e30600affe95b6823d56900b3900941c7cfda900ad753af1ad3fc5e00afc85d0fd3d8eef00a9251d2665f7be500a7d6b7465c72ee9009f5037428a9daa3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨274,102914,0xad2b15c27ed173000ad3379596d8c7b30000000000000000000a97faf35471190500a9b40bd27f91c9e0000000000000000000a33ea155c7104fe00a5187e5043e879100b5af2cfab5457f900b115e1b25e5bdc400b506a3906b316c700af46db00ce0f2a900b31866cb4c4dd7500ad395080de61aa800aff855772c349e000a9d6e0e93439ce200ad38fb82a77268000a581c2029faa53a00a544f0b5521d688009bba6cd2350bc94⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨333,102941,0xa981eec77668ddf000000000000000000000000000000000000a70c3e286440160000000000000000000000000000000000000a11370d94b0815d00b30d86b6b4bf58d00ad5912c02efe81c00b148e2644fd959d00ab9736d24ab26aa00af616f45326b1cd00a989fa2d985205b00ad41b9e220c530c00a728cc89ed17be000a9950396a0927f900a1ba321f9efb67900a19b748a8133aa4009900a6c747106b2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103030,0xaf56b343a32643800a9b317e2f0e55c100ada1921d4b61f6e00a9004698bf28c3000abbefbe98ded09c00a5ec8ebc2dfdb9600a990dcf6b7c2b6b00a3651351d2ab17f00a5e1a761b181ef3009dcc5a95b603669009de128689a361ce0093f40cace6f42f3⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103651,0xa310531283cbbca00a318aaf14adecc900a31e3c50a1357cc009f437e5a2a97243009f7431c83c2ceb4009f8fb9e0c22a0750097269011bc7b94a00999c84cc6ab9fd5009b10b4221f018ce00aba30cf3f2d5f6e00a708eea2d32b08e00a9f91c34e1bc1cd00a533ece065abe1800a90954801a4244500a321ec3dc02eb2e00a5cc5092bdeb5cb009fa1074374690eb00a30207b6e2d463b009b3ad87a9a832580099536d93a69c28c008d256a79778d6dd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104268,0x9f3697e583da5c2009f3fe9fa2c93f3100000000000000000009b77072fb311afb009bb0e2af2928f9c00000000000000000009303b1bcc308c7e0095b01f02fbac04a00a7de3e04e53813800a32d3eeaf81199600a71ea58daa7bb4a00a15c6822684453e00a52c310e738736f009f464f15fade41b00a306c89fbae50e3009bd6cdfeeb8d52d009f32962cadc0f0100974aa21074fe37b009197ddd1907c29500857639205a8f62f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104540,0x9b629f24393b96800000000000000000000000000000000000097b7627973071d60000000000000000000000000000000000008f0546f6392438d00a50dec69fb0b540009f53a73b14c84a200a34278a091ec2a2009d8759916626c9600a14fbf4d58e0d4e009b6af7f5c18d292009f2196f5d6b62500097f38ee29286f2c009b40176ac51b4cc0091f9734f4616fe500895a3022f3f0c7b00000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105445,0xa12b6a8f88ae30d009b7767fb38fda1d009f6145b9b4d2ec50099a9bfc7b1ce62c009d66871af9b49de00977bdbacfe8a33c009b23957ed70a6810093cccf720b85b2900970f6841c6cafdf008b2fa6d33f099930000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107908,0x933e66f01ccaa7000934ff70d9f3cccf009359e8c4ace3756008dd7079189ead10008f3a0457e1f20b5008f60aa419008ff400817734653e96ba30085cad1a6a02ba2300873a0e324556eed009d3c4db5ffdec18009788b9a3cc5429a009b69bf7fd2397c10095ac7aacae987d800995a0554e3c75b5009360af5dea45e670095f5389126751c9008f7914c0ea7d564009148b0d7d00827200876c18fd50464e10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111227,0x8f181d2c66881aa008f27172e9dd55e40000000000000000000897a06162f33778008b056c58a8fb64800000000000000000007d1a9ebc8a16d4b0081d91ea8facd4260099325a0be379c4100937773e68c8ed21009752a3fcc6f5d8a00918a12d045f82ad00953589b40454b33008f310447579f65b0091adb5c5e2b62a1008b3201db1261af0008d2fda9296a23c10083777232b19dfa80000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113877,0x89e93cf8ed1835400000000000000000000000000000000000085661aa412db5fc00000000000000000000000000000000000079236dd1b32a91300951481ba14e8f73008f4f6a1f74a844f00932a3263bcbb931008d56af8475403c0009108ba8fd11263a0089ff1a66077f28f008d67606f9dcbe840085e2fab2793c44300890d11d17e65f75007f1acd49ed01a0a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115817,0x8fdb7f405f3d4a4008b1e426bdcf88da008df76f528828ba300891e752ac8704d9008bb3afeef339a1900859be5ad916bb8200891c9c822164abb008151ebe7d6ff1d20083967f212cc498c00755c658b4506b230000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 244453609813301210467028821861446153046483390879092680480433643435

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N63
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
