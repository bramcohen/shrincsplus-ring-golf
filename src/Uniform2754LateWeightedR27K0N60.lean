import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N60

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,60,27⟩
def factors := Factors.ofNum 4280 5233 4452

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d348b37b4161ca100d348b37b4161ca100d348b37b4161ca100d548b37b4161ca100d548b37b4161ca100d548b37b4161ca100d748b37b4161ca100d748b37b4161ca100d748b37b4161ca100cf9ae05a11ba3ca00cf48b37b4161ca100d19ae05a11ba3ca00d148b37b4161ca100d39ae05a11ba3ca00d348b37b4161ca100d59ae05a11ba3ca00d548b37b4161ca100d79ae05a11ba3ca00d748b37b4161ca100d99ae05a11ba3ca00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨55,65538,0xd5cfde9b2c4441b00d5d09cfea0b05b40000000000000000000d72c05cb9934fc300d72e99d79e2bb550000000000000000000d74cde764e8667500d760ae4bcb4caa500d90e390be97269400d5069979c13222400d968adf1c4d1d3800d55ea548719811f00d9e0e0dda22e41500d5d11eb47de67e700db3faadb54c8d0100d7303caf33c989600dba0e866978701400d76cce4cf7663a700dbbb4b7aa85a91000d1d09d9681ae4260000000000000000000d723f665d7ec99d00d72470044fe34780000000000000000000d77965b78da5a9b00d77cb0fc28bd1f90000000000000000000d7a1419d13fa90900d7ba9153c3b39c900d578a6c90edfe2700d54ac4574b0837800d5f6b0e96082c9500d5b990381248a2100d74ef6c30ee3bdc00d724c2e0045a44a00d7bcbd97f7d2e9400d77ec817b65313600d9201638d7c31fa00d7ca0ef7431b05400d91e816808474e000d1faaa62b84e895⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨71,65538,0xd73065e3ad0cd88000000000000000000000000000000000000d70ffd82d208165000000000000000000000000000000000000d5076cca9c0313b00db2ea89b3b9769600d71633605b944ad00db48e447660764500d72c59f9995d82c00db577f991955b9f00d73159349e799b900db4c9c89fdcc9bd00d71444d27d815fa00db04beeb95efb9300d531f9da37d891100d712bf0c074bbd300cf3baafd4a9aff4000000000000000000000000000000000000d77f22393d047e1000000000000000000000000000000000000d755eb665a6548a000000000000000000000000000000000000d547c49fc2cd2cf00d7aaf146792c62900d75e6e4c74f852000d7d093bd66b343200d77a3f0ee1ecfd100d7e5f7a367076f600d7805914d67582000d7d7b3074e9e25400d75b62c19367ece00d771240386c51a100d57e217783d49d700d371f3ffbd77fbf00cf7fac296cc6025⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,69015,0xd7c0ef8f35cdc5400d75dd70497828b600d7a0d7093a3f86800d73f01f64d2272b00d7688dbadcf7bd300d7053d1af2b846e00d71658a5bd6226000d5661c56231266b00d547213909e2eb700d31bd694298334900cfcdc78e3dd152b00cb367d2f21e3587⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨336,76182,0xd3ee9981bfc188800d3f7d80621aa29900d3fdea48e28d00300d1f1f73686316e600d3124d6889057cc00d320baa68dfe63e00cba111407d4836d00cf0a274709708af00cf62047e47567f700db06db4563ce81300d5bc3d3be099d5f00d9b562f64bbd61a00d569f45cbbd1ded00d94c7b96c19da9500d5010698986055f00d7b840c4a3b02f800d329e23fed0b3b900d5a8bb0276f3b4900cf97ca874e6d97e00cf581fd9c879df600c5cf6168f3f512100d3eb933cfb4395a00d3f4d1c15d2c36d00d3fae4041e0f0d600d1ee04b4edf605100d3105427bce7c8200d31ec165c1e0af500cb921e8221fc88100cf066a97729d9f500cf5e47ceb08393c00d778f3b6443aa3500d5b9d4c910b3dbc00d73ad71fff60b4e00d567f600b8f70c800d5e0232bf693b5f00d3ff06ec6c42b9100d53f6a457b5dafa00d327e8ff20ed87000d33577411b024ed00cf940dd7b79aac400cbd53d9ad6c83f500c5b8619a856fedf⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨478,81279,0xd1a024ff67d248c00d1a7a0686623cbc0000000000000000000cf84918a3b5ff5e00cfa96b6c79d04840000000000000000000c94deeed05a6aeb00cb5f37e88ad5c9700d906ce22c38976800d3b1946b8c4107200d798fea1b5d42b800d3495c7fdda7f5400d7200cfb74d654600d1accd2e2c6408300d55f088f65d45fb00cfc1bb607dd845100d331d753fbf4d5700cbf48696e81968d00cb47fbb68e606ff00c31c32dd60c087d0000000000000000000d19a58e8efbe52400d1a1cb5e1a254460000000000000000000cf7d2625e9a6a2600cfa1d78685ae0480000000000000000000c9333a2de5ce49b00cb50b6dc0c5109100d57a913fa84e0f500d3ac950c18cb79b00d527db74e90104200d3455d79a25f0fa00d3a2013dc14cd2300d1a6f20a7838fbd00d1ffe11bfc98ef700cfba0dc656fb5b800cfbffff5f3c5a1a00cbe5513261d7d9200c7d0a506c8c84ba00c1db6109ee3e429⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨476,84843,0xcf3c285e4979419000000000000000000000000000000000000cd1a2d5b773f5cd000000000000000000000000000000000000c71e956f432ef7e00d5c0177daae69b600d16baacf24cb0f600d54d53bd17d9eeb00d107475d89cebc200d3bc1ac0bd5182800cf40ec0443a49c600d1f81db069d049a00cd314a27147c82700cf88a11a58930a400c906f9022735c2900c791178bdfbb66100bf21a8f5095a35e000000000000000000000000000000000000cf342e27d54d8a8000000000000000000000000000000000000cd1044b5681f972000000000000000000000000000000000000c5fcc88e45e399d00d343b01b9e4ec2800d1648ad82c8088a00d1e3e2eeb181a6400d101aa87852828000d14370a24a0417a00cf38e455c28010c00cf713c9394a12f900cd2722a628f8f9200cd2168393131f2900c7e9effd956203b00c51de993945602700bdd5331758df7cc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨446,87893,0xcfedc00781383e000cf088f5deb8468400cf6377b090436fe00cd6df34e64a21e700cdc38666129043300cb9f380756cc1c900cbdf22c254c378900c95bf162442976900c94a455cff9d35800c3971ea873833e900c143208ef68c79700b97d3b792fdb547⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨305,90987,0xc7d5d299460dfda00c7e483ff03ae96700c7ee2a5fd841b8d00c526e1189ee042400c55814a04e445f800c5741d632a2330176bd3ff1091099dc300bf7d5a7c6a4dd0400bffb6159096598300cfc443d726152a600cb64d325e5b9fc900cf364987f41ac7a00c9d7e94428e2d2000cd711dbd270349b00c7f4bd6d321940900cb6320815ed868b00c585e780adc411600c79aee632617f5d00c124413e6e0ec0b00bf568b4e060a7a600b7158a4ed1a456f00c7d6fbb0a6b288600c7e5ad16645321400c7ef537738e643900c527ee143f20dfd00c559219bee84fd000c5752a5eca63cd976bd45fee481ffd6000bf7f56b32c5b1ac00bffd5d8fcb72e2e00cf24aa6a8979a8700cb6590d5aa821be00cd9419d7b91d66c00c9d8e7e5953d64600cbe3401ac80a07000c7f5e68492bdcb600c9d5daf282080f500c586f47c4e04aee00c7169b9ef14a62100c1253f59cf1566100bdcb370040ad4c700b718540d4aa4d75⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨369,93375,0xc51696e5414ec4800c51ed3081892e760000000000000000000c16c2e93057a3a700c1a4a4bc873f1d20000000000000000000bb17d0ece2f0eb700bd05a8cd082a2ee00cd19a352c9d5da800c7b7b854471244400cb78b708c11122100c71b32bfae1776000c9b541cc922f8ee00c5248ec9917ce3a00c7a2f1473e4ac0600c1ca46700e25c2100c508bf907df107600bd70b3407a2977a00bbed9f403b410d300b37f41a7f3eeaf50000000000000000000c51d61815658a6000c525a11390cf6720000000000000000000c1780b83887fe5000c1b0973d8ca19850000000000000000000bb293f57221bfee00bd1210e35029e5700cf40ba45df6951300c7c10ca2ac034b100cdad0030301d0af00c72145a65db973800cbf1f2167ed9b8a00c52b5f2c28a6aa000c9dd16d429a810a00c1d646a031890e600c72d7e6703ebe3800bd7d4b3d86cde3900bf1911214ebd36500b37cae1a5e3dcec⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨816,94316,0xc1514cad1c1ecb2000000000000000000000000000000000000bde11e8c2676c3f000000000000000000000000000000000000b7d53b86466411e00c95055efe392e7800c5057728d79b75f00c7be3b8ecaa513c00c34e6d6497692e000c70202ebe38ef3a00c158f5bd2a0744b00c3f1c9a588483a600bf0e176b64802ce00c142948f41ec26000b98e5bfec82df3400b9286e54a07c0ba00af88a08eff4b601000000000000000000000000000000000000c1625c9177ae50d000000000000000000000000000000000000bf00ebf308d7c0a000000000000000000000000000000000000b90ec7f6817621100cb7f045d5720e3400c51083fba4dcc1400c9fc2ac2f4354d500c35d369e141852f00c925d263b0fc62e00c16a226316d052800c71b705524ed40500bf1ec915f75883300c36f5a3dc40a74b00b9b854e2500dd7a00bb5192e4cf6243200afff20f693434f3⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨910,94583,0xc7c44f4cd408f8500c1497835bb02a6800c72b2e56c4aaf0f00bfa61d7227292b900c5585faeb15e3cb00bdb50663ace97a300c347dcc9dbe5b4c00bb51a0bdedfb28500bf96f11608023cc00b5cdd296b31cc9e00b763b4795c81c4400ad0bf684c43bf46⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨525,100069,0xbb15d4b68bb901c00bb1ea71b9a739d300bb24725b5e2d05500b75560de3233e2d00b78981bd8ddcdd300b7a735777baee3b76afd34dcb8fc865c00b1d8d47fbe7bef000b3371b3603bd82500c3735d07564262500bdfa3ad9c320ba000c1d02a469d71d9900bd30e3b6d6542e400bff88da84a0bed000bb2864e273305cf00bdc4feb0bff307b00b7ba0e84ce617a500bb08d436841af6e00b364d166085f92600b30d601060b217b00a9871061dbaadb8⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨312,100959,0xb757b23cb3a454100b7617c8b0c1c1410000000000000000000b3bff1a8ea23eac00b3fe160552b76380000000000000000000ad669e3ec9b5d4a00af465cf3dd07f5c00bfcb619cfeff67200bb340645273c89500bf1d21762836d2f00b971283fca657b400bd3617e86c285aa00b7684de513b15c900bb1c2d06e58c49000b513b6fbc183b0e00b766ec82f97672500afc733ac81842e900af5c2b9b0ac6ae900a5dc9caaae6fe97⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨363,101019,0xb3b659e6266c346000000000000000000000000000000000000b1336f8459f7ba5000000000000000000000000000000000000ab2b9080495388800bd1cb993391c2e500b77ae0089be332800bb61db0fe476c2e00b5c7475b99d9f6d00b982e8420fe5a1b00b3bfa7b94b6836e00b765a0be9237f6300b155231f810a2fc00b3c57f966cd27da00abf348900c1743900aba405d1b2a388c00a307dd04e1dd606⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨435,101256,0xb9668f774bea53800b3d8889301e9eb700b7bc2538b9e353c00b31ac873df4f58d00b5e2315b703cfb600b112fccec94282400b3b488d14ebe91300ad8f5cce80f305500b104deb2c42ec0d00a7ea2db095e6b0d00a7da8a407e359cd009f067f899703fe1⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,102428,0xad33fbd49f4827900ad3db6e564e1e7200ad441af4e70c94700a96d23f61b450f600a9a59ce193ccb2100a9c5ca3ca1417c376a1ced878c97944100a3e123065ea880600a53c70011e48d9000b5c520cf297a44000b12619019c0b46700b514a2df617010a00af5a19804f6497e00b325a4089128bc500ad487598010fa4400b1007073d8dc0fb00a9da355e0bd432100ad1f4c14525b92a00a56adebb27a31d800a51b6d8103f5e26009b8a412d649fdb1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,103353,0xa97b04ce483b97a00a985da608c0da260000000000000000000a5ddd978a594fc500a71065aafe9125000000000000000000009f805956d171ea200a154b17e474143400b3165e22b475dbf00ad658abf39fb97800b15171f7fc1b43f00aba23afc234cefd00af65c44f3ca522c00a98d65b6250f80600ad3e93273bbef4f00a726ac1e2f7e6ee00a984e28fe067e8c00a1d7a4dbdfb366b00a181fa9ccd381be0099004a53f937300⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨327,103426,0xa5e20d4984ef35d000000000000000000000000000000000000a349b04ae235f080000000000000000000000000000000000009d47372242c1a4400af572628e8413cc00a9b5cbd476c14e300ada079a2af722b600a900c758857736300abbc4906c34c82c00a5ec53beec76bdd00a9906c73b3ac23f00a36ddfff37e18a700a5f03e30a4ac937009f098193de28f04009ddd89231e26bdb0095240dcc9481883⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103530,0xabadcec1ed29cf100a70fe9854d3a1dd00ab046a3dec379d500a53e5eda969ae4600a914ad1f55bfb6700a32f16f4866d62300a5eb2d5330cefdb009fb0e042e7ad55900a32220983cf585c009b0e5c5dd191b26009b12417bf128a13009115ea1752c3c5c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104169,0x9f4a1d076531ea8009f5461987883f10009f5b3bc4d3ec2af009b818febd90a390009bbc99f510e1cf8009bddfa3bf308fd100934e9208788c8df0095ded3c6ca8a3d200973d7526dc1f2bf00a90331a93ef7aff00a346994c636c70800a736a92d802ce4800a179366c918733a00a543da2c3452fcc009f5fc56ff57769a00a315e485d5d061a009bf2f3e59399c5f009f31b744d67ea3f00976ef4e869fe2ef0095785165511caa8008933768252ed098⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104790,0x9b7431a4246577f009b7f8d571bd32c5000000000000000000097ba153c57ffdf20097ffb8068d77c5b00000000000000000008f23070a10c038d0091f2eda8226248b00a52444dd42fc523009f6eeb98e783f4f00a35c641b6288e72009da5b8c160f923200a16a1c338e9b549009b875905dbb4d5b009f39cd3db7f241c009916af8063b2f09009b6871d79fa9edf00937f858be9ac1bd008dad79172885d0f008178525bf0dcc0d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105040,0x97a4edbd4c65d7c00000000000000000000000000000000000095015189f3dbbe10000000000000000000000000000000000008b240f5eac5e65c00a14623659776aad009b990036c838f1c009f83970b9f169790099d48adc918040a009d90d17335f18c70097af01cf4b4a3c1009b56c616ec8677e0095254ebbf5267de00977668a95a6ba1e008f238e8c33406b800855cbe6ef7cea7500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105891,0x9d6621c6a5009be0097bf9a73cb40c55009ba49fe8152b1180095f91c00d0144c10099a86f4035ac8920093bf8a4783ae828009756bd8a92080da00910cb38f167165c00933be0449cf78f70087536d4b349c32b0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108299,0x8f7483d338ca63b008f89350ba4b5a6d008f94ec594e8907e008b10a7df994be13008b6c34bbb3ac0de008b9947238248d4b007da368fb4d7799b0083007011621600100835f0e74706c6260099773de9034bbb80093d08abc4304ee80097ab7c16405a70d0091f8ad24bd0cc5b009596dde933c78df008f9ce803696cf26009324c57e8b930a1008bb5c08c24ac0fc008d7afbf0efbc28b008396fe931d74fac0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111578,0x8b45ee37753bd77008b5781db95a7d0a000000000000000000085b1b4cd2a2bd2500872d21ed21e61890000000000000000000793beade73d59f8007f086e3c986521000956912c744a2d49008fb94e18809d7f600938dc4aa4eb48c6008dcd727f8d0dbe1009169f2d1e0d9cb2008b6327cb9c35c2e008df34da975282120087610565575daa100895c2986b8a9ce8007fa3ae10c8d60570000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114218,0x871b04f22c8b3e00000000000000000000000000000000000008197e1c23b1a7dc0000000000000000000000000000000000007545c3a363dc0890091440e7efaebca1008b880a268b88615008f5c51bd863064000898f0c425a131de008d33ce48a603587008727ccbc74f731600899f05d101871360083147239afaf6a10085329cfbc047d06007b3c1ee7e840dd70000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116174,0x8d151013585fcd600874caf024c06ead008b2453ea48e045f00854b9b2f4a578490087f780636ee89f60081d9b146692759a0085468e070dfd1aa007d7f4ec3ca5538e007fcd6fca4b3a8ce00718571922ae47970000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 61037754229195600690460658422306029063373615418393454226628360795

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N60
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
