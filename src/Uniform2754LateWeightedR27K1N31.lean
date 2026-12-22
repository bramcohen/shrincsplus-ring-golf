import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K1N31

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,31,27⟩
def factors := Factors.ofNum 5390 10206 6088

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d540890f810477600d540890f810477600d540890f810477600d740890f810477600d740890f810477600d740890f810477600d940890f810477600d940890f810477600d940890f810477600d190ab53614595300d140890f810477600d390ab53614595300d340890f810477600d590ab53614595300d540890f810477600d790ab53614595300d740890f810477600d990ab53614595300d940890f810477600db90ab53614595300d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨613,65538,0xd5bf5c0f34b9dde00d5c01a72a925f780000000000000000000d720922771f3f4900d723263376eaadb0000000000000000000d73bb626d1e7e8700d74f85fc4eae2b800d904baa733489e600d3fae1aaee0dfe500d95c0172750481c00d552685d8dcbd2f00d9cfcb07dedcae000d5c09c28865c1aa00db33d71923c4c5a00d724c90b0c8881c00db8f475e3c45f8000d75ba5fd7ac7bba00db9c15e5f63445000cfb63685311373e0000000000000000000d91495dfe9bc35800d9150c78eda9ec10000000000000000000d964a2a75bd021f00d967d8f9153f4340000000000000000000d9855b191d3fe9b00d99e09d726632ae00d76263b4257936500d73991eb5f9703500d7d8fa4e33b380700d7a296807e3afbd00d93b0840d5ba96a00d9155d45af4e3d500d9a19e26797b6d100d969e2c98b3594b00db0cf33e198195d00d9ad24f69c4443e00db022dfae7304f300d1ca5c1670327f2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨771,65538,0xd714be899c0350c000000000000000000000000000000000000d5e19f14ec39145000000000000000000000000000000000000d38a6532de2877000db17a2d60761c4400d700e346c16ac9f00db2e94ef769fe7b00d713fc7bc326b1500db396a693bcfe7e00d715a987b74b24200db2a16b876fe3b600d5e9e3220c6134300d9ba17037cbbb2700d3dc4354ab5755000d3d06a14f49959500cb83dff1b97b477000000000000000000000000000000000000d9562bf5ad19f32000000000000000000000000000000000000d9297cc517393fa000000000000000000000000000000000000d5e3a28bd44687c00d980bc317d67e3300d93dd693ea7ff2800d9a0ec19740e6c600d955619bb710a3a00d9b09b913fb89b000d95750b9a136bf100d99c9ecd4ba129d00d92ea2e924593e200d931afcb720163500d724d09d086b8dd00d32fcf79595a47b00cdd095f85715662⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨528,69765,0xd97f67b9a3e3c8100d92a6def255076800d95ec9ea9612c4c00d90b70ad3cea72300d927eff026b98d800d7a80782d038c8200d7b42079ae70ad900d70f1d10194141500d5ca0d4bcbefa3c00d353aaa0bf0258700cf15dc3a83bc5b000c925cf532232190⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨401,77844,0xd55fd984f3faa1a00d5675a1fd6fcd0600d56c4785d7a39b800d3393f046e16e2a00d35f955313383ca00d3756d6203656473ccb4331e9b1eb1ee00cf0f7bd087177b100cf78a13c4131f3100db9bcc634f3331a00d7596022df1449c00db4d8edea2495d700d710f12bb4e4aa300d9e691c0057639500d56fa2e7b6f974900d92cfd9ecd3d66400d38349e70efd20300d5fab76cc58e17400cfb8faebc1e792d00cd7bfd50543ed5500c51db38415e087200d560c93f968d88a00d56849da798fb7600d56d37407a3682900d33a6596ade7cf700d360bbe5530929800d37693f443365163ccb4fb19fea3566100cf115b7b04a826600cf7a80e6bec29e800db205ef4bc7c85e00d75a266dcbfcc6600d9d548d2538dee800d711939423982e900d9579f685c28d0700d57092a2598c5ba00d7abe804826b6bb00d38470794ece0d100d56b8ce5f91cb2100cfbada963f783e300cd04ee1e90d2eaa00c520f66ce97751c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨632,83570,0xd304c959fb278b200d30a492afa309750000000000000000000cfb19a48e8bd2b300cfe44a1e19978670000000000000000000c7dfe0cce12f27f00cb440c01485bfba00d9704b1a7183e8400d52caecf8b5976d00d915483bf92b37300d3b83a3a3643d1c00d7749e9f84d9ebb00d30e1862e44060b00d5a89168b517e3c00d102ede5e97915700d34b8c3d810b85a00cbeddba41027e0700c9a1c39551e84e400c13bf50f137cbc80000000000000000000d3063c8e1e02bda00d30bbf24b58b8950000000000000000000cfb4a3674879ba500cfe76ada2657dd60000000000000000000c7ef5aafa66157d00cb47b65694f2d2400d9032efc2d8d96d00d52e1f318b86d3400d78838e07fc926a00d3ba6d2077f547f00d7088012bddab9d00d30f904010f67ed00d52f2d50d6b434b00d10485c21f17e5400d1dcfbbf8d355dd00cbf1e06539803ea00c92cf5a520aec0700c13db2fa85daca0⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨673,87226,0xcf6350bb6f015f8000000000000000000000000000000000000cd1edc048a20abf000000000000000000000000000000000000c581a8e0eba07b100d717e0bb540b11600d1c15f988839e3000d59300e164c869f00d139bec999cf54200d500b470376f72f00cf699bcb3a42d4000d31221c771a337000cd3c1588c3eabfe00cf822d5a0cea96100c7bdb36e263344800c5cd9a09872ef7500bd1ae536ec56e0f000000000000000000000000000000000000cf665fd04ba318a000000000000000000000000000000000000cd21c9fe86a3143000000000000000000000000000000000000c58cfe6285149b200d58b1c591c62c2600d1c4c85e547da4a00d51dfd58defc80200d13c39d60cd0f9c00d36db7f83a3d99700cf6cb1d32064ab500d18916dfef91ed900cd3f1fc16c1428f00cf1756c9120cb0200c7c3de11dc3657900c5506703b4d8e5500bd1e3216ad9c462⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨737,90103,0xd30e85ff7fe018e00cf3236db3baa57800d179d7ad7ddb25c00cd9ad27c7dcfc6300cfcba45a2d2a24e00cbbc6018906ba1400cdca23e6ac1bee300c957ae6b29944ec00cb18445b255054500c33125227eaaabd00c13b4da582c949000b78997766998b6c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,93117,0xc7c5dafcdbcfc9e00c7d5948252789ce00c7dfe85b39aba3700c3fa165f9a45ea900c52da4728de8d3a00c549554ee118be33cbb774973254bbc600bf05aec5429003b00bf64247b968252400cfe1e11ecf0ab3600cb78bd386f880b800cf41d68100fdcc300c9e3459bdcfc63300cd6ffa191ab3fb100c7e6f1977faf11100cb4cdf86a869a5600c55ae7a517a36a700c74e603feb3176900bf9df3e45368c4f00bd6812a7decdb1a00b3fa581d4ec049c00c7c9b9937c68cd700c7d97318f311a0700c7e3c6f1da44a7000c5005baa07c581d00c530f4ecc88b60100c54ca5c91bbb4ac3cbb96053fb44d0c600bf0ac19c41e66da00bf69375295d8bc400cfdedb5fe8a8f3200cb7b4c1f2fc4bc800cf41ff62d7bca0b00c9e6ab984fe200400cd72514915d039900c7ead02e204814a00cb531d29938371300c55e381f5245f7000c7603951769018800bfa306bb52bf2ef00bd758dce4ff8dc800b503cd02ae0c197⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨571,95691,0xc3e52aa536cf55700c3f5a926f503e860000000000000000000c11411ef749a97d00c148c691da7a37a0000000000000000000b91bd654ee55e9300bb45358cc5520f700cd119b45b2d67b000c7a6fd813ad959e00cb6373d2c28bec900c7076d81ee6946600c98aaf2d7ad750a00c50094aad61bf0d00c76133c43e7153f00c16c00775a746d200c387466c7ccda7b00bbe11d9281fe3df00b9bcded828ef45f00b128d03dbf688b60000000000000000000c3f765b16dc8bcc00c503fd8db7da1a10000000000000000000c12350823ed2f6700c158492a7dd6340000000000000000003cb96e400bbe6d1d100bb62031c5c2884d00cfddad04fee953600c7b3d26dbef9eb600cf364882e24314800c70fc3d8239078700cd58879abb5324100c509c572b7d29ca00cb3451a83661fd300c17bae3a31f1d4900c7558dc18391a5800bbfedff9e49827100bd8456a6c0fb9e000b155cab1ed716d5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨1274,96938,0xc1081a3a57ca5a2000000000000000000000000000000000000bd4a2cc13c444a3000000000000000000000000000000000000b5bac2f93e8ca5900c927fce068c66f000c3c719358ba3f6600c77c2502b09c03c00c3185e5c92b904500c5a2b741f3b9f2300c10f334eb1ca7f400c37817e9000e16400bd7e0f302516be300bfaf256638677d200b7c6efab0c5dfc800b5d97245df3985c00ad1a4cebb47ddcf000000000000000000000000000000000000c11b25468c9cdab000000000000000000000000000000000000bd6befdddcbae10000000000000000000000000000000000000b72ffa38d96449c00cd0260060475f7c00c3e14d9704a7c2600cb4bd66eb11ab0600c3299649521504800c96d81e85a3939200c12267ab577338800c7484d1f2c444bf00bda0c9ac723c96900c3785bad930c96900b909a72c28932a100b99d48786e33be800ad8c08cc60d2877⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1457,97442,0xc91277e3b63966300c107487b72a0d7700c75e9f3ba5599aa00bf44ebf857be01b00c57f43f064284d200bd3be6428213fd700c3525c008fc411500b9b68c7742a314100bf6fc7377879b2000b3e17aeef1562ce00b58684a947f788800a967df3de8da72a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨854,119505,0xbb395eefb8ee40c00bb461b62cb6773900bb4e78c1821c73e00b71e0a368d3d66d00b753bb80eb935fa00b7725361f1fdd413cada7e0a62d88e2000b10eb60b29f138600b170c6e9c772d4b00c580d64e92e86c800bfbbd9cb283d94e00c390e8496e7d5bf00bdb9e5943fcf5c900c161d7f1c6fa44c00bb542ba82b8570900bdf71af775ab6f200b785bd36512d99300b9b1a4aab980de500b1accb4d654d0c200afbb2cb0a903fee00a5ab8b90f6d3396⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨284,116488,0xb740d2d69d06e1b00b74cedd0120db630000000000000000000b33b4fe2f28fc5900b3760f9bdf5ba8b0000000000000000000ab1866cf32cbb9600ad452efe0145b4100c16cb1fa2fa1af300bba0d70b5adfd6e00bf85c03a66cd47c00b9aa93b0739c78c00bd63dc99ca7a56300b75563ba2cb4b0700bb0af9a33f5746200b39d4f05d3f953000b7028e56f07440300ade6dc4987eb35f00abd03c841fcaecf00a1d070f546a7b4a⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨311,114585,0xb35a30554c68217000000000000000000000000000000000000af78a27c721d65a000000000000000000000000000000000000a7a24241836d94200bd6a50eed9555da00b79e43f3c3da9b500bb8a4b82a7ca72a00b5b0b4f71b6721700b970f0bb799460200b3640d573ce486f00b71cb8c7995400300afb2dab8383457f00b31c1f19c30ae4500a9bc452f0d7769500a7f4117b6c7bc2b009da729918d0fa80⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨340,113708,0xb977d36e783da2300b3abf248fa4ca9700b79bc1216e0337600b1c1e266aec790500b582a00511a19e700af71da309a29e0500b326269411ac6f700aba9e4c30e6d42700af121d8eb2819dc00a536e0e473876f100a3d113a22161e1c00992ed969b3684aa⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,114457,0xab56c2c01026aa600ab63d92e00b75bd00ab6c71a55bd070700a7340f49e9b9da400a77048a21a7188b00a7929939cc427113c9d71c028c2138e100a106332b961ca4600a1666f3cbc5f6fb00b58bb586c67d8b500afbdb720a3b0fa700b3acf632e0824ca00adce04352cc106200b189dc6f745167300ab724ccf101f9ae00af1de3b8186ac2800a7a85f9cfb3825600a9d5d505665cb0700a1a154b71ccfe47009f9191e810b6a7400959152e10cb5ef7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨246,115490,0xa75fec801022aaa00a76cd7c9e64e4a00000000000000000000a34a0a01f980d9500a38ae90af52576300000000000000000009b10dc508f18901009d4090425b0b4bc00b197f3fc4e055aa00abc682846de113f00afb6c04212166a800a9d3bbcd4da238800ad9182c2cd9557e00a775dd220b7a8be00ab28c08e5c12f7f00a3b6484ba93e41200a7108a26208fb3d009dde91e0c69a8de009bde029843d10910091ceded3238169d⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨272,115741,0xa376d2ff77e09070000000000000000000000000000000000009f85295be9c5b7000000000000000000000000000000000000097a2be7915c676300ada3b323cc01b7b00a7d06b8fd9accf000abc33e6d717c40700a5de8ee699d735600a99f100107e27b400a381803116c818a00a7376eb8f1e0a0d009fc486a40e2b98500a329774caf66f1b0099bad7f3580d2760099071a80c892ebe008dadc4f4fbbdab7⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115854,0xa9b45fe5540fc8600a3df8a332482a2900a7d4974ea8c15a600a1ed7d71ed0606e00a5adaf12f9c7a41009f8afb975faa02700a33da3cc096927a009bb6ddf380177fd009f1f151a96678d400953a8ed06c9e1af0093da9ddad8d047700892e399234f3946⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116615,0x9b6ea9894824efe009b7c0b0d6fcb49d009b84f911dee365600974a7c60c9328f0009786579762be1bc0097a82e1ed7572f2008db0d7fc6d33ea1009121724e4e702b700917c3faab61709200a5c2cc2ce00ba68009fee0953bec802c00a3df587c07060cb009df5e344200d35400a1af89c29e733f0009b8ae2f12bdd59c009f32fd2f787aea20097bd72194ede6a30099f474ea130d9520091b5d6ee2117bea008f955d8db6669940085a4335f951099d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117043,0x976f7a12d56ce2300977cdb9ee165bce0000000000000000000935604b3050cfbe00939802bd48e3881000000000000000000089be645a909f53a008d404d9d4cf069e00a1be706f4c0e1d1009be7b83bb804f65009fd9226e7a8b06e0099ee65a744b8b07009daae83fde3bc63009786137ef0c1e96009b3716aa5be1fa90093c366393231941009719c7842506636008dde3fa60da8361008b27f34b98496b0007b713abb24d070d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116814,0x93757dc5a33a2670000000000000000000000000000000000008f7743bcdeb8a9000000000000000000000000000000000000085cd3f7d8be3260009db328a9a0106c80097db31f6d64a047009bce87a3c7ccacd0095e3ccefe54cf6e0099a4224cbc8b3bb009380502a1ea2928009735f6c833a5a1b008fb7ca0edf2c92900931d5d0d3ceb91700897a1335fbbc75100813837630d86bab007327f40d8c94b9a⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116767,0x99a97ea310d20a30093d0b4e3c1ff16c0097c3b84ad15b0400091d7fa3afe08b830095975799fc93548008f715478b75c1d6009323deb426a05b7008b81349202213ea008de16b1677774a200830cb574cfe43c6007734c097a08393e00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118133,0x8b258627d51b399008b3699a817540ac008b4044d08d7ef9700859286ce38b305f00870ae2ba0fea90b00872b3159583e7d400794c071fccb55a3007d96052917d43a9007f15ea56c1481eb00959917bc5d365e9008fbc8e4f5e937430093aaa8f82f80a4f008db9053f7c6a68c009171ad5e17bdc4e008b46db564f1587a008de5f9680e33a4400873f9a546524a7300892ea66eb61169d007f4232eca6c19d10000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120296,0x85ff366491e937b00870dbfadc4ae9a30000000000000000000814ba84f8acdfcf0081c574051fffa10000000000000000000073f431e34daa8740079a2ace0a2f7cfb0091757f158d0f452008b92ae057d55e8c008f7dc8408f8dcc50089867db7e0069b3008d426f46946c5e90087171d42726bf6d0089a11d66a3a88ae0083083a44c4b75df00851cdb374966c8a007b4c3dd096bb4930000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121930,0x81c16c3d5e930200000000000000000000000000000000000007d40af7ec456e440000000000000000000000000000000000007101e485a128d59008d4783c8a80795500875f04d9cee3e59008b4a3152a000ab700854f640c3fdcfdd008912a6c6d85c15d0081d5c0d2b56b611008560b5674fc0e48007daa6e698d4cf9e0081002dd89288cf30075f484474780ba80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,123154,0x89175e5dbf6485800832a192f09cf7aa008716819e6cdd8e30081192c52ca3064a0083c78c252f25ee6007d7f7e7e0d252f100811baee24029bb300793215c9dac550c007b8727b744f04a8006d344e04b44b4610000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 368176586852123861856591187959495878414792497480995083919717265

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K1N31
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
