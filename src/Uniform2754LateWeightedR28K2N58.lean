import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N58

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,58,28⟩
def factors := Factors.ofNum 4285 5267 4462

private def p28 : Recipe := ⟨0,65537,0xcf9d8bc2380021800cf4ad634f999b4700d19d8bc2380021800d14ad634f999b4700d39d8bc2380021800d34ad634f999b4700d59d8bc2380021800d54ad634f999b4700d79d8bc2380021800d74ad634f999b4700d99d8bc2380021800d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨47,65538,0xd7163adfe0d5a7e00d716f62fc8b5b0f00d7177135396466800d7545539fb67e0700d75a2e432c0fc3b00d75d8340c613dcf00d72a9767b19e41900d759c3b3459bdd100d7735e1f86f077a00d95311c1338575700d5489b4fd656be800d9be581488a6f8c00d5b020df9f2a83700db2337f53a3563800d717c5057e79e0600db76230ab10bf9c00d75fa087c1194a300dbcb9a1fd5da1c100d783097c08342c800dbb36a09768506a00d1778010d4f9ba400d71365108c717cf00d7142060745185e00d7149b65e5003b800d7509ea0c0e760700d75677a9f18f43a00d759cca78b935ce00d725d408d8d833900d75500546cd5cf000d76e9ac0ae2a69800d5dbf8f8d49975f00d54569a418ac95000d73959fa595e37300d5abdad39ddda1f00d798e862b3d4f4400d714ef362a15b5500d9067b32fee331d00d75be9ee8698ca300d94057b5b11551f00d77e461d2f6e1e800d91ae2250e09aee00d1484cc137880d7⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨74,65538,0xd74db8dd7c9f15100d74f668233ed6ed0000000000000000000d719692c3f0c4ef00d721350caba56870000000000000000000d37d35743457fb800d502c180426714d00db5ea33380365f500d740a607a0d0c2200db7614a8e996dab00d7538313263209600db7dfe0dd71099f00d7508c018ba287600db677a5daaee86800d7263546fde651d00db0e0389cedea4200d531ca1a8de249700d5d69383babb5a800cf1cd1a678b6ab60000000000000000000d7455df9f83dae000d747076c7d9407b0000000000000000000d71018fc430672f00d717d1cf3ff17050000000000000000000d354c7acb58440d00d3db9da2cb051b700d7f25e7ab7ba79000d739f4a2ae6800400d90a428c01be16f00d74bfec0ec370fe00d9105df43081bc800d7482a0ffdbc8b500d900fe0b6990f0200d71cc5f2866206f00d7819882b069e4900d51c647d521f32100d3416d16b7f030100cd2da5a4d39e44f⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨55,70097,0xd5b87f50e15c6c4000000000000000000000000000000000000d51e9a3c989ef21000000000000000000000000000000000000d15563de0472faf00db5fc27d071a0df00d732d99f5e52edc00db41423a5831dea00d713cd508ff82fb00db108658869cc1e00d5bb75a4cfff85200d99a476b0553ba300d5288f310680a6e00d7d35a37ca27cd000d1c636e614d635300d3497bff5e15ff500c9f6a4311ca83be000000000000000000000000000000000000d59ec65f67b9251000000000000000000000000000000000000d50579d06488c42000000000000000000000000000000000000d104230707782bf00d7f8ba1c753182600d7266f4fa7e179f00d7ce6504569037800d7070467029905400d78961ba3ec40b700d5a1ab04a633b5100d7294a8a41918a200d50f2b48a27bda000d552c761c9cf0a200d17052a9b6218f000cfc619fe891c94c00c923f8ab30b1add⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨187,77584,0xd74065c56b430a100d55a6dc2ec1406600d7096f5e1a4927100d513c894d45119900d591696b036c4b500d37942073ecf6cf00d5091bc7399eac400d196efa23801c5700d1fb8f0de25f0e300cd91a13131c0dd000cbcc100e833c8cc00c5207b5a40782ab⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨358,83208,0xd10e71c3df633c300d1151e85e1e1e2e00d11980c9484fea300cdaebfe8f12153800cde84afdeed47f400cf048a47de6253200c714866ccdad4b700c96e939d5bc6f6c00c9eae767927c4d600d78138802f895f200d33ae5a6dfac3c500d7231c9ea4d448900d1ce9ba61e784b200d587d695930049700d11c7d60708923e00d3bad7400fe9bd900cf0ef168ece793f00d14ec206ce8853400cb1b7f2371006f200c97c006e52d893300c12c2c233cbe25d00d10cd2d2fd1e4db00d1137f94ff9cf4600d117e1d8660afbb00cdab34b6e85415a00cde4bfcbe60741500cf02c4aed9fbb4300c709205bbe8b3f800c969a1c53e5002c00c9e5f58f750559600d517b78aebe6a1700d33944d6f53561d00d3a8e8449f16aa400d1cc2d522ea6a3b00d31f2688d1fe41400d11ade6f8e4435600d146ee4e5aab4bf00cf0d2bcfe880f5100cdf452c20c3694400cb1906376244f5200c70c375ab9161ff00c1220a6a62454e8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨415,87092,0xcd7af6dd25d54ab00cd83c3c2f4599870000000000000000000cb2bf65e717c61600cb506c03a58512d0000000000000000000c3d05a5e6073e2100c5e81082dc8af6800d52ca37ba0d980900cfe2d990cddc52f00d3b20801e404f5d00cf522bc7b10cb6500d316301eeff1d6200cd89df43491d6be00d12e6d0cd516a8200cb689cbf5be799600cdc861fd14c844100c75cb8b6963989e00c5bbc837fd1b73700bd6f7f840ec87c20000000000000000000cd75ceb0546c9c900cd7e91fdb1a394b0000000000000000000cb2627c329e795400cb4a790ae3aaf4f0000000000000000000c3a9b7fb71404c300c5d4f66264de83000d1b5fe43d791a4b00cfdd88da97a1f0f00d13dd5495ef404f00cf4e3d08c25b24a00cf98e8c7a80d9ce00cd84a6f477960b700cdbf3e86055e8f600cb6292b3241eb1900cb540ffb934298000c752b4569c936aa00c34c19cdfce20e100bd3a90a245683b4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨471,89300,0xcb0188c4fc56323000000000000000000000000000000000000c7a0063f1affc09000000000000000000000000000000000000c18d76b45a5e11c00d1abb34a06ed17c00cd5420ad2c9f29e00d12d489eaeb67c600cbd0884878bc27200cf77dee9b99a70700cb064478c7ce11600cd8c63930d50dbc00c7c975e736efe1600cb1c92a053dc35000c36cf8c473d658300c30c66a1b2af56100b97ebb68c7f195c000000000000000000000000000000000000c9f6a0a22d69be2000000000000000000000000000000000000c791db11528272a000000000000000000000000000000000000c162054d5346b1b00cf3816c51989b9500cd4dcb86bf30fb400cdba0b843a730ad00cbc71d07006971f00cd14b7701ecf56600c9ffff6d5f8fd7c00cb2596c67cc619600c7bae4fcc8f862500c7a8da7bf8b104b00c3558d064ca929b00bf896722ca6047900b93912e2306afd9⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨457,90980,0xcba4772ca6d8fa900c9b9329b02bf45300cb240612efff6b300c925ab86a2a047100c963762614bde9000c73d45249a4fa9800c7684bb1155dee900c3f6bd3e983fca400c3da5b26f8d4abd00bf1a905a78acbb500bbb682ec673fb7a00b3fbaa67254fe2c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,93016,0xc357dec3e20760f00c36318dc79f0ad400c36a787c3e65c9f00bfa2a8fb66210d200bfe9c0234784f2c00c10920e25dd286272b7b90a4971b733f00bb070177fe308a800bb5e79b2faf962e00cb61d62ef03d0b200c714a5f5832aca500c9da860ac88b1d400c5650e0950a4e8f00c912c7e2c32a38800c36f7e82cf79dce00c7011034a46d63100c115fafb6d78b9d00c3213e9e8afb88a00bb9401ee369721700b9d26999dd77ad600b1733df6f5d34e600c35e5b0998436f900c3699522302cbbf00c370f4c1f4a1d8900bfae11a97d01a1000bff528d15e6586a00c10ed5396942d0172b7f9ab415501c2100bb11732064fbe8100bb68eb5b61c4c0500cd71a530a918c5400c71900d0fa540c100cbefb967e3e0d4700c56ac36fa96682d00cb1f0eb0f4c26b700c375fac885b5eb900c90c8c5dfe8606400c11baf5278e903c00c52e2adac05125800bb9e73969d627ef00bbe74031ad4cb6400b18fd8a5c3d6e45⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨623,94659,0xbf8eab944aa227c00bf9ae7b83bb31dd0000000000000000000bbfd8d57b19f97e00bd2744fd14e143e0000000000000000000b569a457c50e8c000b7665413243d90b00c7a409d0a9af9d100c3460a987c163af00c714faaf6bee84900c19db6de3dd6b5700c53c3c94c55188800bfa36dc26cb7b7b00c329c959f43604400bd42449186a814a00bf70dbc369929ad00b7fa98ea0dacbb600b737a7cea40862000add5c8d6eccabd30000000000000000000bf9f0d8f0a94ae100bfab7017c37f4800000000000000000000bd0dd01aca659ae00bd36c37f85a5c1c0000000000000000000b5bb1da7c4391ef00b78aec587196c7300c9b6ce00ec4465e00c350e159c13f2e700c9215aa2a250fcc00c1ac2aa93c580d700c74a5d89aae25d000bfb4104a3cd1cd900c5371748e90f2e100bd520d5ecdbb9a700c1815694f49a17900b9109498c30229300b945945def7c81f00af25a498762b8c1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨711,95140,0xbbdaf4764b52a04000000000000000000000000000000000000b94ce33257b9af5000000000000000000000000000000000000b33101ba4829a4700c3e6902c1785b7d00bf78e002ee00e7000c33fd7a62f104ba00bddd5c7b7a8563f00c16dd3c8ad307f700bbe6189e7d1cbb700bf5c99643ea321100b976ebc5821945e00bbbc80c0637a00700b50daf70854438f00b37a1aa0ccf068200a9f9609cc862823000000000000000000000000000000000000bbfb91859578330000000000000000000000000000000000000b96c5d7bd659a85000000000000000000000000000000000000b381519ad02623900c5fc4d3d0fd2c1300bf8d747dc92aafd00c54e21d8abca96000bdf9578f5d34d2800c37e2beef46d5a200bd038380c50d9a200c16c2c7ea92f8ae00b9977df25964b1f00bdd05cc0fbebc3d00b537581f1d82b8f00b58aff315c1865b00ab54df9a1bd4183⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨815,95156,0xc325d8536a1dd7000bbd7625b045e4f900c1823519f03ac2500bb2c7a46aed92e300bfb8e23058a283a00b935014c62dadff00bd9f7a3a95b606b00b5d9813351a74f000b9fb4b2e72754c700b13f0cd9710edb000b1a64a8e301a9b800a75e40d2284b307⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨467,100501,0xb5861863b77a34000b5929d426325e1200b59ad6204b370e100b1d9bf0bf8b66da00b3118320a10d29b00b326637f761b05172ab38e8fb4f8a04f00ad40c1c5d7203e200ada8141293acac600bf08eadf9fc9bfc00b967e554e1f4a0c00bd49922eee465ef00b7af59e2fb532d500bb6427ffdf91dac00b5a0702866a909c00b93d5fe8507d89300b333a2d7ff0e5fa00b56e694b1e1f34400ade74fe04b5297500ad671b7f62449fa00a3fa41e96818b65⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨309,101306,0xb1dd348388eefab00b1eb007e0bfcc6c0000000000000000000af331281bd2bf0400af5e80e842df7990000000000000000000a7de27c85096fdf00a9b60a8a681ee3d00bb4328dae523f2d00b5b0a7a24bd0e3c00b98f9bfd32f7b3a00b50226d9bc3d82800b7b04e62aceb85700b1f49c7a94d1f5300b5895553797e03300af7b67fea4553c000b1eac4aca30fbc500ab338a7d4df8a9f00a9c978275154f9f00a134028b04a389d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨364,101345,0xaf2cce1d3a99a6a000000000000000000000000000000000000aba0d41c1701fbc000000000000000000000000000000000000a58a2f6fef946c700b78bc21d5adf37a00b306eaa6ac26e0100b5ea048477d85af00b13a9ed71aa871d00b50a7f872068f9a00af334dfc053a04000b1e92071c0efa0100abcfa1b99db864c00af326cc1daa8ff300a74bdea5dafb26900a70ef5969939f4d009d4e6d163871356⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101585,0xb3ec180dc0dd8cf00af43bfaf27e88ef00b32f9cc22cff8fc00ad81d2c92267f9600b147d1b5597e1e800ab7486a27c317d700af26702af63bb3500a90b35edda83a7f00ab5af0a1f53ab7d00a33e61d7c4c432100a32ac5762c71f690099421efbc8f0914⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨304,102794,0xa799f4f092e025f00a7a72396c89964400a7afcbf64cae43600a3dda74ed8dbac700a5149cad6f6a12a00a52a243bfac34ba729d1d1302cefd3d5009f311dba3d41bab009f93ac7034b383b00b1328cf7416fc8100ab8d209c46d597b00af74aeb1fb0bad800a9d10d2bf6b352200ad8911b7c4a31d500a7b5b1f656da0b400ab53ffcabb29d7f00a537cdabad544c900a775cb826575c56009fcffdd7e2b69ef009f584d94fcfaa910095cf5d1245e7476⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨271,103790,0xa3efaed224f71fb00a3fe3125f36bc400000000000000000000a13234656f12a4500a15e8ea00dd23fd000000000000000000099d4a67ce0b9a00009ba5e4d77e1361300ad7319fa74d275000a7db55960d377bb00abbf94037553e5d00a71469b827a0f0800a9d709cc9ef6c9200a504261b04eb75800a79ef6d5b4b3b6b00a17c161d4653aa700a3f0f705cb294fd009d274e3953ea786009bcd00c777a1fe2009328567d6a51f37⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,103932,0xa135615dc8951c30000000000000000000000000000000000009d9e996287ea98b0000000000000000000000000000000000009785b0fe42ce33f00a9c1cbfea68d9c300a51e0669995ddec00a90f600992814b300a34d55994cf95d000a71f1a967a063dc00a13c2ab7bd3844b00a3ff7566bdfbeea009dce050370a555d00a136945f6a7662e009942bf217bab3e10099140b86cdbd53e008f4816181ea427e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104107,0xa7149c560f80d5200a15cb01a965f7ea00a54cff19cf61950009f9543211c23dcd00a35e7ebbfc3aafa009d7d2ed9d8bf17d00a132e82a123a097009b0a8ebe9a5823d009d61d13fab15db700953c6962169b699009532f38adbd112b008b2956428bbcafa⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104827,0x99a76888c30f9480099b4525ef99dbe60099bcf0852fdc1780095f03a4963738db00971c781b37b900300973105865abb9a2008f20c203db5ee16009146aebe95434450091a20518ef4f09800a350be75372db1f009da74e9e4d1edaf00a1918b55717856e009be6272e5348e34009fa006082a1c6df0099c2a5805be7828009d62567a769901c00973df0120f28f44009984480c6a404360091dbf33f4e2e01a00914561c0cb3ae560087b3fe7167ebca2⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105115,0x9701ab43dab21b1009708e74abb1d88a000000000000000000093426dbf994c41e00936e1fe9477125b00000000000000000008bdde607a6ddd9c008dcb077ad117504009f8f4fe9c487eca0099f561250c30f37009ddbe51f7d37f7000992039536c4d4ae009bf05d639ad2e4a00970dddd9efcd1360099b2cbaf9b5fc1300938abfba9eb94570097056f7161be9b5008f382b7dc5d843e008dbc1e4459387c200851cfe0d6e0838c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104554,0x9338d6d83c648e00000000000000000000000000000000000008fa1e09ffe73a75000000000000000000000000000000000000894b3f16e72da37009bd110774e719b000972428f2de79896009b169cdd222057f009552321abc7bd0a009925302da8cd30c00933f904db913b24009703f7742bd400b008fd1337a361c77a009339a07ec58a62c008b3b254ec08e17e00897519b67073131007bf7c4cc9e73388⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104405,0x9908dfb17f85f6f00934c9c0643eb86c00973d1cd8e66350c0091803d8e07ee68200954b24a0cad4396008f656084cf549a800931d8d9c3a6d2b5008be3e697ab79960008f377f071e9ae42008599c580a9caa100081668fa999f487300753c3b3d1c4a4bc⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105648,0x8b50865f0b01ee0008b610c64c6df9be008b6a677231338f300873d6a981041b2700878fda28411006a0087b86fd64cb7a2a007d083137e0ce8ca008138570725e2de70081aa9162be0f4f3009527d042687ecae008f7199b077f872b00935bd1ea6231847008da1366527f260e00915dc2b7db35f18008b70c762dcf3fba008f1806f1157fbd60087d213894c6b3d50089fdccb9c7b86240081ee1947b5c74f10079266989c5e099900000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107583,0x87560d3304812ef0087651b4d207b7730000000000000000000834409abbb73d35008395f072799c6e30000000000000000000778e006a2aaea33007d421340679d507009138b05de05deea008b83b3e3cbefdd9008f687b11a6f6ed70089ac386ba4e01a3008d6224f973c377a00876f1a4f56f08ad008b184f312125bdb0083c875e01485004008712564e50b987a007dfdf3bfe7f4a470000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,108843,0x835dd74033804ea0000000000000000000000000000000000007f676f82109222b000000000000000000000000000000000000739a68266fae3c6008d3de996cad7fc10087883a7bb350e07008b6a5604241062a0085ac26551cdaa4900895fe88970210a4008369e7efa341641008714aa88213b875007fb3e169888defc008310ea15424f6e6007981089411a00610000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,109814,0x893b5e58fafda900083839c9d4383d2200876398bb7f4022f0081a1c741f4c9387008552fee7cd1abd4007f572fb62859fb10081ff5b05fd7cac3007b6f73aaa9082ec007dbc50e8d2365af006feaa1c78c8dc040000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 588498699887023984530771541541674466546084070874301289484724944

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N58
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
