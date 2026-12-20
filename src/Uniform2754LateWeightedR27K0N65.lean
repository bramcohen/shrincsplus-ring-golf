import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R27K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,27⟩
def factors := Factors.ofNum 4268 5156 4429

private def p27 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d343dd4f202e73b00d343dd4f202e73b00d343dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d543dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00d743dd4f202e73b00cf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g27 := p27.grid factors row 27 Table.last
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) (Suffix.last _ _) ck27

private def p26 : Recipe := ⟨49,65538,0xd5d2e480bc1f5ee00d5d3a2e4308b7870000000000000000000d72e2665557a4c900d730ba715a7105b0000000000000000000d7502956d649a1700d763f92c530fe4700d90fefbc440c7bf00d5084270dd50a3900d96af9a96e02e3e00d560df2e9edab5b00d9e3fe6d99f23ca00d5d4249a0dc19b900db41db289dcecfe00d7325d48f00ed9d00dba447f97f1062e00d770192d7f2974900dbc1a4f3a64f3b800d3014924b4430f00000000000000000000d721315a67df10600d721a92ec08599f0000000000000000000d776052f8aa4d3000d779440babe46590000000000000000000d79e9795ba4f49b00d7b787f4369fdb900d5757685917281a00d54790efdaa387500d5f2726bbdf554700d5b54dc5489930300d74c2c9d4d6d7c400d721fad257604cd00d7b933bc88d711700d77b53478bfa51d00d91e29fa81b9cc900d7c6cb3db06309400d91ea63f9bb732b00d3157a89b2860d0⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨62,65538,0xd735c95a54a98a1000000000000000000000000000000000000d716396a6b48e4a000000000000000000000000000000000000d5154a4227cb94f00db33022d04478ca00d71a3e37f76fcec00db4de9bfdfe79f100d73105c351dc31d00db5d53bfbbcb2d400d736be317021d5900db53759adac232300d71a87a73fd6b5a00db0ceddae6a912200d54026c3ab5d64000d735dcec86fe88b00cf738918a101da4000000000000000000000000000000000000d77fb7773587538000000000000000000000000000000000000d7582e463216ccf000000000000000000000000000000000000d5537420aa9a85200d7aab0d9653228400d75ddf7c24e5a9a00d7d0b398c756eea00d77a06cb65e616200d7e6e4c435cf88300d780ebaafbdb80900d7da3de053a1cd300d75d99c244a651500d77700a43a0509800d5896832b278d0100d39b509646bda9000cfbc7d5c4d5956e⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨172,68868,0xd7c59c3ba6e28d400d761932415ae9bb00d7a66b0f2d9c63b00d7438550ef9ba5100d76f2cd4bde0e7000d70a9b398808d0b00d71e02e60e7ab4900d5724304594876600d55730fba708b8700d331858413c5b3900d10e77a0eb9bbc300cb80982df35e27d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨344,75860,0xd503080a31cabe600d507bf9c57f703b00d50ad8b57017c0300d30aad5d53f0ac500d324db19e779c1800d333c5a8c71320d00cbea1abc7f8f0a100cf28c79d784623100cf875b29ae0dd7500db0e42ebc5dd72a00d5c97628b39466400d9c41461b27d93c00d576f4729adbd9f00d95a676b89043f200d50cf50a867174300d7d0956f8fe8fac00d33d3cc7822de6300d5cb64dbe4e7f6600cfc13cd4dd8066b00cfa43a0a5b0dd6600c7199741c8a4d2f00d50147cf492b78c00d505ff616f57be100d509187a87787ab00d3085cb3eea901500d3228a70823216700d33174ff61cb75e00cbd8130e76d5f5100cf2445b1f617dde00cf82d93e2bdf92100d77dc18243f339900d5c6b4c4e06e32600d7407ecadef5ecc00d574a9dda77084000d5ec99fcf5bcd1a00d50b34cf9dd22e900d54bd2975b3ca6b00d33aec1e1ce63b500d3494165607559000cfbcbae95b5221900cd1972a4f6b21a000c70a4d983bbae13⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨499,80841,0xd1bef1816cbfa1500d1c6bba42fe87e10000000000000000000cfaa4bf2afde59300cfd123b29a095490000000000000000000c98cd175af17b7500cb8fe83bee791f800d9144fc278a50bf00d3c8ce918ad11d800d7b0c5da507f86f00d35d7c78c1951ff00d7338c76a30e9b100d1cc1e74d300dfa00d57b93a46a47b7000cfeabf40f6bcb1200d3518ed07bcf21c00cd1947d24bee4de00cb8d34944cb9d1d00c35ee3e63f2e5640000000000000000000d1b80d0c5469e3900d1bfccd1940ba830000000000000000000cfa1527bff2406300cfc7fab85596f380000000000000000000c96b62a43ec601800cb7dcd65e92b29200d5880458571330600d3c2f7465bb472a00d5344c115df149c00d358c8f9e9fcdc700d3b7771fa88893000d1c5289264ec10500d31075f6a5c251200cfe17820206ae8900cfe69300da525c200cd0fcda42e7021100c914d0244269be000c3211f0feddf18e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,84387,0xcf5b13f6948b15b000000000000000000000000000000000000cd3ba7fbfce4d75000000000000000000000000000000000000c758aad0309d77e00d5e208e0fc08ea700d1880ff4350fe9000d568da02d4972f000d11dd2f70dfa3c200d3e4ee7297f895900cf60255b9b17e1000d3167b2df3cb1ce00cd54717c6b89a2000cfba597524bed3f00c930b514c4db2be00c7ee6c5481ad0e500bf6ea4f6b2303ca000000000000000000000000000000000000cf5157832d7943f000000000000000000000000000000000000cd2f5ae56103e4f000000000000000000000000000000000000c72f767ca949d3c00d356f31398c161300d17f87b0a454dd500d301f0c4a3075ef00d1170d4f9b8e5a100d15bc799f9cf1ca00cf5658f2ea10ee100cf91a6d4aea6d5400cd47d8e6d05684300cd40e338a9e2dd800c919bf0df59b33600c55acf984b2243a00bf243cc03866051⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨427,87457,0xd10b4807c68b95000cf225f76244d54e00cf8329bd466bc6600cd94366579e910900cdeffa12228e86d00cbcf46c496d6e4c00cd0a6acb3bdf88500c98af7ac5ed05b700c977f81ff8499a200c3ea9839ef536ed00c19376e70f3882500b9f23c3eb7cb18f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨290,90532,0xc90c3c4ce6cb01a00c9146eabfd1b13a00c919d0d279c27d600c559c4c85c70a8600c5919e9a03f69bc00c5b1714dc63928e80bd9650e7a808b9800bfd464eb585960200c1362170ef67f6700cff951da92a36bf00cb8f816ed5152ba00cf5cbf630074aa200cb09f7a0a69839600cda28befac4c90500c91d7bbf2c1959e00cb9858a175c7afc00c5c5a2e8ac973bc00c7e795a835e3d7b00c1649a4275d771800bfbbf3a8d8a52f000b7749709d16b15900c90ce66da59b4df00c91518ccbbeb5fe00c91a7af33892c9b00c55afd8c993722800c592d75e40bd15e00c5b2aa1202ffa2f80bd9da117b798afe00bfd6cffeb5197a400c13756fa9dc803600cf442ea26ed00e900cb9057ced95aac500cdc2394c251e6f700cb0a8841151bd7b00cd0f8d43b2258bf00c91e25dfeae9a6300cb0ba1b7a94f65e00c5c6dbace95db5d00c746ebd25fa5be100c165cfcc24377e900bf26a9ae958652500b7783add7bad727⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨376,92856,0xc545c372999aff200c54f17e6f85d8470000000000000000000c1b69672897dd3600c1f790999e6bb1c0000000000000000000bb64c49c7bdc9ff00bd483af8843caba00cd41444d89f47e300c7f6c345321ed4c00cbb09c5b4525d3e00c7464d151387d2500c9fb3bb416fcfa000c55596485357aaf00c7ed81ce1ac206800c3116c040ccac0700c540c9b2c22fc2600bdca0d791ce0cee00bd424152396429e00b503b2d8f704d4a0000000000000000000c54e19b581b162700c557721907e18c90000000000000000000c1c558f9f7e29dc00c303361a145b4b60000000000000000000bb7869a46cab29700bd581b1a28c45de00cf6ad644126e40d00c9010830780f11c00cde89696947858e00c74db22e77ccdc600cd1e6ee6e23b3b000c55df3288daef8d00cb16ae9cf2fc30d00c318e1c5fcfeb0200c76a4bcc039030700bdda27f485d6fcb00bf6bf405fd113fd00b3ff77aad036cbe⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨805,93727,0xc193e720827bb2e000000000000000000000000000000000000bf27ef4354be74d000000000000000000000000000000000000b9319ea146512b900c9886919dbef16b00c531dc6d21b163c00c906413db39397b00c38a8a2b16e722c00c732959e5faf1c500c19cbdcf0d1de2a00c52c60424571bfe00bf4a6a7bc00099f00c18f5d014abe46a00b9fc5094cdcae5f00b990b92dedbcda400b110886ec9b4d5e000000000000000000000000000000000000c1a9716a841728d000000000000000000000000000000000000bf3cf7416fba215000000000000000000000000000000000000b960733cabe735000cbbb2fb3548466400c53f8eda27aeb2400cb28306ecf7010900c39cfe87aa0d7ec00c95a413a7dd0a4f00c1b26b492381f9900c7533e36d8ae17c00bf5fdb971d4f82700c3c309ea158a25800bb19e9cbd5f143b00bbc49323ff1fea100b163d1621346d78⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨894,93959,0xc90bfda2d77e41000c18c4623d94a90b00c765484b37bada300c10024053ea7a2800c59fdb5b22be63100bf0d2603837ca0400c39239414ee283200bbaa44eed54ea3f00c100493386e1b3a00b732862e58fa19c00b7e9350877f031e00ad8322f1ebdf2de⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨531,99189,0xbb5dc98130918bc00bb688fe7fbff80200bb6fa38ba0f22dd00b7bb0f30258c74c00b7fc814cca5b95300b910e5c83c750b380b1419eb0d198f1800b34123d0c8c207c00b3a402d916738da00c3c34f838ccc4a800bf351734003403700c31ce9a44a851cd00bd788a27bf004d800c13a0fe524629e600bb7475cd981f7ee00bf1f78c1f98c31100b91cbaa4052fda200bb5b5860cc8484700b3e0856916b8c1f00b379d3a856f7f4000ab1fbb90e870695⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨320,100102,0xb7bc924b9d6710d00b7c8c553ed53b580000000000000000000b52a845b0b5b58400b5521b13c2fdf780000000000000000000adf9e7482a4859500afc528267a6b9e600c11f45055c385b000bb82fe45c2753d800bf68170e0e321c600b9d4d9a66f12cc700bd8cdf8b22990a400b7d14339932df0800bb72462d942c70800b56c6d371c9dfbb00b7e10aa4e3be38000b1389fd4b6156a200aff6f3b4da3bd5d00a765c1edc935391⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100202,0xb522c2582cec489000000000000000000000000000000000000b1a2c4bfdc6c924000000000000000000000000000000000000abb065543face8700bd6e42d78e9aa2e00b7e96939ccc3ff200bbcb67aadfff1dc00b72913bc3f35fc600b9fca32936250ce00b528af2de8de76e00b7ddf53c20edef100b1ce60b6ba3905500b536d3f40c65ea500ad60fbadd9f682c00ad3ad9bcdcbf3ea00a397e2685a16b71⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,100487,0xb9d9f6a8a8cc8b600b5397ef9205865400b9281a792595c2400b37ad9c64274c4800b7454ffdc55c7d700b175f98c8334f7d00b52b562babac27b00af16274ee80ff4800b16f907a3c9764500a96815a0b8209aa00a96e405b9bfef7f009fa606e1bffaf4e⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,101674,0xadaeebab9862e8400adbc2771da947ac00adc4d87027563ca00ab06eb54afca48400ab2e407c98c458000ab44a9c11e1fefb80a363862d55fc0ed00a56a9183f2dd71100a5da08fdb6588e400b7338bb5be7857700b190a74061f670b00b57abe3963c73c700afdc0e867e30bf700b396ee4b8c3211300adcac44fa914c6000b1699b08efc488200ab52e26b2f8234e00ada2383a845fe4f00a70f20784641c8200a5bc69069ff080b009d422e2b8b5fa43⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,102598,0xab10525888f880300ab17d410d205eae0000000000000000000a761a304cd7b26700a790f3f6a439e120000000000000000000a12bfb2078fa77c00a306cb5f175f7eb00b3843aeaf3c435f00adf444b4af53bf400b1daa7dee213db100ad276b21b2e2a8e00affd60e67a157da00ab1d0db05049f2800adcd5286ce9085a00a7b06b6c8ebe2a400ab21919cb38037a00a367d9cb4130ce700a335c05897c66fb0099ab799be97e433⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,102676,0xa76363d1559501b000000000000000000000000000000000000a3f337122b271030000000000000000000000000000000000009f06020b0610d3e00afebe06d91274e300ab3ab252cea724800af2d04b731496f200a974aade798997400ad44f1a1de6906500a76aa98c5dd9d2700ab299fb410f69be00a5139693acc5cc700a77a6bf653d9579009fa18e7c2238272009f8e48590f832480095f5ed865fd1903⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102801,0xad3c952f6e69d6600a791a0dfc0cbbbf00ab82c82233e221a00a5da990e995528100a99fb7978a2e8bf00a3ca90caf304bed00a7770a00125a4ca00a14f7f45b06d69600a3c7513cc9c8646009bb9511b4416eaa009bd76f717be660a0091f0e142a77cedc⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103438,0xa1004c9852e3c8c00a1081110fea795800a10d40127c791d5009d339378fa08c3c009d61557cc3b1099009d7b33a97894b9d009520fdb219a43ac00978ec3b5ac36eb1009907142f54e579500a9873b558fdb4ea00a3ee477426f118b00a7d8c4e1586fde500a32019ba76a340200a5f2a9b2ce41b0b00a110aedb667597800a3b32f94883a56d009d8b7560752bceb009fed84e2738b1a500992f7a66585e989009752fc143715b63008b2f5ece854fa4d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104067,0x9d26b49dc45362d009d2f71e09d342470000000000000000000996751bb21886a500999df50f14cede9000000000000000000091012fe027497d70093a34fa5753c13400a5c27932c6d8f1100a11b8114ee0c8da00a50ea3f0fafcc1d009f48cd21c7f16aa00a31c796aed9222e009d3570805a5d1cd009ff4bffb9d416840099c1c24ebc78d66009d26c93ff69af8f00953fca135f9900e008fa5bc08b15604800838dd715570233a⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104363,0x9952bb0b41bf36c00000000000000000000000000000000000095a6dccf97102000000000000000000000000000000000000008d033c09fded89100a3005b34a140087009d4244085ec59ba00a132e1b4906ae75009b7432d68f3dd1a009f407fc204a1bdc00995a9bcbfcd3eb8009d159e67078658b0095dfef5c8ae9c54009934dea779b88c1008feac57d938747c008770d20f3a0fc0700000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105311,0x9f1e664167fd871009966ac5d4575ff1009d526c65dc742d60097977fd88880ec1009b584149b90a81200956cb89e5407705009918e3078bf3e740091bcd44a98e2b7e009506d0e504ee96600892d4717fe4138d0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107819,0x9133352af1ee95f009144121e1b3efc500914d9e637c10c6c008bc90e177cc7bc1008d304ea61e81cb7008d559d6fecb9e18007f744575061adc70083c73b5db6b932f00853799a4852ac39009b3049cf62e11890095794eb564c17fb00995c5d6cca4671200939c2fbd90ed33400974dd0246b34d050091541fdd83be07f0093e4e8d149ada17008d6d2f2a46ec72e008f4062814854dc20085694047e9f9fd60000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111171,0x8d0f4df169a70c1008d1db9266d29f72000000000000000000087711fd33948cbc0087fd1f35c22674f00000000000000000007b1869190e19b16007fd56bc0e335bdd0097280e3883df09300916a4ef1db30ebf0095477cd91f33964008f7ca31eed15d5b00932bc7e7bd5507e008d2747c95db4c00008fa14d670c3b963008929a94108d5296008b2976510245b7400817482c6c7ed52a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113832,0x87dbbd3c19f574d000000000000000000000000000000000000835f6c437d72f910000000000000000000000000000000000007721268cdee320400930c45bcc518737008d44f149c500fe8009121801087306e7008b4c4ae37bd03e2008f0166f01d973000087f0d8f69576f33008b5e803788b6f200083d855350d0dfe600870868157cabdfa007d189749457116d0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115763,0x8dcf2a11d2e31ff0089166e30d250ba0008beabcd7e91d432008716eb69bc442300089a96f91bbfb34d008392373fafd8e81008716d524f409155007f4c8d0e394ea690081907fedee12a80007359ac426da13f10000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 131616417354878298277251326496215113441605407478752043087088084720

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R27K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
