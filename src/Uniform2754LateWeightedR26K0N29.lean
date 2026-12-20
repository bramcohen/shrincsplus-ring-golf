import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K0N29

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,29,26⟩
def factors := Factors.ofNum 5476 10506 6188

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d549f515adbeea800d549f515adbeea80000000000000000000d749f515adbeea800d749f515adbeea80000000000000000000d949f515adbeea800d949f515adbeea800d19c725b192ea5300d149f515adbeea800d39c725b192ea5300d349f515adbeea800d59c725b192ea5300d549f515adbeea800d79c725b192ea5300d749f515adbeea800d99c725b192ea5300d949f515adbeea800db9c725b192ea5300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨688,65538,0xd5bee7187c39b49000000000000000000000000000000000000d722546a709148c000000000000000000000000000000000000d74e58af579c3d700d9040882793166800d3f98a077fe6de100d95b1418fcd7a5200d551833f33dcd6a00d9ce8cdbefe39dc00d5bf68ce596fd7c00db32fe56095a5e700d723f742062f1ce00db8e11a51fe8c8200d75a78b083b5cda00db9a213650b622200cf97694568f0cdd000000000000000000000000000000000000d91c937064f2c22000000000000000000000000000000000000d97194211fee285000000000000000000000000000000000000d9a8f8de11098e000d76bd53504c51dc00d742195925f082b00d7e59562c1fa60000d7adf96da0935c100d9436c4bba25bf700d91ce69d2b1401100d9acb57475af08500d973ad483aff21700db14026d9e3b8dd00d9b885a991e816b00db0866887d4027900d1b625c50029c29⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨971,65538,0xd986db7746987a500d94383f2615524800d9a74fd915817b300d95b4a29873c10700d9b6d93f56025cd00d95ce58e3bdcf0400d9a1e775c4f2c2900d932d980fde20d500d93412c6728962b00d724eb08a5476b300d3157910648c40b00cd9d29719a85e39⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨453,69837,0xd79e63757cf809e00d7a48fc1cd0bd1100d7a89da6d0e11d000d5cceebb7c1908500d5f852af9c4051a00d70885ec56fe92000cf20ef3789b396400d1de9908d7ca9cd00d349f948d9808a200dd5ae8a3e10609f00d92e839372542a700dd3bb50d946f59800d90e857d9c8f6c400dd088f82d46d56b00d7ab60c3234e5dc00db81aa42f2c23cf00d7105e0d657100e00d99230ec9cbb03d00d38177b0fc03bd000d1b2e61b383c43900c7fb54abf9951fe00d79f8db5ad04dd000d7a5ba01fd18a4500d7a9c7e700edf0300d5cea496485898e00d5fa088a687fe2400d70960d9bd1e5a438cf2b5fb5c461d8a00d1e22d51eef77c400d34bc36d6516f9d00dbf070d63412d9700d92f3f49db7f81f00dbc552d1432381900d90f340ca9d901200db7d2a792c8d74000d7ac8b03535b30f00db173c34aa1911900d71138facb90c9100d9248ecbec87cf300d38341d5879a2cb00d127d0b1a105e1e00c905e15612b5aa7⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨654,77746,0xd56ce5698c28b6000d572dd6e6eec0aa0000000000000000000d35c91d2787370500d37d84bfe2552610000000000000000000cb92ff508ab824100cf1800460e8cf0800db9e32f64ded17c00d75b90796af88fc00db5076089d875dc00d713bdc64078a1900d9ee75dba668b0d00d576fbb186ce80500d93777e33219f0100d39338cc20a7f5400d71114629c9178300cfab6adaa089d6f00cd5e3a47b48152500c50b91de21a25350000000000000000000d56f1fd37b4c68600d5751b4b2fd08610000000000000000000d35f4215c2b032700d38046905c507890000000000000000000cba2fb04c8e5cf200cf1c07a8fbf9f0e00db2a8d7cebaf53200d75d61e7c25402700d9e7270d419f50500d7154145c0cc49100d96733bba61253f00d5793be7bd2e0ca00d7c6f758245721d00d39605bfd1afd7600d590fabe2830fb100cfafc89abe285e400cd00961684526f700c50b25b3cf5d843⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨694,83291,0xd30fa0ba1f8e4b4000000000000000000000000000000000000cfda3d00324f695000000000000000000000000000000000000c93d7aacf01500a00d97606af6f1c1d300d531c489115607500d91a7f3da6b5d2e00d3c11b3c81a167f00d77c5af1c71558100d313b0151d397f500d5aebe733f2f3df00d101d03b630ab0000d3420e291c8d30600cb7bfa30b8fa15300c979de80804f39c00bfce05576306ece000000000000000000000000000000000000d3124bc6ad5210a000000000000000000000000000000000000cfdfe2485deadc3000000000000000000000000000000000000c94917dbd27ba5500d90ee473d64212500d5345a68cde8f8800d79b40733a904ef00d3c51ab6c54872c00d715e988b23924b00d316604f52f149900d53cbda69b66ceb00d104baae3aaa16000d1dd559fdd44a1000cb82932886fb9a500c919193ef77d85e00bfd5a016fa59b65⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨767,87604,0xd59ac4103e2aa3f00d1ca6881812a64600d5272e68069a92400d13d04fa1a871e000d37302057a4e8f400cf63fd8d1a362f600d17e276fd3b15a500cd1e814ac24102e00cddf8557063d94500c5f56cc42e0738a00c5025518fe16a5600bb35b7d3570cc6c⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨650,91599,0xcb73d691a4342cd00cb806f6d10528a900cb88b56b81a7ff100c7a1a5beef1696500c7f2acb4bdfd9aa00c9106be180f436d00bf28c02ea42e06100c1a908e76021b3c00c3222090272ceb700d37949e78360bad00cf28facef504b1d00d300315bdfe089e00cd83a3447041bdb00d12a4808143abcb00cb8e58651fde14000cf120eeff58f27800c91f11daf825b9500cb134a1e4e1c1c000c351a003335313000c119c9a184df84400b78935124d3ec6c00cb76f973c0ff97300cb83924f2d1df4f00cb8bd84d9e7369800c7a71e14c1af63900c7f8250a909667e00c913280c6a409d738bf41f73a9255a7800c1b152d46165f5c00c3264586a7cf0c600d37e577f82bfa1000cf2af8057a50f6f00d3055f0b0dff25d00cd8655c7c5daa7300d1321f2879bf1bc00cb917b473ca97e500cf1cc7cd4e22be500c921ce05e17220000cb28459d8e68b2100c355c4f9b3f533f00c12a5e0f07df52f00b7939c9a4c0d60b⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨677,94892,0xc78e6503cec422300c79bcc895fa1a560000000000000000000c3c35d7482c0f5700c50d731b91cb0210000000000000000000bbb1cee015add2800bf054d06fb1aeea00cfb8abad749172800cb55d7b0e72068a00cf208b64bd610f900c9ad3da58edc1b200cd42d75146f71ae00c7a5246ad12b3de00cb221273131859e00c52ab51b06c317000c73f8e9b164b82a00bf84ed7afbbdd9600bd4ca10867ac6ed00b3c8552124e4a480000000000000000000c7956e9dbc1fb4600c7a2e8b45ab99be0000000000000000000c3cecae763a53d500c51361f6ffb6a830000000000000000000bbe1b7ff3ad26e700bf0fb8a8a68303a00cfbfb1773eddd9200cb5abb72f3b3ed200cf2732305dded9700c9b3b729134eeb600cd4c110b67ab01b00c7ac4d3c058285400cb2d61651c531cc00c530c79522e10b800c752e5bc90da31f00bf90211ce9e3c2d00bd5ebc4a37a53ed00b3dcb32d236a9d5⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨703,96624,0xc3afcb9905c0ead000000000000000000000000000000000000c10bac0ca308300000000000000000000000000000000000000b9534471678d7a600cbe1cd8b3494d3a00c772eafc651219e00cb363c0ce44ce3300c5ca22ebbb38d7900c9563f16bff4a4400c3bb659203416c400c732ec4bef8b6fe00c1369368985a02900c35cf6b012de96700bb6a889df18f60f00b96f0a7f838e00e00afaaf3158935a91000000000000000000000000000000000000c3c3f4133d4075f000000000000000000000000000000000000c11cc74be48047e000000000000000000000000000000000000b99778adb8180cc00cfad66581894c3e00c78122cee14ee9000cf147df4dd5826600c5dc9ebcf06156a00cd3105aa1e83e0800c3cfb1cea58081f00cb118a688d359d800c148215ea73407000c737023b5c5130b00bb8d22f849a428b00bd471eb3351707000affee62c39ae080⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1686,97418,0xcbc86b955c9a5e100c3a3110f2d1fb8700cb2370caf3610fb00c301b53f8ab2c6c00c93e01b04fb6dad00bff0d8e4d45254b00c7176b62013d4b600bd5154050eb31ea00c32c172108247e000b74a6f0f4f8e45400b92cc932bbf5a4b00abd638ad1cfd3c1⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨993,120729,0xbdf23ca5c7d524000bf039f0b1c880ba00bf0a84eae4143f900b9b1200971ec77c00bb0330ddc6073a100bb1b7adbae6108538b126fb1b74ebeed00b379c80c956654600b5014414bd4e36f00c93d280378d592d00c36eff799dcc61f00c7469dc46c66eb000c16886fdb71752700c51b4b9ca4698d700bf0f37feea8d30b00c18813594c6382a00bb2ae492a16b25800bd3e5cc7860471000b52b1cb590374a300b32ad61f8da753a00a9177c18e08d8be⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨288,117568,0xb9ec9525a02bde000bb000f1101902160000000000000000000b5cbe7407e3752200b713bff7ed52a610000000000000000000ad7f64a8e2b577a00afc2ace0af73d9e00c5233ed3ce2ed5000bf4d16a793c764c00c333d334b67a22400bd5066f19358b6300c114240523f543d00bb06e3aa1c3704400bd9353522e3811300b7325fc194d811000b973ddec8f38bbd00b1521766c11db3200af32833cb7270f800a52d914f9c142f8⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,115648,0xb701650834332c2000000000000000000000000000000000000b30c7a4a22df75d000000000000000000000000000000000000ab1b34dcaaddd7400c1176aac56ed4b300bb3faa5c6be6c1000bf2cc081773203600b94996d8de217fb00bd14b09257bbcfd00b70927b0964e78000b9a103cb98eeaec00b3390e8de9f6f6000b5916f0290727e800ad31c5756f0cd5c00ab4686e78ad0a2100a1117be09ebd07a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨339,114676,0xbd183716c80441200b73f5870b53115500bb2ffed4029c33500b54be492151e14d00b91954e05780e4d00b30baa4d7964ce500b5a3ed5f9d16f6c00af2b3fc2b86378500b17d648160af93900a7a2841fecdd0ae00a72daa6dba5c550009b7c267c7d4146d⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,115250,0xade40bf6a76be2b00adf6fd6e8c530d400af01b736433309d00a9a9a8ff431bd6300a9fe4a9fbcd328800ab1741b387b5bcc389fe47c631dd086c00a35ebf333305d8b00a3e04d2f2c9b7e200b91e5df04d483f400b34310fa608328f00b733f9dfe894cd500b14bcb1c234fe7900b5177c209c7b71500af05f42b3a160bc00b18f7e50fa8af6c00ab268e7a6be14a300ad40c00531ffa4d00a517cb85768329200a3011f62f46535d009902a61907bfc23⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨232,116061,0xa9e874ce7836fcc00a9fae05f33217c00000000000000000000a5c118453cfbd0100a70dd67bf8f9c9a00000000000000000009d6415a2753f96e009faa8310152791200b51fdfaba6a342200af419886e351c7000b333db241ae909600ad48c1e8cf47c8300b117578ab62315600ab03df22a8f5ec800ad9847067f4a7a900a72c20d9820aab600a97019e174538ba00a13f66f521de364009f33472b9f39243009529f28c59379ea⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨259,116117,0xa70062e7d1b8825000000000000000000000000000000000000a305edec9a3b3250000000000000000000000000000000000009b1071dcb44540600b1220a233232e7900ab4227d0c7f3ab100af36a2a9544c83a00a94a6a9cb966b1000ad1bf355ed95f8e00a707e48d21bded600a9a670fc1bbf88200a331de7a4567d6e00a58df2f1499bdc6009d252cc9d5cdebf009b501ba38ac3cc9009112870ccf15886⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,116084,0xad2843329aa4fad00a7471395d1d07da00ab3d550eb570eb400a54f82e55fa01c900a921a71c058289c00a30abd2986df0bd00a5a959c97c63ce4009f24e4c919dce9f00a17c2764166e5b8009797dab3647369a00972d5d1f17aa607008b79c2c0f5d8605⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116747,0x9ddca2de8ed36c7009deeb57e681a150009dfac511ffebaf200999ed338597790a0099eeb83768454b8009b0df15be4b5942008f5a7bac7db961a0093419c297ab93e60093b757fdc2c8abc00a9295eb63756f0400a346fe13c561a6300a73b23af74adadf00a14aba0df65ed3200a519c2e05bdb567009f0160e14e22bec00a18beed28d76148009b1c22980e4c9dc009d378cd2756b33100950102050b9dc35009111e0fcd5ea36e008178e8f390ed4d7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,117406,0x99ca1b748a039800099dbc3b1ccfe0ce00000000000000000009593754418036890095e989859553cdd00000000000000000008b08e2a5573bce4008f417fc4492383b00a51cbfb01c12418009f37f2a5afb53dc00a32c3f148bbfd6b009d3a2ab0486714300a10c2409ed813140099e7f08c0d789f2009d7f61eeae870e60097111867cf2477b009949e3a6f387dc800910248c2ea04af800873b76e5d5d6dbb0077ffdab1a37cc70⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,117463,0x95c39856f43ce0600000000000000000000000000000000000091aabd827b0029900000000000000000000000000000000000087050d146e1a86100a10ef3b645265dd009b28c2af1de0af7009f1dcd8b05e470300992b35dbbb7a478009bffcdae3ab3cce0095d17a724c231a300996fd50873ea9e60091fcdc3628a49e500953f4a3449728e0008b75ef291df4655007d092a4900d414600000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,117709,0x9d013d7d1cdef540097197cdfda67f2c009b0e45e79992dc400951a3a062b3fb4d0097de8ba101235f20091ae1142ffd109500954bd151a9432e6008da5200e07d39a0008ffbb6eac1bec7400832f638e45f8d4e0000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,119383,0x8d43ae59592cb0c008d5790c1c8515a2008d62d2f66371d8c00878de45497a0a6c00890eb000b45bd6100893201d952ba0c7007976e1464a970de007dca6c01a998664007f39c89f44b64150097dd3ffbff74fc3009303850b5deb3650095eb1863f06d635008ffa60ab3bc77d000939f5fd7d7aed40008d6a7ed6bc15587009104bf6f59fcf13008948520d3e6ff63008b15b6f629822b5007f6bc85446231570000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,121939,0x890901fc9cde2e700891900d630e2cd40000000000000000000831f60e08dc1d7d0083a10158afbf8850000000000000000000751a6020546cdf50079d8b5d8f9b2c1b0093a1821403dfbe9008dc1dc51691fe080091a378bed9c51a9008baafa43af8c0b9008f576f378768837008923963d01c13b0008ba29b4349473090083f0c5fffbfb4c70085dbecab951b1a8007b771f060c9daf90000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,124152,0x83b0469bd42fd6a0000000000000000000000000000000000007df033935ca70a200000000000000000000000000000000000071232d41e92d030008f5b622bd655285008973530ff9515e6008d564bf3e59f0a8008758d2a9773f195008b114a4325607600083c669c574e73840087454c8f2a53b63007f652e164c78ecd0081885cbb55ec70400771a8ea36739dd80000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,126112,0x8b156c7aa19319e0085267810771117900890c8318712d19c00830bc867780ea750085a144f6a30e6a5007f52575d33895880081db7b4e19a8b4b0079ba761fe17fc64007d19192fde6a317006d5c185cad62ddd0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 3256736399699613179651944197528707456035624549643730765266559182

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K0N29
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
