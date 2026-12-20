import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N37

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,37,31⟩
def factors := Factors.ofNum 5188 9459 5841

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d529131ed952ed000d529131ed952ed000d529131ed952ed000d729131ed952ed000d729131ed952ed000d729131ed952ed000d929131ed952ed000d929131ed952ed000d929131ed952ed000d17357e68fa7a8500d129131ed952ed000d37357e68fa7a8500d329131ed952ed000d57357e68fa7a8500d529131ed952ed000d77357e68fa7a8500d729131ed952ed000d97357e68fa7a8500d929131ed952ed000db7357e68fa7a8500d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨452,65538,0xd5c2f676c1a97b600d5c3b4da361594f0000000000000000000d7230a51f6e9c1200d7259e5dfbe07a40000000000000000000d73f4b44d045fb700d7531b1a4d0c3e800d906cf5003cd27300d3fee6348a7d3ac00d95ec7c9168aed000d55516c6efe107400d9d384ec4092c6100d5c43690134bb8100db3663a0e4c6b8900d7274135917e4e500db92f54b13b181600d75f3b1b7925ceb00dba22adb7f8dd8200d10b020dac5ffcf0000000000000000000d90201e9da7948700d9026fd4ad942150000000000000000000d94cd4d5a45c7e700d94fcef76537c040000000000000000000d96c42135c2c91300d9832255c5b71e300d74b127eb535ca000d72478fcf3016a200d7b9dacc273e2f300d7866cd31a42d0d00d926523425a4c6500d902bab778867ea00d986431af23fafd00d951b29682a175600d9f72a361a3587f00d991226a203ac2700d9e63a0606f3e2900d303dc26e8bf149⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨583,65538,0xd71a818b5f919ff000000000000000000000000000000000000d5ee4d0f169859d000000000000000000000000000000000000d3a4156de95d96f00db1c8c3e977b81800d7056e080bd7ceb00db3426c1c0a7c2300d71922822b2ea4200db3fb415b60385700d71b6e5a83deb4100db3126459bde39400d5f6a130be2a0e500d9c9b572139101000d3f6a0723946a4800d5221df7a62940f00cd070d57a5a48de000000000000000000000000000000000000d9433a12adfd08b000000000000000000000000000000000000d91a818904ae1e0000000000000000000000000000000000000d5dc3f5ba218e7500d96ad371f5e7dcd00d92b52f6e22a56600d9897ed6fe59de800d941ce1d9f217c000d998f285cc011b200d9444b81fbcf68a00d98767c51e6f05900d91f507b62b850c00d92538721538b1600d71dc748125ef4300d36021a5df1f57700cf232aed13441bf⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨479,69615,0xd96e00ad91a0ca100d91ce3ebfcb5f9300d94fdb30bf5fe5d00d900336a545ec5500d91cc4f7403f5fe00d798e87ddc947cb00d7a7a6e4e1a132800d7093f76390a8e900d5c777aaa9357ae00d35e0781b60d3e700cf5b7e3d0d4df5100c97f7dbac6c4413⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨334,77506,0xd55d284e8ccefc200d564646bfb6c23900d56924d6835cfa300d33f6bdd7b3a82900d364edd62e59cc600d37a4ce8b41e00648cb7d2ee7c34e3d900cf225cd0ed499cc00cf8eb7744f79b1500db9081ab58ef84000d7506c1c90962c200db4630473bdd51a00d70b88b151f8cdd00d9dfe942663280800d56c6192f8cf65700d92d295b98ae2ac00d387dca7c3b6c3f00d7053a1e9cfa13400cfd107bb563376900cddff5a0d8b4d0200c564bab78995c9b00d55dd5b65d2e11800d56511d3cbcb38e00d569d23e53bc0f900d3404324e8210e500d365c51d9b4058200d37b243021048c248cb869baa1be191900cf23c680f558ec700cf902124578901200db03db2862a046c00d750fb3b24ca91700d9a923b18d70eaf00d70bfdd252976c400d939ebdc87aef2000d56d0efac92e7ac00d78c6c06fd5538d00d388b3ef309d4fa00d55aa97abc80fa600cfd2716b5e42c6400cd3095e992e17d600c569d59928d8f64⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨559,83082,0xd30a4c506d8f1b800d30fb718f4117bc0000000000000000000cfc6f6ec69b770c00cff997d98697f990000000000000000000c921db6a845d75d00cb652458939271000d96f06efc97467c00d52c4ef3a96811500d91644d848fcfcc00d3bb2a45a420ee900d779c7a717cb92200d3137769a4eb6ee00d5b4ee87d2d686c00d10d8c24c7f003800d35e04be9e0728d00cd0b10cd9f4607f00cb03a17dcb53e2500c18ebef428083920000000000000000000d30b55ebabbd24800d310c2b57998eb30000000000000000000cfc90ecd230eb0d00cffbc0fc8f23cb10000000000000000000c925bb2fcbec6ea00cb675ffe0e0bdec00d7de934a5f5564800d52d5b8eb6d64b600d76c9a813ff87f600d3bcc25a697a61400d5f0b99716c933e00d3148463dbf1fe500d520e48ae3932f900d10ea63025e6c2b00d1d1ef2b819923900cd0c50b7934ca1500c95baf2c4d5276b00c18afad3d6554f2⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨597,86676,0xcf74695028cdb52000000000000000000000000000000000000cd34468e82d562c000000000000000000000000000000000000c5d88c9372f90b200d71e43d86589a7400d1ccc112ebc8e8600d59f3bf580b20dc00d14456f56eae26e00d50b3d5a036100000cf7ac23fc33291e00d3218d6042986f300cd5205d374d064400cfa23d36833599200c7f707c53875f5100c7252a5e0b157e500bd7ccf0cd87466c000000000000000000000000000000000000cf7684ad182ddbc000000000000000000000000000000000000cd3622b6498a32c000000000000000000000000000000000000c5dcbe678b6466d00d576610cd1c4d8100d1cf386614dbcab00d510f11b8c9bb6800d1461af6fc58aee00d3609e3909d816700cf7ce297d97febf00d180776bb7204b700cd53f5cecff415200cf17f41be29e2f300c7f9d3a4977ed7400c58c3d4cc103b0d00bd704e1a29519dc⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨648,89532,0xd306fc31930993200cf410567fccb21000d171fe584944b9900cdb21dbe04484ad00cfc6e4d7dd1effa00cbdbcbed0e4412100cdccac8e42f3cac00c978effe948b92d00cb2313ae872d10000c3737ecf89d441d00c186b467d23663600b916f042dd0a938⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨530,92515,0xc7f546871d825f400c9030e58231d05900c90895bd4c3f6e700c52317becd8929000c55864e0ec9b4dd00c576c3b07c7df1048bbf2ae342d9112e00bf475b9a64b735c00bfba5b5a019110900d102559db57d77300cb94ffb0bac375700cf5bc338dc4f87800cb0618bc6052ece00cd926ad9e74f6a300c90c5a09e762b2f00cb735fa8ae452d600c58a094e377dec100c788808478c9a7700c1005e5c80a3a9200bdf2ce53f44ec7400b569928aea1808600c7f99c4b2b1f70f00c905393a29eb8e700c90ac09f530df7600c526dfd1b03181f00c55c2cf3cf43a6c00c57a8bc35f264a048bd0c34d472a67bc00bf4da38a9cc98f100bfc0a34a39a369e00cfe662052aa357900cb97d71e90016a800cf498ccd9f74e3000cb07fcc9c0827d900cd7f7e43f8ce10f00c90e84ebee313be00cb66089b75503e100c58dd1611a2644f00c785dafa775c8e700c10382549cacd5c00bde8c883821366500b57474102174bca⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨536,94962,0xc51512c1212890800c51e14aa07947dc0000000000000000000c14b402bbbfb21c00c18624c8ae5009c0000000000000000000b981891d656780f00bba211b4e047f7500cd2d71057c00fb300c7d37ec50110f5900cb8b443f56af1a300c7265048416cb6e00c9bd561b7bc77a600c5245bc1c92370e00c797f908b9f549600c1ad77efcb96a7d00c3d9ed88ac370a500bd30c3cf22850bd00bb39718d7f5278300b1b31fdd10bf20a0000000000000000000c520084481a788400c52917024d8b85e0000000000000000000c15e034f1ac5aef00c1993588738f3510000000000000000048b9e74ba26611d7900bbc7bfc163cb2e300cff2c8bb2b273fb00c7e2b429bb4b6cb00cf47043a96eb65e00c7303b32bbab55f00cd7070d944ec0ce00c52f66d8097197b00cb51875ca4395af00c1c0b9ef57103c200c7881870eeda99600bd44326392d21fb00bf03525e1cb26ed00b1f619d1066dd21⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1193,96059,0xc13850ca2779974000000000000000000000000000000000000bd99070cf915a7d000000000000000000000000000000000000b733a0dde84d86d00c950557a0b358ac00c5038c742b1168400c7b4b1ae0cedbcd00c343dc655b7d27800c5e90996c37824900c140424d35f773200c3c23be68424a0700bdd42958ed4602000c10d3a5c362c92900b92b15a597f958b00b759fcb0bfd631100adac8206f5339ac000000000000000000000000000000000000c150312d02715aa000000000000000000000000000000000000bdc4aa04190fc44000000000000000000000000000000000000b7a1565652381de00cd164277b47e10100c51393778f566f000cb694a700b5a3ff00c3591814fc94f0000c994989ae73fc9e00c15853fc49c214900c7747e26ba9b7d500bf007c3144673ee00c3bd7b490443d0a00b95f49ba900069700bb1e3efb0af669100af2fa6e167f45ae⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1335,96466,0xc931cc859264ffe00c138b22e2ee2d9b00c78b4af19cb90f600bf87439a459c8ff00c5b7b5dda1582d100bd8581848d3f13900c38e24c637eed7400bb19c5e5c3919fa00bfc39a5892e2c1800b5526311276a71800b718dfd4b1d640800ab24bdd1e203d85⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨771,114971,0xbb6c26d0ba6f59500bb7a27b58504e8a00bb835a2a2ae8e2100b767349f2f5040a00b7a720905afa53500b7cb8c83cc00f9748af413216fef1b2100b17abb04e8fa58400b1ff683c0c00e0800c58328b8eee155500bfd156c27ee030700c3a40695a7efda300bde3b1ba0858f0000c18519219e4a85800bb899e3d5592fb200bf250977445e9af00b7e2a928e5ecbbc00bb123726835e68c00b3284d9d517629600b158414f4fb8e7a00a768757f8ad114c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨291,112515,0xb78658386ee79d800b7941b968468c500000000000000000000b39e34bd0775f0900b3e5a4ec8b4a3c00000000000000000000abb47693391f2f300add4638d448981700c18393875e598b900bbcda9d38c1190500bfadb666316dc1700b9eb52081444b7800bd9a07eefe5414100b79db81279d459d00bb442294b0c6e2a00b50aa8d540c675300b751848fdf92fc300af58bd4d0fae8b800ad75e321ec26bc900a389f892e402acf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨319,110935,0xb3b6f5b0d5c2e8c000000000000000000000000000000000000afffacf2b072c53000000000000000000000000000000000000a94b31a9ee7e46400bd9534567974e4f00b7e2390439ff7e300bbc85b22f6a5c2200b70530cd4c5bda500b9bccd2def2929300b3c293ae5699dac00b76820d340a665f00b12404ae6f9b1d500b37f0048051138300ab474a245c6d2bf00a99a77061c51eee009f73d62bcb5ffe5⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨349,110290,0xb9b852128edbdf300b504a8a43d5f35600b7f23c31dc5fbfa00b31b8d01cce27c300b5e60d14cc6c46400afe754be40989b800b382fcc77191ca100ad2a331467b479300af80088db854f9600a5f3c7105f9601000a58c1a2b033f859009b2cf796e0d4117⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨318,111157,0xabd77ced55fa27e00abe8bb9390ede3900abf40efde9924ae00a7c61106075734900a90d335501584ef00a9253a12c8a9404489f46e7cc27ef58d00a1b063110ee7c0c00a3258c5fc09191500b5e3bd0fcda264c00b11b0b0f512e20200b50e7a7e7e460f100af2f47a5e67e0cc00b301da1eaf28f1b00abfbc6581a2368800af88702bc0a313600a934791cfebc29f00ab5cd853d0e23d500a354e3e09abaa4900a16ff097125e4b300978035c956fc2dc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,112228,0xa7f7fa7a095063f00a904bae872a9fc30000000000000000000a3fcf5a1f0c70ae00a52ccf526c2080f00000000000000000009beb6492e61c6eb009f0e81da7ada4e700b303e0f5f9515de00ad2c967f4854b8200b1202dbe7ea5ad000ab3f9b18a4e26b400af11b8b64a9c2ec00a90ad4625beb47800aba7f4b9f7fb85700a54bc1303ac748f00a7a2441d0f28e96009f8e8a10d19f0ab009db83a8f554fce50093c224266f49798⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨295,112499,0xa51718d5eef7356000000000000000000000000000000000000a1363c465c12be8000000000000000000000000000000000000997f36e579dae0a00af16d3049b928e800a940106413db0c600ad350569f7a68e100a754add00c8846f00ab26ea535c5fcef00a51e8a11d0edfc200a7cf045d8720a3400a16471bdae73b8e00a3d6eed93db2db5009b7d5d8d786fd110099f1df268c7826f008fb1970bf287af8⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,112662,0xab2e6df0d220ae700a5588303440f3d600a94e930d57d1a9b00a36df78aa6c572400a73e00b3d58153700a1318169c53d37200a3eb1fe2ac2cdcc009d685119e2a22f4009fd778cfa13201c009724e49ba7dcf1c0095e6159c08a9289008b62b0fea4bc590⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨283,113726,0x9d24acec414d80b009d2f7c7218fe378009d36961355aa06d009912a2c67e252ed009945963d839156b0099629e3a8920d65488f8ce5786013ca3009300e75d688318b00935b92249e3d8a300a748ad3431b640500a172165d3ecee8900a5670b9d4cbae7e009f8312ffb24967e00a34db50dfd39d50009d3b6c6a2067355009fee739a55fcbff0099750a4d4e181b9009bac9ca220b96530093930f551b6c2d10091c952462563f4b0087d2042cb504d80⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨240,114690,0x9937db58cd78a80009942bfc2578fdc700000000000000000009534a3f1aa4670400956ca571785987900000000000000000008d2e3aabe12cdf9008f451f8bcb5dec600a35d54623b93d0d009d8549aa30e82c400a17b065d3c1ddd9009b94de82776801b009f6004b9e967acf00994a59d59f57022009d0aa4fbf4a54720095920d87d5cec71009901e0666d12b3a008fdbd9769b6e0e4008f15273a3e881b300851413e45174878⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨262,114751,0x95597805d6f208c0000000000000000000000000000000000009179e014320c75f00000000000000000000000000000000000089da1657b4132c8009f73fe5ad38923d00999c11ef1a73edd009d94404f6b8e7800097ae0b68eb3a235009b7a4dc2bf6b107009562b57f137bc960099237f623dfdde60091b1c9438036004009523fc1cbdccdf1008bcddc274bfeb60008b3b961d90ba68300810d26a792a0c6d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114708,0x9b91da4a526a13d0095ba6e0dbe3fe570099b4c25707ed8480093cdc9fc2d926c1009798129fb0a6bf600917b28a31c4d61b0095364b693bc1969008db999b0f7b16f2009126ebde63efccc00876b7f3c63581e400872a25cc3917517007ba5814623dfb0d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115348,0x8d71a2d79676b5b008d7e7b1f8e02009008d870d8e885d62b0089611e080d3d1d300899d58ae5a0854a0089bf65298d59c4d00810fbfbe58d4d310083594e8db37c29e0083c23c71eed27540097b0a4c32b7ac640091db3cf1f7fee110095d230b88da2614008fea6662869a1b10093ac87cd631c479008d8cbac784a0b7000913b079b222f5460089d4cb0c077e59e008d134be68d8ab1e00850264bcf74b296008313c2e98e51ede007929fbd67f186aa⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115660,0x8982b457ed07ebb00898ff1c549e35480000000000000000000857f88bd49c56350085c381a94cf93cf00000000000000000007d2589851005457007f870934a7273de0093be1cb482337c5008de8ad7b54323860091df8840c8be0ed008bf7a9f7a8697c1008fba3799a8e2b620089990e10cdfb9ff008d4d1687f4ad3130085f026c011a2834008940ef5ade3484e00811fc1fdd88a806007daa23fb57fa90e006f454c6d430f2f6⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115375,0x8597b7e271e342b00000000000000000000000000000000000081b12fb3bd7bced000000000000000000000000000000000000793383f642875a4008fc3d35f713b4760089eed5a397d8206008de74d489dcee7200890033df22d84b3008bc456370e4fde90085a2c4a5d04cb1b00895838b274ec2310081f5251b6c72ef800854cf1601ff6a95007bd0383bf2ef6d300750fea29f34e8e700672f88b0f55aa84⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,115382,0x8bcae2e3d13ba190085f68865b98a5120089ede31082470eb0085033f5936b78ab0087c6336fefc5a9f0081a0482da3dd0b900854e4c968df359e007dc5168e9d0c46800811ec2442b77eb1007566ca1d804054b006b3da271c32efa500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,116900,0x7d5566f565d68fb007d68a63288e8d9d007d738c0418c8cb40077e642cb90882ac007940512e217b128007966514aaa68ff6006bbb55d653293b000710f10f500cc630007173151bb58340d0087c89ce75dd7cbc0081f140183197fcb0085e1f0ea5ae442e007ff422b3f3f5d7c0083a8d1f148ec9c3007d7af8f119fc36300811df691941723500797e530b3899a7a007b746646eb181020071ae361e449cb0c0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119258,0x793018074a5e30a0079404f5a838d3370000000000000000000739cee072e672af007516a12e4dcfb010000000000000000000674df05eacf4d3c006d1783d971741e30083ad1dfe52c32a1007dcf49343f4e74a0081bafa460387dfe007bc66bd33d41f80007f7b8e553141f7b00794b0dd3118a1bd007bf550337e579f200754313c9f01ad9a007765a66cb95ae3c006dbb9edcac7b30d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121023,0x751109d53cb79630000000000000000000000000000000000006f984e1626dfe63000000000000000000000000000000000000635858efab790c5007f81a972bdb1db300799db51486ba414007d8835a2447b1dc00778f5d374a52a90007b4aa3fa4d4dc7800751ce3cdff9c3620077b14ff09d912b700710b555d468b10c00734714e4e44298d00694e27600d408b40000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122289,0x7b5089658f6a37e0075675c37924f76f0079524d079eecef60073565781bde842e00771853a9dbc7c94006fdbab75f0856b60073641093712b58c006b8a71437c5fb1a006df90ab0d4485cf005f9ba8cfbca00930000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 5504823212636081807594889168526914903684090272484403554595957

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N37
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
