import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,49,26⟩
def factors := Factors.ofNum 4932 8418 5500

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨282,65538,0xd5caed5c00328fc000000000000000000000000000000000000d72a9c2d9d7ca30000000000000000000000000000000000000d75a8121110033900d90af3f5871ae0100d503747cc7fde9c00d96450785e0c8da00d55a719d941424d00d9daf9edd188f3f00d5cb6f11dd68b2f00db3b88dc8314e7b00d72c3f05331a77100db9a8c801fca68800d766a1223d19c3b00dbaf4d5aec7eed600d1726fd7b3a6dd9000000000000000000000000000000000000d7d1ef56d4f68dd000000000000000000000000000000000000d92eff57a585441000000000000000000000000000000000000d95ed1fe0231a2b00d72b481f05fee0600d707923c4eec19d00d78f6e33c515ffc00d75fda934ee16bf00d90a1c0fc0a103500d7d274a0c696ff500d961148fc5b6cb400d930adbd4db3c2e00d9c84c7ced0eee900d96b47a13692a7600d9bf708be0f412400d3438fa1e6ea884⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,65538,0xd948c4b8588c59a00d90f84572dc018500d9650e300760ae300d9247130eb17f7900d9742c86c3cc95e00d927d94659164ff00d9669f1857be04900d908a20c6c7213300d912686a7122e7600d7143418abc8daa00d3b2c1c0259632e00cf988e2d2da7462⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨445,69333,0xd7770ab62fd220c00d77c46bbc435a6f00d77fb6d24a8e34200d5b8f10bafee00300d5de5cc2071661000d5f3af25b3ee8f000cfb6b3cb5e49c5a00d30b352d82a7e2e00d360b55ea4ac92900dd2f04cc1d043bc00d908d7ce5bc2c3f00dd166a87e7a4b3900d7dee58934f57d700dbda0c545ae67a200d7820e6b647565a00db638973a8bd4bb00d7009b6c37271cd00d98c3bf9c465c0100d3950920154fcae00d397f0da6e2a9dc00c9c6714917c378d00d77733c1dc31e3100d77c6fc7709569300d77fdfddf6edf6700d5b92e456343aee00d5de99fbba6c0fb00d5f3ec5f67443db00cfb7c47043ebd5d00d30b7956bc1066f00d360f987de1516a00db5b46fa597d19300d908f1d33d5710c00db4014aec2308a200d7df1591223554f00db11503e9571b0900d782377710d527f00d99bbed964773a700d700ba0910d1f4200d7cc0010e41115c00d3954d494eb84ef00d1b7a7e28c6e43e00c9c890fa40adfb0⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨631,76776,0xd5650f6d5c2cc8800d56a65262e6cff60000000000000000000d36c3b61084a24000d38a636fd32f3de0000000000000000000cd4359fb44c7af700cf578055d2237aa00db8006363bd9ac500d743ae16bc180e100db3ccf4207c984800d70550cb18fa49a00d9dc8165335e11e00d56e12d3c904c3500d9372e38187b53f00d39e35d99ef873900d723af6869ad36700cfea5742bb0e0a700cf353f15f10275c00c70d3bd306225800000000000000000000d5653f3c70a27ec00d56a956ec17fcd50000000000000000000d36c3482490f4f400d38a5f055cab70d0000000000000000000cd4084a9b308b6f00cf562aabb19f06700d9bb3010b92af4000d743ebd1a75318c00d96f15f4f72ea3500d7057eaf843d1c400d914ebf13e165ba00d56e436f22182c500d76b6425024859600d39e32fdd834b5500d555dde3beed0e700cfe90e71f059a9400cd5e3c2fac950c400c5d93c5bac2b773⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨549,82032,0xd31f0aa19d44298000000000000000000000000000000000000d10bdf70ac052c7000000000000000000000000000000000000cb0d9b59c284f2400d973c043567739000d531a9401cb3d0500d91df291d74cfa300d3ca38706e1142800d78b4441c8573f000d322e9f2f083b1a00d5d17897e76492600d11ff68aaacd1c300d376cde6707122d00cbf93bd43706c8400cb717952c7b309b00c3064ac1bb5f2b9000000000000000000000000000000000000d31edd30bb2234d000000000000000000000000000000000000d10b04fc19f3d83000000000000000000000000000000000000cb055c1d5e4147200d7aefeb802aedfb00d531d9d7862e89900d74d0f56cf83aa800d3ca55371c00fb100d5ce0077828d89800d322bcfa99a261200d51197b624ff90a00d11f1ccae5d348b00d1bb3a71789deea00cbf0cfea9a9525800c9a61932cb1b5bf00c1d0cc74862966e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,86171,0xd55f7969bd7d60900d1e723519b45dd200d501acc4609193200d1582c36815b0e400d34dbee7018de6800cf90e007437e7a600d1687d6dd97311b00cd59e6141d0695000cdf59e8251fc35600c7a034602cbe31000c5cb4928c10bc6800bd96f78c7518e7e⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨420,89911,0xcbcd9394fdb849e00cbdbc30ab3cf20300cbe51414ab6d84a00c9261a06a0344c200c957038eaa147ac00c972e227b11f79360c14311a821a2f5700c381340b95fdfde00c501056cba3ce2100d3ad103bbda669900cf54415697abed400d32a04385578b8800cdc7e6cacd2ecbb00d1678ccbb5dcd3e00cbeb6cfde6293eb00cf5f173d05af4a100c9849183d3e621f00cb9cb621bb41b4500c528724ccfd047f00c35b6077d4e606500bb152317d25570700cbd19d520055def00cbdfccc7b66cb5400cbe91dd1ae0b19b00c929d53f34caaf500c95abec73eaade000c9769d6045b5dc560c15876795e41fed00c3887168037cf8100c504a41af0fc5f300d37422321c1fd2a00cf56bddf50c26ac00d3041341ac40c7a00cdcb4c513187faa00d13b6c2571485fb00cbef76bae8c6d3b00cf3739d32953c2900c9884cbc687c85300cb76cb52121423e00c52c10fb068fc5000c33808d7fca6bb800bb1f6f250835bb0⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨487,92709,0xc91347f9290818e00c91b52ea7bf9d550000000000000000000c56aa83ee187aa700c5a2dd15e788b1e0000000000000000000bf04126b246c23b00c1035a04560801800d110a549bc0d89c00cbab0e68f386fcf00cf6f5d1ea98726600cb152d05ea5601c00cdade8137cc4cc400c920ec118914f8500cb9f4e383880c0e00c5c8529faf6e9d500c90881f9d5dd9a000c1705782241e70b00bfc75563eafbc2500b75d1b39e66fc7e0000000000000000000c91832e466d12aa00c92049c994ceae70000000000000000000c57335d74ac2d4600c5abb742ee2d5600000000000000000000bf151ddf3e243c100c10c8eac40a5b5400cfd9f756531ce3500cbb1926fedc2c0000cf4152fb7090c4b00cb198dcc25200a700cd79be01397361400c925eb154aa888000cb6fdeb6d78a33000c5d15d6518cb39800c7daebba60ff09300c17a3ada146594f00bf9a2191df05bdd00b763c7b068ee9d3⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨580,93927,0xc54d43fed3a6305000000000000000000000000000000000000c1dbcec669d3292000000000000000000000000000000000000bbb2efe003d666a00cd48c76bf3f4b8600c90019aca666fa500cbb6023e7b85f2f00c748f86b1418b7500c9fca7677ec050600c554cc2c57bfe1000c7ec45d949189e500c30b4e27d8f7ef700c53eb0edc5eb4bc00bd83e2a24530ca800bd0f1f54526782f00b375048f6bfd353000000000000000000000000000000000000c55eaffffd4665a000000000000000000000000000000000000c1fb8a637cb79b2000000000000000000000000000000000000bbf6a84e609817700cff63d22585a05000c90bad3c6fb4b6700cf4e8c66c948a7300c7584f09aeb979e00cd8481bcc487d3500c56650c28a42f7900cb77feb99e1c95b00c31b7f261b933af00c7e6d4263826bf800bda81f7e3323de400bf9e29cbbf213f600b3ac9a6f3c507a4⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1289,94411,0xcd2951864a3f38900c5469341ff1e46a00cb89ef7213c608700c3a2d42cb1fd9e000c9c5c05d45525d600c1b18519a59f99000c7af34d6190bbbc00bf4d042dba2a23b00c508b078a15b35200b9b6f8c6e4d0c1400bbb819ef376f16500afeb2770f14511b⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨715,108677,0xbf79bb5db955e8d00bf871f5d3d6e7c800bf8feac67be45cb00bb9d4a0d819076600bbe19064f27ddad00bd043ba84e8abfc60b3edd538b03adbc00b5f8ed95205e68000b74e46591b9bef700c9463e3cf16d0b800c3a10b431dd0e3d00c7776aeca08497600c1cd47222aa2bff00c574a024109173b00bf95e8a58a1132500c32fe25672335b200bd109371c39252e00bf3c344b41c383500b78057faa9c779800b711d2d40c7d35000ad5ff7940910cb6⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨275,107085,0xbbb0d60001b3f4100bbbeade89a4964c0000000000000000000b7fd72019b339a500b9260fc997427830000000000000000000b165bc1d4a3b4c700b34d13bf08cc3eb00c56341bb842b74300bfc13bb19b90d7000c39efa173ed0ebd00bdf9372f431da3f00c1a515c6cf6291100bbc855c27ce4a0600bf65992c73820f800b940469fd07b2c400bb9afca4be4924e00b3d8f95b30a3c3000b34b32d61f654a600a98a982eaa253ef⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨316,105950,0xb903117cbb20f9f000000000000000000000000000000000000b54d3891887a3a6000000000000000000000000000000000000af198743ef0df1600c18feafca4313c000bbf8a5ac76ce89700bfd8e350c2a1b5d00bb1fc91d6efc25000bde840c10f4439900b9093a404df73cd00bba7355b3276c5400b5766c4542c866500b7eee541850bc1d00afe93cdb5ee0eb500af791204621923a00a59b957029ef9db⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨406,105513,0xbdd1bbcf89550bc00b92423a7e3f076300bd1438202b745c900b74e158d4cc29f200bb1d1bac403cb6300b5329d850d49f3300b7e6a4b0246742e00b19c8d6e7e575ec00b50c545e33aa5bf00abb93ee8d65ee0100ab809c9f6beed0900a1765a304b1f0c3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨297,106376,0xb141b078b98500e00b14c8a0c3d9579b00b153aa47cae75a500ad5e4e346ed32d500ad98a499b2526bc00adb9e203e58d3c560a5603c20b1dec6000a796f3b42ee3bfd00a90fc577928e9c000bb12e03a84ba7c300b5545a9ac55cbf600b9425b59ed2b58900b37fc4d44264f0800b7460919ba2442900b158851e2f5292500b50c531aa06830a00adcef9c8e53842200b11272bfd22f2cd00a9399195c6f2c1600a7a3bc0f77a33b7009df94837e874a28⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,107215,0xad74e712fb86fb300ad807b154c1ae4b0000000000000000000a9ae282427dcc1b00a9f1280cd346ba00000000000000000000a318c6a5f05409d00a50efa12672fa7a00b73d8353617d0ae00b18511992092fbd00b5720c5cd803c2a00afb479ae8876b9600b3762648bc11b3100ad888cf5b4662ca00b13a4ba68ecf31600ab0ee7ae2f28a2900ad6053ffd1ee03400a58263d4b8de89c00a50bdedc1b74582009b35e49e5b2b837⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨281,107270,0xa9bf2bcd159058a000000000000000000000000000000000000a718fdff1f14bac0000000000000000000000000000000000009fc823d0451c7c700b370349ab6c72eb00adc03a5d4497a7600b1adb471ad3431100abf856d766ed3a100afb539a0ad3da3c00a9c9a53df44faa300ad73ec11e0232e000a73bfc2d914f0f600a9a85321302c0dc00a191dfec94b600800a1418b781be65b8009751a7dfb4386dc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107352,0xafb0af2806d981600ab0580b131a93ed00adf83de58e4b76100a925b6d337dc00900abfedf2f999160b00a70871f1eaa02f700a9ab3a34534c5d300a35c3860c5f1eae00a5ccf75fda31ae2009d6ab5f728f4d2b009d4bb694b36b43600931f99f426f1669⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108084,0xa317fd9e40860ad00a320f3097e45d0a00a326ed8cb06624f009f3183b832f004c009f6101f71cdefdb009f7bdb45da471340097330e6bb99ebfb00996a81eda0a128d0099d335b845db76b00abf889a5d79325100a730159724e5a9400ab23248890308a100a55154915e89b8b00a922061ac695bbc00a32ae31a55a7d6100a5d61717e76fe34009f8cbacfffdeb0e00a1dba6ba3fbe582009b0acef362535ff00994cbc06d262eba008f9e76f3d775208⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108443,0x9f39c0708e6b661009f437b6ad82748800000000000000000009b64372158c8bb3009b9be0ec6ca67f6000000000000000000093631c49ceb0a710095aa6b3462053f200a91773b8bb9483b00a34fd7b77f33e8500a74176a343b92fd00a173c51ef17417400a540d72145900ba009f4a2a31c63caa900a3099d211eb5df5009bc061560267558009f23cfeabd93792009732dff0ac842f800951598d2aa08f570087309052190676f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108260,0x9b5dbb277f411c900000000000000000000000000000000000097a361cd987bc210000000000000000000000000000000000008f7d0b3a99aac4e00a52d8625df95c1c009f6a311e669599300a35ba7ecfb44c0c009d9247ea2a9a05000a15c7134009e928009b664a1ef8e7b01009f21cfc1754cfe80097dd0db3bccee17009b39a78f2f8e0d40091ffe69292d61fe008bcbdd6402a654b007f5ac8746bd1612⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,108473,0xa144dbe02ef0c03009b85e04a44102f1009f74caed79daee50099ae17440ca9d23009d707f61e79f18d0097762b2a3c2f31a009b264829e33e9f90093c30388aeb1dc9009716c46add8915a008bbde9990bcf3c000834dfef8efd25ae00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,110214,0x93410c191047d4100935258dedf2ce4c00935c2474c01124b008df8f571ce5fc6e008f49500a9dc62c8008f6f239db88889a0083137e79ca8b087008750e349160b2bc0087cd30c2383de77009d5426cb73c81730097957b5cbf40d3d009b7d8bb3ac03bb60095b27efa37c390100996802abc2d754e009362d112ec6c502009705d7fb8786d2a008f87093b66de84200917c842599351b600890b56b46c409d20000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,112752,0x8f27be1ec30b7a3008f36b03e1634cb7000000000000000000089c05af75beee57008b28e306ec26d1900000000000000000007d9f071026e907800835b6361b481cbc00994d61e1cf111e00093898d6692ebf0b00976ca1c9e02af96009199e67e741109200954d35f49af42e2008f409908a4d43c10091d9d9be2b45afc008b55af0696024d7008d782c8df2b3b5c008513abdab0ea1f30000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114598,0x8b120be8d2c816b00000000000000000000000000000000000085c949fc69cfed700000000000000000000000000000000000079abf6a6f56350d00953697262e1956b008f6c133e76cdc9200934e2d2f6b01ed2008d74ab42a6d54a600912c18bb35244cf008b1d3ea49ce16b8008da71ab5feb494000872527d09f61ab900896005eeeba29d9007f9f4b6cd5c25930000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115862,0x9118430e1b0029a008b46f41b3463fdc008f29e6babaccdba00894a19279b426a3008d06c745a1548d90085ebefb7a1c66e000896674bfdb625c40081c0e7006ddcaaa008513d919f4817fd0075ff9eda7ea8a370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22365537924846480753881735234155972349709186852750832842593009404

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
