import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N73

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,73,30⟩
def factors := Factors.ofNum 4251 5054 4398

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33d7521f786b4c00d33d7521f786b4c0000000000000000000d53d7521f786b4c00d53d7521f786b4c0000000000000000000d73d7521f786b4c00d73d7521f786b4c00cf8cd26a756861f00cf3d7521f786b4c00d18cd26a756861f00d13d7521f786b4c00d38cd26a756861f00d33d7521f786b4c00d58cd26a756861f00d53d7521f786b4c00d78cd26a756861f00d73d7521f786b4c00d98cd26a756861f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨41,65538,0xd5d87bfc0fb18fa000000000000000000000000000000000000d734289f0517eef000000000000000000000000000000000000d7695a7b1f2e9a000d912ad60d64c4dc00d50aea2271001ad00d96ea6485250a6900d5646f5035bd70100d9e8fd6ff69574400d5d8fdb1ece7b2c00db4562a58d37f9400d735cb769ab5c3000dba9cb4297cb13700d7757a7c4b482a200dbcc45fec454d7500d32b12d8f908ef5000000000000000000000000000000000000d71e54cdc5af3ce000000000000000000000000000000000000d7753f853e3a372000000000000000000000000000000000000d7b46ccdb946a9f00d571c3cb869c04e00d543b2aee8a6ebb00d5ed883c9eb980c00d5b029e62ac589800d748f72a1d07ad900d71ea4d3e8d8d3300d7b53976cb9ed9600d7774452fff655300d91c36918abf4bf00d7c362cb2b90b4b00d92021e29fa1e0000d33df45010c9a91⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨124,65538,0xd79ef008d5eb5a900d756275da7fcd7000d7c45d67cc24eed00d77232ac06d3d7200d7dafc3e785f4be00d779f6a9546b58500d7d0ec058d2d96100d7597dc910496d000d774cdcef1dacf400d58ef25ca6e55d300d3c4fea0ec8a07e00d100e98ebd9e5ac⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨416,68685,0xd701df594a6392500d70537536070f2200d7076981bfe99d900d542cae6ef1282500d55b384b3f54b7700d56923642c1194b00cfd0fb529f3113100d1cc07853488ad100d323c3593969f2000db8eda0d492a3a300d75da1310ef387500db72f818c19db2c00d74089df127cd0b00db421a3d3d6ae0000d708e8845f8d6a800d9f43a42488a2e500d571f867b5b914800d92cfac02df954600d3498db9635dfc000d3ed178e4236c6f00cb081c7b3a5737100d5ffcee8da3e24b00d7033f6e832c72400d705719ce2a51dc00d53fc29416ff82f00d5582ff86741b8100d5661b1153fe95600cfc24ed75ca2c1900d1c4b147934184400d320183a68c65d900d9124345069c91600d75b2f6b14ef72000d7ff9d1b0b3304300d73e44c3dcdf2e800d7bd58fc1915e9f00d706f09f8248eaa00d75afe515e87f8800d56ef014dda615300d5a18db2d41163000d345e29a92ba67a00d13c1aab3d7038c00c9ed75a4957d188⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨650,75621,0xd50b6260f41bb6f00d50f00f3991d0950000000000000000000d324027fba0f0f700d33918ae114ca650000000000000000000cd5b20694b44ad700cf3c4919674e77a00db0e2dcf5e1bf2b00d5c9e764e7ea08400d9c627f185238ea00d579778d3d6c94b00d95eead55c3520800d5117f6318cfcf900d7dd42773d8690c00d346ecc2d24a84c00d5df81b1f8af2a700cfad508c8a4cc2100cf617203123a60900c7445cd8c4d29cd0000000000000000000d506b4091f3dc7600d50a4cc83ebfaf00000000000000000000d31d3a7a92cc36200d332318a6b85a370000000000000000000cd3dc6b63ed35b800cf2c7afc07b429b00d775ffc5391a75100d5c3220e657913700d73b79ece89178e00d5739dd2fdf736700d5e8d7bb65b46ce00d50cc73f94914d900d54dc21895ae51000d33ff1dfec1d84400d3500b48516402f00cf9cd166d19d25700cbddac41d7fdb8200c70037f34242e0e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨500,80710,0xd1d0341265ff822000000000000000000000000000000000000cfccb8c260f2626000000000000000000000000000000000000cb2a8fa34e3756700d919dffb25cd50f00d3d27c13e21649400d7ba69f7ec8715b00d36580354c2c71f00d73a5d7338f95bf00d1d5da92afc72ae00d580e637466f93e00cfeab7624bb647f00d34b67b926fdb4000cbec4f3b3d37be300cbba7ceb25b9a0f00c3562327ba48863000000000000000000000000000000000000d1c12508a0cbaa2000000000000000000000000000000000000cfb82ae9bfe00b7000000000000000000000000000000000000cb041faa111c5cd00d587ec574658f0f00d3c6b0f683159ef00d534e4dfff266fa00d35ba9fb919639900d3b86416b9b88c900d1c6b657359d33600d30f00199718f2c00cfd5bae0f56282f00cfd4c8ca339f1a400cbc1d4afdd9586200c92e192165c918f00c3099c4d91234dd⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨397,84897,0xd357bc584ee74f000d17ffc7e045a3a400d3010213b06047000d11465085ae486000d156628d9da375500cf4b687c4be6bac00cf818d9e1caef8400cd2c2946a7519e200cd22c5eb464705300c7a6bfe9aef258c00c56b7f356c462e100bde77d44717d76c⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨270,88621,0xcb98cf9395c2ba000cba489bf30b682e00cbac3d7c878100900c91833be769e20b00c942a593f484a3c00c95ad4c82a51dbd90c175f4b9cd05d6500c39ddb040418c1b00c5105c3f439d25c00d3658c5b1302af400cf1d21eda879f9d00d1f9220827baea900cd8567054f0f36300d1385f9f13d956500cbb17cd1c62e6e700cf3d05358dc555800c96a2d7f773d9f000cb954f46ce619ba00c53867d6c71a1ea00c3a76c4b90431f800bb78d7c4da70c1300cb99d2ea2f32df200cba58d15ca26a8100cbad40d320f125b00c9192ca32cf5d9b00c9439e78aadc5ca00c95bcdace0a994d90c17c4812008095400c39ff93d427675600c5116b5be2cbff900d1c50467b83507300cf1dbcd90b3dfee00d141e0e6b09698800cd863cfca102ac000cf900b1322c326a00cbb280285f9e93900cd99d47c01757f200c96b26642d9557f00cb0b2fa7407306900c53976f36648f8700c314dc97b7722d300bb7c65d8fc27ca6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨386,91273,0xc90557260d9b41800c90c4ddf3f43fda0000000000000000000c57509d7fc53d2900c5a7d0f0992fda80000000000000000000bf49940d705e3c400c12b09058a0531e00cfe39128f1b7d3000cb7d11b3ae96d7600cf4be7d34f75ea000c9f94c61151195a00cd8f664ead0dd5300c91125919d0547600cb9255206832d4300c5c997eae1c24be00c9145ab1a28a48600c19bde7894117d700c135a96630e797600b909454cec1fcb50000000000000000000c906637fddb41c000c90d5d38b2e896f0000000000000000000c576575ed76556400c5a9326ba74b5770000000000000000000bf4752f0a674b9a00c12b0f7be61c97f00cf32fac72cf459f00cb7eaaf500eb36100cda7e41b8d589cf00c9fb5de0c981fa100cd001b3ba83dfc700c91236f60d638af00cb03d8e252863c500c5cb060f6ac8d4100c768d1797442cf000c19c180a54e0f5b00bf982a081df9e7100b7e09f4f91b1d3e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨473,92329,0xc55320df9baa268000000000000000000000000000000000000c304e2d1bfaef23000000000000000000000000000000000000bd2479bb6e70bbf00cd379107bbc7b2800c7e8c36e6fe807c00cba7a5116f899c900c7414cb90a14d5b00c9fae8a4d0adbad00c55a03193d84e3d00c90003b9fa3b23000c3209a4e3f7f07e00c5642c620f4b60c00bddb01a7bb177c700bd96d10d6b6bd6900b5387379291c6f2000000000000000000000000000000000000c55c512bbd5d0b0000000000000000000000000000000000000c30cdbcf53fcb89000000000000000000000000000000000000bd31fc9bc26cb1500cf5c008d934d5d000c7f56a8123e98ef00cdd92fef2984c4400c749883de6e3a5e00cd1b181ccb6a86100c56338d0a2c6c2400cb1df42989ee6d600c328a2f164c2ae100c78dd352c6f541800bde99affa51523a00bfc6641fed2bc2f00b52e78a6bd401da⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨934,92688,0xcbb9cd00223bd7100c544ec981996e5100cb2b12059d9a92200c3a9ce98e42fa1400c9637afd5f7dfa600c1c862c2baa7d8a00c761978a3260f2e00bf730d46106b6ef00c3d6dd1ff412bc600bb154a999d834a700bd09b20b400a0f000b18e1ae00fc70bc⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨600,97923,0xbf2ef9c5dc6b08c00bf380099fafa4b500bf3dee49a0c57ed00bb8c532fa3526a000bbc4d71500ef56500bbe50ab1189175d00b52f56ec5e5e6e100b72faf3f2e73ba000b788c533d57e92d00c7749199c4673c100c301d236800436b00c5dd0b207aee40800c13ed6d609cff9300c50b9305452dee000bf41f846e985bc700c1f4a6182b734c500bbf979ca798526f00bf38d9d0d3a295200b7bf4aa31c80a5500b77aca22f30d99e00af3298bf3c9b842⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨340,99010,0xbb8d16afba1e5cf00bb9789da17bafb40000000000000000000b913d235bc3078f00b9368ed009ab4f40000000000000000000b1fa657f5d6e71000b3bac6109069e0200c3ebfd71af1f17600bf4e0688abcd87700c3382065283788e00bd9a12b431e31fb00c15d7e8837b9a7800bb9ecf1fe240f4800bf4cd628b7df17400b94da2da78210f500bbbec7c7a47a52700b52c446548b6fe400b5079b1580015d400ab845c1ffff11b8⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨393,99182,0xb90ba70ac66fca4000000000000000000000000000000000000b58e20d4550a275000000000000000000000000000000000000afbd0aedc5338a800c1441fe85d18e0600bbb4317e87d006400bf9b404ac14ea1300bb0c21eb499ab5500bdce54e906fbffc00b910db2a77b944b00bbbb576974de5fd00b5b5196f62cd38800b929d5dd76530af00b161554c31d13b300b15387cce0dd43800a7ca7bc004d9262⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨463,99495,0xbdb10d6f6524b6100b92044849bb764800bd1199536df75d400b760b6a81737c5200bb313693d6a832100b562e24cad8e12a00b91edb5b8556c0200b3103cd42de50c200b56d2a130cf1c0900ad79a74653d763500ad96bf47f90e0d900a3eb115c2a99ad9⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨339,100669,0xb1a685488b491bb00b1b3141e099e64400b1bb538740694a700af0b1448d40b48700af3193489905d3900af4782871240ef190a77e596c3d1811e00a983982d5ce3cd500a9f87fee68c709600bb21c1c57e1404500b57ba7fba8e7dd000b968e3cf0243f5700b3c8d77c41d7f6100b789e5d6564b3e700b1c0f204bc0f50000b565f11164bbd4e00af556dc29830bf100b1aec3fc68b0fc000ab2005fba173cd100a9e8221ebf05d9500a173217e18bfe98⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨308,101614,0xaf13142053a534d00af1a5bfeb484fce0000000000000000000ab714a06e7c258900aba0617da6aa2950000000000000000000a547384aba3fe4300a71d58d1e2e3d2100b779c52e5b69e5700b1e90f64e7b36d900b5d2f03d7d0c82b00b1245894ac5a25200b3fcb5db798168800af1f6cc194f6e9f00b1d63b4bc04226000abbfaca0ab76b6500af30ad6c60ee98d00a783d4895f7cca700a75a72aed47223f009df128168c6a956⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨365,101765,0xab70c0136753093000000000000000000000000000000000000a90a1363b6f604c000000000000000000000000000000000000a323a0a51080dbb00b3ee267dbb6d7c500af3d4aea31a298b00b331734e59aadf600ad7bf0c4fc0f68500b14e38424a5fad100ab77f9f1e0ee46100af3788eba570afa00a9245fb8bccc52a00ab9659d84958b6b00a3cbd28e5c7395400a3cbb1b9c10495b009b2a6e612ebb598⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨437,102013,0xb147e58e6f5799000aba0f9d649e740b00af9413933c71a3c00a9f179d878c483700adb76bd8e4d237e00a7e7c3630f3d00400ab9297fd264b76300a56cc825cd4f46300a7f47f79c920c68009ff338a33d2f57d00a1170ba59312bd00097469fb7dc4b494⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,103080,0xa52306e7c626ea900a52ba8300a723f700a531532e5b226ba00a169561f438a84600a19ceb388f4940800a1ba4f4e5b9b71d909b0439a448cb80f009d039459e14667d009d50d925b3b13da00adb516568d4074e00a911d72d3d61de800ad09e26c7415b6b00a741e164a42a8cf00ab1b90fcc88a48500a5352fbbb1710f300a7f84145bdac2d800a1ccf5d21aa7be900a52a5d16a9d0c87009d802328bee1a81009d568f453d180eb0093f59f26c2b9b4d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨288,103879,0xa17d1ff8de3383600a18725a9ab4dd7200000000000000000009df808e99e88c9e009f1bb4d29af013f000000000000000000097c1de2dc46e689009982adfdcff4f0500ab1cd087ed3c57a00a5610f3a0e1940b00a958802af0e4f5500a39d23e672a84fd00a76f964deca340800a18e1ea67806a3300a54d577dd1bd64e009f30c29d11a0d1900a1a980484c66565009b0565887627a460099ea71b38f156c2009153ccdb07d99e1⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨343,103891,0x9f0151daee69e240000000000000000000000000000000000009b6e3d268ba82e10000000000000000000000000000000000009593b49e925845000a775ae1e162d38200a1cbf9919ebf35d00a5c4b81972b387b00a10df6335e60d0300a3e5f23e7dda814009f06500ac732ce700a1bd1d69176e8af009b91cf93cbd15a2009f1e695587ec1d400973a4cfea2089530097487f6d6551a6a008d9d84f128604fc⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104035,0xa3f269eb0e80c6c009f300d63c999c9e00a32d4742d3c0a9b009d63fdaf9918a5f00a141cd1635ea6de009b5734a7d09749b009f222916d3489030097fabe876085aff009b64cf2b47fc70100935b8ba30b6ad10009393380bf6847930089a971aaa75917f⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104702,0x97a145cdd57c1b90097ace6479da8e320097b4a8a147caf7b0095059b93cc1303c0095282a2a1bad1df00953bb352b144150008d7686991108fb0008f83812ce17c183008fe7d445307ee1300a14945da575617c009b90b7c533c1a3d009f8aa073eff5f500099d024e6d5940e2009d9fa72335e6f4e0097b9cc0da87a092009b6e036d7937995009547fa4ed92fdd30097b15cfff852da9009113bad3ddd977f008fdb8634b1afd19008746bd349cdf339⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104927,0x95143802cbd68a800951b22b3fd969ff000000000000000000091722c301a5628800919dac15acd559a00000000000000000008b4e018819708f2008d23f6efd3c8527009da87092aaf425700990209118376ed0009bfcb11be1a3dce00972b5c2abd92ba1009b0dc502ddda78000951fdf01eab92800097e7ca08ae0a2060091ba1d94302155f009538dbe57c7fac0008d81597a4b705e5008d586eb3c5c25b70083c55e27aa2b349⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104357,0x91680932e08f4570000000000000000000000000000000000008dfd4d560d4551d00000000000000000000000000000000000087e806f3f6f57ac009b0addf427af33a009544acdc79d6ba30099416c6e1cfb2f900937afce930d2a660097576cf513b17bb00916ee84797d8787009539122402e9f60008f1762a9ee3445a00918ec6cf520d90d0089a37c1c33a10d800893d70120d0da1b007d14e47b4a7d79d⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104334,0x974456cf3c0e97e00918a2c472f9292b009585ba052488d00008fca5606987f26000939c27d357062df008db35e296bbcf2b00916c5da2b543e63008b34a92873b5bbc008da35db35f2e662008535b19db4baae20081964d1d032c6cf0075aa36bfb6ef73c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105737,0x89b39cc1fb596e90089c7bde71858f3c0089d323a14f47dc20085b3d24d2860dba00870e7e4337cdee0008728616b9af035a007b9d051fb4d0ff1007fdb89387ee24a7008144192a37b6ba4009380762bf920a4f008dd0a02ca221c850091c4e37e3492aba008d077d815ad3fcd008fcc78274f4986f0089dae7b5db3b174008d7a085519ef3be008738bc23abf8e100089711fc35fce40400817722defd338c800799daf25152d10500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,107818,0x85d1c69a7cbf5ab0085e4c92868d396c000000000000000000081d54a67bd660300083202da84341e89000000000000000000077371aabe7f7e57007bea5b9e671a9c8008fad13f5631b3bb008b012bc37fd140a008deedd6b5e36df600891cfbdfe1b5bed008beabf31d4ec2ca0085f16b6359850ae00898d1571f10db650083413838fcef4e1008599929e288568e007d8373bb5d4435d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109198,0x81f14ff77f2a0b50000000000000000000000000000000000007f0b9a2d1b32e900000000000000000000000000000000000007340cd08e41ce44008bcacece2b955dd00871184b89bfcdf8008b053807967229400852b15e89cfd6bc0087fef8ce799ef6d008300931db25057600859852c2fdab5c5007f3ec68c8f9fb5300819fa2d1a5dd89a0079251b158c372dc0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110378,0x87dc5d16f09bd6f00831ab128449b8d900870ba97c8d9a4b6008130537d962ba210083ffbf25f0f261f007df8a1d7e6e0ae200818559521156afb007b15142824434e1007d5680783f5b188006f7f8297f8b17370000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 718316489999805381570226444861288919095261772732798449464623521

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N73
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
