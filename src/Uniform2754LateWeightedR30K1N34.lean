import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,30⟩
def factors := Factors.ofNum 5280 9807 5956

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨523,65538,0xd5c1e789112e458000000000000000000000000000000000000d72461bb8f6765c000000000000000000000000000000000000d7514e0b86d09f700d905c541a10f6dd00d3fce44c36b61ff00d95d64de72ca25400d553bfb3985458400d9d1a8042012eb300d5c2693eee6468a00db351ce6577668a00d7260493250539e00db911be4c0b524200d75d6e0cb2ea2fa00db9f160a0062dac00cfe57a01e579d42000000000000000000000000000000000000d90b14b89be5bce000000000000000000000000000000000000d95af7f7fc85101000000000000000000000000000000000000d98f9a4755eee8500d755e51fdf10e4500d72e45d4e4e1d0b00d7c84cd02f321b100d79381bbd3311cb00d92feecdae7e38c00d90b625cb3baf0900d992f40624bd55b00d95ced620269d9a00db03a177f2df9a400d99e1e37bd3222900d9f4174a6542ee200d1e8e0751ca8848⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨778,65538,0xd97158bb42fc54e00d93186072aeba4c00d990446d6699d2600d9483a1fc70540100d99f7ade901977a00d94a48c3ce1657200d98cbf391634fdc00d923a61e53b00a000d92718afbce9c7c00d71ca43cf2046a600d33a581e3d79fee00cdf42ad60ce54f3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨452,69717,0xd78e8b0e715f85000d794630d0a0071500d7983993ccc454300d5c1611ec33a1ba00d5ea9ecec5939c200d7010f378e19e9a00cf407b4b8fe6abc00d1e4ee2be0d101c00d34a93f6fc0b14f00dd4ad683c0c5bfe00d920a591e2c835300dd2dc3012f0524600d902ca88b3a204e00dbfba6b7af615b200d79ad6f74c235af00db748f9ce6ab7ee00d70883de0d2df3d00d98adb69fbd748400d38080f6675a30400d302800f07be0e400c9264c4b12dff2d00d78f6fdafc7ce9200d79547d9951dd5700d7991e6057e1b8600d5c2b19758611d300d5ebef475aba9da00d701b773d8ad6a600cf460e4c4171baa00d1e7b7ac399689300d34bf8b7286dd8a00dbb9e40717bd38500d92136863efaeec00db9465aca5c7fe400d90350bf176b4e700db5546aeffead0800d79bbbc3d740bf200d9f75fa1af9aa5800d7092c1a57c174800d90bd87f7ffb17500d381e5b693bcf3f00d14717fd8a6f7d100c92de313a77bf14⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨585,77514,0xd565ad3eedc2c6c00d56b66484f54a0a0000000000000000000d35b4a597f761fa00d37b0f2f9d05fe20000000000000000000cbc643b8ef948e300cf22cf9ac7cf62300db90c51b4189bd500d750a4c036e109600db46c0dcb3c955d00d70c31761176de900d9e2e07f2ecebbd00d56f58edd95862300d932d7d4be3a09600d38ff974576f5ea00d7117f03dd1a6b200cfb3eef6050691100cd95400596a69de00c5487d1a98142ee0000000000000000000d5676187e09b51b00d56d1d368059c740000000000000000000d35d4e9ae4e008500d37d20edd0a944f0000000000000000000cbcfe947c63252e00cf25a6e11ea638700db0d98a6969d26b00d7520d6e722ff5400d9b97d82fcc9c0300d70d5c4a53e021f00d94752b405e9c9600d57111a9710774400d7a2295ed3235bb00d39213c191e1c8000d5768459907cc0700cfb7097c89ce0c300cd165563231f48c00c534ca20968fd0e⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨607,82982,0xd30f5a2bad72ca5000000000000000000000000000000000000cfe1dd9866ce6f1000000000000000000000000000000000000c96c4db5ce110aa00d970158a0b0b2ab00d52d5245350f26b00d9173d0c310467d00d3bcc6e1e1eee3000d77a655cf33507f00d3134e7522c179b00d5b0b2f7397495800d1052bc1ae01d3900d349b3d6548d4a100cb938a8c87efe7a00c9c7b86aa470ad300c120c9ec2330d5a000000000000000000000000000000000000d3115623a792de2000000000000000000000000000000000000cfe5cc8dae9791d000000000000000000000000000000000000c9709615fd3b32900d7f19245930cf5000d52f5033b58b84000d77b53da11ad70600d3bfd24858880d000d701f94535cc92700d3154e63732321200d528d4cee9adcd300d1073535883676100d1c7a79f9628ca000cb969f19eb9754500c93cca839637fc800c11855a8c5aefda⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨680,87235,0xd58016a1ce10c5f00d1caad513d13cd700d5156159b55153800d13ee42bae6782a00d35f46c184f19ba00cf696a729543d7c00d16e431e76ab49600cd283268dda88be00cdd870dccc6cc9a00c71c3be69843d1900c52ac1f3c2c557300bb94dac10c1829d⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨566,91170,0xcb8318adc2163c800cb8fe2aef54535b00cb9848f4c0a0db600c7c1f926054675700c90adee65962b5500c922bc55a936abd42bf6bb4a0b6a56c400c1ed4f3541c659b00c34ea42f4bb63f000d37ffeeb6d612d800cf2ed25b0614f3700d3063f2ac60616900cd8de81eff2bc8400d13423b2ba2acd400cb9e01ec22f8b7e00cf1fb07ae3511e400c931e129b1de67e00cb2df11e1e8081800c3847d6a660f73100c167465ea909a2f00b900a06dfd4415800cb8668a40ef0d0500cb9332a5421fc9800cb9b98eb0d7b6f300c7c7d498ba32b8200c90dcc9fb3d8d6a00c925aa0f03accd342bf88862f9a3f73d00c1f6d8b81a2281500c35368f0b7e452e00d37262664b9966e00cf30ea53e9ce16f00d1fd3c49b3fabed00cd90bea62e817b100d12ce63fb021fd200cba151e26fd34bb00cf1c48ed90fb5ba00c934cee30c5489300cb33ff32f1d358900c389422bd23d86f00c168fc7eaa03a6900b90778ed0309464⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨613,94323,0xc7aaa16bda2c8b700c7b876055256b210000000000000000000c3f87aca7db506a00c52a37899359f0e0000000000000000000bd0ff4ffcec688000bf365575736132800cfca418ba5db14100cb645b7f490b5d900cf2e49e3b8e827c00c9c35f445dbe34100cd56431a2a8cb7d00c7c21909d85f52a00cb39a36badcf19400c548ed67c8ec41b00c76821a51d2704200bfc81a8d93c06c900bdb06c696932d8d00b52f4e949f15e550000000000000000000c7b239acbe7d1a100c7c021e222150af0000000000000000000c50285e55b4ed3d00c530bc24c148cd80000000000000000000bd2a21c0192c36500bf4256b8ebb4dc000cfbb14400dce0fa00cb6994479f55a5500cf2644d033d2c4e00c9ca4df47cbace600cd4ee6bb2e1308800c7c9d242b1bff8700cb35d12af1aa3ff00c54f98270bca29a00c76a4da5289b3df00bfd501f0a10a86400bdb200f92cc0ce300b53c42d3fa0d2b6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨658,95900,0xc3dc57ae48388bf000000000000000000000000000000000000c1338bcc150ca62000000000000000000000000000000000000b9b0d06cd0d4a7800cd00f8d55c53cf900c78ce54058fd77d00cb4df1ca4f44f3100c5ef6d32cbe127c00c9759608db7ffc500c3e88eddc9f0dd900c756341c7e3841c00c161633707ac03100c393b73c5d6b18200bbb6c2e2f7ffc5f00b9e3ac7bd7ea0f100b124eec294cbc39000000000000000000000000000000000000c3f3575551a0c26000000000000000000000000000000000000c1477393105da8a000000000000000000000000000000000000bb00fa0236e61a000cfb41e4e5a895d100c79ce322a4d4cc300cf1b6039289c06300c702261f26f543c00cd3d03bcac22eef00c3ffb4f09abde1c00cb2262605dab44f00c175c7f98c4d71500c75694f11d55ac700bbe093997acbe9a00bd9a6e91670c01800b15f24441039e57⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1543,96590,0xcbdcfe52ce3d4f700c3cf24764d749c500cb33a7a87f6bc9300c32019f120019cf00c954c2edd7e279700c11b4b5dbf3dd4c00c73209d7c16412300bd8e7c944cb8c4b00c355146940358ab00b7a8dab7456c02300b988fb8a9165f1200ad57307b801c4f8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨904,116538,0xbf0b227edee40cd00bf15df091df391b00bf1cec32b5cfaa400b9f22ed7ac9124300bb27e87af3efe0100bb429567468510042b192d5ae98f750800b3e188d6b2165e700b54588abb62b18e00c92a62a314b1c4200c3668c22b850e7300c73ed54932b81f500c16e485dd47007000c520eb4f572bec400bf21ba0b0e7ddaf00c1a52f1df68a26c00bb5382cb0d002fd00bd70b8da385a9d000b5796967bc88de700b3a10a90cbafd1f00a9a0913a8755d9c⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨301,113928,0xbb12d91e3ac9e4600bb1d1f1685923720000000000000000000b71372e023c9e1400b746a6134b25de50000000000000000000af0aab1ec09e08a00b125e50530916ac00c51f5d622d690f900bf5557a6480d58e00c339fe38334d7f400bd652d7778d7e6900c12523570565ce000bb244ce64f82b1d00bdc106667908a8900b768daab7582f6a00b9baebcd1bc7f9700b1b2ebecd7abfc200afb674a7942870b00a5c5bc121a1624b⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,112301,0xb729da36115bfb6000000000000000000000000000000000000b34b4f633360744000000000000000000000000000000000000ab8f40667e5124600c1204c2832aea9b00bb561dad2970aaa00bf401e78d7cbc6100b96c9ddf89531df00bd31abcce51a14900b732437abc17d2c00b9e170f867f8dcb00b37e1501b72e5ab00b5eba65bc431b4b00ad95eac1d889a1700abdaefeae49a9fc00a1a55e9910f45dd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨361,111532,0xbd2d39463465dab00b763b11499a3f0d00bb5087698ee668000b57d60a87c94cd400b94280bad3bdc9300b3404f47ef08cfc00b5f5c95200216e200af7aa81e8d13f1a00b1e21fd2b64723d00a929efcb4bbffd900a7c1179f476122f009d41b9a40b3fa95⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨329,112236,0xaf2c4f4f61c8af300af37a4f0fef82e600af3f16a65bc69bf00ab1822f71b494a300ab4dae55bead1c200ab6c309b70088cf42a16f1a0d4d8347d00a3fa83b3d616b6300a5597c5340a14c300b93f9e2b3b09fb900b3752c7cf6b9eaf00b761847532cbd2d00b18ae2f6bd9264300b54bd470bbe546600af4428ff099024c00b1ee996b9ef6c9600ab7f8cb9d3084d000ada8875b788939500a591ee21bbb2f3000a390c262e76dc8200999e255843ad10a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,113155,0xab390b7ceb4527d00ab445041947f3f00000000000000000000a7320e1ee67b7f300a76c3b63baa46cf00000000000000000009f0fd5fea45eeb600a137e57337ee3b500b54d404a825db8900af80b4746a274c700b36e17ca807897100ad94b4c8b1e68e000b15721d42ad6ea700ab4c2e395f3540900af04fa71ef80b8e00a7931c7ac52c66700a9f3855a46df22e00a1cfb25beb86a19009fdbdde3cdb22440095dfb6b8d146029⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨302,113318,0xa752e148e372596000000000000000000000000000000000000a36df3ac5a886f70000000000000000000000000000000000009ba3a0a443645da00b15c168096d435700ab8ee7ed5c483ee00af7e94b061b21db00a9a493b634b3ec200ad68c56e18c3a3400a75c49d3a856c2500ab16a0187f70a0c00a3a74a33edd397600a7141febba82d14009db1fcdd400e8d0009d08f338e3632ce0091c3dd44e4db4ce⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨330,113411,0xad705b11fdac05600a7a2f4630ea184500ab946498b43f75e00a5b9289970b706200a97c1de0965f18a00a36aed0949c367300a72103c47d35764009fa19b3bada413f00a30e6b27fc42e9a00993d974965d030c0097f92a8c8cad4e8008d5a2de40bfb8df⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨290,114451,0x9f530dc2f24e775009f5fe5723020d3a009f6854b405e98e8009b34e43f77e36d9009b6ff19855a923c009b919740d278052429196676e34f039d009511bd7d1295e770095740d7f26c72b400a9872599ed59cee00a3b7b141453d44700a7a81a042b3259500a1c7e80a765fbce00a585c330667f008009f6e13ca68daf5b00a31be94f9bc9245009ba6f12bfb5eb29009ddb7dc571816c70095b03886f13d6f10093c6d9022bc8e570089c8f9b6b513228⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,115426,0x9b60e4e938dcc0b009b6da25152ea79300000000000000000009752077a0e6b9c60097922f76d12e5d600000000000000000008f30d2f4cc70c3c009154e3997d014a300a5965e25f940ef1009fc40157546c98a00a3b59548cea8209009dd1fc503fd38db00a191c9660b2565a009b76875a2bb6b19009f2b3d6f97a9dc00097bd0f911e26de2009b18874ac9ca04b0091f76a4f864a79c009110fb477f4fe1b00870b738d985e212⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨267,115510,0x977e18e36dc51cd0000000000000000000000000000000000009395a70315ae4e30000000000000000000000000000000000008bd8db1afc5815800a1a6c60f399b748009bd363af8e2f621009fc7e090f2f71870099e36b95f0557b4009da5b81bb5cdab6009788b7c5083072c009b3fa80aee3daff0093d4e8ef4eabfea009737ac5f1ae446c008dddd02ee3d6fd8008d318bd017d64db0081fdcd025fabcef⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,115475,0x9dbe1fce4d3668b0097ea20462b3cb0e009be11e71a59c71a0095fb06f95e82d8d0099bc6fcf94cb0ea00939a1a4d6a47c7700974c8ea1684b448008fd192a4577db22009333ccdf1e5e0fa008966d5c0e6e353400891a698a3329079007d7c1448fa0eb98⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,116116,0x8f85bc630de7207008f93a10839f5d4b008f9ce68eef517ad008b69955f3f65b90008ba915079648c42008bccfab0547a119008301912f6bd439e00854f87a34ae45d50085b71d02f184e500099d52ac4eaa521b00950121388e5546d0097f59c07657c1ef009306f23546f13880095c7bf52894c95d008fa30a61b92be9a009349440b0621cde008be389f1595f46b008f160ef0f5f45750085f8cf88aa9b4040083f75e38cf5916f007b0a876a0e7e42d⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,116436,0x8b8f0dede05fcc1008b9d26583e819e30000000000000000000877fb2c1803b9840087c68b5573aec4300000000000000000007f100ab1f2d614a008177a0da4672d8b0095d95c945aece49009102b57faf37a990093f8e03f30fe147008f084187e8851b90091cc423efbcd8ee008ba6dad19e5f2e8008f54e8af5da51740087f51988c237b20008b3ec7ad69444c600831662fd08812e5007f7a9521a34a947007106405a7c86d37⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,116141,0x879d413e4530e6000000000000000000000000000000000000083ab67b588848b40000000000000000000000000000000000007b1b062968513a80091d60b53bb7214e008d00d9cd90b9f32008ff7157c906a03d008b07a4d786ef933008dcddb574c78c490087a8d4df25afff1008b5a1cfdd7b1b690083f177b003bb5cc008746e3d13501246007dbc9ca871351c80075b90ce86cb583b0067c7681ab54011f⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116097,0x8dd470f5c8d636b0089000193b5a6c43008bf4a6836e8f9bf00870609fe05372550089c7ec1d33e079200839f776cecbdc6c00874b2d6e722cf82007fbb0202ccc0fe5008316b55b0173067007749f9c4fac3081006bdc1fb647eb6c000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,117529,0x7f4fa06a5ed90b4007f62d600a579dbe007f6db65b32e65e90079d53a3f05a52f6007b36154ac4983a6007b5b3cf9369f0cf006d97bb50fe849760071f298396ac83d600735548083a192df0089ca5f1598051460083f25f2e9fffac20087e0e119792a7da0081f1cf271c9b4440085a4471f148182f007f751f8ef25fe630083179d92d13e039007b72b5fedee4339007d643ebca9ad72b00738ba969539f58d0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,119790,0x7b27b0daba1077d007b37bdecebe5b3c00000000000000000007588a8af29955be00770aa0f9cdf425f000000000000000000069331eed23c47c5006f01114e4abdf9c0085a8c9ea6d61e68007fca0dc8c2e80f20083b45058ec33cee007dbeb446908e7c500817327b90a13950007b425fc22a7bc33007de530d5849e7e3007735ec688b5c6e0007952d0b1d5223d5006f97fe7a072021d0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,121494,0x7706c827b8452de00000000000000000000000000000000000071801db49ee1e5d000000000000000000000000000000000000653cb1815f20e1f008179423270610fe007b944b0dfe314d9007f7df2fb18d963f0079843d2add99fc5007d3fd265e9850980077126b14970ff4b00799eed6bc3cf3e30071fab463aafe31a00753361692ca648a006b335183a95b7030000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,122741,0x7d459863c64380f00775b5c01b494b1d007b45e56c30efb550075493b4b9532f2d00790c44f986b08eb0071c54187ca88619007551732d7b10759006d70f44569db52d006fd81a09db6741000617a9983b09c3d30000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 8528366975955683245767026740137971481116819745483935970211872

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
