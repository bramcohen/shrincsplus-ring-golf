import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N70

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,70,26⟩
def factors := Factors.ofNum 4257 5089 4409

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33fa7f03529ad800d33fa7f03529ad80000000000000000000d53fa7f03529ad800d53fa7f03529ad80000000000000000000d73fa7f03529ad800d73fa7f03529ad800cf8f91ec427418d00cf3fa7f03529ad800d18f91ec427418d00d13fa7f03529ad800d38f91ec427418d00d33fa7f03529ad800d58f91ec427418d00d53fa7f03529ad800d78f91ec427418d00d73fa7f03529ad800d98f91ec427418d00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨43,65538,0xd5d6aa1ac916ff6000000000000000000000000000000000000d732de483d10497000000000000000000000000000000000000d76751cc5e0c7e400d911a64461a045500d509eb40ebd779f00d96d4577813411100d563192dd0518ca00d9e71d54a77ee9500d5d72bd0a64d22900db440ec9f998c0700d734811fd2ae1d900dba7b5b5ea3680f00d77371cd8a260e700dbc8382f03d4e8400d31b239bf5f85b9000000000000000000000000000000000000d71f68129b3d842000000000000000000000000000000000000d77686e3472f035000000000000000000000000000000000000d7b5510b53c32c600d572eea5dd8b47100d544f411e4da59700d5ef14fdd48c8eb00d5b1d491d67d14300d749f9022f01ab100d71fb8a69d510db00d7b673f665a46a200d7788f4540826aa00d91cc4db05ce6e200d7c4618ec89daf000d91f61631c0690c00d32e78d0a300a15⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨130,65538,0xd79ed46e43354db00d756262e6aa174200d7c3ffe1245397000d771f480d84862a00d7da1cc6cccde9200d7793b010b52bd000d7cf0fbcbbf6fef00d757cb6b027b72500d770f96918d8f0600d587c2f0909315200d3ab601a122e90d00cfdaa2c6bcdaab2⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨418,68774,0xd5fd42ff46d382200d701f7d0bc42b2300d70428e7fcd6f2500d53c09d8994863e00d5545886dd456c000d562322019f868f00cfb2d4f95d3cf6f00d1b8db3c2a0559200d3191080b6b649c00db8c415092a234b00d75b32f0b66b71b00db6fec95e8bd3c800d73db111d5550b900db3e960aafc647c00d705a72c72bd6d400d9ec6bbd46cf36800d56afc08fd714c600d925425939594d400d33e2ca344e52f000d3c7cd2ef0893c200c9e3ecb8a904cb000d5f990b41d6449c00d7001eab278b16000d7024fc2681f56200d539345168ab65d00d55182ffaca86de00d55f5c98e95b6ae00cfa5451e27235fa00d1b2134e8ef88d800d315ac89e92fe3f00d9126379ff0822d00d758e535609d33900d7fefef8971989000d73b8e1e9cb2eec00d7bb9f55215f16000d703ce06de05d1100d7580d0d3e2bb5e00d5682681ccd44e300d599e8844b73b7600d33ac8ac775ec9300d126611fe395e8200c9c4ab8dbcebd3f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨642,75783,0xd504c46efbdc06d00d508591837207170000000000000000000d31a1f5e8f0159700d32ee5ff58e34420000000000000000000cd4216e0f2cb36d00cf2b8506e84a67400db09cc895615f0c00d5c220c922049ad00d9bda17ae161c3c00d571fa9d7c6044500d95708d47cafb3200d50ad0c36ed45ae00d7cfee802d634ef00d33c8708c9170f800d5cda299593188b00cf997c9fff98bc400cf43ec2b5534b9300c726b50ff871e010000000000000000000d5006d4c9f2ad0f00d503fc7d57dc74d0000000000000000000d313e1a4bf7eb9400d3288b304c098590000000000000000000cd277b04d1d52be00cf1d2bbfd5d05d800d7728a117a0215700d5bbce3355fe79300d737c2c7790bc1800d56c87b980711e600d5e14b30fd2c14c00d506706e6715e7700d546cc03cd653ee00d33619c540d38e000d345eeac51c10e800cf8a7fba75ba12100cbb91b4e8077ff700c5d4183c7d1e894⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨497,80902,0xd1bf8532cf31e87000000000000000000000000000000000000cfb834f44f1a8e3000000000000000000000000000000000000cb12ff10e935ab700d91243304e5c5de00d3c5769a701e06b00d7ad3c9c24e435800d35a6cb374f49b900d72fcb367d9252f00d1c50d13086f79000d571dc82dda92d600cfd579b278caa2700d33b4b3557e057900cbcd97c01cd955000cb91d8b5eeaea3c00c33249d6de24276000000000000000000000000000000000000d1b1bcfe46833f8000000000000000000000000000000000000cfa58998cf238e4000000000000000000000000000000000000c9e11a0c61ae16f00d5800bb8ce3908100d3ba9404ba8a13000d52dd604099f5e400d35160342bf754b00d3aca43d881d8c900d1b73130ae31f8d00d3064e408392f0b00cfc2682d954a81e00cfc15365c876f1d00cba77604a0e96bf00c914681c79cb3cf00c1df346f4b614ca⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨405,85098,0xd34d259a1c8e46400d171f5d833579d000d1f0b9dbfc5c4e400d1097b7b909035f00d14979308da969300cf3cbe0d91a6fcf00cf70ab72d8e15c300cd1c60e7687e32200cd129b67c55746f00c784930e13e26da00c5476a6090246f600bdad444afdf95f2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨276,88847,0xcb81c5da242426000cb8cfb2afa3326f00cb9457a70418d6c00c904bc9036ce5a000c92cf310463b7b700c943dcbab75ab528ac14e30bc8532aaf00c37831101a1b28700c3f07a4543e33e000d35535b7f40d36800cf0fd284c0afdf500d1e09552b9a8fe800cd71eff6d9add4c00d127d4cade9200d00cb995b8a01f8b8f00cf2a07af4776a2800c95266dedb788f500cb76de234502ba400c51d0bfc26fe3cc00c3766bb22ed724100bb46e997b24c52e00cb82ba2739e636200cb8def780ff537000cb954bf419dae6d00c905a526e6c245900c92ddba6f62f67000c944c551674ea0c8ac153ffde38d4f5c00c37a2039ec6e5e700c3f2696f163674000d1b20c9cf13eb9900cf10657e4bdb2c500d1337b8b543dc8500cd72ba66fcd6cfc00cf7c6e44f4d335900cb9a4fd717bac9000cd82f5706b4eb0a00c9534f758b6c7ae00c9f0d2bb0bc36ef00c51e03911027d7b00c1ebe3b533072f100bb4a0bd95471753⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨383,91543,0xc7e6c85f418dcab00c7f3fac07ff02900000000000000000000c5563392771efd600c585ee0ab118aec0000000000000000000bf25f92e1c0765000c10c88c8f7edcb300cfc845afeb789a900cb671f0cdb1eb3100cf380e8735ee86800c9da41595fe40e200cd75822238d09ab00c7fd2879169494d00cb75387c5bffb4f00c5a5b0b92888bb200c7f959a8646a42400c173d999037ec6600c110b29770f1bd200b7c97e26d3622290000000000000000000c7e8c577702288c00c7f5fd7ef08f04e0000000000000000000c55779c1dd4feab00c58746dfa8212380000000000000000000bf21866136ffcfd00c10cbd2da85ed0000cf22d2710635c1500cb68a0c26e68ec000cd902e8c7fd691200c9dc34daf62e6df00cbe104e74acd63100c7ff2f10da9f6e800c9e433208b9b9f400c5a7156341c9d9d00c74b8423a2a02cd00c1743ca992a1c8e00bf6906e0a5fa29f00b79fc0f5f91158c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨473,92636,0xc537c2e9398b737000000000000000000000000000000000000c1d91ef986c4cd4000000000000000000000000000000000000bd019aac6ca932300cd225b7941a84e800c7c6dc65770bb2500cb893fa23f853ad00c729aca26e3a8ba00c9d3d9c395e2ba100c53e37966cbe85e00c7d4c2324dd493200c30665f1ec5291100c541c8006f41e5e00bda673ad3faf10100bd5f3503100469800b50a0a7a9ccf20c000000000000000000000000000000000000c5400ff302de7bd000000000000000000000000000000000000c1e77d75ba75387000000000000000000000000000000000000bd0c8230759556600cf458d9fcc65bd400c7d258bffd1f6ef00cdb8eaa0e24859100c73121ecb70685700cd0647e08992eed00c54689c21edcf4e00cb06ca2e3b69dfd00c30da42da88e2f700c768c946bcbe5ac00bdb3ad691b47da300bf89c768170d72700b501b1a435c792b⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨945,93014,0xcb97f73ca39222500c52a1dd482cf10200cb13096c773702500c384e3be351fae000c945016cedc06d500c19db4639c2c9e200c7409b52919491300bf4c349d759b5b200c3a5060234678de00b9e213bfd0fdb8900bbc64ce81bc933900b14b30ff427aa98⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨598,98366,0xbf0f53875ed14ac00bf178b219585c7400bf1cf0b7922d76d00bb5cfb33ff64c6700bb8fb902c1c45bd00bbaca26d0b42c0e00b503aa1f7ff88e600b704b2f22bc680600b7523f4078d25d500c753c959d61b4d800c1d528284862fc300c5b0cf9a7b9c33200c1206a828d9829400c3e202e0257d00400bf209dfb771139000c1be48a6609cb2700bbbefb193f8ca0100bf11bac9a991fa000b781b5073bb201900b73c1670ad1b7bc00adf9e784ca5529b⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨332,99459,0xbb5e42eb3841ee100bb67abaa8240ed40000000000000000000b7de9cb7660cfab00b90e38216a853170000000000000000000b1a9dd33cb6a8fb00b377e82b7bf13cc00c3b9e1e026cd60a00bf2b4f7dc9af26900c316e230682455f00bd6d52ccaae869400c13605511144e2800bb6e37f58df1d4500bf2455799407a4600b922c3f4a76d2ab00bb824df24c57aae00b50045f9f96b48e00b3b40125f473e6f00ab3d08053703eeb⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨384,99620,0xb7d1b1da0bc9554000000000000000000000000000000000000b55584aba02e8f9000000000000000000000000000000000000af72cd19d822ead00c11eaa710a3bba500bb80fc8dffb688900bf69e8567c53c6f00b9d6af7412dc09b00bd94196883d8dea00b7daf3669b3187c00bb8009e021de7c400b577e2f85a5f26f00b7fd09d0149b76600b1296927b7ccd6c00b11604bfb24476f00a772a61b089be2e⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,99899,0xbd797a1eff20dd100b7f5b33ae933c5200bbdacc1ed2c2a7b00b7316065996c16800bb0730364eab08600b530e1250dd801f00b7ea9814fbed89e00b1ce309e1b8192300b5341d1c33a14d000ad38d0ac6a2004500ad4a4f802ba40a000a3890411031bffc⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨322,101041,0xb166992cb74768100b1716306b6c4c4b00b17878ee6bc4e4e00adbfc8fe3dd892e00af009221c2e2e8d00af1330c1ba7a1088aa73b783ba5de88700a93f8886742846f00a9a05e1093999c300b9f2b287a2cd79a00b5464cc4b22a2e400b9354524091289100b386ce8fa07cf8200b74f9aaaf03db4100b17d4cbb944feae00b52e8473fc6bf7a00af1f017c68a47b700b1671353ff198ad00a9dba17821c878f00a98fb96ad9bd6c000a12b63b008669b1⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨296,101943,0xadce1e0cdb48b7500adda868f9ff4a0c0000000000000000000ab32d917aba0b3b00ab5a98b0e03c5b70000000000000000000a50c2ef61a0e8fa00a5d4d249227d70500b7410ed87e2af4500b19f5cf4027f20c00b58b64ff4d588d500afee8d491b2e79300b3ac958209fd11500ade328f347afe4e00b1897b03a7fe56000ab750459775916d00adf8ac97420189900a73f27f041a4b1300a71a1ba10bae6b7009d9057d956898c3⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨353,102040,0xab32ff36eb734d3000000000000000000000000000000000000a7b76ac6264f5af000000000000000000000000000000000000a1dbb2f5699c95600b39f21e33750d1d00af0a832ff925aa900b1ffa913497566900ad3e0d58be2869100b116c2f6edc61f200ab391a0e0c3895200af02742facdf9a300a7e39095d25ad7c00ab4e90f080d171200a37850898bc5eb900a372f96946c6d270099dd83e2c729ce2⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102223,0xb1108bd24de48ae00ab5ab8a9b564a6c00af4f162175600c800a99c93b6dc4ec5b00ad6b35bf758818200a792d72c506583d00ab4b5793829afc800a52b69e08505dd300a7993859751e14a009f95201b551906f009fbe6f6dce917d20095df410038f3e4a⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102904,0xa3e0a39d0231aa700a3ee4946bfe72cb00a3f764c57da187400a12e50568ba49f800a157267b0ed00ac00a16e3c6c6e3f8ae0099a6ceb9d6573df009bbcd21ad49694d009d18e223066df4500ad6229c0719f4f900a7c15afe51e44a800abaf85aa949b00f00a708626fa2dd61b00a9ccfb88450390200a3fd6cc2b11f08b00a79a39064ed93d400a17cbe8909f4b6500a3e636ad9d96935009d3df835b604528009d01aa7371f64cb00936cc15eb091c4e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103151,0xa129dd397db9f8f00a131e16eca2c97500000000000000000009d86214af7ae7d6009db9035cf770d2b0000000000000000000970fce5a66d25ae00991895c20d6cc4000a9b1ba03b84aadf00a5126dc46c550e300a9078bf9859266300a342765e0f03bce00a71a253b0dd561300a1375f1042ae24200a3ff9f27e11c8ff009dda4c2ffa5698e00a142658515c934f009984d177a6f8fb50097e456c25415f76008b9ba3dabe93ebe⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103009,0x9d677b9d816eb1800000000000000000000000000000000000099e7b9046ebd0a40000000000000000000000000000000000009331eb8622990e300a5ff7192551ec6b00a143691dfca31fa00a5373ce48b8776b009f7ccf31704b3f000a34da6f7a7c1079009d6f1df0ce7561600a12daa4f3c8bc8b009b0fc44016cc7d3009d6e5058bdc3de8009559b7c74d8b79500912496737215091008534b328985b2ef⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103477,0xa32b5d5dd1311f5009d79dcc9d57798b00a169492a717b60f009bb7f467a23b59f009f7b9ccfbf32bf400999b28ffccd9776009d46868659a81920097121c444c61cec009956e439782ed5b008f68e54c1d187a200891dff95a79ecf500000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105536,0x9578e43d22bb0b100958be6dac2e8fac009596aa59203053300914a777b95b3c4e0091a7dc21a29e1050091d5d6ceb0b9f850085bdf012b6775c0008b10a84f6c8bb81008b7542c3902adeb009f50b48d40439670099a5829cee39d31009d8b88b5c228a1c0097da9df69a51951009b8adb5090803b800959dffe2b653d7b00993461fb08d0ad30091f2e2f4139d1240093fca162e6776e4008bb0bca1bbe23580000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108297,0x916e33f6ef91c4100917f4168c7d395c00000000000000000008d3a87c3b907490008d94e1a5872b9f50000000000000000000814fe634fa531dd00871927e637bae0e009b5e8f469ff76c60095b21595e0d5d280099904874a0520030093d98e3af539cdc009781c59ad143b5900918a92bd15307c6009525d194b82b288008dcc9419b144c620091067dc727c99db0087be3986cd4cb8c0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110209,0x8d64cc36a2cf36d000000000000000000000000000000000000894f3596ebe51f10000000000000000000000000000000000007d5a5e6a3b5e21b009758d0d32be7c1b0091a7c7aa986bf5b009582e378611cd45008fc5e94781409b000936e1f0032e9588008d721608811542a0091140bcc91bb9dd0089a145d0354f9fa008bfb5467edce85e0083501d8903d87f60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111492,0x9347b62fce10a19008d90c03be75a1b000916af8af131b9ed008ba6fff35f1add7008f50df5832958da00894f25ea82ddca6008be946e28946d1b0085503590be75adc0087958797b436af900799e137208d600e0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 137693743989002654239609562066740736935532504834218913342817837239

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N70
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
