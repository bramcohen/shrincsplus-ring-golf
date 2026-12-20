import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N57

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,57,26⟩
def factors := Factors.ofNum 4288 5284 4467

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34be791d5b5a9900d34be791d5b5a990000000000000000000d54be791d5b5a9900d54be791d5b5a990000000000000000000d74be791d5b5a9900d74be791d5b5a9900cf9ee1764b2314000cf4be791d5b5a9900d19ee1764b2314000d14be791d5b5a9900d39ee1764b2314000d34be791d5b5a9900d59ee1764b2314000d54be791d5b5a9900d79ee1764b2314000d74be791d5b5a9900d99ee1764b2314000d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨60,65538,0xd5cecd61d8b07bd000000000000000000000000000000000000d72d54b36b18587000000000000000000000000000000000000d75ebb41cb0222400d90d31ce4f2332200d5059a790fb149e00d9674d6c11abf3700d55d4f7568ad7d400d9df0310076868600d5cf4f17b5e69f000db3e5c55f69b9f300d72ef78b00b62c900db9ee923e098e5e00d76adb42f71bb2600dbb79809adfd25b00d1b37c7c5aa6cd5000000000000000000000000000000000000d72659d5afd4f8b000000000000000000000000000000000000d77f12551427f25000000000000000000000000000000000000d7bcc70c43947a300d57adff9e52d1db00d54cf744f3ad46100d5f9a6fa33a3bf900d5bc7dca5bf273e00d750ea43ffc088700d726ad801e2484200d7bf3c6a9d31fba00d7812ea7b0eacd200d9217d3a4cada3c00d7cc6b55c6b874700d91eb18b7de11ad00d1de69f8a397b0c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨165,65538,0xd7a18ae2b44364a00d758c5ab98c77a400d7c5ed4c34d3f1400d773ccee3744d0a00d7da19be65320d100d77915f330715ec00d7cadf1ecc4571500d7535f4540ad53c00d763edbd7b049b000d56cd52ae01b96700d345be9ec44c6e100cf4655baf8514d9⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69151,0xd5e651a434a3e9700d5ecfd9e90f512600d5f15f5ed7af2c600d522ca4ff906c4000d53ac8f25fbb05f00d54874efa0547b500cf404482b9c6d1a00d1703727411a9c300d1e126e86b6e09f00db845fe3881d5e000d753a89cd2070d900db6604fd29ab20300d73440a56f0c11000db326f40b75e1a700d5f45b9caa74e8f00d9d0161c0029d5000d55121e75a85b8a00d9083eb0dfd78ab00d313229236c224600d33b63cd9b7066e00c944aa6474a5d6e00d5e398188f6e14b00d5ea4412ebbf3da00d5eea5d3327957b00d520bdc42388ebd00d538bc668a3d2dd00d5466863cad6a3300cf36ecb6646766600d16b8b41166ae6a00d1dc7b0240be54500d917573f8ddaa3100d751effa89a8f3700d9024a85b72644200d732a9bd9b317cb00d7bb6b096688c8600d5f1a211053f14400d7512162af9e6f500d54f155b8507e0700d580899bdfe21e300d310cc9f216a49900cfa83b874897afe00c931dd38d933945⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨596,76474,0xd3d80ab28e9c9cc00d3deeffbedeb4270000000000000000000d1e9bdd4db6959400d30887c0c83d06a0000000000000000000cbca8ba1597394600cdda2521d7e548e00d9f3a82295ba67300d5a5aa966ca41f700d99e34f89eaa9e200d55647c3a60dffa00d939b16b577a4f100d3e3b0f6cfd8a2900d79dfae8b40e84500d31571f876c010800d58a9a510c5045400cf4f7d851341afc00cdb433b78bc696600c57bbcfe210d2ab0000000000000000000d3d1fb1145c0a8b00d3d8d849eaade9d0000000000000000000d1e14e9e189543a00d3043b1e9a1b8e90000000000000000000cba8f937af55bfe00cdc7eb918e6d02b00d769d9e159ab75600d5a11e90743ab3f00d72d244a29335ab00d5526758818228800d5c97f4069e158000d3dd93c61d257fe00d52f3e3e6f33db700d31117fe8d50e2f00d321f8f4b3727e300cf45f004e7faadb00cb355d486b144e300c537694d6c31598⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨482,81741,0xd18115c42e66d7a000000000000000000000000000000000000cf6bc50c60aef61000000000000000000000000000000000000c97aeeba031ebc200d7eb93d783485a300d394bbe071cb27400d77be7c66c6f17500d330f2dedf9a25100d70839ab891ddf700d1862c520d19e1c00d539b8627a19d5e00cf865775086c5fa00d1ff54e799db96500cb5d37d64281ab000cb031baf19bc2c300c170d895d30e1e6000000000000000000000000000000000000d17800736785d31000000000000000000000000000000000000cf5fe3748402329000000000000000000000000000000000000c951ec1ce65ef7a00d565a1858e3ede600d38d49cde4958d500d515a70db39ec3d00d32ad920f30001800d3838bcae485eb000d17d092e1f9977000d1cebce1d6d134a00cf7a2fd8438a56400cf7b3ff6b0caf5800cb4651b1d7044f300c7732abcbdb7b1700c12c797460f1bbf⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,85991,0xd327aec6fd75f2300d13d9027151352f00d1b331212e9f36e00cfc193f5dc2de6700d11b43f04c4a2f100cf063ea9c80746600cf3405129b862ae00cbc4560560d68aa00cbb135ceede840100c709c5589649ea800c39786f5e74b99500bbdcc934407b48f⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨313,89868,0xcb2d80792ffe01c00cb36c81abe6685900cb3ce059dbea91700c77d47561d5e36500c7bd3de56bf945c00c7e1afe59ed07fd70bf8f164088801de00c1e9a34640f734200c347171457bc7ad00d318bad7c4fc94c00cdbd33fb09c635b00d185ffc475b3e8600cd2a38597879b3a00cfd63184d73d06900cb410756270250200cdc9c5afad5de1d00c7f8d06181e0b9800cb09febf87b0c9400c37970db7efacf800c1a868fde00e30d00b952d0160567cfb00cb2e3dc5b127fb000cb3785673f907ec00cb3d9da65d148a900c77ea2a963d6e1700c7be9938b271f0d00c7e30b38e5492af70bf96fc55b2f5b6c00c1ec35976b92ee900c348603ced0a58000d16cfeb4b30527100cdbe1ee5d4872ac00cffe380abae81e400cd2ad842803a95200cf3534ce34a9ae500cb41c4a2a82c49400cd304023ac1649700c7fa2bb4c85964a00c96a94f47cd512500c37aba041448acb00c11dccc46dd794300b9564dd931aef75⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨428,92789,0xc7660eb0affeb1800c77091da21b071e0000000000000000000c3d37d5477b371c00c50e5ccf37270e10000000000000000000bd4a2469ebbcb8300bf4adbbbfe03b8900cf64bffe2bc786c00cb173749c167e6100cde00b3a54b04d300c969d6035946ef300cd1833eb401efed00c777e31bb39a83e00cb0d702c8fc668400c526c55b88572a200c753e3c837b09c700bfd5d5691eea5b100bf20692e06b783600b5b708aaf1963650000000000000000000c767a040984aa8100c77227caaf4177b0000000000000000000c3d5b1061c1788f00c50f84943a050fe0000000000000000000bd4a22b11ead3ee00bf4c12132aba68000cdd0e243a5a9e8600cb1861f68358b0500cd3ac307a6bf93100c96b5990da3daf400cb712983b4e278800c7797c07be2ed6400c965ecc4a5ad4f300c527f5f6404347600c5c9e483175890f00bfd749ccecc02e000bd8708b7dbae94000b5aa5d8d814d555⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨454,94083,0xc3af9bd8ed5ad1c000000000000000000000000000000000000c131fc85c56a2d1000000000000000000000000000000000000bb16402ce545b5b00cbacfc3c0bb256400c74dd43dc56ca6500cb1d2894804fa3f00c5abc6f0e2bb17600c94a244bac951f900c3b96d06e71574400c73e19ac23b52fb00c1582addbf0f8a000c3993c8eb2384d100bbf06c02dfc311d00bb5f3293c12e2b600b1f2738d003da4f000000000000000000000000000000000000c3ba2278d25a1c8000000000000000000000000000000000000c13b06404e402ca000000000000000000000000000000000000bb26f02469a0f5100cdeb325040e493100c755463c14c662600cd468317096b30800c5b55bbee49274600cb7a04cf25fc3fc00c3c3fbb7907d22d00c96c3b253a62d6500c1614cedd6af16a00c5d49576e3d0b7400bd013d77f46b28300bd9220c96e91fd700b1ed8bb65715352⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨993,94579,0xcb21b3be72d20ab00c3997eb0559392100c97f0cabe121b9e00c3054c095d001fc00c7b80c9da7f8ec000c10c12f3edb90e700c5a0e7af13140ea00bd951f431997af200c1fe9685e7f395e00b7faf303fd0c3fd00b9b473c5c99f01b00af1765b182bb6a8⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨584,100578,0xbd4ca9e322fd07a00bd578c14daea18c00bd5eb1f960bf5fe00b989b3a8c92147200b9c87c2ed5bb1a600b9ec42166f868c870b1f7d0a6e27cb2400b5029f1db0f694600b554c3b377aeb8b00c5c835e07ba9d6200c136e5a20f61dc000c51b39e7f47dafb00bf7380528997a7300c3306249d67baab00bd6390aaf1ba82300c10bdc2fb16479300bb017aaecaef36a00bd2b8bccc7767f800b587095ebff11a600b51d2069d7cdd5800ab984cd1679f6d2⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨307,101706,0xb98f5cef80be08f00b99b3533259757b0000000000000000000b5f5d8dca0b2c8a00b71fa551a80bc710000000000000000000af810297f10925c00b160d2fcc120f0d00c313dadb229749e00bd70ff83b5ae1c100c1535fc9cf2846a00bbb59ee3565650a00bf6c0402a27c93600b9a375b8f6e72a200bd46c29cacd8dbd00b738194d9251c4b00b98eda380e5a6ed00b1ee41af1ce90b400b16f06d4dc4f15b00a7e6341a79ade65⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨362,101852,0xb5efc45546f94ac000000000000000000000000000000000000b351df1049e7748000000000000000000000000000000000000ad3be982ac5deb400bf4c5a88fd67dfd00b9b908d0753c2fc00bd9920ba3d51a2f00b90622985458afc00bbb959345f05e6900b5fac39bf2e0cad00b990b100c93b78900b37900563363acb00b5ef47d7fd4047100af0a8aeddfa348900adaeb32b09bbde400a5083d6f073016a⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,102032,0xbb96c991ed5bea400b70b5f0e0cf1e8000b9f38901169753100b53cedcf77bfa8900b90bfb73497b6c200b32fa5f8d60a58800b5ddd872a932bbe00afaf6490e5a037100b3174a126cfd14000a9fd498abbc0d1c00a9d96c7ebf41273009ffc3d0ddb4de55⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,103118,0xaf4b81c57c2324200af56407862f23f600af5d4f0cf2a87a100ab7ffc88ac78d1400abbcfcf35bbdc1600abdfbef8c9768a270a3c5b82465d69c600a5e7a21923c8b5400a742a4b1dc04d1600b7f49a434b28e9b00b34428fa10869f500b72f44993ab214100b17a2fe715ff92d00b53e795e0462c4c00af621ddc9502edb00b3121dbaefc029200abf5cd5646709ef00af2ba14f6cdb4fb00a772e2ce4c9317c00a710fdc7221f3c3009d6e68653e86c36⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨264,103994,0xab8ef2cf4e15efc00ab9ab6af6e14f770000000000000000000a7ead68dfc3b0eb00a9192856edbc4d00000000000000000000a175dcbee5468b000a350e96ef34c58a00b52c57f297dcac000af80cfd06ab50d500b3697b9faaa990900adbe84dc7931f9000b17b6ad32dc5bd100aba2e8b90b4959400af4d3e24a33e26200a930f42a8895ed300ab8d9118f7e444500a3d7cfd47bb1a3600a36e491c6c065b10099d617588b1d3fe⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨332,104043,0xa7f056935ce2c8f000000000000000000000000000000000000a54baa8931dd42b0000000000000000000000000000000000009f36bcd8949f5b500b169b93b734b7a100abcc6b64bdc223a00afb3f99e836db5500ab0bf10027bb75500adcc871ec1949ff00a7fb4c14951be8f00ab99750a5445a8700a571cf529fbf38800a7f01adae8a1e1e00a10199099e37452009fb709561017a1d009704323ee97ac21⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104152,0xadbad22f346d8f400a91774c9cf2cd4700ad0a69fb2cfccf300a7449b3460051cf00ab18315bb49d53700a530fc552d284d200a7ea330bb50902d00a1a9e3a6cf2d12e00a51a26b68559ae6009bf857ab3a09e33009be72b5d5eeeec90091d8adfd23eed65⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104830,0xa1520ba1f91c74e00a15c60a4851313000a16345ca10fe1fe009d8bcae7465b1cd009dc5e0fe7b73887009de6b75d1583c520095cbb14a5b741f800990436cbd6ec0b700994d01e079cca9400ab0cb1375cf8cfc00a5523e6affc6e4200a9405f184fd91cf00a38465cbdae535f00a74bd108088e93900a167d6b987da80b00a51a7652dddd0b5009dfb5a5bafce34900a13530cb2e50c8300997b2d17519de2e0099025da6f73b874008f5aac104a995a8⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105091,0x9d8a6ff2cff18d9009d95ff6c6c25e7e000000000000000000099e119b2b84fb0c009b136efeb668a5a00000000000000000009314e131b0b83cc009539cbedfd908aa00a7353e2f1ef373000a18443031f01afe00a56fd2d6046817d009fbd4c86583027b00a37e09df2483c74009d9dedd517fd41700a14c26c9abfa371009b2a491b76451e5009d8721d945ffb0a0095bd84c44a1bdf20093c38a2261f924700872cad48c40fac5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104885,0x99c63cfba3f6b3400000000000000000000000000000000000097221f7147f3c040000000000000000000000000000000000008f2e07e8e556fb800a359b12e3d82d52009db1df3d8fece9300a19c293bf8cfabd009bf33aeca544c64009fad90729d2285c0099d0ba32318dfc1009d7618d282e8c8d009747183875e86f40099ad73c8e75831d00917be1e73daab3f008bb09d877bcd4d0007f7da6add20a1e9⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105186,0x9f813ebd83060d50099e2e72ec884179009dc883bbbedf2f2009913771c1cc8041009bd40e92fbde5fe0095f355f986cb2d6009985c3e27c75b7900933d47aa7827241009585157135f0500008b6254392dff239008361a08d3198f1f00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107047,0x91b7ce00b1f6d450091cee44adff63c30091dbf6b7bc50a7c008d6cd8f1f0f6515008dd8f2f4c7253ed008f0715b20228db80081b5d2de304bf4d00870bb2415b9a18f00876e7817b1bf6cd009b9f518d3736d0a009702623060315970099e02deb0358b4800951dc5a7fd4eb3c0097d4e63f72988b80091e4dee76bad788009562e891b4b2845008f17e55376e2657009111c71485bc0b20087a8dceada143c30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109673,0x8d9d62bc3245562008db1a0aeb4aaa370000000000000000000894c901a93177610089b3aa91cb82ec100000000000000000007d49c99164cf3710083140a42204f0110097a1026470ae6b9009300c46c19d4bef0095d56167ed7e069009113924bf85618d0093bb2179be0c970008dbf0dce0d43053009147613559c38150089f333b21d08072008d132ca31933f1a0083b61afc208ba8f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111550,0x89865976501a177000000000000000000000000000000000000855911fea46060b0000000000000000000000000000000000007954110213a990f00938cc4ba2b1dc71008de50afbda6eb220091b708e337f3734008bff4657b16c7ed008f971636e86cefa008995be869e72ce8008d29fe5b75763480085b552db9d146d8008904c8753381d9a007f49ffe3b5638010000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112815,0x8f6d2df0485382f0089bc3db301821f1008d8f0f3583b64e40087cdb24fadcba7a008b6b41e2b23cbf80085647ee86721619008900e378fed9210008155a88c92ba36100839bf5e9d44c2380075968aa7934472c0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 22731387908536845816564630882776529744488988922090216504722565796

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N57
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
