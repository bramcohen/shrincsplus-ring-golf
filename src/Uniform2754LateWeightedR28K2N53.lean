import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K2N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,53,28⟩
def factors := Factors.ofNum 4808 7882 5322

private def p28 : Recipe := ⟨0,65537,0xd1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨191,65538,0xd77c3b8bc8212c900d77d53db36600f500d77e0bf4c1039ee00d7b6483c9e5696900d7bf08884b216b800d7c40505b3633d600d7324699aac805700d778dea03a492df00d79f2f3cfb1f5f700d9e914a7ca8996900d5d86eca08b555500db3c71a3400b37b00d730c6c5e4ee5f200db91c8a52c6d33200d77e8961cb839b900dbed2b3c57f131900d7c72f0976c37b200dd15f659439605800d7b6a230c9bcb0100dbb588f039df03700d17a13e0a98509a00d77bdb75d9c5c0b00d77cf3c54804a3700d77dabded2a833000d7b5d067027bfdd00d7be90b2af46d2a00d7c38d301788a4900d731b9cc292c41900d77851d2b8ad6a100d79ea26f79839bb00d9010bdd2f109a600d5d7fd733ac0e0e00d94cd7a87a4614a00d7307c3e6403ba300d9a6e7396c63c9600d77e294bdd282fb00db03a3430bbcc3500d7c6b733dae8e2400db22fc7c4bfaabc00d7b615634820ec400d9aa079bf42d9c000d17581a6de4fe5b⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨284,65538,0xd795289653771eb00d79776103f950d00000000000000000000d744ba23b340f2c00d74ef8899b9f03d0000000000000000000d3889041276b87d00d5149f29b7ff7a600dbc818aaf0b721200d79e38f1b51eb1400dbdaa6e69fdb19400d7ab2b65b68f73300dbd6104a729247f00d79908d7e34ddc200dba9d51d090ade000d7558d24aaa0ebc00db303b0c224457a00d54dc21ebfee97500d5d0f68b53e625100cf040cb4cc3d3bc0000000000000000000d793ca2c1f08b4200d7961717d6544ce0000000000000000000d742b0b7300e9a600d74cecb63c5a8e10000000000000000000d37afb1950df93d00d50dbee67c4483800d9e5c146195b11c00d79d55675bd31e400d9fa7585815fcd800d7aa1c23d2c280300d9f6912875f5cfb00d797a97e97b0a7c00d9c893507a2eef100d7537fcb2061d3100d945db7c9a9f76900d546d49610dcc9400d3dc1b437e9e48200cd6b8d274ea29d1⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨205,71082,0xd5f6ed06b9291da000000000000000000000000000000000000d53bfd2fa4fb8fe000000000000000000000000000000000000d15533b6189b07700dba5b6cc0ecc45500d76ddb043e4245000db7a787ce98baf600d742cd6db1cc3c000db3a55bbc80e42300d5fa93291f979e400d9ccd95168921e000d547ed1cb81f41200d7f7c24654de2c100d1d4d93d7e7f3c800d33252a2810fb9300c9c9394897d9ff6000000000000000000000000000000000000d5ef80995cbd9c3000000000000000000000000000000000000d532c2d7d93137b000000000000000000000000000000000000d12d43fdc93c60e00d9c5420a5cc39e500d76b5b3ab4666b700d9981daee95575200d73fca5af1f424100d953f76180def4300d5f323dcdce5f4e00d7f4867238c545400d53ea4a4ce0807900d711d4d30bb827f00d1ab8950f6fe82300d13d5dfa427ad9c00c95ba323a22237c⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨319,78152,0xd91220a6985ac6400d5a072dfb9839d000d7c02928cdcd42c00d5492ac04165f1c00d74cfd7f1929abc00d3bee31f15be28800d5ad6a873585fd000d1df2394b3e73fe00d38ae8b0c8da87300cddb4c886a3b14400cd4091c4db913e900c55a51054714738⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨436,83471,0xd13fad6138abf5500d14795847b8c7c400d14cc6e9ccdbff000cdfe1b478c0f3df00cf20ee0da11d90200cf343b79e408d5600c752d9afd7d01ac00c9b5da7ac3b6be700cb247e27ec9241500d7ca1857ec5604200d3761a1f7a968f100d75938af88ee46100d3120b77d05da7500d5cf8d6091ade3b00d150509f28e95f200d505b1c1b63b53200cf407b203be911000d18cdd5ce872df100cb51840eb15f44600c9cc5d8d74632f000c1739f2501c5cf500d13f786b33d4d1e00d147608e76b558e00d14c91f3c804db900cdfda7631762f8b00cf20b41b66c76d700cf340187a9b2b2b00c7510a5fad6b24400c9b537dc9b9584d00cb242cd8d881a4700d5f1e3dd9ef797e00d375e4d79a36a9300d5791b48b53d1e800d311e3bb5b3ca0a00d3fc703417a2f3a00d1501ba924123bc00d321222ed1d609100cf40412e0192ee500cfbbb8c397f19af00cb5132bf9d4ea7800c7e6d65f21bd34400c1725823ef4358c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨469,87147,0xcdc13f02c888dbb00cdcba7ae1b7eeac0000000000000000000cb650fa02f392c300cb901b6651366150000000000000000000c51abf6ff6408a700c72598d000c300b00d5643e67705d57f00d11e0e34b2a9fdc00d5010b730f119ac00cf9094f3b62115b00d3498f213746b3700cdd2e100191cd0f00d166cc2a5e8616400cbaca9fc166a48200cf0fe527e59001000c7a1de951e5098f00c71085db3882a4a00bdc523bb75ad78b0000000000000000000cdc04af6ca7258000cdcab268963146b0000000000000000000cb63a21b236e71f00cb8ea93c0106ff40000000000000000000c51413290d726a900c7223f6fe86fc9e00d3845ce582d33c000d11daeb34c1594700d319b0c6c69b5da00cf8ff950499e8ee00d16a74d20b66c1400cdd1eae4f904aa900cf8cfc2a351c9df00cbab34df1ba895a00cd2f17f558b616a00c79e75e131cb99b00c52edc36e8a023500bd9422865b52b2b⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨532,89213,0xcb32a0ca21d0748000000000000000000000000000000000000c7f1c7b1d3a265f000000000000000000000000000000000000c1e5d412695dd3000d1fb703deb7c43f00cd93b4cdcea7cde00d165bbe1f22cb1d00cd13f3f8e720af000cfbef1140e1e81600cb383c02b5039f400cdd88f836b12f1700c9116cc43a5206700cb550cc7b2766f100c3b9506b27467a400c34a3eb33f0207b00b9dc2621d04288e000000000000000000000000000000000000cb310c5e7269a69000000000000000000000000000000000000c7ed1861e9fe1c3000000000000000000000000000000000000c1d0999f449a16c00d1150bd8f0002f000cd928d426d3fa9d00cf88b4d82f58fcf00cd12f844bf8f6fb00cdec5ab6d12a7db00cb36a56c992454400cd05d8c950406b500c90f0a252b7bdbd00c97cdb13cfed48400c3ae0e8760e8ac600c1678bde916502000b99f036395bc20b⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨506,90782,0xcd7691432b2d34e00cb0d1eea29cbdba00cd0482680e37bb600c9678086cfe973300cb3dc799b44b77700c786fb2adb40b8900c943338f177f44e00c53a171921e50d400c5ac6f0ec0650d800bf76f110126bc6800bd972ac80d77ccf00b579946838ad399⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨413,92699,0xc3aea65a4ae6bc400c3bc7c2f3eb0e6c00c3c5925bc02f5ac00c10c83ade3458be00c138edbe1c3352a00c1523c3fe62f45268b92b4c5e215e9dd00bb60e33118236bd00bbd4f40c323f0c200cbb37d0c156466c00c7550e655c81b4400cb254d936b1f58b00c5ba78a0924b41300c9561b165fef18900c3cbc32a41cb45500c7440ba0b10ec0500c1624b471fff7b100c377d3b00e4250e00bd0dfe48073a6ad00bb433efeedf87f300b3060a79163cb3000c3b87f022b8ee9900c3c654d71f5914000c3cf6b03a0d788100c115531f88f1ff500c141bd2fc1dfc6400c15b0bb18bdbb8868b95c8267dbafd5f00bb71dd067ff8adc00bbe5ede19a144e000cdf4a9b2f457fd700c75b8ed540d747b00cd5132bf8b1779a00c5c30d949875b8a00cb894e04292a91100c3d59bd2227372900c9748a9e2d8e45800c16b1ab8c5abeea00c5b0128e57649db00bd167b32bb250bc00bd739f5c74f5bfc00b31e60c75167432⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨758,94217,0xbffc3a6bda6c94f00c105bb83be173430000000000000000000bd4d36d58489e9600bd805e69f1d5c090000000000000000000b5eab7e63ffab4400b7e27351883b6ec00c905f8c1f21751d00c397973c41ece8e00c75b7eaad0e237600c304572ac12c04000c590473dc2a5aaf00c10b09e6de0ffdd00c37e2e27c91886600bda275188b16f1100bfe582bb8621b7f00b953f6b1a75ce7f00b7ad6e2bc16f40e00af45f87d91c81650000000000000000000c10ac8c438531a700c11284372736e920000000000000000000bd64eea141ad89600bd98cb079be7d520000000000000000000b730b1193d708b700b90f1890dd2f79a00cb2d2d8c78a26f200c3a805f87553f1600c98f800fc14512200c30f620a3e33f9800c7cc2ee730d716100c117e6757cbdca500c5b760701d6101f00bdbb5474226ef7400c31715ee1b5251e00b9736f37031e3b400b9edb2b8add237600afa2a32bf5dd367⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨847,94620,0xbd33d8920130896000000000000000000000000000000000000b9b8a564ab007bf000000000000000000000000000000000000b39ed038ce1b22000c53460fdde6994000bfdeef37a04672700c39810d846453f000bf319281764f06f00c1d716e746acc7100bd3ae03862f4f5f00bfc6b3e2e6418da00b9ee52fb76297f200bd276fbaa938a6a00b56c4900bb1123000b503cc0b6297e1900ab5fdf2206bc7c5000000000000000000000000000000000000bd4d8baf540d3dd000000000000000000000000000000000000b9eb1630119a919000000000000000000000000000000000000b50d8fd7e28053900c76287c1dcc2c1000bffeb4b7d2d71cf00c5d522dda4497c000bf475a8f06ad12600c50ecbc261b841500bd54d203a45ed1300c305605765ab9e800bb113d3e8b3e86f00bf53a6a348abf1400b5b0436cfed832400b72aad84d6c93c800abec569caf8be1e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨954,94640,0xc3a0c9f4d01e18b00bd358a63900f43900c3139c31ffea1ba00bb8df1e4db97b8a00c13d4a417e416d800b99eb1766d4272b00bf2e43cd483accc00b74459dda0dd9eb00bb767be5854e6fb00b1c34181a2e8f5a00b3415ebbce19ddf00a90111a135e304f⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨517,107073,0xb75cfa3a347c15600b768d830f92f8b900b770a3706a73fc500b38c920d896408d00b3cbc4594c7d4ad00b3efc6856932def68abe9c94198b425900adf87d561aac78d00af4e3b0239eb34600c11fe02f083012200bb703da7163260f00bf508a7007d0b9200b99e6f05282e45b00bd54fc91d35080600b775f2c9c114b8500bb1d6bb39732fda00b5035005786bf2000b73546a7a8cb8a300af80680c3af38fa00af195625638eab600a56fa2481f4399f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨274,105868,0xb39c4621232112100b3a8df04c093d4f0000000000000000000aff5e3085eda1dc00b11feb1f2d951140000000000000000000a971f93404a834e00ab52aff9bd2c4c400bd44cb8fa1acf8700b79c4d44be9f0ad00bb803a6af953fb700b5d63d5af57cf2300b98c86d907dfc4e00b3b1a6fde77d71200b757f7e7bc1730300b1388a1c828207700b39783d86e93a4b00abdebd88c38d98c00ab6018df0dae58b00a1b38b6da586dbf⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨331,104968,0xaffa446ec142f56000000000000000000000000000000000000ad4e70c0dc53126000000000000000000000000000000000000a7296031ba853e800b97a4203b59c41800b3deb9a00f455a000b7c3eea4e49458800b31427d934282c600b5d917ab9458a1600b102e226790f9d600b3a12236acb771000ad75c0bfb8e43f500aff38d2ab14f51900a7f9aa0fdf8e7e300a798a5ce404d2d4009dce72bf31a42c4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨415,104729,0xb5c5c9f946490c300b11d282c931524a00b50f642cfc1c66300af4924a02c0e93100b31b4eb84b6606600ad326ba939a3aa500afeaaf993eaabcb00a9a53b9cefe7f4a00ad14b58d15064be00a3d880e5d99114100a3af7140d6947930099b23f19e0edd8a⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨295,105719,0xa9493d7ab89981400a954154a935116a00a95b345d7d3737700a56f4c25d43d1d900a5aadcc60a381d700a5cccd3b88acb37689d8dc36b002570c009fbb822bd45898800a126e33ca18526c00b312bb9e2c98dde00ad5487426a65da400b1447e32085e82200ab8315a1a5041ed00af4b928ea3d5f6400a9600e69c89d9bd00ad14e1b0f28831900a5e2569df76b9f300a922f58c766f8b800a153a55965fd59b009fe354267c5bda900972b871164c26ce⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨262,106616,0xa585e0eb986380800a591a0f4f9ce0620000000000000000000a1ccf6be6600f6e00a30912809e000c200000000000000000009b421ebf0fd50fa009d2c565879f349d00af44abf772438c500a98e2c9e9e9928e00ad7ce080c3b7eb100a7c20cd1e90c9ed00ab84d080978408800a599d0ccb87eb3500a94b18a7a2e7e5200a3201d122a8297200a57bec007dc935d009da8a797f0ec627009d3ad364300f09f0093760ae4de25bda⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨294,106700,0xa1dcfea5ccccab40000000000000000000000000000000000009f325c987f54c1600000000000000000000000000000000000099083a67e1c9f1300ab80cdda6f579cf00a5d4cafcf30661500a9c3e35c4daf97500a509a0f4b0ad5b400a7d001e214031f700a1e7ce0be290ae300a58fbe0709b780e009f56ebd1e9bd15000a1d196a04b873960099c3bb9008045e400997c6f6301b6334008f9ddf087279a7f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,106821,0xa7ce2f40093085200a3176a2948ce17300a70ee326506e76f00a13bf0f4338492c00a514d40156e7a6b009f1fb600e43dafd00a1d4c8128a8814d009b8241479c74a37009f027f502033b750095a85b44fe023e4009593ec10acce629008b69afcdbe97c4d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,107562,0x9b37acccd543b26009b416bfe6a411ab009b47ed291efe7fe00975c7b2df142bd6009791296c98f48970097aef17a207f5bb008f73fad70176e230091ae7cb0a3f41f50093147e01268aafd00a5132895ae82014009f4bc2ef4b182ec00a33f6b70fbdd335009d728c1d8ab112000a14112f9c75fb62009b4c3be2e15d010009f07dfd54db6bb40097c1a8d2d741168009b12b137b06012500933b56c1a7ab34000919f0939c7d60c400890647db4ca4424⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,107898,0x97723edf1da5d0700977cfd5e4f956e2000000000000000000093b9a9bae7a4e2b0093f82354e9f0e6800000000000000000008d2da86d97734af008f29516ed75707d00a13ede6e97d1ee4009b7ff52de3303ca009f71cc5504aec180099ad1a90b42395d009d76029dae26fc80097845d63a572325009b3c224b630d90f0095108b126bbd67100976adef31fb0880008f977ab501462b5008f16d439ea188b400855228f283e9453⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,107347,0x93b85003fc57f0f000000000000000000000000000000000000911976e8f96346d000000000000000000000000000000000000899c7042e1599a7009d6b51ee7a6cfc10097b5b9c5b07975b009ba790892612b240095ec85d1d7f73a70099b054b5d0e095f0093c21d7ecb6d295009772620760e871000913ad50001f95970093ac62bc8d6e455008b93c7c79c45feb0089c950846cdb901007d111fefe0c2629⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107159,0x9996010c5ff2d0b0093e8ef1760123a60097d92ca46bb841e009312ad9c14975d00095dfb45c8231bab008feeca34f7c670100939038ee0a30174008d420c9bf5bc507008fa345b4aade6d50085fb409f5425afd008195ac331ba504f007543a923e7063cf⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108371,0x8bca195d56f9ca1008be0f9d8cfefe34008bededce639d8cb00879e984908c73910089062924eadfeaf0089212bc30649113007d44e66f9581ba30081821b87a18072e008307c130af0bad60095bd99d710e571300910b071afe223e50093fe6570fb7a78d008f2562fcac2ea180091f2aee81c88d26008bf6c13bcce14ad008f827d3a21871e60089323c1587e7e5e008b5088600c556fe0083318d744e8c0670079395bb3b35133f00000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110290,0x87cb596a1fa9e970087dffd2d2de3aba000000000000000000083a112b49d6e6f8008506b6b90492c55000000000000000000077e97505cd87377007d8e245c25d9b460091cfd710f4cefce008d13e5fee4ba0d70091049fb9900e12e008b28cf3e85220d5008df1f314a6870bc0087edb086e0cde09008b7df3257c998e500852820d4bac4edf0087671b9ad7f33bf007f3b500861499e50000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111535,0x83d05bdd0c88e700000000000000000000000000000000000007fcaf10d06b4e1c00000000000000000000000000000000000073f8b68001bd734008dd1199c426964c00891352e79f5e6e5008d027b639940011008724e0c369577010089e890602b116e10083e0baa50470712008774c2cf0b8e24b008117bb4639bed6200836330e099ebaf00079dbf83b7e806b90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112475,0x89c7a50848009cf00850cc18c967a72d0087f55b495b2710d00831a7f8d6bbd2c60085d19295305bd1c007fc33ca987a737f0083556f09f4b79d0007bd37069c7c52b5007f201e310d8748d00712dafb3c79a3290000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 634393639248267391845172625670063459778151287939964769387103317

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K2N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
