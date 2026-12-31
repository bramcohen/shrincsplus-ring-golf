import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR33K1N21

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,21,33⟩
def factors := Factors.ofNum 5825 11643 6563

private def p33 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d56daaa7f5fc70f000000000000000000000000000000000000d76daaa7f5fc70f000000000000000000000000000000000000d96daaa7f5fc70f00d1c91551f37b8d400d16daaa7f5fc70f00d3c91551f37b8d400d36daaa7f5fc70f00d5c91551f37b8d400d56daaa7f5fc70f00d7c91551f37b8d400d76daaa7f5fc70f00d9c91551f37b8d400d96daaa7f5fc70f00dbc91551f37b8d400d9014856b0e6bd3⟩
private def g33 := p33.grid factors row 33 Table.last
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) (Suffix.last factors row) ck33

private def p32 : Recipe := ⟨1071,65538,0xd78ece0a2b4681500d761d3816230e1400d90a230470c909500d7d855d188bb52100d96288b18c0964d00d93904b2ea6f4c100d9d5e2f6b01403700d99858abb3b54a100db2e3396d5548da00d9e3148c8d0323a00db1f25388d11a2b00d1559e542ef389a⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨639,65538,0xd976caab3a3a77b00d9798f905e3b06d00d97b61255d064ed00d930b82f6bb399c00d93f27b80d8a13700d9476162370ebf600d1b8a0fca8ccc2f00d581ae5eb9c205a00d70b9c6c2bceccb00dd81c1f107dd68100d9624adb01dec8700dda0b73d69b384c00d97be50ae1e183200ddae37db687eb4d00d97c9e58071119000dd96424165674f000d94c99901e570c200dd26f75a6a2d03800d7395f04eb7bcc300d557385f929d7c300cb8d950383ab90000d9785edf7f5cc4800d97b23c4a35d53b00d97cf559a2289bb00d9324414e6f015800d940b39d88c68f300d948ed47b24b3b100d1cb741e6c6234000d58663272aa761f00d70df6d064417ac00dd2ec1a48166cce00d9639380e94001d00dd478e5061e40a600d97d5ad75728c9200dd52cae6786e83e00d97e328c4c3365e00dd40e862db2202600d94e2575999387d00dbd206cecbdb7f500d73bb96923ee7a600d50056f88398f5a00cb9cd1f14548e8d⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨441,69977,0xd7c10dc8842a14500d7c5ea617f18e8a0000000000000000000d702f64a20be5fd00d713fddda03b4150000000000000000000cf2f62ee751684100d1bc8d4fcd1473200dd75f013e73d09600d946192394c51b400dd5390d45c9719c00d922e315edf254400dd1b893a8b1dadb00d7c94040be3be4c00db9a6b19afa29eb00d71f1003b3e84d300d9a01a7b92621dc00d356fd6ca8073d700d1058729feee70c00c76ce6c613f050e0000000000000000000d7c5556d8a7328400d7ca36b2f629b650000000000000000000d706021d8353d3100d717198fa116c5c0000000000000000000cf4098af37c618600d1c69b4826b4d1800dd288ef3b7e56e200d948bad5c7771bf00dd0e3ac0e879b7c00d9256217cbc06e200dbc4d686b30aeb900d7cd8fc155cb4f100db496e4e488591b00d72235c7b2aecb500d94f39a57af1fdb00d35c75f737aedb700cf9b2c82405ec2800c76ed8067a5c496⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨497,78245,0xd57a569d654e078000000000000000000000000000000000000d36af53bd73686d000000000000000000000000000000000000cbd74fe96bcb03300dbb5e73234f8d7400d76eda0fb0a9e5c00db609e4acdbc59b00d71ffae895998eb00d9fdb3f6e9fff0200d57ed7640bed70d00d93644202c1719e00d3845bcb782f21000d5f030358563a7500cf2956b2c3565e700cd066e7936b377d00c33096374a2f6c4000000000000000000000000000000000000d580363f7d81ab8000000000000000000000000000000000000d371ad0807cede8000000000000000000000000000000000000cbf203a3ce6370700db5df4a78f8b9cb00d773b80921bf93e00db1b1e739c7c28a00d724084a3f3007600d99ae638e290d6400d584c09547f63ee00d7f782b6c1b993800d38b46a885e04f900d5956cf1df83e9500cf31a49c03fba4b00cba5171d1bad8f200c3371ad565c89ce⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨779,84611,0xd92e5e42a217cc700d5375023460340e00d7c1fc99a32271000d3beb70eafe76f600d725d2b3f72321b00d305ce1e2f7e1d300d539f394a6a738800cfb7b76211df0aa00d192b61ccc902d000c96fb1a30ec2c7a00c7655b0d6e343ab00bd74293091858fc⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨814,89910,0xcf152fe0ad12e9800cf1e7386b41c14a00cf24892838b3efc00cb35258eddb624d00cb7353491c1326100cb96c0fd53d1df600c16307ab270b14d00c52683d3cdc913f00c5985652b16831e00d70c8f75935128200d1aa0dbd8e62e4300d5736bc80eba52400d11b517c7ac885700d3b880d6cf715ec00cf28ae5c529824900d199df7557bbcd100cbad3c4c69103bf00cd943d6a92148c000c5ddff532ace65000c340d87c537c20c00b9b0cb53afaaef600cf173af1ce8cd4f00cf207e97d59600100cf2694395a2ddb300cb38d04666b1fef00cb76fe00a50f00400cb9a6bb4dccdb9828c184f52f6ea978100c52bee5d0172c7f00c59dc0dbe511e5c00d724f78500b8c5e00d1ac75252b9ece500d597e394632e8b400d11d0347b5d54de00d3e6b704b00079500cf2ab96d741210100d1cab7634e0619400cbb0e703f20c16200cdd609c1f2a3a7600c5e369dc5e7818e00c36c3f3c2b3de9400b9bc208b3877c9a⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨832,94164,0xcb2496aab80476300cb2e885dbc2f5c50000000000000000000c7417d2aa190bb600c783c04dbe4077c0000000000000000000bdece9d705a6d3200c157ee6f9ec354d00d3407cdda9e088500cdf2df561c6a3ce00d1a66e86885262100cd3b178dd53410d00cfda6a9d9888fe700cb357673f06d83700cda844c361b0faa00c7b013dd46cf5e200c9c5859fb355bb300c307efc14a0b04b00bf64160a04acecb00b5ddf4180c62ce30000000000000000000cb292d2a52c5ccd00cb332af5e2c7b540000000000000000000c748fa7cc4fc9d500c78b88e1c5c3b260000000000000000000bf15f0baf3e0a6e00c16533f83e81e7900d35ec2ea6926eda00cdf901702a48b4400d1d19f60b72ec6600cd3f3d3b3df293800d106f0a42a15b4c00cb3a2149bf03f2900cddb513c23d41d200c7b80c32bfe095400cb03e5e064ec13600c30f1535881755400bf9326cabcc990b00b5f29bc11092420⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨882,96602,0xc734abb1768e5c3000000000000000000000000000000000000c36f9536cd43af2000000000000000000000000000000000000bb75181dc0aed6b00cf5d32ec48bad6700cb0ce1c7ea5fdd800cdc10e86f31ea2200c94b3c608b9c3f700cbec6f0b33610bf00c73d3b097478a5900c9b2f1fab50efaa00c3af82ce22104f400c5dbc50d2e8c41000bdcaca73fd5139700bb756d07e9e597000b19f3ec369afbb5000000000000000000000000000000000000c73c71c1c8f2082000000000000000000000000000000000000c37c6c5d59ed987000000000000000000000000000000000000bba641952cd73a100cf7ee18d0e2520800cb124b69a3b4cf800cdefdcb298d1e2700c95267a57ff4d1c00cd1142b54a8172b00c7451868e5fb56a00c9e716755b36fe600c3bcf186f5154ae00c70f0d134b0f05d00bde38d5e9ea0a7d00bba705b3f77a63c00b1be2ddfe660a60⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨1134,97899,0xcf5da04bb3933f500c7222aa47aa3a0100cdbb68aab9ec91500c5613b2ebd074bf00cbdd900397c0ae700c34cae32d3cf68600c9999443275917d00bfaaeb10f3b90f800c5a05fa138737d700b946a4c319d8d0900bb3690386f1f97800ad41741cd61c337⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨1781,99008,0xbf2752d403f1e2000bf331886332354100bf3ad3d5650c7f600bb274f8de46edcb00bb63adfd7ec379200bb8613b78bd9c7d00b18e34a91448cac00b50fbadbac102fc00b574d841d3af47700c781ab4e248418900c325e40b028a16500c5e25c4e3976f4500c15ec19744dbf7400c3fb8069472610700bf401852e3489ec00c1a1c0ba6fa18de00bb9be783f2ae70e00bd7b77c2259f59a00b5b2ba563777b9a00b353999e4d0851200a998e99261e1dde00bf2752d403f1e2000bf331886332354100bf3ad3d5650c7f600bb274f8de46edcb00bb63adfd7ec379200bb8613b78bd9c7d00b18e34a91448cac00b50fbadbac102fc00b574d841d3af47700c781ab4e248418900c325e40b028a16500c5e25c4e3976f4500c15ec19744dbf7400c3fb8069472610700bf401852e3489ec00c1a1c0ba6fa18de00bb9be783f2ae70e00bd7b77c2259f59a00b5b2ba563777b9a00b353999e4d0851200a998e99261e1dde⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨719,99890,0xbb22f96a80e9eb100bb2e4b6ac8c13410000000000000000000b72e2314b70498800b76e153421b82920000000000000000000adf78fa7960853800b13e5c91daab60500c37a9a11777a16200bf1f63ae5e462c700c1d5e9624e52e5f00bd549c9392a9e3a00bfed0b79a0bb13d00bb363446ff1c53300bd9e46625e92be300b798df7ac9e88cd00b9a703968f4d6d900b1e3abaf0d830c100af588d92267f47200a5b6effca0f871f0000000000000000000bb22f96a80e9eb100bb2e4b6ac8c13410000000000000000000b72e2314b70498800b76e153421b82920000000000000000000adf78fa7960853800b13e5c91daab60500c37a9a11777a16200bf1f63ae5e462c700c1d5e9624e52e5f00bd549c9392a9e3a00bfed0b79a0bb13d00bb363446ff1c53300bd9e46625e92be300b798df7ac9e88cd00b9a703968f4d6d900b1e3abaf0d830c100af588d92267f47200a5b6effca0f871f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨768,99911,0xb72922d5622471a000000000000000000000000000000000000b356a6f0e28035e000000000000000000000000000000000000ab701668fddc2aa00bf7119c9ca7a77400bb18267a30cc09b00bdcae3e732f942100b94d1efdcaad9fe00bbe4de9b648364300b732379dbf4909900b99e80c7b32873b00b393eebf5f8695700b5ba50cbb02142e00ada8efa4cb18bc900ab64dc50c086bd100a1807abfb70f7d6000000000000000000000000000000000000b72922d5622471a000000000000000000000000000000000000b356a6f0e28035e000000000000000000000000000000000000ab701668fddc2aa00bf7119c9ca7a77400bb18267a30cc09b00bdcae3e732f942100b94d1efdcaad9fe00bbe4de9b648364300b732379dbf4909900b99e80c7b32873b00b393eebf5f8695700b5ba50cbb02142e00ada8efa4cb18bc900ab64dc50c086bd100a1807abfb70f7d6⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨840,99730,0xbb69d812afeda1900b712db7a8c328de00b9c2897ee8cf84c00b5474015c81846900b7dba9e67156df000b32b5b39a3addb900b591207ba396adf00af73c1a354d92c400b1942583289d9f000a90bdc15623de9b00a739168642c3972009bfaf20d994f886⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨358,130810,0xb14b1347fb73c1f00b15a4f0c2135ad400b164504d623972900abe13f9cee700d800ad25c8436cdec5c00ad44122d2bc898828a176bed00ec7f5900a530aa5d0e0558300a5a695a6492731e00bd235282690d9b200b72d3a2034b9a0f00bb13bd543ffbdf600b50e9b33777514200b7b0e0a3a2c6b1700b16b2144a1700b300b508b53b52709ba00ad574a881993d5e00af5e1740ec0d2ad00a5eec085156e35700a36eddddf3f97bb0099374e6f8c9814d⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨233,126647,0xad29d559bd0acc900ad374d06fbe9ab40000000000000000000a7c9e5d97786a4b00a91bb34631f193d00000000000000000009dfbaa04b1fb74200a15f4a350e768f500b7dc5784c98484800b1ef953a485bf3a00b5d12f3e8263f7500afcbd3aa93de41100b37ad81abe633e600ad40bb3797e07a100afea04c68037d0700a94064470f9daf500ab7551850274c0700a30ee23a29aa349009f8da2bb3c4336c0095559f3673513da⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨277,124359,0xa91be661cc088d8000000000000000000000000000000000000a3edd94e74463b00000000000000000000000000000000000009b71d3f11335baa00b39d4caeebdfe0a00adaf1a11077585700b19b9f4dd7f17d200ab98e8078952c9900af584afe46b4da300a925f12f31ad44400abcd5caf262e45400a529e166d08ff1300a77832ecdedc427009dcdfe992bc6cc4009b9851b46dd108c009123cdc0083c60d⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨320,123147,0xaf76dca4080c55100a9861f7c9f8ae4000ad78eafc2bc8e5700a775c2f570f8b4200ab3e193180d630800a50e4d395eeac2f00a7a88f486d40e4000a102bfc2b8a116b00a34c0560c9a2f3c00990a8d1d05c297000975bfdfb80f165f008b4a1b29a33f44a⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨250,123528,0x9fbb2cf29f152ae009fce4e2e83b0cd9009fdade8b7dbcd2e009b4d962024beeb6009b96c38d9b9f80d009bc0759ac89ebb62891001dd1948f6010093a895266de39d5009526cddb507b59b00ab5b8553bc8a0b400a566737013a1fdb00a95b14f70db20dd00a3540e0dd60aa8400a71fd95726e2d0e009fe36dd4e2eb71500a37004059fe73db009bdaeaf99511ea5009df16fec9a7f07b0095594d7b19b338d0091f96da7bb042cb0087b0a9411892248⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨198,124111,0x9b9b1aa33a2c952009baca677f25eded0000000000000000000973fefd85f355e200978b7edba197b5d00000000000000000288d617025cf0267e008fea5eb27add99b00a73e3cf38f22bab00a145a22123fca2400a53ce174dcb99fc009f346edc8a2ee5700a307c2ff6c3d868009bb8ecbd17634a4009f5abf63ec57f290097be1fcb316c090009b0a079a633310600917a4d1229a44da008f1cd61f2596f4b0083dee7b949a2686⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨241,123959,0x978e3d794084bfd000000000000000000000000000000000000935b1622e01ee410000000000000000000000000000000000008b031ec0022763c00a325310c1635cac009d2ac1df947190400a124e4a017527de009b1c763a1d0a217009dec42831e4c32d00979bafe86085421009b4a6e12afbaca90093a19c246fd215400970d1636fc9b479008d4328bac902951008b268f9f85d62d6007f9b5d12b64f145⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨278,123788,0x9f1290e2e70f0510099165a158b744c5009d12a5db79bed620097096e6b150857c0099cdb2797e3628100937ef47a9e59c62009732876a1be0727008f6d2f96d9cda250091dc99153d0beea0087774ccd04c28be0085f9daf4d7c71980079d7697822bec60⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨195,124673,0x8f3c8c9db89dfd8008f4a19bd993d513008f53002991b90a50089d97f08f720d08008b20633e5d08eff008b3dcfa9c660f6e287f718344e95f94f00832d1f29f42d6c30083a14c6afcc1e48009b02ebf1b4c718c009503f7ca7c88405009900432c28e33ab0091e8fd59bbec0c20095a59d95cc31718008f59106f94e0fd900930b5d19a71bf27008b507b776f8c598008d66fb5826ae6810083e866501b2b6af008175209aebf111a00773a8daea2fa2b3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨150,125472,0x8b273fc5eb4a21e008b33bd2bc891324000000000000000000085c8d561319593a008719d82ca32578900000000000000000287d01bd8f2fc8c98007f5e114edbcf7a40095de48f24a9bc5f008fdcaa6be31d1ed0093d72e29bc24c13008dbed028306f9ae00918453a320cfe18008b3c79a2b054112008df9c5e9e5e027a00873da3e6584a32f008981798d684e2fe00810cf4a56d86bcf007da812f80c773e000735de10922423de⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨196,125375,0x871f51e78cc425500000000000000000000000000000000000081f20f772abd587000000000000000000000000000000000000797b20be2efbff90091baba744a1eb85008bb7cdad2c3b8eb008fb565215b2509300899e3e757304fa2008d6bca05226f6e3008728eedcb1bd9ef0089e3db861f480d500832b02434af8130008587903e811fe06007bcf6dd1d7612c30079b7b8106bb252d006f2e296e2d471ba⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,125177,0x8d9fd39b11b8bf400879b707e9e11a34008b9b7491ed9ab3f008584355a0be7b39008956662d2bfefa200831586cfb9ac1d10085c2bf95b87be63007f0737f3585997500815cb9731af498c007712e3ae84faac2007570b4b2f9d73b200695fca35627266d⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,125779,0x7dd3d1ac4bfb9c1007de69f69580602b007df32bdbc9d9e41007966dddc9758be50079aeaa9eb450fd00079d741a475a4c68006f4867f3c04af340071e0f6a33b34ea600733fd53cc2ac08e008986e70df434cf4008381fe5f30f677500877fa27096feef10081680fd3e5c77ee008539d8466efb7b8007dfb7b3dd97d43700818cf96e70be0440079f0c3e5147aedf007d0e2badb5b950d007372293f2f2b5ca007112060223ed2b40065ddacfab9fdf33⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,126067,0x79b19b2bd64322e0079c35965187d4ef0000000000000000000755486b6965a2d10075a0d25d355119000000000000000000006b38a5727b66a28006f00fd1a9c4e1ca008563bb4656b0b92007f5e5b60a0d266000835c98a95ddf099007d46d0e18100c1000811ea9cff5149dc0079cf99cc141b07b007d753b578ce3da10075d3114fb3e66ef00791dfc41d864fa5006f88c244bd6f45e006b685171a827866005b16cd286a64b5b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,125664,0x759c631585ef9c70000000000000000000000000000000000007161dbf4cee91c7000000000000000000000000000000000000673cdccec7018d3008141ac7e0b69118007b3cd6249f45930007f3c96a40ad65590079295602d4d89c2007d06b9a620c21a60075a9f1251522a4800795c0be7a4f9d6b0071a9d3bdfade55e007515357ef2259b9006b2d332746fc350006108d649c39b1e800514ab37cb60cfc0⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,125403,0x7d24e1ecf714f6d007720bbc1926f87c007b208fb50c01df600750f0dc18c681810077dd646845a9b2b00718073096cc7e6d007535616650045a7006d5f0e455e87e40006fc2de93f296d05006370a68ec43b165005579f99ba23bc4d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,126525,0x6d201fef77dda0f006d31e664e7fa093006d3bf6e0f03eff800675f79fbffad4580067d7160302f3570006908fc69a554d320059c78524c8af98c005f16842dbd3735e005f7d480b365ca4b0079080cdb7d17bf50073034c0cadb850200770068b2fe61633006fdd45da4c7294400739978c82b399aa006d42d271645524a006fe9fe50f366a3300691b962ee4b820e006b0cca77aee98f2005fba0915bfedeca0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,128376,0x67e207d5a92e6af0067fe907f03598ea00000000000000000006312da6c7c8a344006380910ceb26fce000000000000000000055571df6b5e36d4005b1f3284494a9840073c8b27dda36fe0006dbd9d896f4b4c30071b4822f9143b55006b92dbbecb05edb006f55ce2c66e7a14006908b8b0e61bdb0006b959193392d5d10063c41b989a3e3130065e80c05252f1fe005bc7d02cef6a5910000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,129764,0x639888b779e487f0000000000000000000000000000000000005dfdd39db7374e60000000000000000000000000000000000005161cfc396ede29006f7ec3e70c864be006973b3203a2e6ea006d69d4262e4b17700674c0defa1a8153006b17d22a193443b0063ac71c03bc9fc100674a14487c4a3d1005f5ce7fc22129200061a945774468142005757567b1ab97980000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,130919,0x6b3974e0bebac9500652f3194db28b1700692549e4ff4a61100630b9cb7dd284030065be4f013ec2f9a005f501c5948707f10061fec4e2a9a35510059db43fd75d2e58005d3d9c3060010d4004da6f93f1a893100000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling10 : ℕ := 666612797690823476949213736202375180632457678642051350528
theorem bound10 : Shared factors (atLoad row 10) ceiling10 :=
  h0.shared (n := 10) (by decide) ceiling10 (by decide +kernel)

def ceiling11 : ℕ := 827124142623344285073774151881445807941673423552004003883
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 1008875747893307277667366853643930494649112501457175054735
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 1212945685355810538254910354249065466085558994414052920096
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 1440421773954069087869483060947509977653578867827666187942
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 1692401536762503407626667871206183725642472392499719927626
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 1969992235436714424183011725444187429189649698667033832960
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 2274310980382563279390421007976212098742523071084316710760
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 2606484914982992165566001344189417389885224466562869996445
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 2967651472254497870406918693267314539376220164198476305650
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 3358958702344688004424715688164846441916968482056836865699
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 3781565669327541161928710776753819058539599449883704378677
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

#print axioms bound10
end Fast.ShareR33K1N21
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
