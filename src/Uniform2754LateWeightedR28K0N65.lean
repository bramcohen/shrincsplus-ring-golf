import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N65

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,65,28⟩
def factors := Factors.ofNum 4268 5156 4429

private def p28 : Recipe := ⟨0,65537,0xcf94d4a2e83a10a00cf43dd4f202e73b00d194d4a2e83a10a00d143dd4f202e73b00d394d4a2e83a10a00d343dd4f202e73b00d594d4a2e83a10a00d543dd4f202e73b00d794d4a2e83a10a00d743dd4f202e73b00d994d4a2e83a10a00d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨39,65538,0xd7144cc3786cb4300d7150420cee5bd400d7157c8e89456de00d75355c805f374800d7590f448d7557f00d75c52482edf79600d72e819b2b06b1100d75caf65e820c8700d775bfb062811d900d94f8ffaf0acba200d54544ae6bf575700d9ba3350d7205c400d5ac3efa64c3c1000db2102fbc5a260400d715ce9a9f998aa00db745d88f59ce9c00d75e6426eaf581a00dbcbed616175d1000d7851683301359a00dbb9b935f7fc8a800d1a891361fdfa6d00d7110902e67cda600d711c0603cf5e3700d71238cdf75594200d74f0e321fc1fc700d754c7aea743dff00d7580ab248ae01500d729004089300f800d7572e0b464a26e00d7703e55c0aa7c100d5cd19d9b5c4b3f00d541960025f09fd00d72fe0cb16325ad00d5a752e6a86973800d78d36d4d5b9fcb00d7128ada0da9b0e00d7ff6395f5b849b00d75a1c9104c409a00d939c8168da1f0200d77f95288e3cb8100d91941a5c8f92c700d171a9ae8dcec52⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨62,65538,0xd7520f128fcf15a00d753b97b9da57ec0000000000000000000d71f8cc3ce98e9100d7274e42a14b1920000000000000000000d39c7fae003ba3500d512895fd89188b00db60ae91bf864d400d742afa66b8869500db7918c144e31a200d7567ec54f8507200db825ca0fbb4ea100d754dcc2d8c51f000db6db0713cb7ffe00d72c479c888d60000db16a1f056faae700d5418a8684666c500d712db8b7fa842d00cf62f7b3ca86c1b0000000000000000000d7483fa0f56282000d749e5351a6e5270000000000000000000d714811c301da9c00d71c2ca5a8cf4a20000000000000000000d36b71a43ffab8600d3f2529b0fe6ef500d7eaa7c93270d4400d73ae07cdda546e00d906b5da82f001200d74db56f0ae72e300d90d9fc215fe8ab00d74b0531a2da88d00d7ffb44a876b18900d72118107462df800d7855d2661908cd00d527a59db0df16d00d36ffa6cbea625700cd6c92c2f105360⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨47,69919,0xd5cb0173aa04d26000000000000000000000000000000000000d5306c97142a7d7000000000000000000000000000000000000d18a0c58f120d1d00db69212b2b6463e00d73b5e8a258342f00db4b3bd16ceb9f700d71cd4de35c090100db1af14d897bc9e00d5cdffe212a237600d9af4d177986b4b00d53a85cb5d84fb700d7f9c3928926bd800d1fdf9991b9237100d39febcdb013bb000cb570be2e5ed4c9000000000000000000000000000000000000d5abb508e967d00000000000000000000000000000000000000d511550464198a5000000000000000000000000000000000000d12236ad462b5de00d7fb23ec03ba0df00d72c85bde0be5cb00d7d28e7d5bc07dd00d70d70dbcc1812e00d78fa22db1f37d300d5ae9eb902d9bf100d731b8700d92aa600d51b1e69ae3723000d566718efb539b100d1908f617f5796c00d1184551f009c2100c979f66fac32659⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨176,77273,0xd74a0537e7dd75400d5688836566b47200d71372599f8d7ea00d520b15ad81611e00d5a57217d88019a00d38effb9726693600d51bd06e9251e2200d1b6ff05874500700d31add74c3ef4bf00cdcf99e6ab96d4e00cd336e8a780b30e00c58fe9c7e138941⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨380,82721,0xd127c7128db783100d12ed64de9bb34e00d133793e17cbf1e00cde7a55a0b2a22d00cf12dc8133943d000cf248bedf75caf300c75fe226317d44500c9b85b129800f1f00cb23eef29ff38ab00d79a3082e2507f700d35012ddea032c900d7383c3da37c14c00d1f1d3d764817e500d5a8ff2a3c1ce3c00d136a1e545f617a00d3e943b031a468400cf2fc4defba375000d180bfb36c7ffaa00cb4fd92e30ec36200cb009061b01740700c1986bb6113a2e100d125bba8d78c6ea00d12ccae4339020900d1316dd461a0dd800cde31690c746c0300cf10951c91a28bc00cf224489556afde00c752849a029fcf200c9b1ac4c809237600cb20978f943c2d600d52372e398dd28500d34e0d8ffdaa0aa00d3bddf902742f2200d1eecad1b6973e700d330a485c59f07900d134967b8fcb03300d161216d7d28e8b00cf2d7d7a59b1c3c00cf189a1bb76fe3500cb4c81cb2534d8e00c760cde6ae1914e00c1890e193ee4154⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨437,86441,0xcdad06f1c06c9fe00cdb68f618a28f560000000000000000000cb5fc9f86955a6b00cb880a920c50ccd0000000000000000000c52d93db1520b5d00c72e2112ae6cf0000d5499b6af4c31f100d1097c23996c85600d3e02f65818e33900cf77b83ae9c2b3100d337e8eecd3a45800cdbd2c4cf0909d300d159d91d54bcdcc00cba2b8b41e50cbd00cf0de0aa7bc431a00c7a8984298ac0ab00c72b30a96dc22c100bdfdcdf976da0550000000000000000000cda6469b8b2b37a00cdafc2f0bcaaf470000000000000000000cb57fad1351097400cb800ca57e115010000000000000000000c514b472e3c138500c720a9e551283c800d1d5d30d42f07cf00d10617e50cd13d400d157f82ae4614da00cf72a741048d09700cfc066b3138027000cdb6579d15cfe7500cdf40765d4734a500cb9a9d19b408f4e00cb88cf1112c392f00c79a7fd5b7ff44800c3a58dcf31a1f6700bdabe95572c570f⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨480,88574,0xcb2d1f937e314dc000000000000000000000000000000000000c7f5ea16a12a75c000000000000000000000000000000000000c307e099efbf2ac00d1e42725c181d2600cd825238efed3d600d15860b6d16db3600cd0ab2dc48ee80200cfb38b46e1225cd00cb32657c4ded64100cdd41a04851dbce00c9125ae7594fa4c00cb5a9aa0720341500c3cf0e65b2b2bf800c373447b62393ff00bb12f568e18cba0000000000000000000000000000000000000cb24ab442dfb68a000000000000000000000000000000000000c7e224c41414f48000000000000000000000000000000000000c1d2a89e5100b2f00cf59a187616c2cc00cd79f60394fbef200cdee3e027f866b200cd046901315e0b300cd399a64cd9e6ce00cb29e128241edd100cb52fe4db20996800c9083499e53f1ff00c7f98ea12d83b0400c3ad00ad61bbccb00c105cc5ed96117600b9b7cc327b2ece1⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨430,90260,0xcbe0d9b3a7d756500cb017560c2e02b900cb51258a1f61e9300c95a431b6e646e100c99ff7805667b8700c77c3c74258783c00c7add14c3c39f3f00c53596f152fd0fa00c524c8d1bc8a20400bf7a10164b16fd200bd349108c4b349100b57cd35f2e964a8⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨298,92284,0xc3aa59d9071d3de00c3b7ce57bade22e00c3c0a496a44e11700c10d9a9a16d566800c13961be4afce6700c152536b6c022a880b938394c6efa7b600bb69923fcd31a5500bbde9a72df7c7f800cba8311e4f9fdee00c74cbfc26e7e61400cb1f16cd81f993b00c5b2042f88efc6000c9510d3bb7596a200c3c6a9d760e7c6f00c741f5a22e50e5600c162278a72583e000c37aab8dd218a4000bd131d2b8a6e53f00bb53cebe8e3805100b31c086ffd3e28300c3b335dfcb22e5d00c3c0aa5e7ee3cad00c3c9809d6853b9700c11592f171a3b8400c1415a15a5cb38500c15a4bc2c6d07c680b966f4208855e2b00bb7923f632f6a4600bbee2c2945417ea00cdb96f5d730c76900c752933202abded00cd2ac252cc8a20c00c5b9b757a17088900cb5ec0ad6cc564a00c3cf85de24ed6ef00c94f0c064e02df100c16a1fe1cd268fe00c58a10170deaf4500bd1ae606bd50d3800bd619eddfd2ffc000b3331af1256d8b3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,93867,0xbfff3ad62f5310d00c1071c6e68507220000000000000000000bd549b4b79e1ee700bd876c8e077abd80000000000000000000b709bb85ed7987f00b7fae6d6fe238da00c903a57b8f14e8b00c3948379eb6a4c900c759de6f74eb45d00c30398a703f2af600c590cc63c04f33600c10c54af5fcefb800c381d495ac8401a00bda9467d91e380700bff134e5151ea5d00b9618d8616526ff00b7daedb04caab0500af70778d5033a280000000000000000000c10b39e31e336cf00c112d31fc510aa20000000000000000000bd6a96e0e53eaa800bd9e0bb6aedc3440000000000000000000b7426979238548f00b919b9d5e52801f00cb0e336d9cddda500c3a37214f41d94200c967eda22cc3f6200c30da802420ce8100c7a11732ae586bb00c1181d3e7ce96c600c59183a1e20f3f400bdc04d72bef3f7000c302b579c28136700b97f4b9c54a8ce400b9ee3be9bf4880a00afd1c85da1e4c42⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨707,94278,0xbd3ad85c65cee91000000000000000000000000000000000000b9ca6362e093fba000000000000000000000000000000000000b3cb025be7b0a7700c536ba05861325600bfe334c42a7861b00c39ce96440c84fd00bf35c6bc564680300c1dfad7464dd9eb00bd41d9a2431460f00bfd336b194d076000bb0019a3904de7400bd34a45e802e19e00b5869a97f654de900b5289ca0fe60b0200ab9c8a33e9efaaf000000000000000000000000000000000000bd52d70f2b0c2e6000000000000000000000000000000000000b9fa1adfb0daccc000000000000000000000000000000000000b5223804b9caef400c7435b854f8e5c900c1004443e5c1edb00c5adb240fc0a74900bf49f5bbccf068800c3f32d19681740c00bd5a11948db146e00c1e634a2bcc50f300bb18bf3fb58a98700bf41302cf793f9900b5c896607677b8400b734ab3ee9b7ce500ad1a4c6840ced1a⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨794,94265,0xc382baf235de0e100bd3b515ec957a9300c300f2a7e24e72200bb974e221d1da8c00c129f7d23c7bd5300b9ac0359c670ba700bf1f14cafd5489800b753e171ac87ff700bb6bbf990c8af8800b1ed20e1b9b768a00b3576af6b07d9f600a9318b960e139cd⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨475,99243,0xb71702627a4448400b71f93a83c4716900b7253422c46853e00b36217c8933ba4f00b3964678c53c65000b3b40211f0e9c1a80abff3ac0ed6ffb700af0000a679ce18b00af4f8887f0b612f00bf686f1cf82cc1d00b9ecb7584b3746800bdc6ebb4edc8dd900b92c13fa973e44100bbf5938bb38171a00b729098635d83f800b9cb9173502386700b3c6e01e106dfbe00b71636d3714c3af00af8034f28d0ebb200af2d90f0bec983400a5c607b9b96ab2f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨319,100093,0xb363112ecec1bc500b36cc99f211b4190000000000000000000afdd397d723c08600b10e3601f515dca0000000000000000000a992a9d618f242100ab692c173e0e1b200bbca8ee2a2ce87600b734c17b9c5811800bb1f753cc36052600b5762d0db1e63c700b93cf737660cb7400b3738db5b4ee24000b727e6f0677a3fe00b12337f3be4dd3500b38089a7face33100abf329ea4af51fe00ab907631a96e37b00a31d345067cabed⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,100191,0xafd0a6b0725f2b8000000000000000000000000000000000000ad4e948e6b6ebd2000000000000000000000000000000000000a758a362d69037b00b924a5bc68ca7bd00b386e8fbb154de700b76f1d97b7c55b500b1daa46d75c9d8500b59685e17d9dd8e00afda1b47245dcdf00b37e0404d42a38c00ad7167d0322148200aff09e07ced8ffb00a91977baba0583000a7f68adeb0c0a03009f44e39ba624d72⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨440,100495,0xb57af5f99b25b2800aff51a82453324800b3d974323fc351300af2ebfc41c58fbd00b30408f56936b8200ad2ac9b9154c18400afde5c247fbe8ac00a9bc30efd15b25600ad256ae7a98aa8f00a51f18fe611f64000a5241bc0b86601e009b5068d0d05c3f4⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨298,101699,0xa9582a99462b9e100a962bd44bbf42c500a969aeee890167e00a5a3ad59290836a00a5e27d1070012ce00a7032388928b7a8809f1b958d6a46f3000a12126315f2a3c800a17a05b52b3b50700b1ebde9eace8f2500ad403b759dbb3b700b12ec8e9ee617a700ab7c62a73b84b7600af4533e06592d2400a96e6a0ab7e237c00ad20d5793fc10f000a70e7e79029257200a94dc9552db426600a1b069d2f98a80d00a16285727c06913009900d2394e90c65⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨277,102632,0xa5b2dcb5049b1f700a5bedabad9bef9e0000000000000000000a31a2e07102121300a33ff3de71d09ad00000000000000000009bde89b1d4c502d009da3346170c762a00af36670244e00c300a98fc5352762c9f00ad7b5eaf89d390200a7d7f868bfb9e0f00ab96f48e1eabc6c00a5c733a53b0847800a97061c53239d3800a35912a7224ac0d00a5ce2eb606b2e01009f1efe1d8c5d0ce009dee2d4f403a88d009554cf5ff165fc5⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨335,102711,0xa31bb202fc07e520000000000000000000000000000000000009f8e50eab97f68f00000000000000000000000000000000000099a1ffd06f0035800ab892b1d2a21a8400a5f6d236fab49bf00a9e10d3efaf843700a5299d42e8bc0e500a9038ad3c70426c00a32180bcd57861800a5db3e42516a10b009fb7ca5a3046a0b00a32dffdb286979b009b4d0f77a4d5369009b3dc50251aa40f009190344277786c3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102834,0xa7f9fcf97f3bc9b00a340ca2131580e300a734fdf9425504000a17af2245f5beeb00a54bfeab4b99abf009f6e03de3fc758400a32b682f19539c1009d0bb126b199a17009f6b6255c7c2d9e0097600c91129399b0097782957c0553d2008d8c58422aa4f7b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103468,0x9b991efa680c2a1009ba585452cd3b0d009badcba2169e1730097ead848d38fdf5009919eeb698dc8b200992e9285e4bb323008fcd24c23b9621000933e1f5679167e50093a3bf3e96691f500a53899d4bad9810009f8abc4154b4cc100a379a3c5329029d009dcc05dc2c8fb6e00a18e34905756c4d009bb3467abcf85e1009f5b6ac8cc1c73100993b8b23fb5d672009b89e40019d07cb0093e433b6b774a6700930e8b45eebf6e20085e41bc0592ef28⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104095,0x97d66c90e0a0a970097e45fe38ec28cd0000000000000000000951eb73ef50740500954a4fda572dd8800000000000000000008b9a6c419db8863008f4e85febc374d800a167e7cf3238223009bc4c8a52ba2f39009fb0572e6048b22009b067e69d2543c4009dc651e14917a170097edf199b8195d0009b8fc2c66eee95e009566e0e0ac7c1400097d69039f7fdaea008ffe3d516ebaa4b008b50ac06cb66c11007f3d8443eff6154⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104389,0x950e5a2ee0fa86b00000000000000000000000000000000000091516ccae6768b0000000000000000000000000000000000000879db21ada0d67a009d999e5fd8d944900990156a6f13dc21009bea3a303192e51009729230a878212a0099ffda84b888e6d009514a3d2e3f0db30097bb43f7e3917ab00917ef6d2126f1cb0093ed0d82e521bd4008b878923d6e615a0083268048c891bd400000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105337,0x99c99f28d15751d00951e6939e51a53f00990e4ed79a74e9a009345522bc321724009712e64e682c72f00912319b3607def50093c07d9e6911efc008d62f56c70440ab008fa38b86917c3bb0083e0ca2c13255f10000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107845,0x8bea66ed8d7ebd6008d02a90420c360c008d0a47e6206b91900876cba163e7b7e10087e5aa8a09c32100089109a79a60cfae007b290abc404a44d007f6b3cd7a475337007ff1433f05cd9ac0095e635ba07d4b9f00912d4b4b29feb4f009516407d87af387008f49113bab603fd00930a90c2d879cef008d0f7930dedbb35008f83224d89d991e008923692f8baedad0089ff77aaac63e890081203fab1fb7fce0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111198,0x87b1191817cda160087c81d650dbb97d0000000000000000000832692278d240d10083964909524e704000000000000000000075bf7d396bb2a7b007b768f306c8afad0091d90fcbb1006ff008d2152324edf54500910594a35e04a29008b2fe29a0968716008ddec97fb918b8c0087d75efabe75f88008b4d2a9c1c8fa070083db12294c3f9ba0085dae30ad32714b007d293ba9c5a205f0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,113859,0x837bbbc1ac509850000000000000000000000000000000000007f18742f54d501700000000000000000000000000000000000071cd6fd4af32dc1008dacacd7b4f20be0089037cc56d5202e008bce7c41e46e1fc0087094b533f3ee5c00899b1cbaea5280c00838c94d1ea6d586008717d746c6dca7a007f78f0143d1ec380081a62012c33e8ee0077bfc6eeed6954f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,115790,0x89720e31afdc5630083bcb2f189abf3c008787fe4c84c59470081bd604b5ea6a77008553c0dbda5a48d007f410e5071c77930081bd4120c52b54e007b0965de89aa457007d3fb458efde6e7006f13d18e0e13e620000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 26289485733889794682746052433116452046349780046126557141182052649

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N65
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
