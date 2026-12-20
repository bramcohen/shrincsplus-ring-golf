import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R28K0N59

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,59,28⟩
def factors := Factors.ofNum 4282 5249 4457

private def p28 : Recipe := ⟨0,65537,0xcf9c21f47e175d100cf49b4c39812b0e00d19c21f47e175d100d149b4c39812b0e00d39c21f47e175d100d349b4c39812b0e00d59c21f47e175d100d549b4c39812b0e00d79c21f47e175d100d749b4c39812b0e00d99c21f47e175d100d9014856b0e6bd3⟩
private def g28 := p28.grid factors row 28 Table.last
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) (Suffix.last _ _) ck28

private def p27 : Recipe := ⟨46,65538,0xd715dfa44a3631000d7169a5051dc02a00d71714ea2184d3100d7541cd5eb9a38700d759f0c161b191500d75d42d4b7b85fc00d72b24f829fead100d75a27fe6ab4cb500d773ac04546c2a200d9527339246a3ff00d548042fa27bd7400d9bd9adb587afdc00d5af6f08cc9963100db22d0de2851a3000d717687112e9a5b00db75ca07f4f08a200d75f5e42251385400dbcb91f803f06c100d78349ab5e9a02d00dbb44e3c7a297fc00d17e6f6e5a5c2e500d712fa007b9491e00d713b4ac833a63900d7142f4652e333f00d750515bdbe6fd100d756254751fe56000d759775aa80524600d726463d95e1bc800d7554943d697dab00d76ecd49c04f39900d5d979dedffaeae00d544c085eb5b0cf00d737c28622e350700d5ab11160697a3800d796f0983b5c7f400d71482cd444806900d90555b28387bda00d75b92c8156049f00d93f3853e1ae13100d77e6af0ca7d12500d91a8a3fadb5fff00d14e20256fbac95⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨72,65538,0xd74e475c6ba6a9e00d74ff46a7bb877d0000000000000000000d71a3ddfb080cc300d72207c45af4e9d0000000000000000000d381946892d85fa00d504f3634f01e6900db5ed83163bd3cd00d740dd2631d377c00db766dbbdee663600d753dd8a2cf130900db7e8a60d58ec7100d7511982802e44f00db684cf8909c09e00d72706b078aeed400db0f31af0808fa300d533f8cea38212600d5e187d3c1bff4900cf264d3bb850f8c0000000000000000000d745b78e610d7ce00d7476052d18186a0000000000000000000d710af2f5ee0fa200d718659b79cae380000000000000000000d357f42daf3491d00d3dec6883ab2e4e00d7f0f34d849354300d73a02f41f0815700d909973441f382500d74c2ae2bd83d7400d90fd14e1c24d0500d748827f084287b00d900b0856efd3d400d71d582c9181e2d00d781ef5d18a040c00d51df32cf0e723d00d347d678acd954300cd3633bb169067b⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨54,70070,0xd5bb079c9a84a1b000000000000000000000000000000000000d5210c4922676cc000000000000000000000000000000000000d15c9060ee986f500db61057778f3cc000d734000825ba34400db429ca016dde4200d7150799cfecc0a00db11f258e58b28800d5bdfef1f9120c200d99d28663aaa9e700d52b05f05aa37a300d7d899e5605cc5400d1cdcf9868ed27e00d35507095f5d65e00cb071b95e97ce8c000000000000000000000000000000000000d5a0891870a351c000000000000000000000000000000000000d5071aaf0430bc4000000000000000000000000000000000000d1084524aa028c700d7f8ca3e7be989300d7273e7b983a9ec00d7cebbe3e2efb7800d707e1ab97bd61f00d78a0eacc55210e00d5a36e4fc18d97200d72a52d50a4f5b100d510cf1c995087600d55559b0ca369c900d174bf535deb52e00cfd4525cc89d1f600c92f32eee0c610f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨185,77539,0xd741945c0c180b100d55c5a5d05975be00d70ab291d2029cf00d5158c4d46916c300d593fedba9af51900d37c3b739b062fa00d50b8fb5e84b8d200d19b502b5289bfa00d3019ff39346bf600cd99fc929dec94c00cbdfe6fa5369b5000c52e8602130cb21⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨361,83138,0xd111e266341de1d00d1189ca1040336a00d11d07bd7d9349500cdb66a275d386ef00cdf093afbb765b400cf08dbc4ff6ffb200c71cf9427022bd600c9785269a7a46bc00c9f73c7687f6eae00d784a0e0147eb6800d33dc951a13b5a000d725fdc0f07f68100d1d367fa7aa82a700d58c590428ce5d500d1200a5bd3f14d900d3c120562a78e1e00cf135f8b392cc6100d15575ccfaaa61700cb2274527504f3c00c98cee4336e640200c139f14c3565f8d00d11034d8568c26c00d116ef1326717b800d11b5a2fa0018e100cdb2bc688cfc88b00cdece5f0eb3a74f00cf0704e5975208100c712a216b453e0c00c97326d3c9bcfd600c9f210e0aa0f7c900d51935d12fbc3a300d33c1accf54217100d3ab9b976cdcbbb00d1d0e4a80a0d0a600d3216def590c64400d11e5ccdf65f92800d14a6041a06a45100cf1188abd10ed2f00cdfc5e4c915938400cb1fde8786113c900c7170165a998fbe00c12f2914bbafa2f⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨418,86999,0xcd81b027c2035e400cd8a968e94ce9400000000000000000000cb32dbdca22244600cb57d503715bbd50000000000000000000c3df77a05aa917200c5f73d80d48c19500d53090338b51fc800cfe95d3081e9c7500d3b844aab53a37a00cf573d497aee79400d31aba4f849be4800cd90c3a8d899bc300d1343d10f5b687400cb705c196fd4aff00cdd36ef9126e77700c766aff62de49f400c5cf29028d71a5f00bd8174710deff910000000000000000000cd7c5234f0bd07500cd852eaccfb08880000000000000000000cb2ccab575fdef500cb519e1c3f6737c0000000000000000000c3ba32810966fe500c5e3252839fc88a00d1ba291ec312c8c00cfe3da2c8448f5400d14143d32b9367f00cf5327eed6b996600cf9e1b6c2df120d00cd8b5502946028800cdc63256de2cb3b00cb6a0d3dcca749a00cb5afd50d38822900c75c2708e3bb85e00c357d9a9d34b79400bd48ecdf5489c41⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,89195,0xcb0752d9ce9a2ca000000000000000000000000000000000000c7ab5457e29e0d3000000000000000000000000000000000000c19cd2af81255ed00d1b3457a102a1b800cd5a510a08b9eb400d1330bb3b1d8af100cbd9ba598395d4a00cf7fd0f3ef1375400cb0c212d99ce71a00cd95e18f94d08e000c7d57c3b2e6e3b600cb24b366ac63e6d00c379a9614845c8f00c3195fa0cc2135c00b9937aabd5406b3000000000000000000000000000000000000cb00d093241b97f000000000000000000000000000000000000c79c7266dda69c0000000000000000000000000000000000000c1707a62aa7cd9e00cf3c803e270b7a800cd53b7cb9ebb11c00cdc0e8d0246700700cbcfe5bbce3e96400cd199021467186300cb05921b1d516e900cb2b8a4b8135aee00c7c6302c4c563c200c7b35e43b5508db00c360e8b77cabc9900bf992e89719acf100b948eeecfc2862c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨453,90876,0xcbac6215b80cdf200c9c2fc73b23733800cb29ee664495d3200c92ca17f7e8483900c96b5d09db7e08800c7458fe0b8f23a400c7715659ab556f200c502f8ff7b6b6b300c3e8a204b6d383000bf26bea4a1febd900bbcc895d3c3261000b50d5498194f478⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨299,92910,0xc3629b3d0c4142700c36e2073231870600c375b168498f92f00bfb22a30226c24300bffb67cd94ec18700c1129189f8a12a074b7cfd73ced7f72d00bb136ffa4a1331000bb6ead7f2c2fb4700cb6b182d8fb1c4d00c71c05ca13c56f800c9e798aed0222fc00c56f22dcc1e5f7b00c91ae9c4f5a161f00c37ad90b2b0270a00c7097b288d0ab2200c11fcf26883c15d00c32caffe514772c00bba6847e2a9577300b9eca491033c42c00b18ae7c1ccadd0600c36964ef0563b0b00c374ea251c3adea00c37c7b1a42b201300bfbe2522a93593800c103b1600ddac3e00c1188f033c05e1974b90a056f536f09600bb1e830a90306fc00bb79c08f724cf3200cd7b185651aed2500c7209124c5373e800cbfd1561443e31600c575199d637bf4000cb2761622b9466b00c381a2bd2424ded00c9152e1dee81d2b00c125cc9fcba0cd900c539f01fbe4c60e00bbb1978e70b2b5e00bd012d18c39461500b1a99636c69d794⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨622,94543,0xbf9d2893f03485300bfa9c0eea08ea5d0000000000000000000bd09affc944f00200bd338502668b2f20000000000000000000b57e8c3a17ebff900b778dcf6219844f00c7b0f76a1d4eb1600c3504033846637a00c71debf87590cd600c1ab627235f7acc00c54728dd51ac76d00bfb2870dfb15eb200c33514049e5803100bd4f6825034a83100bf811e62fd0316500b909dd6c2bc489c00b74b774976c383400adf5f7a488c9fdd0000000000000000000bfae66a9e8a756f00bfbb2733b86d8680000000000000000000bd199608e96cc4000bd43e5ff32f7aee0000000000000000000b5d3ca3795eff3400b79fe1019ce46ce00c9c40bd1426951200c35b9c784dd5d2100c92a8586807f16d00c1ba8e231c6c8f600c75593a2526dd8800bfc408b39f332ea00c542b2ce727254100bd6017251c1af6c00c1921701c9b961300b91e6aa9943598a00b95a12a32b8750e00af3a5d35b97a201⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨710,95013,0xbbeea8133a99974000000000000000000000000000000000000b95caff4c33a5cd000000000000000000000000000000000000b343db46c126aac00c3f7f1e692b779400bf868f50ea86ae500c34bcac463364ae00bdef965ad568b4300c17c5f01f232eea00bbfa2b4c5931c3e00bf6ba52746b29e300b9883cae55ef88e00bbd22bf7f434b3900b51ca79aba3799e00b394167fd521b4a00ab0fb5d21137201000000000000000000000000000000000000bd08968ec4137ae000000000000000000000000000000000000b97e27830ddfb3e000000000000000000000000000000000000b39912b9b67aad200c7071383c1ef4f800bf9c3d5bffcc6ad00c55a69cbdab587600bf068eeec0e77e600c38d2211c0273d100bd0e82ec1d3b80d00c17bab8669c82d500b9aadb8ec8b367a00bde6b6f7f96fa6200b5493f11489c62b00b5a5e51da73e18e00ab6f4c797fd0266⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨811,95023,0xc331b2fb40842b600bbeb9b8f2d7816700c19271e931ea93f00bb39fbf0d5c089d00bfcc80a7572802300b943f29e5bb556a00bdb36a7059db65400b5f31e371d5450c00bb0b514df7d330000b1541e66459d5c600b1c5f2abbaf6a1900a77ca04cbd31897⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨467,100304,0xb59ae4a57a304fd00b5a7fd717564d1700b5b09776d85e08500b1f67092e47f3b900b321c96c751384b00b337c300962b9d874ab50e71f5ef55b700ad57c0ef822fb6600adc5d2255fc74ee00bf14d9ead73beac00b9788076a28a16c00bd59319044574a800b7c463feb157d7d00bb76343b02c2b6500b5b673afb9a773700b94ee639d43e66b00b345b4caf2b2dde00b585833daae936900af04976aa8aedb400ad845a0f1ac645c00a514a95c88e595a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨309,101114,0xb1f9d69d75b224400b3042b1318424ae0000000000000000000af47c89c9af724a00af75a6aecd5cbc50000000000000000000a902e4240327faa00a9d84b5740bc4d700bb53f0fca709a8c00b5c79703fbf31a600b9a54763fccadb800b5107fd4effed5b00b7c91fca2cfc7e200b3093778b4ad8e900b5a19c63e9c5fab00af942b9dd43398100b3063cf5f69f45700ab4aa3ff5ed225600a9f2c433e09150e00a15336deda1f3d6⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,101157,0xaf40edcf08bd97b000000000000000000000000000000000000abbfaa6c162c479000000000000000000000000000000000000a5ae8a33074706600b7a325dc21ce61800b316bd551b503cf00b7040b90ba61da000b14e59e8a92d53100b51bb02561f71e600af47cb15c2ea8eb00b3055e75ea9559400abf145895a9395300af4990a70ef31b000a7680f7a2535dcb00a72b2eb12f55697009d7555352df3191⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨433,101395,0xb50680638bd9f6000af59ca21618797300b344a159e60009000ad9d1abfb5d6b6a00b15f99e31b291a800ab9078540d8f80f00af3d313671010b600a9213a9f6a229cf00ab78bb72a87020500a35ef0a309cbb6d00a34ff25c22a4ed4009970f733e021233⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨285,102575,0xa7bdb6747768bc200a7cbe23ec6ced9b00a7d530dfc5a5a3200a50697dbc18dfd700a52f7df206523e600a546cba87b67dd6749d47236769a97fd009f56b2f960da5da009fc355c78a0fa6500b149dc94a65972800abac020accbf91c00af9213c3c95393800a9f6b464dbf4b1700ada9b751e07eb6800a7db8824a9a8e4c00ab726834c91f9ef00a555954916f9ec000a79c2d3f4aa67af00a102e91ca43d191009f8ede863f341d800971311cbb913fc3⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,103505,0xa510b53b03916d400a5189084413a5da0000000000000000000a155aa93ff63d9c00a18600482d7dc2600000000000000000009b0f7202b27bfdc009be2e12fb89d47000ad92feccb8936f500a902b0ac0d770e200abe7ad5490d178800a72e00ed37432ef00ab01df9b0ffb9a000a51e092b9ad4d9400a7c99f0228f5a5800a1a62be78e1bc1100a515a684d5419e7009d4f06c5a7f504a009d0eebe5e89befd009365019b1650054⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨325,103575,0xa158f4667444ccf0000000000000000000000000000000000009dd532316dcf21600000000000000000000000000000000000097cbecbf836f9b400a9edde75e14568300a53aed1cf79f5b100a92b3187fafb92400a370b72ed70d05600a73e658d18d56ff00a1605f44b1d29df00a51e0074fd5249d009f04a3cb6b1548000a16086374137691009976d3556fd24b300994cb389981a9be008f94947aa86040f⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103674,0xa7337f8c7c132ca00a184f3ef5db769e00a574030ad28d3ec009fc69127e12767500a38a4f959011990009daf6d35719cc2e00a15cd59cb84887c009b3284eb97e3a11009d99bdbf59596a500957a971789e14b100957be2c212b6959008b7dcc70ea081da⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104313,0x99d34f0df84cb2a0099e1eca1e5441ad0099ebad92c713e0f00970f5767490e75800973925a468063a0009750c7d6c4eeb8e008dcf1317ddcf06f00914de5a745bb7490091bb2ee8bfc7f6800a370f51192e1f2e009dd0c51afaaabfa00a1b980ec115a3d2009d0be668ee5477a009fcb274438618e30099f2232037abe27009d889ce70737dfc00975fa217eb0997d0099ad2311d14bf060093003fad72c1ea200910208687ca227b00839db65af2bd241⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104931,0x97065516895590e00970e6324907b82300000000000000000009335df1d7cc509c0093670d8d84b556a00000000000000000008990f614560c5ed008d5b4c6fefaca9f009f9e2f013a91cee009b03e9bb5670624009deceff1731c88d00992a31a4c7296ca009bff2e69deb75f3009713ea99c6784cc0099b990e3c8ef7e50093874c8b0a56b690095f88f567d911e8008f0b63420fe14db00892130c31bd3bb0007bf30307fe45b1d⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105171,0x9327a79dca30f750000000000000000000000000000000000008f67e4dd365893300000000000000000000000000000000000085920b536053aa9009bcc3a54e222df50097208247950fd67009b11152343f9092009549f9ad62a1cc8009919d75f08902ee00932ec732a10d7820095e0c9a30e668a9008f9a9dde90c34ed009305942a61391f1008995ca6316dd1af007fce475d020995500000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,106002,0x97f7822b74a129d00933a996548bf51100972756aa84aab3c0091628c9592352060095298969798a762008f397fc8550bec40091df88a291542b3008b773dcabe012db008db8998a51444cf0081d33fa3c8444f40000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,108387,0x8b044a2575720d4008b12c8d1227aea9008b1afdcf87f839600857bcf507db1b730085fba8e0a29dcaa00871d4d20a518dd9007920ad0a0e29077007d6101dea95d0ac007de341f14a28c18009506fed426dfcfa008f458f872cc247b00932b55ef5e13014008d6150dcd348e0a00911c86be391b44b008b2095629b0f58a008d98ba2b3e3de530087312ef49246b57008907774c5506c57007f18215f4cddae30000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,111648,0x85c69b4a639affc0085df327b7fe1ff70000000000000000000812d225f2b4e73b0081a2c02a394b0ee000000000000000000073b2e2caaee99eb00796c02962196884008ff8f0ef63cd520008b349237a877dc6008f15ecddbdd8c5600894260f7aa561d6008bf93b8e2d64b940085ef7e2d9fdd23a00895be0b280a2c7f0081eb299fef1bfcc0083e30693a58c040007b20dc96cd7f42a0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,114282,0x8189fa5804618570000000000000000000000000000000000007d1a7c3d238e2920000000000000000000000000000000000006fc070d596c02a3008bc443de73d2c2f0087119482afad74d0089e5cbd25947dba0085163dc86cd87ac0087accf0c0187f9b00819bd56ac2ad7df0085208abf3cd3d73007d7f975aff1a709007fa88fe63b7909e0075b32a6cbdf9c740000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,116242,0x8781ea0893fbfbd0081cf64d1316e731008596e1c0e6a2fb0007fcd7b81e0eb41b00835df9581062c7a007d49033830a6696007fc50b6c426815e00790914648cb38f4007b3f09d0042136d006d0c0ce186331600000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 10085500102990203023186665166444863915274826071241973399048094797

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R28K0N59
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
