import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,61,26⟩
def factors := Factors.ofNum 4277 5216 4447

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨54,65538,0xd5d1376b283344e000000000000000000000000000000000000d72f0655661d961000000000000000000000000000000000000d761558a9f39e2f00d90e90a969cd7e800d506ee58548254f00d969234c344e3b800d55f17121c5069e00d9e18005b107c4400d5d1b921056968100db401a7b62c3e3800d730a92cfbbb6a300dba193c0d8ab08200d76d758bcb5373200dbbc8ba45129ffe00d1da74f8e801b4d000000000000000000000000000000000000d723cba4ae8265c000000000000000000000000000000000000d77be48cca20780000000000000000000000000000000000000d7b9d396b7280b200d577e748726576200d54a0767d1cc6cf00d5f5b1e175cb26800d5b894a7e07205b00d74e4ebdc0c02fa00d7241e3b7a5bde300d7bbe6cc24d284100d77df9eb52a774200d91f9da86a4fea100d7c94458355098b00d91e71856c3773d00d3020dd18d7e118⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨153,65538,0xd7a0218dd62d28c00d7577c46c43860000d7c4b2cff59388f00d772b546af7eb3600d7d96ca02b78a5d00d7789580551674900d7cb77d1b1cccb700d75435d7747dd3700d76751fdd2f269000d574651c89613f600d3637bd287c7b4600cf706cd013ebdd4⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨421,69037,0xd5ec7b5520c00ff00d5f32509b0f2dc700d5f7854bdc10d7300d529dfa8d34207d00d541ed76f6602a400d54fa2191d51c4e00cf60e03f21f115200d184d52eedca84300d1f81c39190d58300db863365f66877400d75572bee8abb2000db687c8bcfe639000d736a590c93840d00db35a243aca8e6600d5fa80855afe3ea00d9d7db598ee1b9100d558548d1195e9400d9106c1bb37744600d31f549ccb66d5600d363201ce52817e00c97080713bc277300d5e97855eaf4d3600d5f0220a7b279ff00d5f4824ca6459ab00d527988a24f3a5f00d53fa6584811c8600d54d5afa6f0363000cf5655b610da89500d17f8fea653f3e400d1f2d6f4908212400d91502e7fc23e0300d7538d8349f275000d900ae36e1359d500d734e4fb476637e00d7ba2bb04e49ee100d5f77d86253302200d75239b1b16907f00d5560d6e634787600d587023a340cd8200d31cb1fa872132600cfd70e1fa0713b900c95a3beb46d1fac⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨612,76263,0xd3e5f1c5bb7fe4e00d3ece8de14b387f0000000000000000000d1fecdcdc40bd9d00d3135d7cda2cc290000000000000000000cbfe9bbfc2f2f5300cdfd40783b5811b00d9fc72f15f6756c00d5ad865c0afb51e00d9a6eeaac52677000d55dfe33555458300d941e78a4d4c85400d3f1b5f6176e22d00d7ac0a5c8aded8e00d3207951d24a6c100d59d818e2f594ec00cf644ebf0bc8ce400cdee553717d567800c5b4c683c284d430000000000000000000d3df22002357cc600d3e6102e57ca58d0000000000000000000d1f53a4a1a32eb700d30e7c5b26181000000000000000000000cbd7a339b8342cf00cde8249c47a4fe600d76b68c4300f0ab00d5a875c4e64a0b800d72f72a378f2dd900d559a93e4b43efb00d5cf460d3e1422f00d3ead7338b61c5700d5355cd2987ce9a00d31b895af7b437700d32bba5547f60f300cf5941a463f47a300cb59b9fb3edf58a00c56205e6495313e⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨487,81482,0xd192aa286b1f526000000000000000000000000000000000000cf813fcc3066f60000000000000000000000000000000000000c9aa44aff7aa4e100d7fb9598e3d3d0600d3a27005a198c9300d789c959d7c46d400d33c9f97a9c853700d7135d4b491ecdc00d197e0491bbb8a900d5498231dd537ae00cf9c932df90cb3e00d3105af02f7f3db00cb7c7595c34878e00cb29c58d8191b7f00c1b156d251cd5c1000000000000000000000000000000000000d1884544da93d19000000000000000000000000000000000000cf737fe235118df000000000000000000000000000000000000c979bcc7e20dfd300d56c7092903cd0900d39a04055f23d0100d51c02353fc720000d335b12ae69399500d38e8b12b1ae47500d18d6be3bb61fcc00d1df8acead8900600cf8e842025f339600cf8e7e809b0c95b00cb617102e2947af00c7a4a81765b1eaf00c15c2c5ef84c2cc⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨436,85713,0xd331cf9f217570400d14c4d2fda738a700d1c3ea17fa6965b00cfd87397620064700d127e33108505f300cf1588694cf7d5100cf44a73112ce78900cbe4db5f56c984600cbd10e769e0d5b300c72b889cafc490d00c3d93121fa6260d00bd1faad52997ac9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨300,89547,0xcb44eb39b74101d00cb4ebd594115a3c00cb55308d87ea58b00c7a3dc2aec572ef00c7e86bfbe022bc100c907be6278ee68878bfd5e406626408200c3183b2f209eda700c374f435e5eb93300d329a77b84b4e5000cdd8bbfe79f4f6400d19f4cfd4adfba800cd3e3c0fc6eb0a300cff805abe314a6500cb599581d947d3600cdf017885e917c900c91423745e8b24300cb27d44978a96c200c3adb377e12aea100c1fc6891161394a00b9a1ad1c215d3e200cb45b7f0e3b07a400cb4f8a106d851c500cb55fd44b459d1400c7a5583cc0b409500c7e9e80db47f96600c9087c6b631cd5a78bfded0744e31a8b00c319b1aa082830900c3766ab0cd74e9400d1801847791547500cdd9b7a6248df0e00d10d986313b259d00cd3ee7f79a8cd7100cf48e4f1001b0c800cb5a623905b74be00cd4710dd4ae57f500c914e17d48b991600c98f5f72f0a1dab00c3af29f2c8b440400c153720bbd3845300b9a5e3111ae0330⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨412,92393,0xc78960531a0a2a700c794a2f2a9652ba0000000000000000000c50721d5bb7a02700c52ed48dc2f5e790000000000000000000bd8c92df10a12d600bf813e7576a4a5200cf805758719e78700cb2d591b38d079100cf03ef81352ece000c988df538abe31a00cd31e26369cbc6f00c79c78f6fb379e600cb29cf13d135d2c00c549471346be9da00c780885ecbd181c00c10f57ef836946a00bf613ae74f77a6100b715382af4889bf0000000000000000000c78b112c32797a200c7965887ab4e4450000000000000000000c5084b32c15798300c5300d26fdc5b5b0000000000000000000bd8a6de102394f500bf82519766b9f6500cdf10dc081c00c400cb2e9c50f10f77200cd52429c40ebe6600c98a82a1b30bd9400cb8fd9c6d5904ac00c79e31c5a80489500c98867b39583d9900c54a89576ffe38d00c700ab410216f0d00c11004cc5e225ae00bddb07052f54dc900b7079f85362ce84⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨461,93617,0xc3e379671c129d8000000000000000000000000000000000000c15e84337d45b99000000000000000000000000000000000000bb52447e7525f3e00cbd6875e5cdf6dc00c76eed10454f69500cb3aa48c4b6bfaa00c5d967fd31450ef00c96f7f07e5c711a00c3ee2516bea63af00c7669f4d509a26d00c188676ddb95f2c00c3d74133b35c72000bd254afa448095b00bbb26fcd601ddfd00b33d2dc85a9006e000000000000000000000000000000000000c3ef9e39e1a064c000000000000000000000000000000000000c168fbbf802a484000000000000000000000000000000000000bb6494cc90bf0a100cf0b6df021c8fce00c77773a7b42d45000cd65a90b79bbbde00c5e4690fa2bd5e200cba1bd65fa3148f00c3fa529cb8e618b00c997a714e29f3a200c192f90abfa11fe00c70bd78ee2710ad00bd2f8f5306e048a00bdedd5167441f5800b336cd0b38fd6dd⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨972,94071,0xcb4195374fbdac700c3cbb409aeea05000c9abe51d3ccda9200c3276d3f66d7bd300c7f014449d30ba800c132b002f33378f00c5dc2eefc18090800bdd8cd4a491f69800c32a3e38ad93a6700b93692c0fbee53200bb133b401f6636600af6fdfde3256d42⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨590,99841,0xbd83186327ac73c00bd8f7370364c8a300bd9790d6fa57ef300b9d6bb95804246e00bb0fd08956fe35700bb24951140e687c00b33cf7c7b3f22e700b54299ad780dd8d00b5a6fd2447de8d800c70193c122bb1a200c160a1bec48b51500c54285ceb9df2db00bfa95913ce2188800c35eb131dff409900bd9d1828d0e7adc00c139c79bc3a3a8500bb31c2bf4d315a600bd69af4428b736700b5e46d6d79f8f3e00b56cb45fd138dec00ad109b7f4b3ef99⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨314,100964,0xb9db94ae0cbc0c800b9e93ef1ee7c5c50000000000000000000b73329974c468b500b75e5879651daf20000000000000000000afed2f29277dd8500b1bfd8198eccf6100c33ed67cc424adc00bdac547a8a3e10400c18b8feccb0b8c600bd00648435814fc00bfad4494239e99600b9f2c3432f4eedb00bd8794e44401b6200b77b1577172a1d700b9ea9c023e3287500b336f62c4c3d0df00b1e21cb64dd405600a949e2a5127823d⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨370,101115,0xb72db870dff42d9000000000000000000000000000000000000b3a554af9342105000000000000000000000000000000000000ad9cfca37e73de900bf894ea9e91a21500bb0607c593ece9000bde82e25662cc3900b93a5d1a24d097e00bd0a4d681f2f61400b7342e56dae5a2500b9ead78c54237c900b3d3f5df97cca3600b7366183af9d43600af5745139f126eb00af2246543e19a6e00a56ee1266562111⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨445,101326,0xbbecc74f5fcd99b00b7451c95861909c00bb30f4de747a13f00b584c1bee962a7200b94ab9d6210f34800b37988846f841aa00b72b2ccf9d5700100b111f788939f64c00b365fb901615d4000ab51e0eff48e40b00ab47da0d903cf8800a16bbb7db944662⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨300,102433,0xafa60acb1b7c9c500afb366cdaccd49a00afbc2cf7dafb73700abf4c6ecdc67d2200ad2121101aef75900ad3733f9ebc4b5578a53c1543aa7b67a00a74a325bdb18b9f00a7b2ca19276769800b9362cc77a636c600b3931fe7c626ed200b77ab278a1bda7100b1da5c9fa41f8cb00b591f41b95e1d9a00afc22743e3fa62500b35f2be6764b64500ad4535d7ddd1d3c00af8a1d94710407300a7f2cd12da3374c00a782be9f62676b3009f0cce639f51999⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨278,103318,0xad03728984c4a8700ad0ae020310c72d0000000000000000000a94732b8c5c14c000a9751d6421c80dc0000000000000000000a305557424eda8200a3d1446c30a88f700b57c795b17f247800afe92dd1f520e5d00b3cd5e33d3a3f3300af1e33b2d973b5e00b1e955ac4da17ab00ad100c4daa59b5200afb3f8dc5c2e93b00a993abf2e3c226f00ad0a3ce11ceddf800a542c2cc2a73e9b00a5061021845ab69009b5b78b2ae0e84f⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨341,103386,0xa9498ac08e5e8c8000000000000000000000000000000000000a5c2693653868500000000000000000000000000000000000009fbb19ac3c983be00b1d4a8b400823d200ad2b2e37c3d263b00b11c7d9b5bb4a9900ab5f0eff533aebb00af2f8e1f3ce016e00a950948f8cc599300ad11967a8c3df3000a5f405befde776c00a952b6aa95d99dc00a1693a8cf7f229100a14204c8a190e2b0097897106ca096c1⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,103519,0xaf25519eed0c43800a9733b8a62675ed00ad636c63e53737c00a7b29d31dd7567500ab797e968744a3700a59d7f439a2595900a94ec2fa815082500a326b09a142b81b00a58a54a19f7021a009d6cf3a29293953009d6fe332ee6d55c00937103ef54ed10c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,104196,0xa1d53d0395bdf6800a1e33f18e38d71200a1ec9844d534c15009f1945d7436bb05009f41770d75993a2009f582fc1af271d000975b43fe0b4307d00997fe73d45136f60099e940a13f9323900ab6bc4e66299ec700a5cb303e960959100a9b4d0e3e49eba200a509c1ff962d46100a7c9065bf452f9800a1f2c91a237bfd500a58ac1a2dfe5081009f667745b1846e400a1bba573e3cac0f009b1608ebc299401009990fdc8cc4bfd1009111c22e0504aac⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,104449,0x9f171e6d335c6df009f1f13e5911dc0c00000000000000000009b5c9313c6a2192009b8d69f6115c8c8000000000000000000093ab289ebba5f690095d5732ecfcdbdd00a7ab0dd4d1457bd00a30cd4247af405700a5ff8d11c0754bf00a136c97f9dbaa0700a50c51487733334009f248900069f79a00a1d90d7a669029a009bad64b5b95d6e1009f1cdb1a834140100974ab41be713457009566a9d80bc9be5008902d8d9dce2d91⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104261,0x9b465770aa707c100000000000000000000000000000000000097a944cd01337c60000000000000000000000000000000000008fd6684ff98c55c00a3e5ae27bc61ed4009f319b03978e14400a323822063c4ade009d62544e5a7a1b400a132a7a5f03a1ef009b4dacc68786fc5009f0e606b01d17bb0097dd98d1e40717a009b3c273da4b4dca00931d9ff5f69916b008d72cb942a6b89600815b30c0b8490ed⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104616,0xa112f8d9666e42e009b5986fe843220f009f47d19ce2f79dd00998cddfa8c0489e009d52d6da81bd87b00976b5b23a246dab009b1d2e2abd80ef50093d51a125711c6c009721611321368dd008d145d3353e16c50085419e9b41ec07a00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106543,0x934428046d78243009354f4cf0bf960900935e77ee4d253b1008f11b9f6bb4d4bf008f61a4206dd41f2008f88fc1057e0d1b0083557caa7d3fd880087a19657a2d9eb700891dd53a760a45d009d2c87dca0e6931009776c22a7031678009b5d4c999e8685f0095a0f12256553d10099579319c226f91009364f32c74b0113009706b6b4408cd5a008fa1d7074d5fdf100919e178116d98f400894b60c8384fb7f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109217,0x8f33e6ece7b6c2d008f42bd3ec83c6da000000000000000000089fa0114e198545008b498ea74a73a8c00000000000000000007f0138f3ad760500083ae9a5b0c59ed50099314b0580cc531009378b40f56dad000097594180164edb200919676502a35bc800954824e53fe6501008f4c951f5b739b90091e9a83956e11a2008b78bcfa9dacfc1008da3d1e73e05232008555b4ea25ad0c70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,111108,0x8b25a95749f4a0f0000000000000000000000000000000000008708d7df63cd4410000000000000000000000000000000000007b093d61c8933e400952592150ad0c54008f679218f2d2f5e009346530d53e9e33008d7d01258e637cc00913097e83fcf676008b310862edb72c7008dc240a18b7b94900874da9b2d3cf18000899070ae37689d700810163521c43a5a0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112377,0x9110fad0d9c01cd008b4cb4d94bcbe6e008f2ba1c4bd5d5b700895b8bfd82f0aa6008d127ec49b622b400870ea5181826115008987a91636e0c3e0083075bc7b43d72200853d8dd3296c6a400773d168b15961db0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 40407984899627910964425189706266926628803565323390954362953462035

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
