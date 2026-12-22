import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K0N35

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨16,35,30⟩
def factors := Factors.ofNum 5247 9686 5916

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53034380049d1d00d53034380049d1d0000000000000000000d73034380049d1d00d73034380049d1d0000000000000000000d93034380049d1d00d93034380049d1d00d17c4146005c46500d13034380049d1d00d37c4146005c46500d33034380049d1d00d57c4146005c46500d53034380049d1d00d77c4146005c46500d73034380049d1d00d97c4146005c46500d93034380049d1d00db7c4146005c46500d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨497,65538,0xd5c2811fb7a15ed000000000000000000000000000000000000d724cb0c2845529000000000000000000000000000000000000d751e707a01b38200d9061deac4511df00d3fd8f823073f9300d95ddb1d59f910100d55431f8ecf8b0000d9d246d6174ffc600d5c302d594d781f00db358999728cd1700d7266de3bde326b00db91b901b8ec01900d75e0708cc34c8500dba01a7be86861000cff580963342cd0000000000000000000000000000000000000d90811d45aa98de000000000000000000000000000000000000d957146f8b3a8e7000000000000000000000000000000000000d98b40d1352edfc00d7521f9b59498a000d72adbf0a9698eb00d7c34415aacc37800d78ef331bb3e4ef00d92c953dc7cf00700d9085e8336a887400d98e877abe3a34700d95903a9d1f19b300db00d2bc8125aae00d99996e8980359600d9ef3ba93a94bca00d1f31ca32c9e0a3⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨747,65538,0xd96dada62c8414100d92e742d663a14d00d98c580f0b3e0b800d944fb1735b49e100d99b83ad54d1f2200d9472099df4470000d9892f07626f59100d9211932409deec00d924fa5fbd0aca000d71b68d88cbf9fb00d341e349977fca900cf0352306c29517⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨451,69693,0xd78bffad64ee99800d791c95f7b1c39100d79596821fabae500d5bfbcaace11cf300d5e89e0709a4a1500d5ffe90c0877a9800cf47412414baf6900d1e6e953df9c1c900d34b2fe9389390600dd4828b78f9d65000d91e5719adfa4f000dd2b74ee20dfaf100d900dc118db0dd500dbf82901414222d00d7982d7fb636cdc00db7283fee828eb500d707587b910432400d989fa32344da2600d380e1284014e2f00d30b332cee898b300c92f364db2a90c100d78cd728b35c16e00d792a0dac989b6600d7966dfd6e192bb00d5c0f9bdebee51500d5e9db1a278123800d700930f932a15d00cf4c85c8f03aefc00d1e98ba64d5c19200d34c81126f738ea00dbb0e4e8d82170600d91edfb92964a0d00db8c5799f544b1200d9015a7e2ee350f00db4eba9f26fde2e00d79904fb04a44b100d9ee635514d71de00d707f7051ff273500d907e5f088208db00d382325176f4e1400d14db6dd7a2c9ad00c9369cef3a39c10⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨574,77467,0xd564c2c17d2925100d56a718892875d70000000000000000000d35b89adecdcb6d00d37b1ede0209dfa0000000000000000000cbd13ea3c54809a00cf256acc843adf900db8eb07e3da519f00d74ef7b2d01219700db454d3c12f3ba900d70b15cf877232400d9e1470018f174700d56e5d122e3834300d9325eade8501c700d38fe9353170c5900d711fbe254033fe00cfb64bcd202e2e000cda12aae771c27b00c5562ea6de1959b0000000000000000000d5665cdc8c7d91400d56c0e2174b92e30000000000000000000d35d6bf537b470500d37d0ddb10616470000000000000000000cbda0197868502f00cf280363646a47900db08e05326440f700d7504be861ab08d00d9b21473b4d6cc000d70c2f5cf30142a00d942304292b774700d56ffb5d9befb5300d79c51d895f622300d391e042f88cdca00d5727c26c8c21e700cfb923f2d0eeddd00cd1b2388b630b7400c53dcdb96bc03b8⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨593,82919,0xd30fb16bad75fa5000000000000000000000000000000000000cfe41c0ca5a9178000000000000000000000000000000000000c9766bbec24efcb00d96f6dcb4250bda00d52cde89950592300d916fdd3b7aa73e00d3bc8ea4a18209100d77a8df2dff131c00d313a1d29e3e7ad00d5b1ba5f406ab1e00d1063b7d69b88cb00d34bbec59f6e5eb00cb98f5f1a01e8fb00c9d91a69828da8300c12e8153a58945f000000000000000000000000000000000000d3118a17656ce1d000000000000000000000000000000000000cfe7b019711b569000000000000000000000000000000000000c979479ba75d3ac00d7ea87eeaaf5c9a00d52ebe4a07a9f9800d7764a0a2b30e0700d3bf696541149ce00d5fdc01b229c40500d3157e380cef98000d525d49d461c06000d10816585226d0200d1c4b890cb2e7c200cb9b42c0a08568d00c944a926c5512ad00c12254784a6a80b⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨664,87161,0xd57c071770190fb00d1cb62f1c598e5e00d512b903b7db4e400d13fb9ba2abc5fe00d35c70b66672e5500cf6b079aa6199ee00d16c315ca3f7d6000cd2a956ef9dd08400cdd85983bea586c00c72396949de055600c53436883654ce300bbaafe7abd8c100⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨552,91084,0xcb86c3c4328c83700cb939c641cbf17b00cb9c0c4403c6d9a00c7c94a7ff01ded500c90eddfa5dc590a00c926eca4d0dcbc644bf7aa9bbec969fa00c1fc6accd89c89700c35878c715d682100d381e6772919bd200cf306ffdad7f7a600d307d973a19c3aa00cd908fd1a9deabe00d136965e828d1cc00cba1cbc6176bc4000cf22e4d837a5c1800c93630b659558fe00cb33e82e18f8c5a00c38fb6af60fb78b00c178e61a0971a2700b90e62c2f4f4f0d00cb8a1db8f07a9be00cb96f658daad30200cb9f6638c1b4f2100c7cf3c0a902a49d00c911d6bfadcbbee00c929e56a20e2eab44bf9844fffc17f9900c3031d3ce36d03c00c35d609d8cf541000d370f4ece39240700cf328da423edfde00d1fbd70c3d1afa100cd936e2f7f0f27600d12c9c44a517de100cba525bad559dc700cf1ce187ca284bb00c939297ba95bbe100cb37146d5701c7f00c3949e85d81a37a00c1772130bc5549000b915d9422fa9c9a⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨602,94210,0xc7b115acdb3237c00c7bf059182b56510000000000000000000c5022983a616d3100c530a8630c860d90000000000000000000bd1c60166151dcc00bf41478fd327fd900cfce81ffd01f37c00cb67d70dbd3da1e00cf318acc35f569500c9c89199d70b35800cd5ac20cde570a200c7c8bb6d097d99400cb3efbb0510a07f00c54fb5a5ca2969b00c7712d699f626eb00bfd70ac0031dad500bdc73fbb67ed5da00b540b81f8cfceb80000000000000000000c7b8cd6b45d6f2b00c7c6d12702b51750000000000000000000c508924a0fd81e700c5374e273fc84460000000000000000000bd370395aa8963100bf4da4f3826bb6000cfbb427985d1b1300cb6d224120bb8b100cf26cf99c5079e000c9cf99f7cb446c200cd504a5e4d8636000c7d09486e1f112300cb3844482773a8000c556821df07906700c76fead9405bb8900bfe454e049274c600bdc4e54d369a4de00b54e4df05e9b513⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨650,95757,0xc3e65e9e7e037f3000000000000000000000000000000000000c13c728bdb3798d000000000000000000000000000000000000b9c61ecf6af10d400cd04ab732253f1100c792dabc4870af600cb535aac7becc7500c5f7e8150ea150c00c97cac6b0c7db3900c3f2baad8e6223300c75e1fa6e069a8100c16af6634cf4b6400c39ff7d933290fe00bbc7edd30e986ee00b9fe9130dda371800b138a48add6602a000000000000000000000000000000000000c3fe004470df81c000000000000000000000000000000000000c150fb3edad58c0000000000000000000000000000000000000bb0d13cf932675200cfb68b3142d098700c7a33c36e6a5b0200cf1d75ce075e74d00c706a7214fd967c00cd4037a92c49dd100c50541aae5ad00f00cb2684f007d5e0800c17ffe58f0486c500c75de8249ca112600bbf3614b263845000bdad7b71f2f074700b175c31998fa5c3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1518,96429,0xcbe25a8e9847f3800c3d916ca866ba5600cb37b892acfb97b00c326f21cf3f329d00c95a439322a869d00c123228c307a77f00c7384996569151b00bd9c436af20129d00c35e85fc226517900b7be96ad1a2a67a00b99f2dc619669f200ad719fc22f654d2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨888,115813,0xbf0fe260714831f00bf1ab65aecb70e700bf21d2e94d17aa100bb00cd4fca353fb00bb30a23784b104d00bb4be33260e2a9c44b1ac96137904a0f00b3f9dfc07359ef100b5557badf1d3b0700c928be71e874d4600c366e20bafdbb1100c73f291e120c49200c1712f6d30032b600c5237d44063861b00bf26ab3e7a0f94500c1acf050c672e4300bb5d2e89beb6bd700bd7cbc608cd780100b58bac905d5451900b3bda18c49645dd00a9c63738e774ddb⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨300,113295,0xbb19e74d2cd836200bb2452547bbffd30000000000000000000b71e3a0d450337400b752b8d617e34440000000000000000000af1d6ddfe3c8aa000b136616fb71d00c00c5205f2c427ffc400bf58c6294c8f51a00c33cf6ea583a5c200bd6b0f1bff335a700c12a0a83d490e3200bb2b99c8336de4800bdcc7f6687fb38f00b775c95d8c0e14800b9cbeb14c0da67200b1c9f74c9f592b500afd923ff611459c00a5eced76de72baf⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨330,111714,0xb733ae4575f0e4c000000000000000000000000000000000000b35a590d8212a95000000000000000000000000000000000000abac9dcc159a16200c123c120ad8eed100bb5c6eac93bb0b500bf45c5db737570700b97591e3116055000bd392c907795ee300b73c42b78fd9ab800b9f1413abc00f9f00b38e9919e0eae6300b700b696f9f6c6800adae628411faa1500ad009020d785ee400a1ccbb2ce988399⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨360,110974,0xbd3340977ec914d00b76d17b0402dbd300bb5919e4e2c72f000b589b042e00c75100b94cd87b74ae3cb00b34d24c0ebd344800b704f449b17d66f00af8e04592358abf00b1faf59a4e807b400a940ce2799b7aea00a7e8d7fdc26fd8c009d67b1d388f4127⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨328,111690,0xaf3ad063d8171ab00af469a47ffa60d100af4e58588be67ab00ab29458717be9f600ab618dbd2ba400900ab819f57553d0c744a19300bf2f1864500a51239875532d6e00a5758842e96cca500b9487213ed6853500b381e1a58a1e80800b76d2fd35b4bff600b19aa082689193800b558fccd85bf01e00af539eb6977fc0000b303379019b24a900ab95f8dc3da4b2000adc32de2a0c6d7b00a5b24f2f75a049a00a3baec675ce2a570099ce4738f548125⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨280,112606,0xab4aa30b04d0f1700ab566a071e5f6810000000000000000000a747975f64d5c6800a784f7d40b70fec00000000000000000009f2c0d95a01294300a1539a24d4e469e00b558f86a0ee84c500af90bc87b3b8a2300b37cf51309f1c2000ada7f2621bd890000b16760a5458c3ff00ab5ea2a890d78d900af1395db690cb1e00a7adfa6e025e29200ab0b238462ca31300a1f757a3301720e00a107ff235a4e0e900970d5699b46e829⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨299,112761,0xa768a436b28de5e000000000000000000000000000000000000a38a686df9171b50000000000000000000000000000000000009bd1bafe9a8daaf00b16b15290d8ba3800aba2b80815ff6e000af912fb7e696c8100a9bbfcf1c1b623500ad7ccb99bd31fe200a772876fb13830f00ab287d91dccbfaf00a3c7239209eab8a00a7294790f54ed93009ddb0a503d1c882009d287b06f373fbb009300cdde3dd36ea⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨321,112847,0xad8348d8a016faf00a7bb51b7c33605800abab78269d4ae3c00a5d583a964efab600a994786fb424b6a00a3854dbd0b8511000a73614a922394b3009fc53baec2c999900a325af87a0be824009962a9bfbc0fc4a00991ee98ff0bd7fc008d96584af623627⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨275,113864,0x9f6f7cfa9638604009f7d439d6a35d95009f864fceff97349009b53e1c1bf536c6009b93f8cacdd8ed4009bb87d4c10570624491d66b6a2d2698600953591ea722843e0095a35bc3831417100a99eb26683e217b00a3d5523ac24675200a7c42d5290cc04f00a1e9980c52a5a9b00a5a2856f2649974009f8c79d0da6cbf900a333bc20d3d9c17009bcfa985eb808c3009f06173ebd6b1760095e68cc6cc635bb009509e9fffdc05ae008b11306a292a37d⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨228,114791,0x9b827803681d91d009b9038e89cd128d00000000000000000009778cf4b94b57d80097becfa280d6fdf00000000000000000008f65922a8046a9c009186336b7f65aeb00a5b28267e35e8c5009fe6d52c8fac95600a3d6bc2c33e7c09009df931dac0f72ad00a1b39020f9473b6009b99d2bba042e00009f47b3c642210d90097ed9488c18ecf4009b38711a0073e9100931e36f4b725d21009143b9427a50a63008743b524e8f50ba⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨251,114818,0x97a6fe5b32f26f300000000000000000000000000000000000093c92598fa3d1e80000000000000000000000000000000000008d17f375d20133500a1c83c94a597edf009bfc568b8c8281d009fef38e3b9fcf63009b08c5a23838176009dcdf5635097a530097b28bbb7b8729f009b61f884e79086e00950749714a0903c00975ef44ac1c459e008f141827fd1ca78008d6ebf37995be05008339db0e45ae08b⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,114724,0x9de63ff171e559600990d5c0666482e9009d0814258fc6ae0009718cf72d07e6730099ec4fdce35669c0093cb41794b4dfb2009774c1ea740e050009109412c027202200935f8d7154f0c300089ac19849854aa20089593975960ab01007de3ef3b1c70646⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,115309,0x8faddd0f9aa0b91008fbd6bfd398a0c2008fc7cdfec6096da008b8d2b235ec9320008bd58612c75b2c1008bfe6d78ad5759500818da9c6f8f4c8200855a11d18da1f3d0085d5a5c05b34a480099fc4b8215a39bf00951885220b4975b0099114fa8d1d66a50093209fcfa9bff8a0095f3cb1e7207ef0008fceae35c6d869800936b89431971611008d0c111e339af41008f339194e0121b000871203592338734008363b1910f5869400752c45247182ef0⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,115906,0x8bad896ff6c9678008bbd2ca5da9bcad0000000000000000000879377c40360eb10087e31017994f60200000000000000000007d3854c3e3a69b500815c7533ab1699c0095f9797528e870f009115fc410564c5500950e8e180487b03008f1cf07ce8fedd30091ee5ce002d16c4008bc7f1f02680287008f6da19b1146c0000890bb336aea6917008b4eff98db2742b0083155fd29f7db180079ed6064e09fba7006be424b48181aea⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,115954,0x87b68e6a952eb0500000000000000000000000000000000000083b625a8388ff710000000000000000000000000000000000007934a64e0e8709d0091f3c0a576cec0d008d12c7571db700000910b8c3c6100963008b19e1a32040a6f008de9b1fe81397430087c33455f7c8d00008b6ae5ecb0a2ce5008501c4e50397e6900874a76f74be71e1007d958715c20f15a006ff69dd5b8642f000000000000000000⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,116300,0x8dec2d15829003500890e443273ba6bc008d061cd048eab4c0087133ee0f27150d0089d920625051e370083ae17a57f92cdc00875099e6ab1c209007fb6d8c52e288f200830aa48c88d918b007566b501638eaf70000000000000000000000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,118163,0x7f4ca02f0d6be04007f6082e30efd291007f6bc542741fc130079a4f56b68f1e72007b1d3d68617d1f3007b420bbf615d813006bbb3bc0c7408cc00710f01022f59ef3007172ff46709885a0089d770becce0ed70085011bf764107750087eabb65537b32e0081fc552a443504b0085a5d0d9aea0a81007f73713ff49a07800830e6bbfc3e6e52007b594c53f5bfa07007d297f25f048fce0071ae1cce6504ec70000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,120972,0x7b14e42b89d1dfa007b251ee5ce8003d00000000000000000007536bf7d14873630075be5bc218fad990000000000000000000674ddcb8dd4e268006d1773675e5fe930085a71a9d2b44e6b007fc8c925fda26530083acdb5f924ce1c007db5f20bb72b3ae0081637764b9a026c007b2fdd18150dde9007db868ec57915fe007708e89ffc0654000790316424694086006dbb84c2d4aaf3e0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,123384,0x75ca5620c6c4f1e0000000000000000000000000000000000007111e87f2c1690c000000000000000000000000000000000000635844ad15f0fbe008167153019966fd007b804c7eceaf6b8007f645225b837515007967d0bdcb8fb13007d1f7ebbd7847cd0075e11514ad4095800795ba13f4de61c10071848e6e22982e70073b22bf9ed9911700694e13b7011b3850000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,125418,0x7d23aadcd35255b007735e0f305c83c0007b1c22c8ebe740300751c0133bd415320077be318d6ff5e8300716c62b0e917f400075028cb2b05716a006bef16040527130006f3afda5266f5cf005f9b90974b6a1310000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 46050533558581769961207985091584719146364333859138102101374888

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K0N35
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
