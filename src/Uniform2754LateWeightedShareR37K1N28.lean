import Uniform2754LateWeightedShare

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
namespace Fast.ShareR37K1N28

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,28,37⟩
def factors := Factors.ofNum 5538 10715 6257

private def p37 : Recipe := ⟨0,65537,0xd3014856b0e6bd3000000000000000000000000000000000000d5014856b0e6bd3000000000000000000000000000000000000d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd3000000000000000000000000000000000000d550857623f24d9000000000000000000000000000000000000d750857623f24d9000000000000000000000000000000000000d950857623f24d900d1a4a6d3aceee0f00d150857623f24d900d3a4a6d3aceee0f00d350857623f24d900d5a4a6d3aceee0f00d550857623f24d900d7a4a6d3aceee0f00d750857623f24d900d9a4a6d3aceee0f00d950857623f24d900dba4a6d3aceee0f00d9014856b0e6bd3⟩
private def g37 := p37.grid factors row 37 Table.last
private def v37 := p37.nextRatio factors row 37
private theorem ck37 : p37.check factors row 37 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h37 : Suffix factors row 37 g37 v37 :=
  Suffix.extend p37 (by decide) (Suffix.last factors row) ck37

private def p36 : Recipe := ⟨721,65538,0xd772994f8b3140c00d7482c400ecfa1700d7ee9de21a3323900d7b61586039676300d949775933299a900d9225883028d5f600d9b4c224597dda700d97ae757a92757a00db19286911d83fd00d9c107361293df300db0d01622ef819800d1aeb013776b702⟩
private def g36 := p36.grid factors row 36 g37
private def v36 := p36.nextRatio factors row 36
private theorem ck36 : p36.check factors row 36 g37 v37 = true := by decide +kernel
private theorem h36 : Suffix factors row 36 g36 v36 :=
  Suffix.extend p36 (by decide) h37 ck36

private def p35 : Recipe := ⟨485,65538,0xd961d0dd086122700d963ea95de9382800d9655557586bb1200d9240bf936d74bc00d92f97a6cdb84e600d93677bec77cb8800d30bcd111d597aa00d57ed3e5d660d5f00d7067308ef473ae00dd69d95ca6082c100d94c5d24db70a1800dd872ebbf55352400d964b19b412c7e000dd948a6c7bdd0fc00d9665461af1730400dd7f5567dd8418900d93af0c11fec6e900dd19384d540f12300d7313992c479fdf00d5b66d1d9dc993100cd0d43da0fb3ee600d963505475272aa00d9656a0d4b598ab00d966d4cec531b9600d9257f41bdd745100d9310aef54b847c00d937eb074e7cb1e00d31498e70a561e800d58339d0ccdf27d00d708a5fe6a8663c00dd05590d4b0b75100d94d9f1046b621000dd1af6080db6ad800d966198123c36d400dd252a430df16ca00d967d3d91bdd38700dd16a473e62c99500d93c6409a6ec67e00db98cf272144a0d00d7336c883fb926e00d52d742edf9ba8200cd15cee778103b4⟩
private def g35 := p35.grid factors row 35 g36
private def v35 := p35.nextRatio factors row 35
private theorem ck35 : p35.check factors row 35 g36 v36 = true := by decide +kernel
private theorem h35 : Suffix factors row 35 g35 v35 :=
  Suffix.extend p35 (by decide) h36 ck35

private def p34 : Recipe := ⟨370,69817,0xd7b34e9e00cee4200d7b72669ebc448a0000000000000000000d701d145e11778600d71045090328f190000000000000000000cf8560322d23c7600d1d7817cc13933200dd64e8848093a6500d9377a656ce9b7c00dd45194c8a9be9900d916d24810096a100dd10f54e0d934be00d7b9dd45eb9777300db8eed25b9e78ec00d719e39be968f4100d99d22a05d511a600d36078e65d5c1b300d166b58813b509500c9048fa64a741ee0000000000000000000d7b755b345f0b5b00d7bb31389fc4e260000000000000000000d7049679426451700d71317a49f3312c0000000000000000000cf92602ed32cce300d1df63f1ed142e500dd047364974bcfe00d93a07b3fbccacd00dbdc14153d28d3200d91935ac41d5faf00db9119398b3ebac00d7bdeab2f29201b00db2696e9f1f3e9f00d71cbef051d233300d932178c738a93600d364d4da52c011e00d1030c8d416fade00c7fa90ea61d1014⟩
private def g34 := p34.grid factors row 34 g35
private def v34 := p34.nextRatio factors row 34
private theorem ck34 : p34.check factors row 34 g35 v35 = true := by decide +kernel
private theorem h34 : Suffix factors row 34 g34 v34 :=
  Suffix.extend p34 (by decide) h35 ck34

private def p33 : Recipe := ⟨354,77886,0xd57b7fe80ab5a03000000000000000000000000000000000000d3785cf6a4230b1000000000000000000000000000000000000cd3b62aa863e9c900dbac9e3a3f9be7d00d767ad8bdb483e200db5b29bf40251e400d71c3ab8a3e812800d9fabc777ef022c00d57f3dfff3f063800d93951e206832e100d38eef34d68e2f000d702c28c3fb672d00cf4cdd23eb18ea500cd7b3b00bba7e6500c3d2f66c7a43746000000000000000000000000000000000000d580d165de8f80a000000000000000000000000000000000000d37e0488c622c81000000000000000000000000000000000000cd4325a0863f2fc00db3b21703adb66500d76c52ca9bc7b0c00db00677519e372200d72004d94e1d0bc00d977c4f86f0660800d58497473e6fc3c00d7d3a4e9bded79000d394c1cc9ba0b5900d5849af22eb9a5e00cf52250611c757000cd175d4cfbedece00c3cb22a129c9dc3⟩
private def g33 := p33.grid factors row 33 g34
private def v33 := p33.nextRatio factors row 33
private theorem ck33 : p33.check factors row 33 g34 v34 = true := by decide +kernel
private theorem h33 : Suffix factors row 33 g33 v33 :=
  Suffix.extend p33 (by decide) h34 ck33

private def p32 : Recipe := ⟨575,84008,0xd918705d1e2ce9e00d53a325d910b67200d7a4ff621636fad00d3c71ff60c6d56100d716f3e92f97f6300d3100e3948d986300d5312d071d6c1e400cfdab6365787fc300d19cc16da8bce9b00c9ea5badfe1a5c900c7fe12c06266de700bf49497b124004c⟩
private def g32 := p32.grid factors row 32 g33
private def v32 := p32.nextRatio factors row 32
private theorem ck32 : p32.check factors row 32 g33 v33 = true := by decide +kernel
private theorem h32 : Suffix factors row 32 g32 v32 :=
  Suffix.extend p32 (by decide) h33 ck32

private def p31 : Recipe := ⟨636,89036,0xcf2f438fcb175b100cf38e41126dd43700cf3f36af0002d4300cb6c7255a31d42c00cbaf92e56a7699e00cbd5d26cc8413ab36c310aa5ec1cfe2500c5979631da1402400c717b0b5214f0ed00d71826a746f681200d1be28c0c6f918000d5882966fd1d49d00d12ce89112365f900d3da419f3bbcb0400cf43856fad5fd2300d1c8cbd48f8b8b400cbee17c729dfd3100cdf083a6354604b00c74623ca695928800c50cee2bf39e0d800bb7a3218d1747c700cf31cfe1e10ccda00cf3b70633cd2b6000cf41c30115f846c00cb7126aa96a956200cbb4473a5e02ad400cbda86c1bbcd4e036c329eb0bf6a7daa00c59fc23e2a95d6600c71bc6bb498ff8f00d71f63b54870a2b00d1c126fe1b3e44a00d594dcd2d39107b00d12f02766c256e200d3ec664fbbe5a5800cf4611c1c35544c00d1dfca30f57f75700cbf2cc1c1d6be6500cf0cd54dd13e80800c74a39d0919a12900c51d41a2078bb2800bb8557fd93c94a2⟩
private def g31 := p31.grid factors row 31 g32
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 g32 v32 = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) h32 ck31

private def p30 : Recipe := ⟨689,92958,0xcb534b366c4935900cb5dfab5dbeb59f0000000000000000000c79893d57b8c0de00c7e293000c9b9870000000000000000000bf8a585d4a3532600c1ee14c21a7c9c600d35d33e0a1ba22200cf1138685893f3000d1d39e0a0de213f00cd5f99c735af6c200d10d4eeba5547ab00cb656ba922a0e9300cdf6666a726cac500c909feb8d5a532d00cb25798df9496dd00c37317130d5ac2e00c132e841bc1281900b7ac9e37178b6f10000000000000000000cb594da26cb331200cb640c3796291fa0000000000000000000c7a2d8a0190b89400c7ed3857f0e00e10000000000000000000bfb9f13ed94620300c30136810488f2b00d36751f6984559300cf15259be6a156c00d1e464230569d7c00cd64efb0d23977500d118661db3b986900cb6b8771d4ac76100cf07ff1eb222e7b00c90f70072108d9500cb39ef015fa08a100c37e08625b01c2e00c14693e985d5a9e00b7c058c766608ea⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨730,95073,0xc77bfc00f834d55000000000000000000000000000000000000c3ec9f5e41c1d2e000000000000000000000000000000000000bd33e66349d8c5b00cf90a7ead4b1e0100cb368e723dfb61300cf06960aa39fb6600c9872d119052b1100cd287e9d1f16e0500c785931e10130b900cb11b2ac5dd539e00c51b445c62544a800c742ecf1a8a029c00bf540826d11eb9f00bd4ec10dc7b1b8f00b3888be65c70c47000000000000000000000000000000000000c786bc7cd9f92d8000000000000000000000000000000000000c3ff392eadd8a47000000000000000000000000000000000000bd5a11311c12a4e00cf9ceca7769113e00cb3dc747b560e9200cf106c61a3db4c100c990d969bfb678000cd35035e3eeb75400c79071d4d21fa9400cb1f8ce6fda7e0e00c524f6cb951787500c7580b70695272000bf6768fcce764ae00bd64f45e68aa79f00b3a6dfca5fb9b3a⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨967,96187,0xcf8fad7ad88767b00c765a990077568a00cf02b9ef478881a00c5bdccd8565d12700cd1f3ffc93429de00c3b5289854615d400cb016147cf0f27c00c12d2f8e0a9e78700c71900065c83cde00bb13703c9fc379f00bd144cd6852c90600af5c837f358b7ab⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨1424,97215,0xbf9ed30e16c2eed00bfae4b335aabbe900bfb8741c66a79be00bbc177e5a595ba600bd0b52deceb945000bd239734d9909f600b38d9d81aafe86000b5e04dbd8d2dbd300b7456a6eb3b8dd600c7f49060a0721c600c380679074092aa00c73fd15da190b8100c1d64672a41debf00c55b64ec5bf21b800bfbf6017ff13f1000c32bd6f4822235800bd32fd55092da4f00bf2afab25ac313500b779991508d000f00b56849a4468872600abce60e40945b1700bf9ed30e16c2eed00bfae4b335aabbe900bfb8741c66a79be00bbc177e5a595ba600bd0b52deceb945000bd239734d9909f600b38d9d81aafe86000b5e04dbd8d2dbd300b7456a6eb3b8dd600c7f49060a0721c600c380679074092aa00c73fd15da190b8100c1d64672a41debf00c55b64ec5bf21b800bfbf6017ff13f1000c32bd6f4822235800bd32fd55092da4f00bf2afab25ac313500b779991508d000f00b56849a4468872600abce60e40945b17⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨594,98052,0xbbb1f7d765c5ea500bbc176586a78fdc0000000000000000000b7ec66bc37e23f200b924a0ccbb912c60000000000000000000b1040bef07688dc00b3249363e370c3a00c504c3b84e430fd00bf8f047774ca69c00c34ab85a330317400bde4cf56b15097c00c1663991402e59900bbcc47051cde3c300bf3b3d2e11c51ff00b943a67203d9af800bb5e5b035b425f700b3b20c3cca08a8400b17fb65040e0d8100a7fa1feb929db710000000000000000000bbb1f7d765c5ea500bbc176586a78fdc0000000000000000000b7ec66bc37e23f200b924a0ccbb912c60000000000000000000b1040bef07688dc00b3249363e370c3a00c504c3b84e430fd00bf8f047774ca69c00c34ab85a330317400bde4cf56b15097c00c1663991402e59900bbcc47051cde3c300bf3b3d2e11c51ff00b943a67203d9af800bb5e5b035b425f700b3b20c3cca08a8400b17fb65040e0d8100a7fa1feb929db71⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨637,98052,0xb7d585a33384f59000000000000000000000000000000000000b525ddba7aea250000000000000000000000000000000000000ad8653a1701b44300c10de9e837a7be000bb9d038ce81623000bf56f5d365c807a00b9f78628f57917c00bd76132264a2dbd00b7e2839aecc18a700bb4e6ed1878864c00b553b9445eea17700b78018c0ade79cc00af9313f910cd99800ad9bd39a93af68300a3dc76950bde351000000000000000000000000000000000000b7d585a33384f59000000000000000000000000000000000000b525ddba7aea250000000000000000000000000000000000000ad8653a1701b44300c10de9e837a7be000bb9d038ce81623000bf56f5d365c807a00b9f78628f57917c00bd76132264a2dbd00b7e2839aecc18a700bb4e6ed1878864c00b553b9445eea17700b78018c0ade79cc00af9313f910cd99800ad9bd39a93af68300a3dc76950bde351⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨784,97881,0xbd1900dd4e4c10700b7ae4d64ed136e700bb658129947449f00b7068d4cf8756c800b9856189d4dd80900b3f471b5eae2fb600b75707ee2d5d29400b14d64240bd0fd900b3733f1d48c3f4300ab2325afacaec2000a97531bee6220a2009f65f05de931222⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨404,123023,0xb1fdddcc9108e1300b309e01deef756800b3110fe05aad23300ada3b2522a028b400adf9e0821f4e4f100af157d9eee3b24a36a3c01c9d977927800a746b72d734f60f00a7c092466839c6e00bd60bab25864bb100b78affcd4217d4500bb63fedf0bf015300b57bd80a3bfcacb00b92d7320ddcd69200b315f54acc4302d00b593d360f2485c100af251216d16beea00b13281576a65e0400a90592f7979c4a100a5ce416586bec50009bba010d8cb4fb6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨290,119608,0xade894572a6310f00adfcb8018d4cfed0000000000000000000a9ad38f314dcf1a00ab042de4fa72b070000000000000000000a13b63b4bbaf27e00a3864e2b16d7a1300b93653b7c0ce2b500b35c8cbaf28005e00b741e5d89a957fa00b158d6ea29be7be00b519b7ea8bdfdea00af05672d1ee472000b18d7e677c7b78100ab22aca0197ad8900ad58cda831ceb3c00a526b0cd43d165e00a3032711ac8a58b0097f14060bb922e4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨320,117707,0xa9ef146cbbd14d8000000000000000000000000000000000000a5e91a15f2a4fa90000000000000000000000000000000000009dd907b77bca58000b520f4907853f4600af4495ee785f18c00b331083ff73b69100ad4790ddc34304800b1118de209ff05a00a9fec70a42a6aab00ad8ea9ba1c1f85200a7202f3785e1aab00a96d5f2bd4aa85b00a1085874bff3230009f15463cc9656c40093bec582aef01a2⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨356,116729,0xb118c8b67358aca00ab3a25a94bc3a6000af2ac9404d8f4f700a93fae612f8e9ff00ad0dd232c60c22900a5f48ba11f79efa00a986b261889a5ae00a30c250c08a559f00a555244b7feefa8009b5d3c242672fc10099f4f4145465289008f2722112a57d02⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨317,117232,0xa1b79649746f5d300a1c94ca4add316a00a1d4eeadc7de0e6009d73caf3f14a64f009dbfa0a018cb441009dead64566ccd87369383ccdf0455a87009720b0a59f4aa6700978ccc54fb1e67b00ad16645e1bb5b0b00a734459d094848200ab25ed54fbe082100a53653b754aecf300a904aa6aa628d8d00a1dcdb9831b3dd800a56a23fc5fa3358009f0320cc231fb0200a116de1d47978170097cef614dda9c40009595b217a72b67c008b84200fc3fa2c3⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨260,117951,0x9db19414f5ab734009dc2803c2f935850000000000000000000997ef95a9a4311c0099cf5e46544a2b90000000000000000000911706705cd4feb009359c0e26d5ddfc00a910986dd8eb33700a32aca9052359da00a71e814fddc79b200a12bcdbbcf6bc0200a3fd086bf6c2950009dce53a3fe5d94600a16a84e03635e4e009b0294d617a38fa009d3a99f2a75bc5e009505133385fb40c0091d9006217e09940087b8769220e55e1⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨291,117936,0x99bdd5e38fdd9bb00000000000000000000000000000000000095b6a36dbb250660000000000000000000000000000000000008da4feaace7e3ed00a50c552486b9d38009f2450b769af90000a31aa3a863745ab009d26835211cc12f009ffa614302a530b0099cb6389674a125009d6f8cc6fd42c4a009701eb94271df9b00994e80bf936dc7b008fd57e589379d89008dfcef7e09ed81c00838d514e87c64ba⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨327,117877,0xa10c61079777222009b2267bcb86678d009f1ac9ca0b32c43009924b9213ed915c009bfa1f262ab98ce0095c6b285a3c54c500996ab98a67479f70091e2a710dc4940f0095394e339ba3594008b37dba5799a5e00089cd3f53506435e007f06c19bc6a2e14⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨286,118828,0x91920598cdd6bf40091a21c9f8ef088b0091acade1ca16701008d50165f1abb322008d9456642a1e416008dbb39b5b310e0036835dfb1f51bc08a008702b71a117271b00876340ca9f66dbb009d0e1be40a3841f009721028769fca4d009b195fbb9104a7100951f210d1dd82790097ecba4e12e5cba0091b3e0f4e5f8187009551ed789ac8d97008dd3e6ff7654fac00910132a890d9d8400879e55c676f39050085768065849764d007b5c1e918bff875⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨231,119753,0x8d8e4d7ea806a98008d9dbcd1aa410910000000000000000000895bb39814da74e0089a42c7b57889e800000000000000000007ffb6bd13004764008336ff67cb7bb3600990a922c631831300931a5762d489a10009713feb99c0b631009117218adecc9cf0093e35380531f77a008da885d005f83b00091536aad9e2a9250089d4a9cdc5af30e008d22f6ed7143e060083d4b070f4bfe450081b70f242b2801100778ce76baabebb7⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨261,119804,0x899b1f60e58b277000000000000000000000000000000000000858fb37434886040000000000000000000000000000000000007d80186ddd7ee310095079c3a13e6040008f159eca2e7cf75009311626400e5fc5008d13728fa0bff1f008fe286901714ae30089a7877804451d8008d594266126045f0085d56bc924ff90e00893652b0d605a14007fa7b9816c7e12a007ddae3c91b1f2e2007369308704b04b4⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨292,119744,0x91087fda16f39a5008b14e450b749e56008f126aa19a29030008912dd9d8d60f88008be3e431ed2ed900085a4f2bf56fb9d3008955fb99e96764e0081b98d8ab04719a008524031ed7afa77007b1dad64d6489ba0079b2a86953b97a7006de4c45c52e14b7⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨241,120665,0x81764501609cd890081852a4de00b25500818ef2c51149ef7007d36245df3ec6b1007d749493ef976c8007d982829c4de039367347fc48558e6560075dddbb287ea2620077475ccf0315066008d0af283b2e237b0087149dfb36f8480008b11ef20e4b51f200850ec958d7715770087d8f0a9e5814e30081959d0ba165eef00854042f5ac96353007daebb829c67c65007fe3eba22cf2fd300777d7c0a61127ca00756760a9fe63c83006b496c10cdca6f7⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨192,121519,0x7d74ea356f506c4007d83409bb229779000000000000000000079437e13efb6e1f00798601fe19eab8100000000000000000366fe14eea09943a60073217cbe68ffbeb00890813fb8ce99ba00830f3ff11ea81b600870d8aa4609aa9f0081087219fe5f7620083d1cb9af10e95d007d8d4516e6f641f00814353ef1187ba70079b28118650566c007d134d6d9514a950073b24e109853e120071aa99569f17b8700677a1fb90db5ccf⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨223,121473,0x798332dd5701d5500000000000000000000000000000000000075764c6e36b47110000000000000000000000000000000000006d6e19fb01acc4f008505e871da78af3007f0bd4eac143c4a00830bfef100cd5fb007d064761df028bf007fd3364aa0cfc7900798ec4f6c9051c4007d4ac4ae56e624f0075b6829f420632400792760c95269da7006f8c97ceae2603d006dcfbf396efe79700635a95a39414a7c⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,121315,0x8107aba61542634007b0c59ee0715009007f0e1ffa8cf198a00790724243a59c24007bd6e4aeef5b6a600758edf69d2de4100079499d638411dde00719ff49f816d53a00751803f87dbc01a006b10ecc3902e12800699cac848863270005dd7977994b3e8b⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,121919,0x7169e4a010933d200717767e08eada110071806c6872eba81006d32ce92348235d006d6b89d292ffdf9006d8b9c1de15927c00636cb6b919f31a20065f0da8046fd67500674735fe67035ab007d09586474faabb00770d7f52ec4db08007b0d9ee76ff7b470075055208a938ba70077ce51ed305bdde00718665307de2af7007537e67d7c40036006d9fc3e32e1790b006fdcdb73a480a9f0067792ded2bd488b0065576daf9cf8f60005b464dbe03c4531⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,122224,0x6d647dfd036efe4006d71d14c2a5011300000000000000000006938064d6c6c4a700697614ec3516dee00000000000000000005f721020f68b36f006310d2f754f90650079013aad00de5200073048d05c7d4ef1007704d810f9b0c1f006ff8edcbdc1fff60073c11072cbc8f87006d7b00a4d2d27c3007137087d86e66cf00699ee5b0c4212d1006d09322b1002dc00063995fbdd9e156b005febc7df4d42cfc005108e328f79828b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,121882,0x696557504089e0c0000000000000000000000000000000000006552be9815413400000000000000000000000000000000000005b7cb33c125dd390073ecce1ba73534c006df31e2d085bc2d0071f5a3ab64147d2006be6382825255f9006fb33b4b7bb2ed800696ffa56828730d006d31bda5c50148e00658ef620b12165800690a42c97dd2e1e005f417ae8574ba400055e36f59d347fbb004791350080a8ae6⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,121745,0x6fda76246ce2d980069e0c2051b40ac3006de2ceec82942e90067d3a984b5b1f3a006ba0645af43f37300655d3169c11ae3800691c9e782495006006159616bb63fb680063bde56886655a50057bb66b712583a9004bc216cae6f28dd00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,123073,0x61125328e8fccb00061227850572695300612b9c84e039544005b65a644f856e54005bdb534a797788e005d0aa133b0a62df004f11f14a153a5fd00534efd9613b7ef60053ca97d96e57ca6006bc226e79790e490065c5fd1431994670069c26742d589a810063afc742e18dd9b006775a908995f5c8006131d71660452150063d53b2b132148e005d1cedfe44cf7a7005f153596a7b3619005509d546b4381840000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,125225,0x5bd9ebda3a1bbbf005bf47f51260cfc0000000000000000000057238d59a8eaa0d0057907bb31501bfd0000000000000000000499cb0b537c9655004f596e8b341432a0067968856f9a2f2d006196e82394b35f000658f070fe62214f005f7aae84a6df1bc0063431018498e91c005d030bf7d8b142d005f8fc467bcbeb8e0057d38f0beba3cc0005b0306ac1c018360051121e698f3ca090000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,126858,0x579d8a2e1c3971c00000000000000000000000000000000000053179abcd19d1d500000000000000000000000000000000000045a98da5a09109c00636146a0edf9a35005d5f971e26d4fbe0061562e6e12d1b13005b4290bf2742cf8005f10fcc0b1cb7450057b08725bc77966005b4f6b0fc964beb005375e9ab10829030055cf07873d3e449004b9cf4af577b64f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,128105,0x5f2ae1957e140300059282b3620098c0005d1e4fb050cf4fe00570c467718f9ca00059c1395963bae5c00535e48afabe66f200570bb1c21d2246a004f09ab7a95572f000516002cd96f81ea0041fcbd3ce9d1dc50000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling11 : ℕ := 14088902853660632800836040527800275570093479569839780808
theorem bound11 : Shared factors (atLoad row 11) ceiling11 :=
  h0.shared (n := 11) (by decide) ceiling11 (by decide +kernel)

def ceiling12 : ℕ := 17125849281608097798427422435826049551044946101970019273
theorem bound12 : Shared factors (atLoad row 12) ceiling12 :=
  h0.shared (n := 12) (by decide) ceiling12 (by decide +kernel)

def ceiling13 : ℕ := 20522954673297093244254224714822148733867649850986685515
theorem bound13 : Shared factors (atLoad row 13) ceiling13 :=
  h0.shared (n := 13) (by decide) ceiling13 (by decide +kernel)

def ceiling14 : ℕ := 24296221231088118429896501508562574215502825388258615860
theorem bound14 : Shared factors (atLoad row 14) ceiling14 :=
  h0.shared (n := 14) (by decide) ceiling14 (by decide +kernel)

def ceiling15 : ℕ := 28461765593260690181020027964754716551939071686428019268
theorem bound15 : Shared factors (atLoad row 15) ceiling15 :=
  h0.shared (n := 15) (by decide) ceiling15 (by decide +kernel)

def ceiling16 : ℕ := 33035818925791918302328172249928566081005931180370734489
theorem bound16 : Shared factors (atLoad row 16) ceiling16 :=
  h0.shared (n := 16) (by decide) ceiling16 (by decide +kernel)

def ceiling17 : ℕ := 38034728113320503909834788231935260134014153103011469974
theorem bound17 : Shared factors (atLoad row 17) ceiling17 :=
  h0.shared (n := 17) (by decide) ceiling17 (by decide +kernel)

def ceiling18 : ℕ := 43474958020893726768279174702415845659515342334057969703
theorem bound18 : Shared factors (atLoad row 18) ceiling18 :=
  h0.shared (n := 18) (by decide) ceiling18 (by decide +kernel)

def ceiling19 : ℕ := 49373094798690266909079041545189942930848220783055160053
theorem bound19 : Shared factors (atLoad row 19) ceiling19 :=
  h0.shared (n := 19) (by decide) ceiling19 (by decide +kernel)

def ceiling20 : ℕ := 55745850202589005042326773970075482804219324096548343239
theorem bound20 : Shared factors (atLoad row 20) ceiling20 :=
  h0.shared (n := 20) (by decide) ceiling20 (by decide +kernel)

def ceiling21 : ℕ := 62610066904205130048387000418739638114086263984889555159
theorem bound21 : Shared factors (atLoad row 21) ceiling21 :=
  h0.shared (n := 21) (by decide) ceiling21 (by decide +kernel)

def ceiling22 : ℕ := 69982724764832416731913088569147910299252664172274928114
theorem bound22 : Shared factors (atLoad row 22) ceiling22 :=
  h0.shared (n := 22) (by decide) ceiling22 (by decide +kernel)

def ceiling23 : ℕ := 77880948048607456407763444942081126991936511903160863341
theorem bound23 : Shared factors (atLoad row 23) ceiling23 :=
  h0.shared (n := 23) (by decide) ceiling23 (by decide +kernel)

def ceiling24 : ℕ := 86322013551141493443772774268344041019989923857878326595
theorem bound24 : Shared factors (atLoad row 24) ceiling24 :=
  h0.shared (n := 24) (by decide) ceiling24 (by decide +kernel)

def ceiling25 : ℕ := 95323359620842410959266669991039956321532672030471284734
theorem bound25 : Shared factors (atLoad row 25) ceiling25 :=
  h0.shared (n := 25) (by decide) ceiling25 (by decide +kernel)

def ceiling26 : ℕ := 104902596051167858568287265801514961388156767182313533845
theorem bound26 : Shared factors (atLoad row 26) ceiling26 :=
  h0.shared (n := 26) (by decide) ceiling26 (by decide +kernel)

def ceiling27 : ℕ := 115077514823105507923295823367192086333299554994838236704
theorem bound27 : Shared factors (atLoad row 27) ceiling27 :=
  h0.shared (n := 27) (by decide) ceiling27 (by decide +kernel)

def ceiling28 : ℕ := 125866101678263358152334175912557008504034183741651371652
theorem bound28 : Shared factors (atLoad row 28) ceiling28 :=
  h0.shared (n := 28) (by decide) ceiling28 (by decide +kernel)

#print axioms bound11
end Fast.ShareR37K1N28
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Exact.Weighted
