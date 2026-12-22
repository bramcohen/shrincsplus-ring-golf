import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,69,30⟩
def factors := Factors.ofNum 4259 5102 4413

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34078fafb9968f00d34078fafb9968f0000000000000000000d54078fafb9968f00d54078fafb9968f0000000000000000000d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨44,65538,0xd5d60ee10f6c092000000000000000000000000000000000000d73270671dae7df000000000000000000000000000000000000d766a54d7784a9200d9114e87e2af13700d5099642c62564e00d96ccfd7635198700d562a71d4c897a700d9e67d5d812f4e300d5d69096eca22c400db439dbe7c49bb800d734133eb34c52100dba704f599acfef00d772c54ea39e39400dbc6e2d20a5fe2700d315e59a980423d000000000000000000000000000000000000d71fd66af814842000000000000000000000000000000000000d7770c5edf30275000000000000000000000000000000000000d7b5ba117ade6ff00d57369fac0c9c0100d5457428fac8ebd00d5efb8eb2bf0d6b00d5b27ecca9f864200d74a641d08b2e9200d7202733ac09eba00d7b6f915339d77400d779161527ad1ef00d91d06fe91910ea00d7c4d46ef0acc7600d91f356497813e700d3296bcd128610e⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨133,65538,0xd79ee594f4321b600d7563b9e85a79cc00d7c3fda9ff32f6f00d771f79af4c092000d7d9f1251a12d5800d779152b3e4accb00d7ce90249f9b8de00d757521387c23c000d76fcdf8395bafe00d5857d4fa78950100d3a31217fe66b8400cfce0e53994b773⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨418,68804,0xd5fb40c6d5b6aeb00d700f65ed43240600d703273dce2943e00d539e60ff0f6a9700d5522c29ec1dc5500d56000dfbf197c600cfa92652534f02a00d1b2b82d92c23a100d315a4f35f2f21900db8b7eb422292cc00d75a7b5a7ba1b4c00db6f02a41e1dd3400d73cd4ca3e0804a00db3d81a9004cb0000d704a55becee86100d9e9fa044fc803f00d568c7ae8883b7100d922cdca2eba62800d33a89fd8e12a5a00d3bbd894578e58200c9d62549b284ba600d5f7a2b9b59dab800d5fe4eb0884b7d700d70158373e1cc2400d537212834878ef00d54f67422faeaaf00d55d3bf802aa61d00cf9bf297f257f3e00d1ac1e506246b2c00d3125804c6f15de00d91291e0fe43fb400d758398e80f23c700d7ff0d24f7a389c00d73abd1fb0e5eed00d7bb46edbc5547e00d702d6555ce204800d75740df6b975dc00d56602c6cc149c900d59798f0aae040300d3373d0ef5d4e1f00d11f71b03510fa200c9b7bc8892fd090⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨639,75836,0xd502aa98ff5928d00d5063c38d74f2440000000000000000000d316f81b8dbf5da00d32ba5ea8a08ff60000000000000000000cd3a20dc7db8be900cf262f46ce0bed000db086cc7089414100d5bfaf381f56a6d00d9baf164e5804ca00d56f9d3d46dd3fa00d954898f88316c300d508b1d1b642c2800d7cbb17337466ec00d339370bd62658d00d5c7f10df24bc7500cf932d39503e34b00cf3aacbd5d12c4a00c71d65a96c2268f0000000000000000000d3fcdf4a9c6ad5a00d501fbea98fc5310000000000000000000d310e66ad2361ec00d32577cf25dd9f60000000000000000000cd205b97e52088300cf184863a1a084300d77195738dd78c000d5b9822b2873e8a00d736b1636075c0400d56a4bd6623d68600d5df0d28e7ccc7300d5046dddb89004f00d544ad04ee7b5d600d332f6e83529acf00d342cac042433db00cf84a70f2961f1600cbadb1f8a170c5300c5c61c4575652fc⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨496,80966,0xd1ba34bdc2a2e3e000000000000000000000000000000000000cfb1ac86e1d35c6000000000000000000000000000000000000cb0b87d69f71ffa00d90fd7ae22b1d0b00d3c1527ce861c9500d7a90b33817485500d356e61f7355e0900d72c6d7622a28c700d1bfb2eff2cb3cb00d56d12a2b9f680600cfceb661e9f3a1600d3362c01ade25c000cbc3d935bcdd42100cb85138f533cabc00c3271d920bfff3d000000000000000000000000000000000000d1acd4088cfa6ba000000000000000000000000000000000000cf9f982901e9bfa000000000000000000000000000000000000c9d4a51555d642f00d57da6c9212a22b00d3b6baa8e5ccf5c00d52bac5660bcb8700d34e1a13fd5b72b00d3a903174aa555400d1b23f0a7cb71a300d30399c88ab17f100cfbc3e929e146d100cfbb3c7293f791900cb9f107409deb9e00c90c5b0251b72d800c1cee36c4af8b2f⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨408,85165,0xd349dafeb8b0ab200d16d7d473aa100200d1eb5655c890cdc00d10600e6100329f00d14570235544cd600cf381145169c06100cf6b612af5b2abf00cd175a0a3aad95200cd0d882cf0b0ba200c779bc724e74d0800c53c217b366021a00bd9b2b6e3cdfb27⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨279,88923,0xcb7a706004b3ee600cb857b57660e3c800cb8cbc03144562e00c7fd1c7c4754e5800c9260ec5bc35ec100c93c90c0fc1d01488c1417e5a30f4b8a00c36c4dc752f7e6200c3e13c1629d489b00d34ffff8bb97fb000cf0b94172264e4c00d1d8c23178eaa9300cd6bbc018fdd17b00d122900aa205a7200cb91acf304c147100cf23fd80d1cf60b00c94ad919c49410400cb6d3790d5544f900c5146610eb5921f00c366e2548613a2600bb374fa5899e6af00cb7b5ff9a4157e800cb866af1056fcca00cb8dab9cb3a6f2f00c7fee378538ebf800c926f243c252d9100c93d743f0239ee388c147233792f811600c36e2e3e55445fe00c3e31c8d2c2103700d1ac0d9699aed6600cf0c249478a276600d12eee004f6910a00cd6c82d6df1aad400cf7639b8785d97500cb929c8ca422d7300cd7bb8cd1979e4b00c94bbc97cab0fd400c9e4f415c60842e00c515564c6c7f5ec00c1d846148a6d87100bb3a502a82fd4d2⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨387,91635,0xc7db6078eef54b500c7e85747a7918e30000000000000000000c54c6f41a762a6500c57b317b8f124370000000000000000000bf195b1f8acc60b00c102ee37ee1714900cfbf9326ac73d8d00cb60211a1578e7300cf31bccc2cb76c400c9d06026af3fcc200cd6d469edd124fa00c7f15bb4992b63800cb6bfb87868a82c00c59a4ff8040a7fc00c7ea6005f48c7e600c1673ba6542af4900c103dc450c09d2500b7b0c46634245350000000000000000000c7dd54d18dfd0d600c7ea512ab429e8c0000000000000000000c54db2f57cb37c500c57c876c5cc86280000000000000000000bf159624d5010f300c103303284c49a500cf1db3ebf822df200cb619b612ffb6ea00cd88abf6411e62100c9d24a30909bfa900cbd724817bf789800c7f3595e03545e900c9d8f8d41afe7f400c59bb17b9499e3500c7424458796168a00c167aaea201497900bf589a4fc6ff40500b78b8d479eecda6⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨472,92741,0xc52f12e9c0dddb0000000000000000000000000000000000000c1c9b58a246cf18000000000000000000000000000000000000bbeba7c5d4b293b00cd1b9a71de81f2600c7bc11624f7e71100cb7f94556b9cbec00c7222985627921a00c9c77191e8c36d000c53564c1889558c00c7c7098c2c2dc5400c1fc3107937447400c536e3495afb3cd00bd95c4b2aa1922900bd4cf9b2a04903700b3f68f57f36a52f000000000000000000000000000000000000c537172f4494733000000000000000000000000000000000000c1d795d755824a6000000000000000000000000000000000000bd00aaece816df100cf3e6e393a4507c00c7c72d3de032d5800cdaeaf1ca903ce800c7295ef5a84a2ef00cbff5f9443c8eca00c53d6e11c9ab0a500c9feeac852daa4100c30517724def5b700c75d10d2ad1777100bda2ab9b8874d9d00bf75dd9c7fd7fad00b3e6e8ce511bf25⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨949,93128,0xcb8d371167dcdac00c521937d6c5724800cb0b67843d94de200c37924a3901484100c93b54dfe9fccf000c19025282f48ae900c73622e19ef086d00bf3fe366807346b00c39523b23736c4800b9cb1635e61379700bbad98eff83c94200b136204eb51e918⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨599,98526,0xbf053ba0c7487db00bf0d3126fae928800bf126b5703a264600bb4de028e08a88500bb7ec8190146c8800bb9aa5c99c4c92b00b3eafd2d7fe4d8f00b5edf2a45798c6300b740dbbf4c6d06600c7495f5078c019c00c1c653427f8076c00c5a2c114e9201f200c116b5c6c9eaef300c3d11f737c43e9f00bf15fb09c5963e900c1ad013d945d2e400bbac5492427eecf00bf054ad47d23d8900b76e1388976231d00b7282229484fa7700add77da85c4c820⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨331,99629,0xbb4f3e6d5e9f19100bb585236bef99a20000000000000000000b7c71f91c448a9900b90141d39465d370000000000000000000b18f63032c95e7000b3623eeea81308c00c3a9f08bb320a2200bf2034fedd1da8600c30c4a449f4449400bd5efe5f16119a800c1296c44dcaa20300bb5ea3846c577b300bf176353227c9a700b914ff3a83eae0b00bb6eee9deee4db000b3e42a2d87f651000b3963c5f076828400ab259bd78301dca⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨386,99795,0xb7bb0e16138c496000000000000000000000000000000000000b542fab73a77aca000000000000000000000000000000000000af5998b1610d06000c112a0ef5b84e5e00bb706e36137e6e100bf5a02b9ceccc9000b9c16f10e440d7000bd814856389ade500b7c3f150d9e0cb400bb6cce1aa18627100b563e0412fa6a1b00b7e0bfa14f232fd00b116cf26a86b38b00b100ffd6b48edf900a7537c450e9d048⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨461,100077,0xbd673fdf666c10700b7dceedd7f1233f00bbc2f01caaeacea00b721a30490ec64500b9f2808b90a3b1a00b5201ebe04f5b8e00b7cec6b8988445f00b1b23444980a89000b520a70f73ccca800ad218ce85257e7900ad2d59b0c13ec6400a3616e6271b9b08⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨331,101239,0xb14fb4019fdef0300b159e609979ff9400b160983b33cc0be00ad9f60e3f0e6a6b00addcc713d452baa00adffc316049db1088a71caa69893dbd100a923a35d741209b00a97d45414b941ea00b9d7115831b3f5c00b533c72550ca11d00b92372fcf543d1600b36fa70f7d780cc00b73b32c1b0c853c00b16528199a0eba900b51ab441fec499f00af0afb1fbab497000b14c4820cceba9e00a9b42054a9a0cb600a966289466be6df00a107a50d3f7103f⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨302,102182,0xadac66c71b9a55900adb80dd4ea4f5a80000000000000000000ab196df9284dd9600ab3e8f1e7889af20000000000000000000a3df73d7aeee9c200a5a61fa03dac95c00b72cd5b8d5840b600b1847df623458d400b571721c70250a600afcd18edeea7bbf00b38ed8cef601a1a00adc029e0a48dc4000b16c104cc9725e800ab573ec4af64d2000adce3b942ebbc2a00a7211d72eb40e3c00a5f34beff986fb6009d5c1f9d07f71f3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨361,102325,0xab19af5306fc631000000000000000000000000000000000000a78ece94fe5d4f8000000000000000000000000000000000000a1a3af448f8d7c300b3817cbfe77a2aa00adede746abbc1bb00b1d98f222ecf0e500ad25a0843c1269c00b100d0dbcafe81c00ab1f5fbf67cac4e00add92395039f58b00a7b7c8010878ff400ab2ee42f76a2d7f00a34f55bb95387d100a341c96b2a42901009999078738cdad1⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨434,102552,0xaff54e39a861a3b00ab3e132bb1f6c0e00af33038570c3bc300a978e8d4491ddaa00ad4b0b3e139772700a76d95220f7d13f00ab2bbd8a7bbd8c900a50cb17edabca8800a76d58dd0ac5c93009f6248b13954ffe009f7e3891ec202220095b32d35d6467b5⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨306,103617,0xa3aaf7b5f751d9f00a3b7e77616d1cf100a3c06686370bb8800a103a17137f751a00a129a02387e61d000a13f46471c6a582889965e5f80f7c09e009b694380a0dc523009bd6ef4e47f900100ad477dd230bea7700a79987b92bc999600ab8c052a323cc9100a5de157badc85a600a9a2b10cae5927700a3c630614ff518d00a76fa27aed07ba500a14d031ed57b4e200a3a951ab216ad60009d0d06f72de4d92009bd034a720a84b200934959336518c53⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨281,104418,0xa11207e53c0141800a1196f69d5fc2ab00000000000000000009d62edb8070ec87009d9116b9094def600000000000000000009730dc0e05a4893009908568bb8e9dc000a9a22e03fbb3cf300a502b86837b2bc100a7f6c2c622cb6a400a32caf4aed446d900a709ea3a1780bf600a11e968c75923cd00a3dc7ee904f6398009dafc5d6e14bcbb00a12a284236cc73b009968422ad524b25009946881515d0456008fb7d800b966319⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨339,104421,0x9d6af9f6c2c541a00000000000000000000000000000000000099fb14702753691000000000000000000000000000000000000950c7ebe60b74ba00a70cbc9424b19d800a14a43fc57ea15f00a543a75ac09dd67009f8117e87b1b5cc00a3588355ad83aeb009d723c2df3cc40100a137fbec04395c7009b17236fede0331009d8a3dd4100625c0095a77e334ee9cdb0095a8ab44a801caf008d05a22fba0d55d⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,104547,0xa35f39137b5fcf7009dabe83472076c800a1a62f24cfffc25009bf1c81cfee7111009fbf47344996c9e0099dae88758625aa009d8eaeb2cdf5b47009758a75069f48f20099e0beef047ce040091c7aeb7fd248720091fd97a1ca48a190089055908fa7184c⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,105216,0x971a878caa2813700972292e3359191c009727f12facd5b2900935b3e08a9878bd00938a3fbf97804b20093a4d2a7eaf3fbf008bd8198acf47ee0008df298866a1e52b008f3b1164c0941bf009fc6e0585f33579009b1463e3e8f11e8009f0f013f95496e400993e09418e4306c009d1b0c61aea1ede00972b7f4a34f035b0099ec6b6dd6308540093b585f3da8ee6200971d23b8fc8fc54008f64c8443bed692008f2514bdc3b7dd800858cc4b38fa9362⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,105449,0x936ea3d0943cc4600937812adb9a74de00000000000000000008fe19e06c2cd9f800910e10d1a9088f50000000000000000000899db943f89629e008b7159f5419151b009d1f5631d1c683b00975cdbb94b3ae4c009b565df99dbd0e70095920ef8028cd8800996817c915abef100937e88ce945b5a1009741c007849d607009121345c3130b84009394e7eadaea060008beaef2dfb6fba7008ba279825b452bd00830f407f785cd1f⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,104873,0x8fd5ed79f6afccb0000000000000000000000000000000000008d46a054d496c1e000000000000000000000000000000000000872a70a011ce433009962ca42590045b0093af06974531daa0097a8e4d5d8922870091f3ea85687cb140095c25e9f4fa3af0008fdf2657c7c190600939622e7cfceb1d008d6781c03ff41a3008ffc9b20833b4ba0089065f2f805e8dc008779343ce715d6e007b33d6b9186bf70⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,104817,0x95a8ae4ccfd0065009101b8cb5701d5b0093fb96f53ba7490008f29e393a25f05d00930a6beffed6653008d185619990e571008fd2405f92430910089878cfd6aae504008d07c426954e7920083784825a204b6e007fc45e0ed615a050073c47a7354aa96f⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,106191,0x89147ee8b9f8473008921750df4c45be008928cbcc99c968c00850f9c724ea56d1008552508061fac66008573275d1042ec10079f1282b9db418f007f204ec17d47a35007f8933342b40eef0091f0672ad7392e4008d2b999db1ddb7c009122f1457692b5c008b51e9c9faede2c008f25bb38602376d00892dcbf010705ba008bdd514d7e0c3df008587e669f951ab40087c87b8adca3eee007fc73632e6615f60077b6d7c75fc915500000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108249,0x85241cc8cc688e20085303fadaef9d8a00000000000000000008120e85b20b495c00816469f248ec8da000000000000000000075767acb650805d007b294b3885ca143008f1179a087c76a600894776ea4bc0904008d39f4777004e1f008768f88cd23ea0b008b35442872008cb0085385004f304c570087efb303667f3c200818e12ddb8e2ad80083f70185f7d1a3d007bd60fc46a330370000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,109607,0x8134c862760750c0000000000000000000000000000000000007d47734768fb9eb000000000000000000000000000000000000718226d7f048adb008b20f6808cdc4b200855831597c82406008947a3172963e8700837689aa31e25a800873e82258991aca00813ecccf74b70c00083f8ee8b8b3a32b007d879ca6a3f6884007ffc31ac79bf8e9007763686f6b175a60000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,110737,0x8728d8695432b6d0081600ac22ecfaf200854c606ba1788a9007f796d92138653c00833c27fa2d7a3a4007d36ebc8e818f50007fde130901dd22f00795215c2ae35963007ba19f38a47a5a7006dcda2b22a7713f0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 391171555629395462082607496438830849762213586981024731666539325

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
