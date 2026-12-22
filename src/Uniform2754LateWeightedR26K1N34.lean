import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N34

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,34,26⟩
def factors := Factors.ofNum 5280 9807 5956

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d53401118816ba600d53401118816ba60000000000000000000d73401118816ba600d73401118816ba60000000000000000000d93401118816ba600d93401118816ba600d1810155ea1c68f00d13401118816ba600d3810155ea1c68f00d33401118816ba600d5810155ea1c68f00d53401118816ba600d7810155ea1c68f00d73401118816ba600d9810155ea1c68f00d93401118816ba600db810155ea1c68f00d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨523,65538,0xd5c1e789ae242e9000000000000000000000000000000000000d72461bbfb6b770000000000000000000000000000000000000d7514e0c1b5637300d905c541f088ddb00d3fce44cdc0ca2300d95d64dee077b4c00d553bfb40a40a2600d9d1a804b77f1ee00d5c2693f8b5a51c00db351ce6bfe457500d726049391094b100db911be550968f000d75d6e0d476fc7500db9f160ac66a4fd00cfe57a0ea5f4c15000000000000000000000000000000000000d90b14b8f9d97ec000000000000000000000000000000000000d95af7f87dd48e8000000000000000000000000000000000000d98f9a4807bc36500d755e52046e30ed00d72e45d547d944d00d7c84cd0be70b4000d79381bc5b92f4200d92feece115ec1b00d90b625d11aeb2700d992f406ad1f2d200d95ced6283b958100db03a17850d35c300d99e1e386eff70900d9f4174b67e1eb300d1e8e08460b5ada⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨778,65538,0xd97158be76e633f00d9318609a0549ce00d9904471077d23900d9483a228bae9ac00d99f7ae290bb2b900d94a48c6d1e7ae100d98cbf3d48a61e700d923a62169835c800d92718b3adf58c900d71ca4425927d2900d33a58325ab2f6900cdf42b0db08b703⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨452,69717,0xd78e8b1b605290300d794631a069b5ea00d79839a0d25740700d5c16132c27695d00d5ea9ee3347fc3200d7010f41e5618fe00cf407b98194883c00d1e4ee584f3f88a00d34a940edf6b5ef00dd4ad68c09208b300d920a59980c168c00dd2dc3093a2f73e00d902ca8fff310c200dbfba6c682f029d00d79ad70457d286600db748fa974069e200d70883e878a67d700d98adb7bd0df80c00d380810f50c41d100d3028047d53016b00c9264c5a413f01200d78f6fe85d2a15800d79547e70372e3e00d7991e6dcf2ec5c00d5c2b1abffe4dcb00d5ebef5c71ee09f00d701b77e8418b3400cf460e9b9f96a5b00d1e7b7da126699800d34bf8cfc0fee7800dbb9e41221acd3300d921368e249f6f700db9465b7648298600d90350c6a5786f600db5546b8eee454b00d79bbbd154aa0bb00d9f75fb2968c27200d7092c25175da0d00d90bd88b9581c9f00d381e5d03257a5a00d147184a6ee3ae700c92de323adf922c⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨585,77514,0xd565ad5d18dd92d00d56b6666a3529fc0000000000000000000d35b4a811d3a4ec00d37b0f582d3f4340000000000000000000cbc644a3cd3ec4800cf22cfde495ad7200db90c534f26d42800d750a4d6e276c4e00db46c0f3281605f00d70c318984e4ab600d9e2e0a3df6227900d56f590c494ee2c00d932d7efb330b7000d38ff99d838f60c00d7117f230c017df00cfb3ef3f99beabc00cd9540cf50d0f0100c5487d3e93af9490000000000000000000d56761a74d8244500d56d1d5617748e50000000000000000000d35d4ec3fa09fe400d37d2117df0728b0000000000000000000cbcfea3942a02ee00cf25a7267fb1e2c00db0d98b7d1dc76f00d7520d8629c488800d9b97da1343df7f00d70d5c5ea44a2ef00d94752cccc900f100d57111c9250015100d7a22983726fa0c00d39213ec406e33a00d5768484574910400cfb709c8202e4e300cd1655749054a2f00c534cb630ece716⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨607,82982,0xd30f5a6c49c9420000000000000000000000000000000000000cfe1de32677dcde000000000000000000000000000000000000c96c4f76dceafab00d97015cc65778fe00d52d527e7a7aad800d9173d421a86b0c00d3bcc73cdb85aaa00d77a65ade21510400d3134eb6040d89b00d5b0b362b95e3a700d1052c10075bb4600d349b4442784fdf00cb938b820bafe0500c9c7b8acf6c9ad100c120ca3b0c2fdd0000000000000000000000000000000000000d311566779eb977000000000000000000000000000000000000cfe5cd300af4bf6000000000000000000000000000000000000c97098088287cd700d7f1929f042617d00d52f506feebfdaa00d77b542304cb5c300d3bfd2a7e51e34c00d701f97c3642f4a00d3154ea78d3d41100d528d518838d47c00d10735881b5fa4800d1c7a837feded4800cb96a028b96744100c93ccab1bdb13a800c11859347c31dc3⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨680,87235,0xd5801753e68183b00d1caae3cea3f04000d51561e433d9d1f00d13ee4ddbaaa46e00d35f4786f18e70900cf696b616667ccb00d16e441590e515e00cd283375c04b6d300cdd872af738020c00c71c3eee294180500c52ac26f33c1d5600bb94dc92cbe2db9⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨566,91170,0xcb831b432c8a07b00cb8fe54cd32004000cb984b982b5807f00c7c1fe1df216c1900c90ae188557010200c922bf0d4f5d32142bf6bb71de2c973500c1ed5a17ce5b8a300c34eaa90a702db300d38000a5823792000cf2ed3caf92e79d00d3064075040095e00cd8dea35b5d5cc900d13425732550df100cb9e049355b5c4d00cf1fb28adec326d00c931e3ef175fd7200cb2df4b016f029100c384845eb00208600c1674883254b8fe00b900b1e4f09e16e00cb866b6e1d475e800cb933577c3dd5ad00cb9b9bc31c155ec00c7c7d9efbead15000c90dcf713bbb39d00c925acf635a85bc42bf8888fa6b727a000c1f6e4432bc1eb100c3536fa655b60b900d372640ef30817300cf30ebe49e622bb00d1fd3ec707ffda900cd90c0e98d011ee00d12ce7f2839278800cba154be46731ba00cf1c4af1c83a0c400c934d1d7fdab00d00cb3402bd9402c2300c38949745eb538d00c168feab806b3b800b9078ad25a7509e⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨612,94323,0xc7aaa7e831374e100c7b87c942e437f40000000000000000000c3f88716bfb98fc00c52a3dfc0db36930000000000000000000bd1008cdf829b6c00bf36641540a050d00cfca4637e4a984e00cb645f55c60db1a00cf2e4d474a282a000c9c364ac8f0a31100cd56478d60c216c00c7c21fa57675e1500cb39a87d20f765800c548f40c1ac4d9f00c7682a4339c0d4100bfc82b42e71320600bdb0aeb00336b8500b52f7a93b2aa4780000000000000000000c7b240e64840be700c7c0292f685bb720000000000000000000c5028cb0624372900c530c33ff166f5e0000000000000000000bd2a4ba0398293300bf4266b2eb3283700cfbb18bf6417b1200cb69989c8095d8c00cf2648172ae99b600c9ca54050d3aaeb00cd4eeb0e24c561100c7c9d99d8e7fed500cb35d6215e7405600c54f9f767ea020100c76a562e9b4994d00bfd5141008d847700bdb24236fc4aae400b53c7145aaef0d9⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨656,95899,0xc3dc66f012d8c84000000000000000000000000000000000000c1339a9924cde15000000000000000000000000000000000000b9b10e701b5c1d600cd00fe7d55fc1b300c78cee77a44682900cb4df9de53c44a300c5ef79fcdc26c3400c975a07caaaef4000c3e89e41186870900c7563fe62e0689100c161728afcbfb7800c393cb484690ab900bbb6e916457890d00b9e4557b2d82e7b00b1255c8949d53cb000000000000000000000000000000000000c3f36b29375f1c1000000000000000000000000000000000000c1478683ef7a5b1000000000000000000000000000000000000bb012b56f85ea5c00cfb427e7c685b4500c79cef715b6c97c00cf1b6714051d04f00c7022e8a4e3a17300cd3d0c9b49e64dc00c3ffc8e97b337fe00cb226c6116f653b00c175db7c70e3c0e00c756a5f3e8c12b500bbe0c347aba6a2500bd9afdf97272a1000b15fb7cedf99d78⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1541,96589,0xcbdd12289ec8c5800c3cf3f9aafc392700cb33b5cd314956800c3202c9182c98a300c954d52b72daff200c11b61823ff839700c7321e5c9f2c84700bd8ea8435a57cf700c35536e3396499600b7a94efb1907c2b00b9899f3cbfa04f300ad5803421907ee4⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨902,116531,0xbf0b43a2b12d20100bf160103c4682bf00bf1d0eba742d99700b9f297cb0ab5f0c00bb2822167d6d1e900bb42d1ef6d9be2842b193b19014f35fb00b3e24aabf2b424500b54600c8cb04b6300c92a6afd972464300c366a3e6283625b00c73ee440412688d00c16e684600b587200c521006ab6967c200bf21dcf2ed1cc0a00c1a55fad9dc1be500bb53c12e3f83f6c00bd71087ad544e5e00b579efb733b25d200b3a20b63ec6857700a9a201e5546934a⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨299,113915,0xbb13114961e77ab00bb1d5857d12c0410000000000000000000b713cfe0b06337800b7470ab544367ef0000000000000000000af0b9f01690f5fc00b126918c3dd627e00c51f6a934d184d600bf557af37a544f700c33a177ef62040100bd655fd977c06c600c1254857a752cd600bb2486e8b34a86700bdc15cafcdf6c2600b769445527c9d7e00b9bb77816c36e1500b1b3c4e523e673d00afb840fea28ca1d00a5c8560ddf89e05⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨326,112282,0xb72a3f479eb9f58000000000000000000000000000000000000b34bfbaf183c5d9000000000000000000000000000000000000ab9163c07059ee700c1206c506cd3ed000bb565eb11d6f8da00bf40530f6be7d1c00b96cf806dba870900bd31f31ff48205000b732a9dd519d3d400b9e20f444089ea700b37ecb83496c83b00b5ec9bfa6f93b8600ad974c7e6f5e80c00abde5631508ed2f00a1a9bdc7d72564d⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨353,111503,0xbd2d81a51cd947400b7643046a7497c800bb50f3adf9d5a2400b57e0ae4901b1a300b9430bc19dfb40e00b3410bc7e12ce4b00b5f6f18587ac9c300af7bee3bd25884100b1e3d9f880607dd00a92c51c22d0646a00a7c72536ceeb605009d4824dd3ef5318⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨314,112188,0xaf2da7d44c79ba000af390421801c59e00af407a385b9323e00ab1a2ec02a15c0100ab4fe83c2382a2600ab6e84c859d7fec42a177e900008a01400a500dcd7eb738b700a55dd422dd5b45c00b9403a17ff2a5d200b3762b6443927a000b76262df04a5fb700b18c2e88921ca8800b54ce7e9bb8027900af458f8d1a7ad5200b1f0d20cbaa60ef00ab81f193254ca0a00adabbfdcb0c991900a596b9805d8b5f400a39baed2324019d0099ae9cec71168fe⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨266,113068,0xab3b3e218ccb05100ab468d692f0bf280000000000000000000a73580ef7f4f6a800a76ff6f55b4144c00000000000000000009f1852db33b74da00a13e3030a20b7dd00b54e356067c1ad900af824b8cb1119a500b36f7bf5a469f0400ad96cb9452f113700b158e0c0aac73fa00ab4e72a6ea38c7100af06d0147a4a33a00a79707e7d2a590200a9f9006fccbf02d00a1d780218fecc83009fed495c59277910095f57517437a8ef⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨289,113186,0xa7563c231cbec9e000000000000000000000000000000000000a3736359d388a3e0000000000000000000000000000000000009bb249f3e8ec2db00b15d8d4ab1d7c9900ab914920f0420ad00af80b5cf8bdf97900a9a7b771030e9be00ad6b70ab7558f8500a75fb1b8213bbf900ab196c06f8814ea00a3ad1b069cc610900a718390bcf5ecaf009dbc6de3337e345009d1372d22060ef60091da5ad84ba057e⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,113232,0xad72869d34bb00e00a7a65b937c0e9d100ab97808e3a91d5000a5bd9d0abaa67ef00a97ff1f2840eee200a36fabfd235023e00a724ea46fbda285009fa953a2cef125d00a313c3779373f520099490d680b941860097f9e9a9d52034d008d5c630782f65e9⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,113949,0x9f5ce7035c78d62009f695bac58b1ba2009f71ab9feaa1d5d009b484c5314de674009b824ec5ed416d8009ba31a09e43d3580091d4a38f6ba2481009532bf17e66591c009591bb93952eee100a98664ec68eadd200a3bbd6bc0a54b9d00a7a944644c9232000a1ce6bc3571520300a5898d971bd1c93009f772cd21df23bf00a32141fdd804e3c009bb7b60e08fbb5c009dee7d57b08eb740095cdfa31b4dadbe0093be65289a400860089e78747db939ed⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,114356,0x9b642aa09c5609d009b70cac86a982e90000000000000000000975ab150a4a08f800979b427c395484d00000000000000000008decaa10fa577400091569e9d5e9637f00a589da5a18e6770009fbe62d82553a4600a3ab9e7ad333563009dd0107dcaaf8fb00a18c93630872af6009b797c4536954e8009f2a690fac4be060097c5b18939f84b2009b1a7660f2dc6070091fc8f82c4216d1008f4d9d842c518c4007fd55d14d7a92d5⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,114137,0x976fa4e940a309600000000000000000000000000000000000093810e806af156f00000000000000000000000000000000000089ffdb2e70302bb00a18672b6cf53de7009bba5765f6116ba009fa920f82b61ff60099cdcc848fd451f009d8cc491b03abc8009779feabc4137ef009b2dee25869d0240093c0c40d2e1c555009720f136d21a8c9008d9550416cf399c00857d7a44cf8c752007791507cb4a3cbe⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,114129,0x9d840f13c0ae1430097b7a1d988de177009ba5d026cd075d10095c992173178c85009986706c5fe59980093707ad84feb128009720081f1daef19008f8e5d1a03f62300091ebaee78bf6eda00872a5804b0b394e007b949e046a5d3e900000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,115540,0x8f28bfe76733532008f39c957c495cfc008f436ecdc0019040089a4d53554bde0c008b1647c7cd08897008b37b0ebc0915e1007d70a565a1c2d310081c2cc7cea28ea100833490d56e09a2f00997a9709829f4810093aaa47af4ec8d9009793f499c7a7d420091b1599f85ea0ee009566e0a21cf7f9f008f4a0171ba577ae0091e512bf7e63018008b4ccc620b49125008d393c467848537008365bbb19f0f12f0000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,117750,0x8b04dbb0b8d74f1008b1311e7e9595c90000000000000000000855f1cbe38f95250085dd730fa50f8fe00000000000000000007915ae0b2bf7e71007dd0d980aa9830c00955de71961aa9c0008f87150e77dbd5000936d93f8a660da5008d83e4281ca3c8100913c2fc2710cdd5008b1c7bbab6b652d008da3fae4b6a1e9c008715a08903e9fac00892950e28634610007f70e21e85978b70000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,119414,0x85ceb0018c2dd1b0000000000000000000000000000000000008156b69c2954489000000000000000000000000000000000000751e55b5179b6be0091360328fee5bed008b585f9ddb22021008f3f4b7f77f61cf0089505d8ea79a8c8008d0fdaf1352727d0085e34280e5580d300896661ff3a7c1cf0081c4c6c999e103d00850d48c1dac4fb8007b15dbc83dedb1f0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,120636,0x8d0af63d761a79300872738e2c598601008b0fd6713b0353700851c9e0018f1d6e0087c713a80dd963900818e38007b66303008522d8adb37efdb007d48caf119d6ba1007f9d2198e08df7d0071564e82243f5a00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 1905289545309550069767632448631282893148246277650072720821382879

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N34
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
