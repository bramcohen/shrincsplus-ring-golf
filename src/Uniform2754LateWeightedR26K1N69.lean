import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K1N69

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,69,26⟩
def factors := Factors.ofNum 4259 5102 4413

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d34078fafb9968f00d34078fafb9968f0000000000000000000d54078fafb9968f00d54078fafb9968f0000000000000000000d74078fafb9968f00d74078fafb9968f00cf909739ba7fc3200cf4078fafb9968f00d1909739ba7fc3200d14078fafb9968f00d3909739ba7fc3200d34078fafb9968f00d5909739ba7fc3200d54078fafb9968f00d7909739ba7fc3200d74078fafb9968f00d9909739ba7fc3200d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨44,65538,0xd5d60ee21d967d5000000000000000000000000000000000000d7327067d48567c000000000000000000000000000000000000d766a54e6ef15bf00d9114e8876398ea00d509964359a486a00d96ccfd82ad38c300d562a71e141761c00d9e67d5e8f59c2700d5d69097facca0700db439dbf33367a400d734133f6a233be00dba704f69153e9700d772c54f9b0aec100dbc6e2d359948f300d315e59fd305191000000000000000000000000000000000000d71fd66ba05714e000000000000000000000000000000000000d7770c5fc2ef19e000000000000000000000000000000000000d7b5ba12af0ff5500d57369fb895470d00d5457429b281e6f00d5efb8ec3b0e17e00d5b27ecda28945b00d74a641dc04158900d7202734544c7c600d7b6f9162c2e58a00d77916160b6c11700d91d06ff39d39f700d7c4d47024de4cc00d91f35657b4030f00d3296bd39664e25⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨133,65538,0xd79ee59b55588ee00d7563ba340572ef00d7c3fdb11df23f200d771f7a036cbe5300d7d9f12cdd23e0a00d7791530eb21b5f00d7ce902cb66bac900d7575219536218100d76fcdffe0b7b7c00d5857d59fce726600d3a3122d10f8d7100cfce0e7612fdef5⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨418,68804,0xd5fb40e1d1084ed00d700f66c5eb552200d703274b611d47e00d539e625788791800d5522c3fdc9446000d56000f5eb54cd000cfa926b0719aa7000d1b2b86286afae400d315a50f729807100db8b7ec59db524300d75a7b6a38ebfcf00db6f02b50a5850900d73cd4d94fd533500db3d81b8a8dddc000d704a56985a2c7300d9e9fa1f47e7da600d568c7c4daac60800d922cdde4d1681e00d33a8a1a9c1122b00d3bbd8e1b30e39f00c9d62562eda08a700d5f7a2d2cec7f4800d5fe4ec9bb2a49f00d7015843dffd1ac00d537213c484585f00d54f6756ac523a600d55d3c0cbb12c1700cf9bf2ef066e3f000d1ac1e81d1197a400d312581f17cced100d91291ed1c3af8e00d758399d136586f00d7ff0d3c792147900d73abd2dacf14ca00d7bb47038b2288900d702d66204829a000d75740f2471f0a800d56602dbaa6a55000d597990cf0b9d9c00d3373d2a414608b00d11f71e636628b100c9b7bd78e9461e6⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨639,75836,0xd502aabc7b7d08600d5063c5c7dd56970000000000000000000d316f84c62340a800d32ba61c5e690ff0000000000000000000cd3a21809a28cb400cf262fa2e0946fc00db086ce49ec85ba00d5bfaf6b9cf016100d9baf19904b821f00d56f9d69f1c03c200d95489bad65b74400d508b1f579c4e2700d7cbb1b4d780d5e00d339373e4ed833a00d5c7f15e79758dc00cf932d9c2e7396200cf3aad5dd1d2c0400c71d65cee0f60460000000000000000000d3fcdf8b9ad708f00d501fc0b3fcb3ca0000000000000000000d310e698669f0df00d32577fdab4a5ae0000000000000000000cd205c41fbbe2c600cf1848c22678baf00d771959ccfd000200d5b98259d092cb200d736b187d1edf7400d56a4bff027781a00d5df0d65a7f4ad200d5046dfe7a74a0000d544ad33348a49e00d332f7175572f5e00d342caf989cd1a800cf84a77424f826d00cbadb2e974e999300c5c61e546f46374⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨496,80966,0xd1ba3568fd6cc59000000000000000000000000000000000000cfb1ad5cd6ba296000000000000000000000000000000000000cb0b8931505ae0600d90fd8039f5264200d3c1530e67b477900d7a90bc002b79bc00d356e694bd1ee2e00d72c6de1c1b237c00d1bfb39bcd89eb200d56d13368ab5f5200cfceb73b1287a3000d3362ca21c60de800cbc3daab32e400c00cb8515d5985895c00c3271dfa62b962f000000000000000000000000000000000000d1acd4a4a2b7976000000000000000000000000000000000000cf9f98f0084fd58000000000000000000000000000000000000c9d4a7bd80e1aaa00d57da740dfbfea300d3b6bb2b771d50600d52bacb91f8c19200d34e1a7ddae06c500d3a903af2d7124000d1b23fa7254076500d3039a318dc3ad100cfbc3f5ca3201d200cfbb3d594ab965600cb9f11e2d827ccb00c90c5cbeb7d3b7a00c1cee9a6156415d⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨408,85165,0xd349dc0850d0b0800d16d7e608a9ceda00d1eb57f82a4bbf300d10601bedfe918400d145715443761e800cf381271acd991200cf6b62b6e38697800cd175b6ee583f7a00cd0d89bcfcc9b8500c779c0e7662a39f00c53c2245dd907c500bd9b397b1e49d27⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨279,88923,0xcb7a7433c01ea5c00cb857f35c47029900cb8cbfe86f04ffa00c7fd245e99e962e00c92612e954dada100c93c9501517897188c1418245be3ac6500c36c5835693692000c3e147e57bcca4900d350026d906e4a900cf0b961d8e2fd8a00d1d8c5e847e0a0100cd6bbefeaa2351400d122929e572d10300cb91b0dd21e7bd500cf2400a7a6eb65f00c94add6c563e22700cb6d3d84c7702dd00c5146c64ab97bb400c366e8b6aaee11a00bb3753e6548a40100cb7b63dcddcc0e000cb866edee21d91d00cb8daf918cb267e00c7feeb78d620f9000c926f67672f6a5100c93d788e6f9462088c14727353d35f1700c36e38cf0acb2ee00c3e3287f1d6141600d1ac10b4dd7ed4f00cf0c26a40cb3e4e00d12ef05e53c76cd00cd6c85e0ab73c6700cf763d0540fc52400cb92a0863f9525700cd7bbcddd64513100c94bc0f97459ed700c9e4fbd9738d57600c5155cb17c6209b00c1d84dd9708ab9e00bb3a548590dc108⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨386,91634,0xc7db6b900911ec600c7e862797874f000000000000000000000c54c7a937ce51ef00c57b3d3ff11720f0000000000000000000bf19a636dff171d00c102fd067b0a4a600cfbf9ab94b00b7300cb602746021f69500cf31c260efe014200c9d0690607bac7200cd6d4e28a5c09c200c7f166f8cadf6bc00cb6c0482dd1162e00c59a5c06ef8661100c7ea70672840ee600c1674c37d1c8b3e00c10420f5d16856800b7b13b02b768e030000000000000000000c7dd6019878f4ff00c7ea5c8dc03b5200000000000000000000c54dbe6539f945e00c57c934fdc57d4c0000000000000000000bf15ab0d7996c7200c1033efc613a9d900cf1db8bcb36862c00cb61a1b2ac7152b00cd88b31715d36c700c9d253401c4aade00cbd72e2ceae6aec00c7f364d3aeb378300c9d9046e13d9d0900c59bbdaa62335b800c7424f0b8433e2c00c167bb7a309c93800bf58f5766517f1b00b78bc6bc2370794⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨471,92741,0xc52f21f073408eb000000000000000000000000000000000000c1c9d522c5f1c3c000000000000000000000000000000000000bbec2f9196bb6dc00cd1ba4df5d5221400c7bc22502d132b800cb7fa38e7852d2b00c722358f36cd28300c9c785ee51aa1df00c53573e3e6b1a9700c7c721c5f8346c000c1fc5185de98dec00c536fa497094a2100bd95f60499842fc00bd4d5b47778914300b3f784a1674553b000000000000000000000000000000000000c537283638ac165000000000000000000000000000000000000c1d7b8c359a18c9000000000000000000000000000000000000bd00d602193f78d00cf3e79ee8b57e7200c7c740e48ac81b500cdaec03447397e500c7296cc7256cfbd00cbff7670c5d172000c53d7f34de42e4300c9ff05fbb7df5c100c305295c56bf5fb00c75d2aa5d557e2e00bda2dd8d1a79ccd00bf764b2d0e46f9900b3e79898ab4df67⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨948,93126,0xcb8d52c5c58bae700c521abd5c61fae600cb0b7bc5560a7d500c3794717de3bf9400c93b7022811769a00c19050375789c6e00c73643b79f73a6000bf4011485165f3700c39563fd2f8fd1b00b9cb96fb4e3a5e600bbae7645a08550a00b136d0bcddaa8f7⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨598,98521,0xbf056daae71f70d00bf0d640c5c420d300bf129ecc653c9aa00bb4e3f8a94e9eaa00bb7f2e7e76ecf6100bb9b102e444d2c400b3ec13f1872c3a900b5eedd06504029c00b74165a9ab3b70600c7498100eba253d00c1c68d82a1ec49f00c5a2f3df724b0de00c116df6d6e62c4300c3d1650550bbf8d00bf162ee1428f36100c1ad55310c8905700bbacc180332f35200bf0598753d9aeec00b76eaa21e6b90b800b728f97ace1ed4000add91cff55f1c6d⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨329,99619,0xbb4fae6c66c8b7600bb58c3b1a79c24d0000000000000000000b7c7f825aee86a600b901b447477bfc50000000000000000000b190f961a8d8bc200b3634c38c9a6f8200c3aa415123b093f00bf2076a2280cc9900c30c8611158823700bd5f5b4645cbae500c129bcb6bce872700bb5f1605cfbb1bb00bf17c27eb2b891900b91575b84c819bf00bb6f9b4976d4bf200b3e564f10f0a9bd00b398173125a5bfa00ab27821f20bc5e3⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨382,99779,0xb7bc0dd6b91287b000000000000000000000000000000000000b543f7b079229ef000000000000000000000000000000000000af5bd19e38a758300c113023d37b5cb700bb71069b7842aa700bf5a8fc6201c08500b9c2436691934c700bd820276dc4983400b7c4f36c1bfe3b000bb6da654eceed7a00b564e72979c734300b7e2419f5c1200c00b118240e994d8c900b1032d684a76fce00a7578af2e4ba812⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨453,100050,0xbd682c535dac56600b7de588230f69ac00bbc441afc49d8a300b7229baf340d5ea00b9f43791d11daaf00b521492cfa654cc00b7d0bcd665bf02d00b1b48a541b14dae00b5225e6f12fab8200ad247d5c4db8a6100ad3232e913a6fab00a3696f2ce51b4b3⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨320,101189,0xb15262e59a0f50e00b15c9f7d070e56200b163589e310518600ada4390c36af21c00ade1f3cde3d7e6100af028fffea8fe5c88a724af11b32174200a9295530dfc93e600a983e002126363500b9d9604baa0135400b53581df5f0a47c00b92512c5d1551f500b371ff08fc16f8300b73d46fea1dcfab00b167ed36438f0ed00b51d09b662367a100af0db8de8cd2b5200b150487d9f8eaef00a9bb49a319ebb3f00a9717324c62c6ba00a11280a309285cf⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨294,102090,0xadb1d4e474aa90000adbd8fdbfb28df60000000000000000000ab1e78ec95c325200ab43e7fd30675f70000000000000000000a3f02d662c1281800a5b25717a93d32200b72f29ab05fc98700b187f293920292500b574bb7c97bc2b000afd1cc44ca727fb00b3931268afae6a300adc5b9a60685ba900b170dbefffa510100ab5ccaa1f4aa56b00add69c2cd08444100a72845fdee0035c00a703b3a7bb481ae009d6dda5d74ad570⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨352,102185,0xab1eca5f7204378000000000000000000000000000000000000a7987a4fb477a43000000000000000000000000000000000000a1b5dc3074ab50f00b385ec9a7392f0100adf459d5abfbf3900b1dfce34d2a82ab00ad2a02ba68d250400b104d07bac748bf00ab2489b3ad4ddc300ade2278954154fa00a7c1ed59a84f31c00ab36956addfdbf600a35b62999d4c71a00a352f2d994690f80099b1e44290ace40⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102363,0xaffd55ed2f7143600ab43cb3afb3350200af389cf7e56b54000a9809e1d0089ddc00ad521b994cb1c4400a7767f2623a6ef500ab338183e0e85e100a5151afb6f10a8400a779deff2ab67ae009f73865300cd23e009f9599a4e7ec6d60095b04f7b10c1f88⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,103043,0xa3bc695fedf2df000a3c91939491372c00a3d190acc9364db00a1161cad114d89300a13be7eb7244cd800a1514588ef03aa900997fe73d448cc30009b96025c507af95009d00a0be444789500ad49415790d7a0000a7a184bc73acff000ab908b47c6eaaea00a5ea6fc9076a23d00a9aaefc2d42a0b700a3d72c076c69f2500a77ab93f1c969ea00a15eb2ec0f774fe00a3be61f9d2b66df009d22a3630d7fb58009bd151c1886b74300934812a421df4cd⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103289,0xa11234430b1949500a119a12de6b7a3900000000000000000009d655a11ed0e062009d9450dd76cb350000000000000000000095eb41590575e670097fe71b769b878300a99162b7ae9f85e00a3fba6124826e9f00a7e7098407f625400a329bbdd076aacf00a70423e80b7e67400a11eb757996ba8200a3d6510e633c968009db30a407d6ed1c00a126f5350aa3b230099624e0bd2adad80097b2ff5a7a9c2d3008b6b6f4bc85659c⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,103142,0x9d49cf515b2f88b00000000000000000000000000000000000099bd92c3b64b3340000000000000000000000000000000000009313c802ad10aa300a5d77a509e5b40500a129fa7e328021400a51e7ea306f1ace009f5e49933e3fff500a3328302f156b67009d50db1e826826300a11463dfd40a0580099f0f451ce09f0f009d4e47b5790cabe00953a038fd95d5ce00910285050152cca00850d62f3ff1e790⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,103598,0xa312fe39bd250b4009d5aee92a5c80c800a14b71067c867a8009b935b6c957c058009f5ba5b50272d9c00997823605aba1fe009d2a56b8fa358fb0095f3d00f073024b00993823cf6e277e1008f452fb066bb61e0087f326fe8a69f3d00000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,105643,0x9557c8d3dcc31be0095692ce9ab40bec00957305b2a5c2f1d00912c3732287cb490091815cb3b214fd50091ab4805d86e155008591d051fd51c6d0089eb5b9c93256bd008b5053f186b2b2f009f345990d906758009981d92b901b0ab009d69cfdfb5c8a040097b1e7c5563ee15009b689ef5c639024009579bb4f4560bad009919017ba6d61e90091c5c38decbb7bd0093cd3851416afb0008b85eb4362edc060000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,108395,0x914d370fecba6ec00915cc9f4de008d400000000000000000008d1cd8f893f69e2008d6f218dd9b90d40000000000000000000812ea9c45bd48920085faac415ed3b34009b403130c0f214800958c53c4e544ef200996d3a965541dc20093afda6ceb0a0b200975f76271bbb6210091671fecb92a80200950b17e587d6452008da1da800f352b1008fdb267852dc5fd00879212817a4d7590000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110306,0x8d43e9b87f2f215000000000000000000000000000000000000892f02002bd295e0000000000000000000000000000000000007d3818c70cb9ed300973a2dac4df58f0009181fafafcdd6f7009560282878c805a008f9cf179a5798dc00934cc2f7ddd6f6a008d5006f08652746008ff4b8d3b6b6fd4008979a8c2ea79218008bca8cd1671de5500832edb9ee990c860000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111587,0x9329e4c1ba7e14b008d6c2705799d660009149a00a93affec008b7ff126cdc0013008f31801fdb40fe300892fa538f6a0e98008bbae1c23359c9900852fa4776001fe600876e3cf43bbee1a0079751ac368eaa550000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 120664735826928734704236670210042815744481222653355541104112195477

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K1N69
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
