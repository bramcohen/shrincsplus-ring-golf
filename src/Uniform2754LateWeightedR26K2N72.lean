import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N72

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,72,26⟩
def factors := Factors.ofNum 4253 5065 4402

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d33e2603b32053600d33e2603b3205360000000000000000000d53e2603b32053600d53e2603b3205360000000000000000000d73e2603b32053600d73e2603b32053600cf8daf849fe868300cf3e2603b32053600d18daf849fe868300d13e2603b32053600d38daf849fe868300d33e2603b32053600d58daf849fe868300d53e2603b32053600d78daf849fe868300d73e2603b32053600d98daf849fe868300d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨41,65538,0xd5d7e0a7adc8e4a000000000000000000000000000000000000d733ba63c78fb78000000000000000000000000000000000000d768ac62a37ecb100d91255b0869524e00d50a95306c6ca5900d96e30af85f3a2700d563fd46d21e2de00d9e85d5d46c9ab300d5d8625d8aff07c00db44f13d18d3a2c00d7355d3b5d2d8b900dba918dbdac8bf800d774cc63cf985b400dbcae9c49fedafc00d325ba3823d9399000000000000000000000000000000000000d71ea73be123d03000000000000000000000000000000000000d775a06b03483ff000000000000000000000000000000000000d7b4aa57b318d3500d5721b81cd3af5900d544134bf19feae00d5edfc95e30f8bb00d5b0aa12a0715de00d749427d725358d00d71ef76e9ad171200d7b594177ece2af00d777a658b93b3a800d91c5c98b360a6d00d7c3a8ab26312fa00d91fd78cea4ede500d338bc8b19291e1⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨126,65538,0xd79ed98bf65419c00d7561bf7b92c1b100d7c42f9f5645b1900d77211ef76c1c6300d7daa22d5c3cd4800d779aba1da58e3900d7d03d801b0488f00d758e1221ca0d9500d773791dd66e65c00d58c7d23d60d42800d3bc5568c08a96b00cff4839718b8f4b⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨416,68715,0xd700c0ca83456ff00d704181aae00af300d70649d9745d43c00d5407bee64e8d4d00d558de3f4dec51900d566c308a7afc8c00cfc6be1067f157000d1c58203f55670b00d3201f34bf4c70200db8deec85cf170500d75cc5ac4802d6700db71e719b56223d00d73f8b6b28da04300db40e21dc98b1de00d707c8900c0fa0a00d9f18b718374c1600d56f940b01e0af900d92a5876a716a4f00d345adfa68c496900d3e06af8c13a3dc00cb00baa5177c31a00d5fda66c677b69c00d7022a865e78f4100d7045c4524d588b00d53d84b277b4e3200d555e70360b85fe00d563cbccba7bd7200cfb871daea9388600d1be5be936a789400d31c8c275ff4fc700d9123c09f66b18400d75a5ff45ac6c0400d7ff46a68201a6400d73d51c0077746800d7bca80616f59b300d705dafbbc87e5900d759eb692b2ddcd00d56c9ccf14acbdf00d59ee231d3b966800d3421aed096d22d00d134b3ffcc8aebd00c9df852a5eddd8e⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨647,75675,0xd509203a877bd7200d50cbb5c8df2ee70000000000000000000d320a51ac66d61900d3359fe6f7080190000000000000000000cd52a625fb47cce00cf36997d693fc4700db0cacd2a6c536500d5c73c79705482700d9c33c629dee2f400d576e779e05ae6200d95c39473db1f1a00d50f3772aba160600d7d8b74aa61341200d34362675f26a9d00d5d96df4d6e4cb400cfa695b2ca3767d00cf57807f9c4905000c73a60f9a9e89ee0000000000000000000d5048f24f84a19b00d5082492014551e0000000000000000000d31a0b2ce74594a00d32ee789f7fb27e0000000000000000000cd362f48a0b08ce00cf274434b6cdebe00d774bed1778e72600d5c09db0add999b00d73a26b0c0d7c9400d571304d07683af00d5e63000d25899800d50a9cc4c21211f00d54b56896cf99d500d33c96ba68382af00d34c90a976d865900cf9693eb3b66ebb00cbd1554de59458a00c5f144480261003⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨499,80774,0xd1ca869f4dce75c000000000000000000000000000000000000cfc5bfd12160535000000000000000000000000000000000000cb2290de70cc37300d91747516fcbf3100d3ce0b7a5f2f0f900d7b5ec60170478800d361ba35858bc9400d736c40a7591fd100d1d022a5f39d21600d57bc8c8827504400cfe37ef5b159c9f00d345ee89a9b066800cbe1e1e7628a6aa00cbacb59b938d79200c349ecfbc74dd7d000000000000000000000000000000000000d1bbe4862f8ca3d000000000000000000000000000000000000cfb1d1d8a923609000000000000000000000000000000000000c9fae5291ef422e00d5852e3fc0fad3800d3c28e5bcf0c7af00d53272591eb7dca00d358277d077d07c00d3b4558d7a846ee00d1c16bdd43592e800d30c02dea9e496000cfcf252ab0a025c00cfce207f570842000cbb8d6c9f9a1eaf00c9255fcd91cf05400c300b02251793c4⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨399,84964,0xd354170b5cbeb3300d17b344faf7052000d1fc12d3fdbee7100d110acb061ff54300d151f4c1759904f00cf46688a21fe8b300cf7bc63aa8fbb9100cd26c75e7b0e25e00cd1d40b82b8291e00c79b126afe5768300c55f5846c7c3b4000bdd36821ce8e967⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨272,88696,0xcb90f2d357c699d00cb9c7fb4226295d00cba415b254cd06600c9118ce797b13df00c93b3be4ddbe23100c952fc14022fa628ec1684036bb52c9600c390f1e1524f57d00c50818f83ec6a7d00d35ffa0bc9284ed00cf1897ea5f86f5d00d1f0c27c16da4f700cd7ec348b494fa900d132babebec6c5800cba940c36e47cbb00cf368970b60209400c9620e58518a4ad00cb8ae68243b904a00c52f0961203e12900c39682cb138175f00bb678ea6d7e47bd00cb91f0f394aac2400cb9d7dd45f46be300cba513d291b12ed00c91280268f01f3800c93c2f23d50ed8a00c953ef52f9805b98ec16e65bbfbcc6a700c392ffd2ed9199500c5091ff10c67c8a00d1be856e72607e900cf1930144452e9f00d13cf311590b6bf00cd7f9540944e37b00cf89545dcad581600cbaa3ee3ab2bf4300cd9200503392c1300c963019748db00500cb04c1af1e4c9a700c5301059eddf33500c30a3024baba2bc00bb6af732c591bbe⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨385,91362,0xc7fe68a2ab83bd500c9060b2128cee760000000000000000000c56a7a2d7e8c6c900c59c36c7c96609c0000000000000000000bf3d568c054768200c1208be2794e76400cfda3fee2f63cec00cb75937ead0fda500cf452094788078d00c9eeb2010d4771b00cd868d62b97f93700c90accb4b29496200cb885fe33b0dc1600c5bd4d8297c757800c90c3d0f9349f6500c18e1fbee59db2100c128eb03d8836a900b7f92b7a32b17fe0000000000000000000c9003be3afe263000c90715a3b8c89eb0000000000000000000c56bc5311dcf0c800c59d954bb3b82390000000000000000000bf3a479dc813d6000c120a2819a59cec00cf2d72a9477874c00cb7724988ff9caf00cd9fc5f007873f100c9f0b91d79e871600cbf587a8bb53c0300c90bd937bc60f2e00c9fb884443b93e700c5beb866703e73700c75ec3ca8d1666f00c18e67f099d914100bf87e91611a2eb900b7ca1f0e19d46fd⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨472,92430,0xc549c0ec5d36904000000000000000000000000000000000000c1f9124b5f98d13000000000000000000000000000000000000bd18717c1e69da100cd3050ba179abd900c7dd2ba35317a4400cb9d3f283b707bc00c739373aaea39b900c9ed8943d72dac800c5507db938f87b900c7f131f4b395b4b00c3179c3271427c600c5585ad7cce056100bdc8e436d20b91b00bd8385f7d70aff700b5288eb7b03a628000000000000000000000000000000000000c552a3184206d92000000000000000000000000000000000000c3043ccc301526e000000000000000000000000000000000000bd25094e7854fc400cf544fc69ab583200c7e96c20ebc90e500cdce20c8b5b861f00c7412ea248fb38800cd13f51432bcc5a00c5596536f9d5cba00cb1600d2b6b9e1100c31f5f448a6e26900c7811656a3943f300bdd70572198984f00bfb15ca88ff2c4700b51ee3b3a74e4e0⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨937,92795,0xcbae337663f013300c53bbe590aa327600cb22d38bc0153f000c39d27677faea8600c95904b914c18dc00c1b9bd16692cd4800c756411b883a3a900bf65b125551044500c3c5b2f01ff917800bb08c19628ab32300bbf8df6ff12f2b800b176e042efbfb8c⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨600,98065,0xbf2416ede0d343300bf2cd6c0bd3595500bf3295ce1550a8a00bb7c00cde4d642000bbb288e77d0e28100bbd19b2dc392e5900b5200974965535000b720d198bde2f3a00b775ead545fc66200c769460630b0e8b00c1f3ac789260b4700c5cdce442d6f09300c13462f89c7c71c00c5026b343c9ddb400bf368005e1997f800c1e1e58bc1d546800bbe552ad17ca16c00bf2b52fcdce01a500b7a9ff944109c4200b7650453eede92e00af1fbf13e17312c⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨337,99153,0xbb7cf251ba8f0c700bb8709f39cad7c40000000000000000000b9073630110b77f00b928a1ee164b5d20000000000000000000b1de5b6ee5878cb00b3a39e0978c1c9200c3dab179efc0c5f00bf4211850e9181b00c32ca766d8848d200bd8aa8bd4ccfd5700c14fde637b824c500bb8e0fac96b0a8600bf3ed8716a09f3300b93ed6e7fc6b49300bba9da1e9431edd00b51d09daf91232100b3ef5c9379faf3100ab6b95051e17005⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨389,99320,0xb7ff492170d31b9000000000000000000000000000000000000b57a93c6aea4ab1000000000000000000000000000000000000afa35617007161400c1372c3b418474900bba2870538e9f2300bf8a3227c240d6300bb00d267f8af67800bdba34723965da300b904a5f4c9f7bb600bba6d67c73f858e00b59ff6502a271a700b91ad88f71806bb00b14e0114293459b00b13e3ee301bfa9900a7ac5d90b932e58⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨459,99620,0xbd9dd334d76d52100b9135bb1c3fbb8900bd05157bf7c541800b7506429dd5b03600bb22b187226cac100b551a676704654000b9108185937da9600b302112a3fedf4400b5597ba97efb63a00ad635fdbed9780300ad7caf57c604bb200a3c9a4b5e66f951⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨332,100780,0xb190a390520b5b000b19c9647bae9fb300b1a46f285d095ea00adf8bc173635d5100af20dc11faaec5f00af35a7075018d058ea7683fd932b9c2800a96ca97b679c97700a9daabb414f3e2700bb13d44b76b352300b5695384091894100b9571f420719df700b3b22f90544e3e000b775dd77e13548b00b1a9c7cadd39f3700b552ef5b16b907900af42d8c97c42ab300b196485f18a616100ab0eff9bd12f7d600a9caf743e0482e800a15bbee29a26e70⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨303,101704,0xaf041de0f4e864600af0b0732fdc74700000000000000000000ab5c3bba40fbef900ab88cf0ed0015a20000000000000000000a534159f261d5ca00a70c7e7bebc2ec100b76649be5446c5500b1cfd9bd5a6232000b5ba6b71862abc100b114f77ffe96fdf00b3e1552b119907200af0fd63cf28d57f00b1bc1d47500944900aba66ea69cb0af700af1eff4eae8d37400a76cecdb57e02c600a74588fee3cfe2c009dd215b99eeb1df⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨361,101831,0xab5be82819f13f6000000000000000000000000000000000000a7f526ab6f2568a000000000000000000000000000000000000a3124168da1365900b3d31a53e29c16100af2bff6c108816800b320862080e59e200ad66f071862781e00b13b625851a538900ab62c01f3bc62b600af259d373d4279000a9136f54133747100ab7e5d03a4fe05500a3b06d5ccd9175300a3af2416b61fc62009b17177f0d1e0c3⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,102052,0xb135022a876846800ab89209a5f16e9200af7ca1f5d1194a900a9d4c970cd59d1100ad9da913a9737b400a7cb3e6e069255e00ab7aaeab9c43bd600a5570b0ecbf5f7700a7d6382e7e410ab009fd495a2f47626d00a104b6da6c06e310097195ab76f77bf7⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,102762,0xa5139ccaa842bd700a51b64344495f2600a520952c3bc5c7e00a15c7afcabfb2d200a18b447982aa88e00a1a5b7988f2fb870099ed364db636d7c009d024af4ff9a71e009d45eccee9e943300ad94258633c2c8d00a9005eebb2a970000abed35ebbc42b8f00a72e3a2679ca63d00ab080c916ded14b00a5240541e6cde0200a7d778029601cde00a1b656ea9cbd81600a518f5ef669d2da009d70d209f082ae7009d2e5573b2a16230093ad14d353f7300⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,103028,0xa168494b12cb71c00a17176415f83ec000000000000000000009de6c7180b2a60b009f109e4807af605000000000000000000097b31838db3d93f00998130bedcb03ea00ab017c484f928f000a54652016119de500a93a17a9f16707600a3812023d6d892400a7527fbd4aa120600a177beedfff6e5f00a5363b251a11aae009f23bc7a8fb2b2900a1916908fc16b680099fe9101424105d0099b1fe1e869b5ca00912701e1d310208⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,102489,0x9dd08d89eff700a0000000000000000000000000000000000009b4bd521ca80573000000000000000000000000000000000000953b545dca0a11900a74027b06d5167800a195f72a3b0c57300a5886d625739ae9009fe2089e951a54700a3aa112da64922b009dd993d277b5a1300a189f0cc6c0aa81009b6cd10d632df30009dfaef376cdf235009712c7620b909c200958a6627ea5774e00895858008c5bda3⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,102454,0xa38151a35901454009de81b2aa46a7bb00a1d748b6789fc82009d20bc3106365b8009ffaa571274a161009b167514602deff009dc67aea6ae2ce800978f6a36d9e803e009b08429e581c2d600918e8e2ff1b3645008de50147fc8e91200830191bda451a4d⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,103809,0x97141617c203589009720f5ff7c1f15f00972840267323c69009316eaba62f0b9e00935af5bfe2eaad100937c7575deb822d00890830388a04521008d3198fbbf7bbae008da0b2eed3a8461009fc4a7f0bfc02ae009b1d1f866911ff2009f0f746b9e535340099491fc39249590009d18a2827367eec00972d37b55d017b20099d391a303ca22a0093919f2e71be53b0095cc52eed1ed731008de261a18f0c5760085df0d1d06626a800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,105829,0x9324fe389e3576a00933115f0223a1b700000000000000000008f2a11616559a4c008f6f15ae05ad9ee0000000000000000000838dfee9809b75000893b1f688bda336009bf5141726c5d1b00973916e374215b1009b2645810949ce3009561309e8e335fe009928cf5d41395510093391f0408750450095e7a8ec03684df008f99add3b34bfc80091fc9534a9dcfd10089f2276eedde66b0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,107163,0x8f36e3b93d8127d0000000000000000000000000000000000008b52a2bab4ef4760000000000000000000000000000000000007f9a6699c84a7e6009909e5b9980486400934a874c42e03490097346c1b0a409fa00917007c21d980d7009532f09879dea4b008f40e7b7a794a2c0091f28793529b69a008b94601a16a2aab008f0159e0feff3ac008578b8d114129d30000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,108286,0x95123e535e157e3008f53657137751e400933a1117e3f622a008d743b048a10aa0009131b4eceaaaa36008b39f6952d0ff95008dd949f22decea400875e038b2ffeda50089a76a49e1b3186007bea9fed5bc33a00000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 55209708813543724796213989010501130309945495832464211449498679515

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N72
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
