import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R26K2N49

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,49,26⟩
def factors := Factors.ofNum 4932 8418 5500

private def p26 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d508616595281ac00d508616595281ac0000000000000000000d708616595281ac00d708616595281ac0000000000000000000d908616595281ac00d908616595281ac00d14a79befa7221800d108616595281ac00d34a79befa7221800d308616595281ac00d54a79befa7221800d508616595281ac00d74a79befa7221800d708616595281ac00d94a79befa7221800d908616595281ac00db4a79befa7221800d9014856b0e6bd3⟩
private def g26 := p26.grid factors row 26 Table.last
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) (Suffix.last _ _) ck26

private def p25 : Recipe := ⟨282,65538,0xd5caed5b81e79ce000000000000000000000000000000000000d72a9c2d47761b4000000000000000000000000000000000000d75a81209bdc13400d90af3f54411cf200d503747c83fab5000d964507802b7a3200d55a719d376b11500d9daf9ed54f548c00d5cb6f115f1dc0000db3b88dc2e2495e00d72c3f04dd13ef500db9a8c7fac05b4a00d766a121c7f5a3600dbaf4d5a4ec849d00d1726fd2b81d7e2000000000000000000000000000000000000d7d1ef56532fa9c000000000000000000000000000000000000d92eff574d1f2e3000000000000000000000000000000000000d95ed1fd89d233500d72b481ebad3c7000d707923c09088e700d78f6e335eb270500d75fda92efa9ee600d90a1c0f7acda7200d7d274a044d01b500d961148f667f4da00d930adbcf54dad000d9c84c7c6b480a800d96b47a0be3338000d9bf708b3027e6a00d3438f9cc830aeb⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨461,65538,0xd948c4b6215150000d90f8455831ca3400d9650e2d8b07f0400d924712f0ea5f8900d9742c840b7415d00d927d94455671fb00d9669f15811762300d908a20a5e07e1500d9126867c52656700d71434150b4578000d3b2c1b2093824800cf988e186ba4159⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨445,69333,0xd7770aad4aa88be00d77c46b2d5ec52700d77fb6c95646d2100d5b8f0fdc62f95000d5de5cb3d2e7bfa00d5f3af175555f5700cfb6b393370c6a000d30b351d674526c00d360b54d69dc4f500dd2f04c655c278f00d908d7c91e3f71100dd166a8250e8fd600d7dee57f317ad5900dbda0c4a0f6894000d7820e626c18dfc00db63896ae5731ba00d7009b64fa65c6100d98c3bed12e167400d395090e2a9705b00d397f0aeaa52f9e00c9c6713b1341d3b00d77733b8ebe169000d77c6fbe77252f800d77fdfd4f77faf300d5b92e3768c2fd200d5de99ed757b27a00d5f3ec50f7e95d800cfb7c437d0b897a00d30b79468db032200d360f97690475ab00db5b46f3bd7532100d908f1cdf8cdd3e00db4014a85a1554e00d7df158711bb6cf00db115038aa7da4500d782376e0d51bcd00d99bbecf45c41d100d700ba01cbaf7a100d7cc000225d72c600d3954d37510211100d1b7a7afebadcab00c9c890ec208c9f8⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨631,76776,0xd5650f5790e78ac00d56a65104715d8a0000000000000000000d36c3b43d81c02f00d38a6351fb672bc0000000000000000000cd43599f9e0f9e900cf578021ba2577700db800623b5d092f00d743ae068c9503500db3ccf31d295ab800d70550bd2bc9b3e00d9dc814a92b307700d56e12bdce7a57200d9372e244a939e100d39e35bb5b789df00d723af50e6ea39200cfea570a557825000cf353ec1d4847cb00c70d3bc03f796e20000000000000000000d5653f2696b0c0500d56a9558cb5b2360000000000000000000d36c34652bbad8900d38a5ee797110f00000000000000000000cd40844fd4b483100cf562a7877f987500d9bb2ffb66ea63f00d743ebc15f1a4fe00d96f15e240ee51900d7057ea1859a44c00d914ebe1d1b6dc800d56e435918a9bfb00d76b640df03384d00d39e32dfa6756ea00d555ddc81abe45000cfe90e3a6587d9a00cd5e3bc6eafa50300c5d93b4c3016851⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨549,82032,0xd31f0a70cf680ba000000000000000000000000000000000000d10bdf354192d34000000000000000000000000000000000000cb0d9aa399328cb00d973c011856c36a00d531a9158d7cb4e00d91df2693ce085600d3ca382c7accfa200d78b44045c0886d00d322e9c1f12105300d5d178451f7bb1e00d11ff64e461f69700d376cd8f6e5ad9700cbf93b0e57c4be200cb717831af52f3f00c3064a93d623898000000000000000000000000000000000000d31edcffc048f56000000000000000000000000000000000000d10b04c03867f2c000000000000000000000000000000000000cb055b5c20cf13c00d7aefe7e670cc9300d531d9acbf77bca00d74d0f27af9908500d3ca54f2e10bcbd00d5ce002feaf921d00d322bcc96d1e6d500d51197858f83fc200d11f1c8e0a490d500d1bb3a0a0cc181800cbf0cf19cb9e1b800c9a617c4b17bbf100c1d0c9463e93939⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨535,86171,0xd55f78f1dc1b2ad00d1e722a30583d9900d501ac66bceb35800d1582bb1b6f6b7c00d34dbe6040887bd00cf90df52b6e035c00d1687cc2427419100cd59e543b5c624400cdf59d3320fc21d00c7a031e3841334200c5cb489ee598eef00bd96f633c3a5ccf⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨420,89911,0xcbcd917b4adbf7200cbdbc0ea9d620aa00cbe511f062cf1f600c92617eefe316f900c95701598fdeca800c972dfe1cc54f1e60c1431053ab5294e00c3812f141d81de000c501028e737763500d3ad0edb0269d6a00cf544032fcd806400d32a032f6161f2e00cdc7e51fc6f688f00d1678b5ff03ed4a00cbeb6ad6c1b3bf800cf5f15882934f1100c9848f334761d8800cb9cb30e77ebf3000c5286f323a3248000c35b5f28c99521600bb1521e7716c1b500cbd19b160e86c6e00cbdfca85610cda500cbe91b8b2679ef200c929d3072be802300c95abc71bd955d300c9769af9fa0b84960c15875049d0ab7000c3886c2ca9c75a100c504a11ab99a21400d3742101535a95e00cf56bca70219ab800d304125bbe5c49100cdcb4a89b22231400d13b6ae8476e88b00cbef7471855e8f500cf3738534de0b7d00c9884a4b75186b200cb76c89509942ae00c52c0dbe805506000c33807a96deb70800bb1f6debee9d1d9⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨487,92710,0xc9134524fc0740b00c91b500edf6a27e0000000000000000000c56aa2b0911f6ca00c5a2d748fd712720000000000000000000bf0410a5a0f4bfb00c103533c3a3084e00d110a34d7cae2de00cbab0b2a802ee0500cf6f5a37749d7d600cb152ab6c0d41b700cdade4358e42e3400c920e930cdf195a00cb9f49b81e51eeb00c5c84ca9f787f3f00c9087e0c92510c600c1704fd3024538500bfc7523b4355b8600b75d187f50aad6b0000000000000000000c9182fce7c0bcb200c92046abd51c6420000000000000000000c5732fd1ca3594300c5abb0fc3aefbf90000000000000000000bf1513b8f16cccd00c10c875ea2b51b200cfd9f3e6635c1b900cbb18edc96d2b6c00cf4150752d549d800cb198b43c708bd900cd79baa0767f2a500c925e7f22752ea100cb6fdac0e2af3ba00c5d156f3f1c1a9100c7dae4ba816ccea00c17a329f0a91a1400bf9a1ea3d9934d900b763c4d71dcd5e7⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨580,93928,0xc54d3cd427e89fa000000000000000000000000000000000000c1dbc080affa457000000000000000000000000000000000000bbb2d867b022cf700cd48c2461a213fc00c900157ac06c58900cbb5faca8cbe4c400c748f28753cb48b00c9fc9d9ee2b8a1200c554c4f34f0e31200c7ec3a9d308d93c00c30b46ca556f5ff00c53ea73f6617a8b00bd83d01464fd34f00bd0f09af48311bd00b374e6003493352000000000000000000000000000000000000c55ea6e714caa45000000000000000000000000000000000000c1fb78783a7a719000000000000000000000000000000000000bbf6813fd8a11c600cff63545364a6a500c90ba7c9d25e08800cf4e86b584cfb9200c758477bd3d22c600cd847a43c31b14e00c566479a136808700cb77f624df7da2c00c31b75f1dcffe5a00c7e6c55c48e484300bda8087e635985900bf9e08bb523784800b3ac7a3fe242241⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨1290,94412,0xcd2949a67de27db00c54687cdd5a96a900cb89e40f372d30200c3a2c423a05de3000c9c5b16e68c268400c1b1718ae9311c400c7af23b2bad14ce00bf4cf03c6fe1f2900c508a2034820b8100b9b6c73ec0bca7000bbb7de29b7461e000afeaa57a728fa57⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨716,108680,0xbf799f50a055b1700bf8702b57e5db9f00bf8fcdb92b3459f00bb9d1cd5d49063100bbe15f1696a54cb00bd0421d6ef403b660b3ed3dc21fa60f700b5f890c2253525200b74e0eb46e5a68c00c94630ad666cc0c00c3a0f632278bde700c77758b9675203b00c1cd2c3ab4f2c6900c5748a2f5d83c0700bf95cb5306a60e700c32fcb440f0def700bd1078e32b52f2f00bf3c103af407d0300b7801aafb25ffc200b71175ccb96cd8400ad5f63f7a77a499⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨276,107089,0xbbb0a0889d30aad00bbbe779026a536b0000000000000000000b7fd15fa4031a2500b925de98ca902b90000000000000000000b16505da22d780900b34caf6c06676fe00c5632b071d3c14700bfc116ef062737700c39eda1871fa3ff00bdf9067fc8744ca00c1a4ed86471b03300bbc81ece1d6bdbf00bf656d497b6416f00b9401357db6a91400bb9ab4de0b9c10200b3d881de15d51f400b34a78d04f0479100a9896d4979f2361⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨318,105957,0xb902da3f4d6c267000000000000000000000000000000000000b54cd45094e654b000000000000000000000000000000000000af18b16643d992000c18fbbcd894332b00bbf85bed8d052d100bfd8a127947cb8100bb1f981d2d01b6300bde7ed797fb0e6a00b909026a5a5806e00bba6da5dd2add1b00b5760365423395100b7ee4fea00dd94900afe84b708b68fdb00af778a924d5084100a5994fa6fefda83⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨411,105525,0xbdd153cd48f6c0200b923d45b18de01200bd13efcfaa8de3600b74daca3630f71900bb1cc133fcab8f500b532264110cd84c00b7e5e0798afcd1400b19baf4cf0c965300b50bb51f90d707800abb73bf25af63fb00ab7da9ef1b0145700a1721783fb7adad⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨303,106400,0xb140b39ebbcbf0f00b14b88f9d7c33f500b152a66fd08ec6500ad5ca35aa36899500ad96da56c26800f00adb805db39e6e6b60a55bb405ae74faa00a7937640f94809500a90db709702bd0000bb126c7ba922e0400b553aaaad386adf00b941babfc16034e00b37edd476a7289d00b74540effe3b76900b1577f62c653f7d00b50b7b637c19f5100adcd1244d23a40600b11117bbd5c1ed200a937525fe69feb200a79d943223a9500009def081429184ce⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨270,107260,0xad730cb7e6a640800ad7e99452d2b4ad0000000000000000000a9aaf45e1c8b53500a9edbd1a33c1ebd0000000000000000000a313f385455252700a50b9027c1cf69a00b73cab6ebf57cbf00b183cd56585c7c300b570ded2913b5a000afb2cbf8ae4e9e600b374ac455e638e700ad86a5fedfcb33500b138b050d08123e00ab0d20200c7cdaa00ad5db7cb3d7f1d100a57e4bc5ef0d24500a5068516efa2303009b2df29f1180957⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨288,107340,0xa9bbf046f186ffe000000000000000000000000000000000000a71623ebb3757f20000000000000000000000000000000000009fbea4fb6b4870200b36eb73cf653f9600adbe09dbb3640b200b1aba148c8322f600abf56fe4dc811f500afb2a2d8a54f13700a9c65f48447777100ad71208f5ae47d800a738f9719949ba200a9a3e57c21123ba00a18b8adaf15b11900a139aca5ec66f400097471d508d827f5⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,107450,0xafae2ac1072006b00ab03b0e6e25082700adf4c5b08ec6a3300a923556bcbdcb2500abfa9b9282d333700a705cef6fcc633300a9a6bd212ae05ee00a35790db6ee261a00a5c63cd2925c6c0009d622ce04727da9009d417286033fc8200931417449a4c0bd⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,108209,0xa31421e9b72518100a31d00772495ec100a322ebb7cc38d32009f2bcd8e36be1bb009f5aa94ab5a8c93009f7526babe2b058009729286cd7eb555009960a3f8488a2c10099c6e1000e8b5ec00abf447e02d686b800a72d269eaefb8e100ab204b8d4057fbe00a54d91bbfc0297b00a91ea390e60876400a326d72a68d421700a5cf4375ef2c938009f85cc8886aa5a100a1d204ef2442727009b03dc8feda82f8009940390828e8780008f8ce2d1f9c0ac7⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,108593,0x9f3f9e6c5ecb859009f493a757dccb3400000000000000000009b71bdfcb431876009ba88987bbe5fcb000000000000000000093d7873a379a3230095de63c310a96a200a91adf8b4db608400a3540cc1fd5839600a7458b082b962c600a178ad1a30c9d7f00a54579a7f89b931009f4fd422a274d0000a30e7a7a8dc1ae2009bcc79117bc4828009f2d7921bec176800974a88f8e8036770095a789e4dbb3961008bf88de05acdad1⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,108070,0x9b73b2f329b8bdc00000000000000000000000000000000000097ceca57a7ffb38000000000000000000000000000000000000913d9eeb81914e100a53ad13ce5eb0d5009f7a9f57d36688400a36c275f1889331009da638701c0bab300a16f80f4f92f079009b7c4bb7f8a252e009f35f05a14bfefd0099043d0e03d2cf3009b5dcfd78b9f5070093412543b5e2e950091526447e0c3ae60083709958c647cda⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,107849,0xa1588d2775fc7be009b9e4024b5f078a009f8e9a6bea14d3b0099cd9115ef116e0009d8feeeac859c6800979a3ffae0ae573009b48f66a088af7b0095055f346162ad700975105d01564430008d845ab7437218c0089129db653c80a1007b996a92af03d6c⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,109001,0x9374ddfd7ea93d3009387d5d508d63ec0093929339c2fd338008f49bbf5c5ff1ad008fa2c985333791e008fcea12fc9a126a0083ee6a59f8fd348008927389af5298b90089937a94a7fe3c4009d73064d5a4377d0097bc0f33c565e5d009ba62c32b27d5440095e43846b78390a00999896f936a2743009399e49b47bdb8f00973865a8d570199008fea53c224ba8e2009308e163bd3c08c0089d37ae7bc3bc5d007f8bd9db9a94f0800000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,110857,0x8f706ad625444b6008f81594d50c5f5a00000000000000000008b465b6b676cacc008b9dbb79628ce6300000000000000000007f746a279d704d00085306c3bfa59a1600997bc77f47662790093c349401e0a9d70097a847906916a8c0091e2377915108e5009591da111e80836008f8c95b1910e76f00933075665c7e1a6008bd39d1692e4e93008f17f53d6764a560085e2598496a64500000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,112057,0x8b6fb31f6cc7b210000000000000000000000000000000000008763e03070ed4f00000000000000000000000000000000000007b8005ba090c621009577187e0a7f7b0008fbbab2f914d02500939eb045c96fb0f008dd509678d3a5ef009184d6ee429704f008b7cfab6f07af40008f257611b0d00f00087b46881a6f79a8008b1319196d0cbc800816bee326c60b6e0000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,112944,0x916a764d1539102008bab457aa085c47008f8cf1056a6eeef0089beade043994f3008d6e1f990e735c100876190b41e64132008b0a21953e12dd6008368ef60422a2710085bc85937ca19360077cb170575d234d0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 6681015156510480392228073206422509033688265018400988223404465581

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R26K2N49
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
