import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R31K1N53

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨32,53,31⟩
def factors := Factors.ofNum 4808 7882 5322

private def p31 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd300d3014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d5014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd300d3ef17d3d22a03d00d3ef17d3d22a03d00d3ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d5ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d7ef17d3d22a03d00d1356ee4635a42600cfef17d3d22a03d00d3356ee4635a42600d1ef17d3d22a03d00d5356ee4635a42600d3ef17d3d22a03d00d7356ee4635a42600d5ef17d3d22a03d00d9356ee4635a42600d7ef17d3d22a03d00db356ee4635a42600d9014856b0e6bd3⟩
private def g31 := p31.grid factors row 31 Table.last
private def v31 := p31.nextRatio factors row 31
private theorem ck31 : p31.check factors row 31 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h31 : Suffix factors row 31 g31 v31 :=
  Suffix.extend p31 (by decide) (Suffix.last _ _) ck31

private def p30 : Recipe := ⟨228,65538,0xd5cc7d649e818ac00d5cd3bc812eda450000000000000000000d729a3b329a901700d72c37bf2e9fba90000000000000000000d749213f75069a900d75cf114f1ccdda00d90c4625e87f4a600d504bb064b537a900d9661460265b89700d55c265dff6b7ed00d9dd5c63e13096100d5cdbd7df023c7800db3d3192b5301a700d72dda96c43d8eb00db9d0d37c1064d400d76911161de66dc00dbb3d62d511076100d19619c3f71ee830000000000000000000d7b54f858c6a81500d7b606b49d5ec3b0000000000000000000d91a76c304de65700d91cf1d4d5650860000000000000000000d9375b35be2ea1c00d94a6b1dd6cc24200d7199cc51e01bcb00d5ef83b027cfe1f00d777d9b3126df9700d74abf19ea99c1700d7f4d58ab5c1dab00d7b68381e8c5ea700d94c570843ecad400d91e84d2e28973800d9addf30f1da11c00d95615a8f78a7ca00d9a7b592802da3a00d34ce8b6a3cbac4⟩
private def g30 := p30.grid factors row 30 g31
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 g31 v31 = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) h31 ck30

private def p29 : Recipe := ⟨295,65538,0xd72a6c9c9ce0ff9000000000000000000000000000000000000d7090a527c2a94e000000000000000000000000000000000000d3ef96ca28559c900db29d2453957b8f00d711ba12f6b155400db434f9eefdd3dd00d7272eb24cd5b3100db510370784965c00d72b5e395a9f0cd00db44f5733e9677400d70d49dfbffee3d00d9f704d92c2607900d521fe3bec69bbb00d5d56525efceb6700cdfca7d61af40ad000000000000000000000000000000000000d91b5edacd8eb88000000000000000000000000000000000000d7f6c20410aa02a000000000000000000000000000000000000d5d17bca56b129300d93c6835270cd6800d9041d6cfc2756d00d957f69438e835a00d91870157ebcba600d9671de29fb3fd600d91c4752ecdea4b00d95b24022e293eb00d7feeecf47506f200d90c43068b74ecb00d71157ef8248a0800d3dbb61244dd18e00cfd296e8059903d⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨344,69188,0xd949c7dd1e21db800d900cf26fa7ea2d00d9312d623493ada00d7d2804e7821e9400d90679416c784c600d77b40b5c2bd4da00d790fced6cc03ca00d5fff639a7336f200d5cba8122b200df00d38282eef4ac91200d1199b7b688369500cb69c00ccc06be3⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨346,76555,0xd55e25a8a988eb900d564db73c2f548000d56943a6552e4df00d3581cd90d15d3c00d37c4f5abb302e300d390ef488f5b2e700cd0c5ad9ae933f100cf629f9f2729b9500cfda4558787bb1800db7bde82449515400d7407f7bd4f459b00db3a2f926cd479500d70363511edfe5e00d9d967a906bf67b00d56c44487dadd6600d934f6967a7540200d39e05bcb027d3600d7221347f29735c00d111bf7eea8880e00cfa32413d9a044a00c72c63fc2da628b00d55decea24f1bbc00d564a2b53e5e18200d5690ae7d0971e000d357d3d9f6c39d400d37c065ba4ddf7a00d390a6497908f7d00cd0b4f17dd58f5000cf6219be3e8c94300cfd9bf778fde8c600d99a6572891210c00d74051c33226e4b00d954cdb88b4c6d400d7033d9fe6240b300d9019912cc8e52e00d56c0b89f916a6800d751fb12d1eb23400d39dbcbd99d59cd00d53efedec3f6f2f00d1117c8e7639ee700cdb17940c4a3bd800c72af5b26835c23⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨505,81745,0xd3204b7f48bbd0000d3259f96ba88da30000000000000000000d107fba823fe8a700d121d99b9cbbfaf0000000000000000000c9b640cc965813500cbd39fa42de3dc700d97414425ee75fe00d5324fb6fa9820e00d91f96e7ef4c5e900d3cde8a5f317b0b00d7915fb684f2c9600d3294f51ca955a700d5e30e855be87d300d132ed7673ca15700d39d561811fe41c00cd4ebbfc3c26c9c00cbae0cfa657eea300c373c9f73f2361c0000000000000000000d31fba5a088a92b00d3250dc983fc9340000000000000000000d1070ceec35e09400d120e7f5288e8330000000000000000000c9ac3fc0424671c00cbce75e1606ec0400d793cff3cdf3bcb00d531eb5c4b0814f00d7398359175c5af00d3cd3bc8f44f20000d5b6ef0b43def0c00d328bd12258b33600d5097770e6489fe00d131f9f4a956c0c00d1c89313902d6ee00cd4c1a7c755a7a700c9cedf75471df2700c34891b4e2c7194⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨531,85241,0xcfaf97c764e332a000000000000000000000000000000000000cd7c44a4b014238000000000000000000000000000000000000c779d13e75d659d00d7372a6e867ad5c00d1f825f394b940f00d5cc49f144a14f100d16ab40d66a7f0b00d53062bf7ee1b9000cfb6406b4f0baba00d3566e63f63ee4700cd9c44dd2405dbc00d1079f0597d897300c95dbfc165d028000c907c18f5832ed000bf7c86e03e839a3000000000000000000000000000000000000cfad7461133dba5000000000000000000000000000000000000cd78d88b0526d7f000000000000000000000000000000000000c768e3906a01c3000d552b012fc6612a00d1f6bce9f62ee3600d3f773040500b8e00d16972af6a519aa00d34e1167f40252100cfb41a78dc5631d00d179fe99a4ef05a00cd98ca84a289e9100cf24ecb909017b500c954b8f5040c6b700c71bfebc5c3b70500bf4b8d8244d9587⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨505,88134,0xd1fceb585d3d53400cf72d2dc2a9be7700d16cdaa59cc908e00cdff9fc690ff8c800cfccfb797a4bfdd00cd21960f083274400cde606ffc39d3de00c9e573eb371a32700cb4c264f6ec4ddd00c523990f6eb96c200c33fe17488e962500bb2913b6eba5737⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨391,91057,0xc94844d946f684300c95284292c5b11c00c9593f13c24b11500c59f8f973c479f800c5e434fa5da3a2000c705a906f2c722068bdd91c9d983b74b00c112709425b5cbb00c16cb4b9523ec5600d13ba31e427fe9700cbf2058366bdcde00cfb0f45d882cedc00cb4948206bb4b6f00cf01a7c7a5be18d00c95dd4e3784287d00cbf151912ba159700c71211ff29412e900c9235e7d2e938c600c1a3f319e1b1ac200c10060501d08f6d00b7a084a6c0c9cc700c94aedeb42bad4b00c9552d3b281f62400c95be825be0f61e00c5a469490bf687d00c5e90eac2d528a400c70815dfda9e96268bdf4cec1134224300c117230e770d37c00c1716733a39631700d10643ec36aed6d00cbf56641659c22a00cf69fd8c0da77e300cb4b8de0bd5168f00cdb1148e30bd38200c9607df57406d8500cba6494833e642e00c7147ed81118a2900c7fa940275ff3dc00c1a8a594330918200bfb90bfd264cec300b7ae5fc7aa98ca1⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨471,93298,0xc5874ca8490786f00c592ccc478636db0000000000000000000c3025147913de9000c329df1386df2b40000000000000000000bb814d5404d43fc00bd778aea65b41a200cd891f39192970000c933112df60fc1800cd0744af358f21800c78c34d988f4d6600cb325db4aa1fc5d00c59ace80e68eadc00c92703f26f1467200c3443a90497ee0f00c578df87403a3fd00bf088fa551224b300bd558a48537235100b50af46f594abc80000000000000000000c597a0d5d21a53b00c5a330b1edbe80b0000000000000000000c310fba168f916600c338bb336adf13e0000000000000000000bbcb76e57adb27000bd9874bef2467ce00d11f673b964d33300c93dfb09bc240f400cf80f09d6effd7d00c79a9c70f768dee00cdbff4a338ff95100c5ab3d2947f9e2700cbaf5bf56a0a85100c3533645d30d1e700c913862ab90c95c00bf1975e65b1718000bff362c0e082ed400b527c5074d81cb4⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨1033,94149,0xc1dc2adcabfd4a4000000000000000000000000000000000000bf56291366f56a7000000000000000000000000000000000000b945e3f4de7a54300c9d704abda0c70000c56e85c434c8ed900c93928341ab6af800c3d605aff3c85a500c76b560884febc900c1e6e698d3aec0100c5602e2f422b25d00bf7fb317675ef2500c1cb6fceb39accf00bb1c4794fe78c7600b99e9302c42ed7800b114b7d14cbf176000000000000000000000000000000000000c301aee5b87e364000000000000000000000000000000000000bf7c48c916bf9df000000000000000000000000000000000000b9a8ed8181dad1c00cd585a02432127d00c58763b7c438c4600cbc9e298af4f3db00c3f79fe5459171900cb09a09daa7adb800c30730d276b162600c90178c3bcb7db800bfa6b58844a05db00c54fe275757e24000bb4ef12f414a52600bd2f1629fdbcdec00b189700fa5a491e⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨1122,94402,0xc9986875d3eb8ec00c1e1348b345cae900c90ebca4731889e00c135f2443bb209f00c738817ab0791a000bf4403f4a7e2a2b00c52a770a505cf6f00bbfd798f18826c500c172fa91437058c00b76cdc91525c7ef00b93ffa83d2c303200adabac622256ba2⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨617,106777,0xbd1224799fe43e300bd1b6a26a348e5000bd21811d02c2b1600b93bd52f542e5c900b96d7739a69128100b989bef420db7ea68b1967b49b22754a00b39bd3cc7a8a51500b51033f58cdca0000c5bdeaca2b84cd700c11e8a98e94edd300c50580c405f019e00bf43a3f38543a4b00c30a28007a9332000bd25a739558b53a00bfc0e4cee62397600b99bb10693197ab00bbeea8b1c3bee7f00b538c5c6eaab83400b3cf40853a25e1700ab33058133f1bef⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨280,105523,0xb946c6bc8224c6500b950a72f76ae5030000000000000000000b593357cac67cd900b5cda368cd225820000000000000000000af2cc1a70e993d900b113efd260b76ae00c1fba57bbbd462700bd4301637aaf42000c12d66c46d48b5800bb71f8dad7c736e00bf38bd50f31989400b957898db9fb7dd00bd11798aca2c77600b5f488d431dcce000b94857153c0b18400b1858bc9702df6600b11eb9b8a4aed2000a763b49e735b494⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨334,104594,0xb5946452a57b7b8000000000000000000000000000000000000b30dd67c1829d96000000000000000000000000000000000000abe2337147594e800bf2a09bb1a9c55b00b97a1f1d2df831900bd65833ecfe7ca300b7b6300476ffb6000bb7841439ed9e1b00b59d76b39cefcd100b94e088ae37c65500b32d119a5572faa00b593a048d41c03200ad9b1ce8ec4823b00ad4accac4fad1f200a3779884110e22e⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨420,104386,0xbb685e6f04c13ee00b5c5eb269fb1ed600b9b08ec5340f09f00b506f8382c9ac6200b7c5845e6785e5d00b1ec2486474ecf800b58ab76c0a38fd800af5463c669893d900b1bf7ed360506b000a97e5c25ca3b1dd00a95c4c648b1b009009f5dc42e14bbd50⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨300,105451,0xaf0923e7b4680cf00af11d90611bd3f600af17910b88ac17500ab285bf7117046b00ab587e1221d15f600ab73eb09df0672e68a33f484c68f70a700a5656ef468284d000a5dbcbaf8ca9a4f00b7b6f545568fc9b00b3108804ca8a2af00b703e8f8b00f6c700b136a73049a6a3100b50a5f58d880ba400af1b767916015cf00b1be269039cbac700ab85524afcd9e0600add579f348d108300a7121dfe1e98a8500a5834fb825a10cc009bdeba6ba162ac1⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨267,106441,0xab3a0ccf96507ac00ab4380d1e8dbf4f0000000000000000000a773570142af19c00a7ab352588084a60000000000000000000a101ac27670248500a1e26e27ddcc74e00b5045726d5878ea00af3fb27f9a941b700b331e52313ea23a00ad69ef478a1dee700b138c36b4546cdb00ab4a16e346851c700af0aa45a57625ed00a7d06c5c4c91f8200ab31f4de4f8044200a355ad72038b5dd00a1f66b6e3b6146c0099299ed22c97107⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨296,106607,0xa77ff5d52dddb1e000000000000000000000000000000000000a3ecd07b0a5ff630000000000000000000000000000000000009da61152c66ae9c00b1351ba6724298000ab78e7e498e208a00af6b477395ed0af00a9ab71c5e85e3fd00ad753fc0158521100a788a9ce6764e6300ab41988eebaefbe00a513e86cf1e9d8300a7762f7616f91a0009f6a1d78a1f0508009f2f9316333f54d009549614e6f8d2d2⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨393,106784,0xad7376018ddbc6900a7c16b3c68ff24600abb38a216d0ba9d00a5fc439ce2c48ab00a9bd187fb7bfbfb00a3cec1d0ff13e0a00a778ab1a2e02c5400a1363cc5219be6f00a39ea7a64db6423009b531f12f7ca76b009b4247ecf6c98c90091395000989866c⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨274,107877,0x9ff026456abd08800a10043279a57e5700a105a3c2963d4dd009d0f0385bdf3e8c009d3ae21ce52366f009d53e1266c35c5f689525200520ffc8a009742342c07795760097ab2e6496aaae100a9c07d9f9066a5300a50ba2776bf85e000a9038669ba01cd300a32a04fbc6d084700a703ae23ac5458b00a1094da1d47a69200a3a879305832771009d63bdbfe8e6cd9009fb4bcd6cb5a0a00097eb6da3c9e783f00976cdfd159f5777008db5797c2739e8f⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨242,108735,0x9d25e883a0e167b009d2ec4b84551b330000000000000000000995564482fe7375009988621e8ff6fd4000000000000000000091df407ecea6f990093b8ac8c41ee91600a70836807596c9f00a1383a75c4db8c800a52fee8769734ec009f5a0661b0c01e600a33036814260fa0009d34f122cb1e088009ffc2b6809315ca0099aa5933a2bd8d4009d1e707ef2a0801009535ed8e183e6690093deda6c78ac941008b13d68c4cedc1e⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨268,108718,0x99687fe32fb671000000000000000000000000000000000000095c826345841d1a0000000000000000000000000000000000008f8babd3ef12e0700a338b3f1805232f009d6f66a9db454dc00a168788248936c1009b98badcdf32f8a009f6b74dc7896f16009970a652415323b009d33be2c7465cd60095fe205343cbeb8009961472965d6e9400914dd720121086e009124e742865a5aa00873620865b8a2e9⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,108723,0x9f77b1bdd156e500099b690710b503fa009db0d228d8bf2c60097e77596dc38b6b009bb3053844efca50095b4e303fc8e12c00996ad1194c380e4009321996a1d9079200958bf7241e68c09008d3f924bf197e18008d3a77eebe40f510083156a34a505a89⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,109372,0x91dd00806dd89cb0091ebcd6eef044c90091f5adf9d0c280a008f089511eb41b7a008f30148ad14236b008f4668c437eb89f00871dc4c7ff7a0190089470230e2610ab0089a3420cbf1b323009bc1064ba1adb7d00970573e67d838d7009b006da2e8eea7f00951f6888f54b3390097fbce3a37275ba0091fc3874b4dca1100959c0bc41c04e1f008f547122aefcd400091aa73f0ad6a8a00089ddc44cba771b1008948abb95228a8b007f94bb4fca5bf3c⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,109621,0x8f12d2787297c1c008f1b05706ecf4fa00000000000000000008b3dbb3c0354299008b6cd3242c3740c000000000000000000083545e5603628000085879fa2b833ec40097fdfa82224c12f0093282c9b85905840097229823248e36700914543e5d3af197009520a2f70d7fb12008f20a5f960a77f40091dec0bf494cf1d008b8baf4c5a75504008f0b6786b756f8600871706d02e700f600851b84f46f0c34800775006978c731e3⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,109381,0x8b396c064f2c948000000000000000000000000000000000000877c917816431480000000000000000000000000000000000007f7191bb4ef8d33009519ce1673b05c2008f47390f9ebe0d500934203835691e02008d68a9b1aed4ca200914122acefd74f9008b40c9cc06b691c008f0b1b96b44cf9e0087ae250b9fba069008b23d86eb4602dc0081d8f4e610781c2007d05523bee79608006f9e5e0350ac4d5⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,109644,0x9136d05035efcfa008b6884df2b1f2f8008f6134df6ba9b1e00898a44753f508f7008d5ad9e0b0c9f1d008755d647a570200008b143fbe458b24400839e3ae5ee5c2ff008707023a82c7889007bb13e9dcff308200739e5101c365c2600000000000000000⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,111519,0x832adaf0016177500833aa9061a2539e0083439bee5837058007dd8d629695ed8f007f32fc3641bdcee007f55ba03c188b9b00730baae4e7098d90077475134c7d42780077c016aa57b1f87008d4c33e125abd7f00877e94745faf2dc008b7091174289287008595e2a9a92c315008958fb6db0e1e1c008349b4e8a2163f50085f3d45f879f4b7007f6bacb0d6c082700816f117cbe4c1d0007903be6f3c74d800000000000000000000000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,114200,0x7f1754e729f1078007f25217e27b7d65000000000000000000079abf2ba37f186c007b1921cf643920500000000000000000006d933cb2a8f56ac00735184efb89bf4800894b3eaf37cf6bf008379a04623b1ab4008765f7722b2fb5f008184f900ab6607b0085441e7c3c984f9007f2e4858e3cf5260081ca9c44c6b96d7007b4283c5d401f28007d6f4dcc9816a2800750bd6fbc758f890000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,116125,0x7b0667e01d57a6a00000000000000000000000000000000000075ba03fa9073992000000000000000000000000000000000000699fce3551f0d400085394d5b1ba9d67007f62997660aaa3500834cebcf30e7911007d66d16c7b49fd1008128207594b14be007b10db429fbd894007d9f437781b6249007718f56b1b95c3100795aed83c222dfa006f937f1e2ad75d90000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,117428,0x811ec83afe3e368007b43029c291b8ff007f2cfe6666f7b3100794250523520b49007d06e36bba13ad70075dd0c97849fbe2007964503b8d07ef90071b4a8213ab91de00751172fee8f59160065f115ff8e5fbaa0000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 103825085534849586153067655026963252985351101650057871868532655

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R31K1N53
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
