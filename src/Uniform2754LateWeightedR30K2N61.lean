import Uniform2754LateWeightedInitial

namespace Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted

namespace Fast.R30K2N61

set_option maxHeartbeats 50000000
set_option maxRecDepth 30000

def row : Row := ⟨64,61,30⟩
def factors := Factors.ofNum 4277 5216 4447

private def p30 : Recipe := ⟨0,65537,0xd3014856b0e6bd300d3014856b0e6bd30000000000000000000d5014856b0e6bd300d5014856b0e6bd30000000000000000000d7014856b0e6bd300d7014856b0e6bd300d3217161870394d00cf014856b0e6bd300d5217161870394d00d1014856b0e6bd300d7217161870394d00d3014856b0e6bd300d9217161870394d00d5014856b0e6bd300db217161870394d00d7014856b0e6bd300dd217161870394d00d9014856b0e6bd30000000000000000000d347a21e6545d4f00d347a21e6545d4f0000000000000000000d547a21e6545d4f00d547a21e6545d4f0000000000000000000d747a21e6545d4f00d747a21e6545d4f00cf998aa5fe974a300cf47a21e6545d4f00d1998aa5fe974a300d147a21e6545d4f00d3998aa5fe974a300d347a21e6545d4f00d5998aa5fe974a300d547a21e6545d4f00d7998aa5fe974a300d747a21e6545d4f00d9998aa5fe974a300d9014856b0e6bd3⟩
private def g30 := p30.grid factors row 30 Table.last
private def v30 := p30.nextRatio factors row 30
private theorem ck30 : p30.check factors row 30 Table.last (F.ofN 1) = true := by decide +kernel
private theorem h30 : Suffix factors row 30 g30 v30 :=
  Suffix.extend p30 (by decide) (Suffix.last _ _) ck30

private def p29 : Recipe := ⟨54,65538,0xd5d1376a39c744f000000000000000000000000000000000000d72f0654c46d5b4000000000000000000000000000000000000d7615589c3fcd4400d90e90a8e8c197200d506ee57d2e774d00d969234b85656a800d55f17116c94ac100d9e18004c3a2da800d5d1b92016fd68200db401a7ac1ad20500d730a92c5a0b2f500dba193bffe1d5d800d76d758af01664700dbbc8ba328bc3eb00d1da74ef9e7ca3e000000000000000000000000000000000000d723cba416b3a1e000000000000000000000000000000000000d77be48bfc3a0d2000000000000000000000000000000000000d7b9d3959ff84a800d577e747bf12d0000d54a07672cc133900d5f5b1e082cb94c00d5b894a700a8f1f00d74e4ebd1bdb2ea00d7241e3ae28d1a400d7bbe6cb450970600d77df9ea84c109400d91f9da7d28126200d7c944571e20d8100d91e71849e5108e00d3020dcba3ae57c⟩
private def g29 := p29.grid factors row 29 g30
private def v29 := p29.nextRatio factors row 29
private theorem ck29 : p29.check factors row 29 g30 v30 = true := by decide +kernel
private theorem h29 : Suffix factors row 29 g29 v29 :=
  Suffix.extend p29 (by decide) h30 ck29

private def p28 : Recipe := ⟨153,65538,0xd7a021882fbeade00d7577c428f80b6900d7c4b2c9a53b36c00d772b542013cd3000d7d96c99486db6600d778957b4788af700d7cb77ca85d38cc00d75435d24d7164c00d76751f710d4a3e00d5746513682da2200d3637bc04b7642300cf706cb358c4c4c⟩
private def g28 := p28.grid factors row 28 g29
private def v28 := p28.nextRatio factors row 28
private theorem ck28 : p28.check factors row 28 g29 v29 = true := by decide +kernel
private theorem h28 : Suffix factors row 28 g28 v28 :=
  Suffix.extend p28 (by decide) h29 ck28

private def p27 : Recipe := ⟨421,69037,0xd5ec7b3da2aa5f900d5f324f21bfa21300d5f7853438100ed00d529df96420693900d541ed6407e1f0200d54fa205f9b005900cf60dff0805977200d184d50267f9f6f00d1f81c09bfbd7b200db863356ad0948e00d75572b11e19cf400db687c7d093d6b300d736a5839b8967a00db35a2360bb54a100d5fa806dacbfcf600d9d7db423c0131a00d5585479cc3bdbb00d9106c0a8b6106600d31f5484415a3f000d3631fddcecdb4d00c970805dc302c8a00d5e9783ffcc78b500d5f021f476174cf00d5f48236922d3a900d5279878c45040700d53fa6468a2b9ce00d54d5ae87bf9b2600cf56556d07e7ca900d17f8fc0abc120c00d1f2d6c80384a4f00d91502dd26d19f100d7538d76797d4f400d900ae2c62dd71f00d734e4ef017e35a00d7ba2b9ce4f4c6400d5f77d7006dcfb100d75239a102d360900d5560d5c4e8588800d587022187c0a0600d31cb1e3633dd3e00cfd70dc55fb869b00c95a3b2eafe8e2d⟩
private def g27 := p27.grid factors row 27 g28
private def v27 := p27.nextRatio factors row 27
private theorem ck27 : p27.check factors row 27 g28 v28 = true := by decide +kernel
private theorem h27 : Suffix factors row 27 g27 v27 :=
  Suffix.extend p27 (by decide) h28 ck27

private def p26 : Recipe := ⟨612,76263,0xd3e5f189c200d3300d3ece8a1d14d3fa0000000000000000000d1fecd7c4e67b0900d3135d5341b6b9b0000000000000000000cbfe9ab6882f51800cdfd3fe29d1b1b800d9fc72becb1c0bd00d5ad862ffeba9ea00d9a6ee7e6443d7400d55dfe0d4ba573900d941e765a72cf9b00d3f1b5b9a17d42200d7ac0a25864d83300d3207927ab79c2500d59d814bc3a050b00cf644e6e7237b7600cdee543c18f9b1d00c5b4c64c91452b00000000000000000000d3df21c8f15fb1e00d3e60ff6e08ac0d0000000000000000000d1f539fdb90727b00d30e7c342413ea30000000000000000000cbd7a225bea863400cde8240226a7a2000d76b68a01fcfea800d5a8759cc877a9900d72f7283bd0831200d559a91b85eb30c00d5cf45d8a7ea36200d3ead6fbe4be0bb00d5355caae8dc01000d31b89336f14e3e00d32bba24efda8a400cf594151cc876da00cb59b93a047349900c562044fcd75d42⟩
private def g26 := p26.grid factors row 26 g27
private def v26 := p26.nextRatio factors row 26
private theorem ck26 : p26.check factors row 26 g27 v27 = true := by decide +kernel
private theorem h26 : Suffix factors row 26 g26 v26 :=
  Suffix.extend p26 (by decide) h27 ck26

private def p25 : Recipe := ⟨487,81482,0xd192a99c321e1f7000000000000000000000000000000000000cf813f1f52a5bef000000000000000000000000000000000000c9aa428f4a1bf2900d7fb950af8ab19f00d3a26f8ccacc64a00d789c8e5c6ccbed00d33c9f36c99f1aa00d7135cf2ffc300400d197dfbc5b1a61100d54981b9d58378800cf9c927e69b8b8700d3105a7019c370e00cb7c746f5502bb700cb29c3d16bc77b500c1b15640b0b9fda000000000000000000000000000000000000d18844c4321900c000000000000000000000000000000000000cf737f4042d41cc000000000000000000000000000000000000c979baac6fb6cfb00d56c702ce93237c00d39a03983f745f300d51c01e1d19b9d600d335b0d2e73fd2600d38e8a933d8ac5000d18d6b6295d5b6900d1df8a2031b32c400cf8e837babfb7ab00cf8e7dc4177a50700cb616fdf0cbfed100c7a4a55ff83159e00c15c27b7f513210⟩
private def g25 := p25.grid factors row 25 g26
private def v25 := p25.nextRatio factors row 25
private theorem ck25 : p25.check factors row 25 g26 v26 = true := by decide +kernel
private theorem h25 : Suffix factors row 25 g25 v25 :=
  Suffix.extend p25 (by decide) h26 ck25

private def p24 : Recipe := ⟨436,85713,0xd331cec424bab1d00d14c4c4b26d95a200d1c3e8c0cc5cb8400cfd87238cd4b46700d127e238ca6947300cf15877855b901c00cf44a5f253f534c00cbe4d92af51195e00cbd10bfea07c9c200c72b852d99d349f00c3d93008096cdec00bd1fa108e31e689⟩
private def g24 := p24.grid factors row 24 g25
private def v24 := p24.nextRatio factors row 24
private theorem ck24 : p24.check factors row 24 g25 v25 = true := by decide +kernel
private theorem h24 : Suffix factors row 24 g24 v24 :=
  Suffix.extend p24 (by decide) h25 ck24

private def p23 : Recipe := ⟨301,89547,0xcb44e840ea3dcaa00cb4eba57ed341aa00cb552d869a638c800c7a3d627e31e7fa00c7e865a9084d27a00c907bb225078cde78bfd573f5057c26100c318338745056be00c374eb7de9c17bb00d329a58b29a228500cdd8b8cc0af17be00d19f4a12aa121b200cd3e39b7734177d00cff801a7b56fad300cb5992771b0559c00cdf012ad7b9817e00c9142025c893a5300cb27cfcc4adaee800c3adaa1959b5a8200c1fbee3a297abc400b9a1474ac7ffeee00cb45b4eaf384ba800cb4f8701f67b0aa00cb55fa30a3aa7c600c7a55220b6eda4000c7e9e1a1dc1c4bf00c908791eba6060178bfde5e4124c9daa00c319a9e759ef77300c37661ddfeab87000d18015c9541e02900cdd9b463dc8a7ed00d10d968111457f200cd3ee594603aee400cf48e2561e7108400cb5a5f21244c49b00cd470db10c32dd100c914de22327b37700c98f598343bd23200c3af20796e9fb3700c15320d47a4649f00b9a57c22b822f73⟩
private def g23 := p23.grid factors row 23 g24
private def v23 := p23.nextRatio factors row 23
private theorem ck23 : p23.check factors row 23 g24 v24 = true := by decide +kernel
private theorem h23 : Suffix factors row 23 g23 v23 :=
  Suffix.extend p23 (by decide) h24 ck23

private def p22 : Recipe := ⟨413,92393,0xc78957e72071aa800c7949a71d72213f0000000000000000000c507191f3d6ecf700c52ecb7ef53a1c60000000000000000000bd8c1487eba072b00bf81233615ca47a00cf805189f64572c00cb2d54600c057e600cf03eb3ed1c42b100c988d88f16ca04300cd31dca8bf9f4b000c79c7067d09015500cb29c8376e090cc00c5493dcaf89af2900c7807b002162a4200c10f48fd94d5c0100bf60c81954a191100b714d62348baae30000000000000000000c78b08959ef672000c7964fdbf15acf00000000000000000000c508425e8bb7c2f00c53003f977e3f200000000000000000000bd8a219d5ebbb2700bf823633e5b146700cdf10645e873f3500cb2e9775f676b8500cd523d19c8a2ec900c98a7bb4399be5900cb8fd255d2caa0600c79e290b60b032d00c9885ebd251337500c54a7fefc6e58fc00c700a27b889638800c10ff5c5d841ed800bdda72adcdd379c00b7076d35eb18804⟩
private def g22 := p22.grid factors row 22 g23
private def v22 := p22.nextRatio factors row 22
private theorem ck22 : p22.check factors row 22 g23 v23 = true := by decide +kernel
private theorem h22 : Suffix factors row 22 g22 v22 :=
  Suffix.extend p22 (by decide) h23 ck22

private def p21 : Recipe := ⟨461,93618,0xc3e362a514cebcf000000000000000000000000000000000000c15e6bbd0d3a007000000000000000000000000000000000000bb51da39359d6aa00cbd677b46bd5da700c76ee05b919fb9d00cb3a99205f8a10e00c5d955e3faddb9c00c96f6fadb35ca0900c3ee0e2a77daf6900c7668cc2341abd600c1884e468b6a5b800c3d71ce0d71fec100bd252427536987c00bbb1de1f66eb47900b33cd560b4fd047000000000000000000000000000000000000c3ef847edc76008000000000000000000000000000000000000c168e0d550cba75000000000000000000000000000000000000bb644183260eaf400cf0b65090b4a0b900c77764e6d8f981c00cd659c0fcc99f1000c5e4544ccad900200cba1abf272e24aa00c3fa38b6a97d0ba00c9979200c13a65400c192dd6d74e8f8c00c70bc2e9ca44a4a00bd2f6825c81230700bded2f7db1fd72300b3367c2dfd2c18c⟩
private def g21 := p21.grid factors row 21 g22
private def v21 := p21.nextRatio factors row 21
private theorem ck21 : p21.check factors row 21 g22 v22 = true := by decide +kernel
private theorem h21 : Suffix factors row 21 g21 v21 :=
  Suffix.extend p21 (by decide) h22 ck21

private def p20 : Recipe := ⟨974,94073,0xcb41808f1a9c76200c3cb903b69be67f00c9abc6d99e9225c00c32753ea778e81a00c7efeb83798224800c132906a1eb4f5300c5dbfe09c172e5300bdd88a98a33c3a200c32a0fc3e20dc3600b93631d179ee6b700bb12caf71b92af100af6ec9f114ef757⟩
private def g20 := p20.grid factors row 20 g21
private def v20 := p20.nextRatio factors row 20
private theorem ck20 : p20.check factors row 20 g21 v21 = true := by decide +kernel
private theorem h20 : Suffix factors row 20 g20 v20 :=
  Suffix.extend p20 (by decide) h21 ck20

private def p19 : Recipe := ⟨591,99848,0xbd82d219d17c1b600bd8f2be0ff323d900bd974871bc24bae00b9d635200f5a31b00bb0f882a6a24b3400bb2449c45f7397c00b33c406ee51244000b541f8d5bf593ed00b5a63cf749ae27d00c7017f46745311a00c1607a10dbaa23500c542653f4d8b6d000bfa91f18086f73600c35e82dfdfd32b700bd9ccf31c1e5b9400c1398e22478153800bb31759686a9bf700bd6942b180f97ea00b5e39a13660eb6200b56bbd32934bfdb00ad0fb3e6eeca1f5⟩
private def g19 := p19.grid factors row 19 g20
private def v19 := p19.nextRatio factors row 19
private theorem ck19 : p19.check factors row 19 g20 v20 = true := by decide +kernel
private theorem h19 : Suffix factors row 19 g19 v19 :=
  Suffix.extend p19 (by decide) h20 ck19

private def p18 : Recipe := ⟨316,100976,0xb9dafd831ab793600b9e8a5aa9295de90000000000000000000b73298fbced934c00b75dbf0c1b1b5f80000000000000000000afeb03df790d5a500b1be8581155aabf00c33ea497ab6046200bdabfdd85180e8b00c18b435ef0bbba800bd002629892915100bfacdb28b0fa9bd00b9f22886302315d00bd8716bd5c9c60500b77a7640d89205500b9e9b920c60089000b3362c09f52585e00b1dfc909726a4f500a947cdf64a59e2c⟩
private def g18 := p18.grid factors row 18 g19
private def v18 := p18.nextRatio factors row 18
private theorem ck18 : p18.check factors row 18 g19 v19 = true := by decide +kernel
private theorem h18 : Suffix factors row 18 g18 v18 :=
  Suffix.extend p18 (by decide) h19 ck18

private def p17 : Recipe := ⟨373,101133,0xb72d1462f1a9a51000000000000000000000000000000000000b3a417331f15d56000000000000000000000000000000000000ad9a4c4909847c200bf88d686fa7a3c200bb05a6284db241600bde77d1f21c993c00b939d4420d8b05700bd09d7c3d1d3d1800b73388acbcf5a0a00b9e9c7618522bff00b3d2aab2da08a6700b73574af8d8ccaa00af55b058796908600af1fdec6727d4f600a56ae606d9f48b8⟩
private def g17 := p17.grid factors row 17 g18
private def v17 := p17.nextRatio factors row 17
private theorem ck17 : p17.check factors row 17 g18 v18 = true := by decide +kernel
private theorem h17 : Suffix factors row 17 g17 v17 :=
  Suffix.extend p17 (by decide) h18 ck17

private def p16 : Recipe := ⟨454,101354,0xbbeba4d7f84b1fb00b7443c6927dfed000bb3025b0701903800b5838f0636459ca00b949ae62eb7f89f00b3781d80c5e75b900b72a000a01e76d600b11095c2d9e181400b363ff19e4a2a2400ab4e8f46f62caae00ab42db8dfa9fd8200a1638e8a5ab5d71⟩
private def g16 := p16.grid factors row 16 g17
private def v16 := p16.nextRatio factors row 16
private theorem ck16 : p16.check factors row 16 g17 v17 = true := by decide +kernel
private theorem h16 : Suffix factors row 16 g16 v16 :=
  Suffix.extend p16 (by decide) h17 ck16

private def p15 : Recipe := ⟨311,102483,0xafa2f5b9a5d726b00afb044e3baf252500afb9029e20accca00abef5dbbc3373e000ad1e3a70ffe63dd00ad3430d9d071b4e78a533bc8fa104b1200a74422a583f460e00a7abb35e20478ca00b934d731c80190900b391182fa2e406900b778d23e6c42e3300b1d7a06eb049ed000b58f919def893bb00afbef72ab79220900b35c884bd33233f00ad4220a15830a0200af85b65bf53984300a7eb155fa8d02e500a7774550414f504009f02469c54982fc⟩
private def g15 := p15.grid factors row 15 g16
private def v15 := p15.nextRatio factors row 15
private theorem ck15 : p15.check factors row 15 g16 v16 = true := by decide +kernel
private theorem h15 : Suffix factors row 15 g15 v15 :=
  Suffix.extend p15 (by decide) h16 ck15

private def p14 : Recipe := ⟨285,103409,0xad00770435648c100ad07d907fcab7af0000000000000000000a941cf1d623639000a96f60e33782a960000000000000000000a1fa246012eaa6900a3c4d805c78cdc700b579e6178ed3d5200afe54da30c0044e00b3c9bc89fbca3fa00af1b94cc0457c9b00b1e4b2f0e9ab45300ad0cfd3752ea41c00afaec8c81c5118300a98db53385b711d00ad05d419e29ee1400a53b65f6842f69000a3f8e639e3e94ae009b4b46c8f67cb4e⟩
private def g14 := p14.grid factors row 14 g15
private def v14 := p14.nextRatio factors row 14
private theorem ck14 : p14.check factors row 14 g15 v15 = true := by decide +kernel
private theorem h14 : Suffix factors row 14 g14 v14 :=
  Suffix.extend p14 (by decide) h15 ck14

private def p13 : Recipe := ⟨349,103522,0xa94427fe9fd4c69000000000000000000000000000000000000a5b879fa71430170000000000000000000000000000000000009fa9b8980d7d42300b1cfe940069cec800ad27b42ea98f91800b119293b337326900ab5a5d4e4ae8eff00af2b54a00f36e2a00a94b212d297895c00ad0ce62d6ac433300a5e99080f8cde3100a94af0fbec646e400a15d69c1489422400a13257a6438502e0097740aabca890bb⟩
private def g13 := p13.grid factors row 13 g14
private def v13 := p13.nextRatio factors row 13
private theorem ck13 : p13.check factors row 13 g14 v14 = true := by decide +kernel
private theorem h13 : Suffix factors row 13 g13 v13 :=
  Suffix.extend p13 (by decide) h14 ck13

private def p12 : Recipe := ⟨423,103702,0xaf212ad9bd094ea00a96d4b36506bc5400ad5daaa2462654e00a7aaacf5d8bfd3600ab724f0aba7958700a5947539a4a634600a946ff82c319c0a00a31e614304bfb2d00a57e35e3bbd7726009d5cfa51117fd28009d5bb948ff6656000937595722758694⟩
private def g12 := p12.grid factors row 12 g13
private def v12 := p12.nextRatio factors row 12
private theorem ck12 : p12.check factors row 12 g13 v13 = true := by decide +kernel
private theorem h12 : Suffix factors row 12 g12 v12 :=
  Suffix.extend p12 (by decide) h13 ck12

private def p11 : Recipe := ⟨284,104755,0xa1c3bbc66742c8000a1d20bb0d861f3d00a1db720bbfc5bfb009f06f864fe84b07009f2f7758677268b009f468a4adf6c61278974916575551b5e009955b86dd785ddc0099c1bfbcd4316f600ab6a554ee965f9400a5c335ece1a5cb000a9b0975f594580600a5039725c76f3ac00a7c1070d855505c00a1e1d97ac0be10000a57fff3db40d22a009f552ea11acb76f00a1a78b22c651ff0009b01ee82201e24900999d674af5cec85009112bff2644e82e⟩
private def g11 := p11.grid factors row 11 g12
private def v11 := p11.nextRatio factors row 11
private theorem ck11 : p11.check factors row 11 g12 v12 = true := by decide +kernel
private theorem h11 : Suffix factors row 11 g11 v11 :=
  Suffix.extend p11 (by decide) h12 ck11

private def p10 : Recipe := ⟨263,105548,0x9f162f4cf04a2c2009f1e234c806b7b000000000000000000009b58b0ed6fbac14009b88c992329a1b7000000000000000000095118702bb30d8a0095e21427022173900a7bb65515486b8300a3115641d34358700a70732b478fe9ba00a1392b25197b93800a5116b145f4fb08009f23ad175f9c78000a1ddaf820e80b31009ba8caaacf55dc3009f1ea225a07255400974e30eb1bae643009718444b81e26e9008d63d4a309425ab⟩
private def g10 := p10.grid factors row 10 g11
private def v10 := p10.nextRatio factors row 10
private theorem ck10 : p10.check factors row 10 g11 v11 = true := by decide +kernel
private theorem h10 : Suffix factors row 10 g10 v10 :=
  Suffix.extend p10 (by decide) h11 ck10

private def p9 : Recipe := ⟨326,105527,0x9b621bc516f1e5e00000000000000000000000000000000000097db66396b08e0c00000000000000000000000000000000000091ce91b5f18ac3a00a511015bb422cb7009f4e7d7b8cd272800a344c6f7f5e0226009d80a5233eccab700a153b75b20b137a009b69a68b4fa78be009f2c5afe2597cae009907bb9688336a8009b6d3414401dcae009376b7b3078f3ef009356d319cb872630089940aedbe63459⟩
private def g9 := p9.grid factors row 9 g10
private def v9 := p9.nextRatio factors row 9
private theorem ck9 : p9.check factors row 9 g10 v10 = true := by decide +kernel
private theorem h9 : Suffix factors row 9 g9 v9 :=
  Suffix.extend p9 (by decide) h10 ck9

private def p8 : Recipe := ⟨0,105611,0xa155fe783a5c28b009b9f99757f93068009f963fb642371090099dd08344a3d9a0009da7211422ca36e0097bd35b86e6725b009b70268bfdc8dad0095378972555ad330097a9f17a2c55147008f7cdca52e132b0008f889b3bd5e0ca500857b9ae7cc797af⟩
private def g8 := p8.grid factors row 8 g9
private def v8 := p8.nextRatio factors row 8
private theorem ck8 : p8.check factors row 8 g9 v9 = true := by decide +kernel
private theorem h8 : Suffix factors row 8 g8 v8 :=
  Suffix.extend p8 (by decide) h9 ck8

private def p7 : Recipe := ⟨0,106282,0x93fa7cdfc805ac6009504c8fe7cd744d009509d159cd7f9d500912a679cd55b0f8009154e50bb1e0cc400916cea488af8b7400896afb1abb2481a008b90ed7ff9f68b9008bfedea16167c59009da8e961a74f9630099018607f607e3a009bf4489ae98d0c70097244e49778e794009b00b591d25e28100950d268a7bb4edb0097b348cb7f295de00917c02c7c0bbfe00093e11e0ef4cb26c008d224cc667f88b9008bacd07bc009a7e0083198e5aae69e5e⟩
private def g7 := p7.grid factors row 7 g8
private def v7 := p7.nextRatio factors row 7
private theorem ck7 : p7.check factors row 7 g8 v8 = true := by decide +kernel
private theorem h7 : Suffix factors row 7 g7 v7 :=
  Suffix.extend p7 (by decide) h8 ck7

private def p6 : Recipe := ⟨0,106527,0x913b52e5b955d5f009143e83d9838b1a00000000000000000008d8cf516f180326008dc0ab48ea6120e0000000000000000000873280ecbbe687100891ece3c9d6d543009b01753d7136a3f009537c52316507ec00992f194c7ceca0d0093626e4454316e5009739474a78dfc52009149cae28b0c28f0095111e6d5f5a255008de286f7577e41900914a0bd3b76ebaa008982fe977dbc21400892942d68cd3de4007f75ad9cea18f1b⟩
private def g6 := p6.grid factors row 6 g7
private def v6 := p6.nextRatio factors row 6
private theorem ck6 : p6.check factors row 6 g7 v7 = true := by decide +kernel
private theorem h6 : Suffix factors row 6 g6 v6 :=
  Suffix.extend p6 (by decide) h7 ck6

private def p5 : Recipe := ⟨0,105938,0x8d8653ab7d5cbda0000000000000000000000000000000000008b0567685d97a9300000000000000000000000000000000000083aed3f60011d9c00973217da4a5e794009172ec3c6090ad600956a4d827bb4474008fa88b560717227009379b43fff5812f008d8e7289d8cc5df00914cf75f71cadb6008b21c6644cf0ba8008d925330579521500858e617371ba4c70083ffe11ce8b32e20077692f2e4695192⟩
private def g5 := p5.grid factors row 5 g6
private def v5 := p5.nextRatio factors row 5
private theorem ck5 : p5.check factors row 5 g6 v6 = true := by decide +kernel
private theorem h5 : Suffix factors row 5 g5 v5 :=
  Suffix.extend p5 (by decide) h6 ck5

private def p4 : Recipe := ⟨0,105816,0x9362efd027b4520008dadcfdba7b861f0091a39c9fa8ec289008beab470ea52999008fb1c5a965683b40089c4e155138398a008d73875d83fa8d40087325cd52eac1630089959f4eefafecd00810c27cdc878d0f007d0a3a54b3d9192006fdfe655dd71c31⟩
private def g4 := p4.grid factors row 4 g5
private def v4 := p4.nextRatio factors row 4
private theorem ck4 : p4.check factors row 4 g5 v5 = true := by decide +kernel
private theorem h4 : Suffix factors row 4 g4 v4 :=
  Suffix.extend p4 (by decide) h5 ck4

private def p3 : Recipe := ⟨0,107126,0x85b182092f6c34f0085c672767567de10085d24d8dc5d52ec008199c702d75fa990083011464671194200831ac6350b4e7d300775c67e5c244642007b9973130531a25007d1779cf080fbc7008f92edbe7dd51f80089e56556ced03b3008dd392861328fb800890e9908f03b66c008bd13309d2de48f0085da619a70d919f008971e51be12352500832b01c0fb791480085527e407ee42b5007d43ab0cbca3bcb0073d076c26052bb300000000000000000⟩
private def g3 := p3.grid factors row 3 g4
private def v3 := p3.nextRatio factors row 3
private theorem ck3 : p3.check factors row 3 g4 v4 = true := by decide +kernel
private theorem h3 : Suffix factors row 3 g3 v3 :=
  Suffix.extend p3 (by decide) h4 ck3

private def p2 : Recipe := ⟨0,109134,0x81bea2cf9a8443e0081d1e5fae634b8f00000000000000000007da87c2939a2ef2007f086c792716b39000000000000000000073066f1e58a85ee0077a636279d8b600008bb03daf17a67bf00870253450d07bbe0089eb8ff1e3d4991008519aea3dfa8aa30087dd8c3c0a61e290081deb0f312445fe0085771192e00b95b007f289de597e406e00816f64f2b7e905a00794e1b5f2f009ff0000000000000000000000000000000000⟩
private def g2 := p2.grid factors row 2 g3
private def v2 := p2.nextRatio factors row 2
private theorem ck2 : p2.check factors row 2 g3 v3 = true := by decide +kernel
private theorem h2 : Suffix factors row 2 g2 v2 :=
  Suffix.extend p2 (by decide) h3 ck2

private def p1 : Recipe := ⟨0,110447,0x7dce28cf36f225e00000000000000000000000000000000000079da8c1a7bc8de00000000000000000000000000000000000006f0e9d2209b99030087bd79ce9418b08008308e2d2c615f790085f4ab8e59c339200811d564249f1c140083e08f4d1112975007dddc19c07c92200081765d0363a2f73007b1e48c7db18733007d6f8b91b9611730073f8be84410a8600000000000000000000000000000000000⟩
private def g1 := p1.grid factors row 1 g2
private def v1 := p1.nextRatio factors row 1
private theorem ck1 : p1.check factors row 1 g2 v2 = true := by decide +kernel
private theorem h1 : Suffix factors row 1 g1 v1 :=
  Suffix.extend p1 (by decide) h2 ck1

private def p0 : Recipe := ⟨0,111485,0x83bf68daefdd508007f08f99b7b67be70081f12b0d3eebe76007d19a115dd2a5a8007fd3e67d04ba0170079c99f3c07ce05d007d5cfe62864ae540075e6e13adcac19e00792c3771346dfa0006b438338d6d10250000000000000000000000000000000000⟩
private def g0 := p0.grid factors row 0 g1
private def v0 := p0.nextRatio factors row 0
private theorem ck0 : p0.check factors row 0 g1 v1 = true := by decide +kernel
private theorem h0 : Suffix factors row 0 g0 v0 :=
  Suffix.extend p0 (by decide) h1 ck0

def ceiling : ℕ := 109751006053008664549138504084104940449168251152106945315037450

theorem bound : Bound factors row ceiling :=
  h0.bound ceiling (by decide +kernel)

#print axioms bound
end Fast.R30K2N61
end Short2755.Primary.RootGame.Alias29.Reentry.Uniform2754.HighSource.LateCount.Full.Alive.Prefix.Weighted
